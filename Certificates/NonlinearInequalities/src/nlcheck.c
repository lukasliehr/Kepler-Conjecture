/* nlcheck.c -- rigorous verification of nonlinear inequalities on boxes.
 *
 * Problem format (text, produced by the front end ineqfront.py):
 *   P <id>
 *   N <nvars>
 *   B <lo_1> <hi_1> ... <lo_n> <hi_n>      (hex doubles; the box already rounded outward)
 *   K <nnodes>
 *   <node lines>                           (see below)
 *   O <ndisj> <node_1> ... <node_ndisj>    (claim: for every x in the box, some f_k(x) < 0)
 *   E
 * Node lines (index = line order, operands refer to earlier nodes):
 *   c <lo> <hi>      constant interval        v <k>        variable x_k (0-based)
 *   + a b   - a b   * a b   / a b             n a  (negation)
 *   s a (sqrt)      t a (atan)   q a (square)  r a (reciprocal)   p a <k> (power k>=0)
 *   m a  (matan: atan(sqrt u)/sqrt u, analytic continuation, value 1 at 0; requires u>-1)
 *
 * Proof search: branch and bound.  On a box B every node is evaluated in second-order
 * interval automatic differentiation (value, gradient and Hessian enclosures over B) and
 * in first-order mode at the centre c of B.  For each disjunct f the Taylor bound
 *     f(x) <= f(c) + sum_i |f_i(c)| r_i + 1/2 sum_{i,j} |f_ij(B)| r_i r_j
 * (diagonal terms use max(f_ii(B),0)) and the direct interval bound are used.
 * Rules (each recorded in the certificate):
 *   L k     : leaf; upper bound of f_k on B is < 0.
 *   D mask  : disjuncts outside mask are >= 0 on all of B and are dropped below this node.
 *   M i s   : every remaining disjunct is monotone in x_i on B in the same direction;
 *             replace B_i by the endpoint s (0 = lo, 1 = hi) where all remaining f are largest.
 *   S i     : split B_i at m = lo + (hi-lo)/2 into [lo,m] and [m,hi].
 * Certificate: preorder text stream of these rules, one problem per block.
 * Checker mode re-evaluates every rule independently (same arithmetic kernel ia.h).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include "ia.h"

#define MAXV 6
#define NH 21
static inline int hidx(int i, int j) { if (i < j) { int t = i; i = j; j = t; } return i * (i + 1) / 2 + j; }

typedef struct { I v; I g[MAXV]; I h[NH]; } T2;

enum { OP_C, OP_V, OP_ADD, OP_SUB, OP_MUL, OP_DIV, OP_NEG, OP_SQRT, OP_ATAN, OP_SQR, OP_RECIP, OP_POW, OP_MATAN, OP_SIN, OP_COS };
typedef struct { int op, a, b, k; I c; } Node;

typedef struct {
  char id[256];
  int n, nn, nd;
  I box[MAXV];
  Node *nodes;
  int *out;
  int *strict;   /* 1: claim f<0 ; 0: claim f<=0 */
  int *isc;      /* node does not depend on the variables */
  I *cval;       /* its value, computed once */
} Prob;

/* ---------- second-order AD over intervals ---------- */
static int NVAR;  /* number of variables of the current problem */
static int NHV;   /* number of Hessian entries */

static void t2_zero_derivs(T2 *r) { for (int i = 0; i < NVAR; i++) r->g[i] = ipt(0); for (int i = 0; i < NHV; i++) r->h[i] = ipt(0); }

static void t2_unary(T2 *r, const T2 *u, I f0, I f1, I f2, int hess) {
  r->v = f0;
  for (int i = 0; i < NVAR; i++) r->g[i] = ia_mul(f1, u->g[i]);
  if (hess)
    for (int i = 0; i < NVAR; i++)
      for (int j = 0; j <= i; j++) {
        int k = hidx(i, j);
        r->h[k] = ia_add(ia_mul(f2, ia_mul(u->g[i], u->g[j])), ia_mul(f1, u->h[k]));
      }
}

/* matan(u) = sum_{n>=0} (-u)^n/(2n+1) for |u|<1; = atan(sqrt u)/sqrt u for u>0; = atanh(sqrt(-u))/sqrt(-u) for u<0.
   We only support u in [-0.5, inf) here (enough for Flyspeck's uses); derivatives via the series near 0. */
static I matan_series(I u, int deriv) {
  /* derivative d of sum (-1)^n u^n/(2n+1); |u| <= 0.5, 60 terms, tail bounded geometrically */
  I s = ipt(0);
  double m = ia_mag(u);
  int N = 60;
  for (int n = deriv; n < N; n++) {
    double coef = 1.0 / (2.0 * n + 1.0);
    /* falling factorial n (n-1) ... (n-deriv+1) */
    double ff = 1.0; for (int t = 0; t < deriv; t++) ff *= (double)(n - t);
    I c = ia_div(ipt(ff), ipt(2.0 * n + 1.0)); (void)coef;
    if (n & 1) c = ia_neg(c);
    s = ia_add(s, ia_mul(c, ia_pown(u, n - deriv)));
  }
  /* tail: sum_{n>=N} n^deriv m^(n-deriv) <= N^deriv m^(N-deriv) / (1-m)^(deriv+1) (crude, valid for m<=0.5) */
  double t = 1.0; for (int k = 0; k < deriv; k++) t = up(t * (double)N);
  for (int k = 0; k < N - deriv; k++) t = up(t * m);
  double den = 1.0; for (int k = 0; k <= deriv; k++) den = dn(den * (1.0 - m));
  t = up(t / den);
  return ia(dn(s.lo - t), up(s.hi + t));
}
static I matan_val(I u) {
  if (u.lo >= -0.5 && u.hi <= 0.5) return matan_series(u, 0);
  if (u.lo > 0) {                       /* atan(sqrt u)/sqrt u is decreasing in u > 0 */
    I a = ia_sqrt(ipt(u.lo)), b = ia_sqrt(ipt(u.hi));
    I fa = ia_div(ia_atan(a), a), fb = ia_div(ia_atan(b), b);
    return ia(fb.lo, fa.hi);
  }
  /* split at 0.5 */
  if (u.lo >= -0.5) {
    I p1 = matan_series(ia(u.lo, 0.5), 0);
    I p2 = matan_val(ia(0.5, u.hi));
    return ia_hull(p1, p2);
  }
  return ia(NAN, NAN);
}
/* derivatives: matan'(u) and matan''(u). For u>0 use closed forms
   f = atan(s)/s, s = sqrt u;  f' = (1/(1+u) - f)/(2u);  f'' = (-1/(1+u)^2 - 3 f')/(2u)  */
static void matan_derivs(I u, I *f1, I *f2) {
  if (u.lo >= -0.5 && u.hi <= 0.5) { *f1 = matan_series(u, 1); *f2 = matan_series(u, 2); return; }
  if (u.lo >= 0.25) {
    I f = matan_val(u);
    I one = ipt(1.0), opu = ia_add(one, u);
    I d1 = ia_div(ia_sub(ia_recip(opu), f), ia_scale(u, 2.0));
    I d2 = ia_div(ia_sub(ia_neg(ia_recip(ia_sqr(opu))), ia_scale(d1, 3.0)), ia_scale(u, 2.0));
    *f1 = d1; *f2 = d2; return;
  }
  if (u.lo >= -0.5) {   /* straddles: hull of both representations */
    I a1, a2, b1, b2;
    matan_derivs(ia(u.lo, 0.5), &a1, &a2);
    matan_derivs(ia(0.25, u.hi), &b1, &b2);
    *f1 = ia_hull(a1, b1); *f2 = ia_hull(a2, b2); return;
  }
  *f1 = ia(NAN, NAN); *f2 = ia(NAN, NAN);
}

/* evaluate node list; mode hess=1: full; hess=0: value+gradient only */
/* Centred-form mode ("CF" certificates): during the evaluation over a box, the enclosure of every
   node value is intersected with  v(c) + sum_i g_i(B) [-r_i, r_i]  (c the centre, r the radii,
   g_i(B) the enclosure of the partial derivative over the box); both are valid enclosures. */
static int CFMODE = 0;
static const T2 *CF_VC = NULL;
static double CF_R[MAXV];

static void eval_nodes(const Prob *P, const I *x, int hess, T2 *val) {
  for (int t = 0; t < P->nn; t++) {
    const Node *nd = &P->nodes[t];
    T2 *r = &val[t];
    if (P->isc && P->isc[t] && P->cval) { r->v = P->cval[t]; t2_zero_derivs(r); continue; }
    switch (nd->op) {
      case OP_C: r->v = nd->c; t2_zero_derivs(r); break;
      case OP_V: r->v = x[nd->k]; t2_zero_derivs(r); r->g[nd->k] = ipt(1.0); break;
      case OP_ADD: { const T2 *a = &val[nd->a], *b = &val[nd->b];
        r->v = ia_add(a->v, b->v);
        for (int i = 0; i < NVAR; i++) r->g[i] = ia_add(a->g[i], b->g[i]);
        if (hess) for (int i = 0; i < NHV; i++) r->h[i] = ia_add(a->h[i], b->h[i]);
        break; }
      case OP_SUB: { const T2 *a = &val[nd->a], *b = &val[nd->b];
        r->v = ia_sub(a->v, b->v);
        for (int i = 0; i < NVAR; i++) r->g[i] = ia_sub(a->g[i], b->g[i]);
        if (hess) for (int i = 0; i < NHV; i++) r->h[i] = ia_sub(a->h[i], b->h[i]);
        break; }
      case OP_NEG: { const T2 *a = &val[nd->a];
        r->v = ia_neg(a->v);
        for (int i = 0; i < NVAR; i++) r->g[i] = ia_neg(a->g[i]);
        if (hess) for (int i = 0; i < NHV; i++) r->h[i] = ia_neg(a->h[i]);
        break; }
      case OP_MUL: { const T2 *a = &val[nd->a], *b = &val[nd->b];
        r->v = ia_mul(a->v, b->v);
        for (int i = 0; i < NVAR; i++) r->g[i] = ia_add(ia_mul(a->g[i], b->v), ia_mul(a->v, b->g[i]));
        if (hess)
          for (int i = 0; i < NVAR; i++)
            for (int j = 0; j <= i; j++) {
              int k = hidx(i, j);
              I s = ia_add(ia_mul(a->h[k], b->v), ia_mul(a->v, b->h[k]));
              s = ia_add(s, ia_add(ia_mul(a->g[i], b->g[j]), ia_mul(a->g[j], b->g[i])));
              r->h[k] = s;
            }
        break; }
      case OP_RECIP: case OP_DIV: {
        const T2 *b = &val[nd->op == OP_DIV ? nd->b : nd->a];
        T2 rb; I u = b->v;
        I f0 = ia_recip(u), f1 = ia_neg(ia_sqr(f0)), f2 = ia_scale(ia_mul(f0, ia_sqr(f0)), 2.0);
        t2_unary(&rb, b, f0, f1, f2, hess);
        if (nd->op == OP_RECIP) { *r = rb; break; }
        const T2 *a = &val[nd->a];
        r->v = ia_mul(a->v, rb.v);
        for (int i = 0; i < NVAR; i++) r->g[i] = ia_add(ia_mul(a->g[i], rb.v), ia_mul(a->v, rb.g[i]));
        if (hess)
          for (int i = 0; i < NVAR; i++)
            for (int j = 0; j <= i; j++) {
              int k = hidx(i, j);
              I s = ia_add(ia_mul(a->h[k], rb.v), ia_mul(a->v, rb.h[k]));
              s = ia_add(s, ia_add(ia_mul(a->g[i], rb.g[j]), ia_mul(a->g[j], rb.g[i])));
              r->h[k] = s;
            }
        /* tighter value: direct division */
        I dv = ia_div(a->v, b->v);
        if (dv.lo > r->v.lo) r->v.lo = dv.lo;
        if (dv.hi < r->v.hi) r->v.hi = dv.hi;
        break; }
      case OP_SQRT: { const T2 *a = &val[nd->a]; I u = a->v;
        I f0 = ia_sqrt(u);
        I f1 = ia_recip(ia_scale(f0, 2.0));
        I f2 = ia_neg(ia_recip(ia_scale(ia_mul(u, f0), 4.0)));
        t2_unary(r, a, f0, f1, f2, hess); break; }
      case OP_ATAN: { const T2 *a = &val[nd->a]; I u = a->v;
        I d = ia_add(ipt(1.0), ia_sqr(u));
        I f0 = ia_atan(u), f1 = ia_recip(d), f2 = ia_neg(ia_div(ia_scale(u, 2.0), ia_sqr(d)));
        t2_unary(r, a, f0, f1, f2, hess); break; }
      case OP_SQR: { const T2 *a = &val[nd->a]; I u = a->v;
        t2_unary(r, a, ia_sqr(u), ia_scale(u, 2.0), ipt(2.0), hess); break; }
      case OP_POW: { const T2 *a = &val[nd->a]; I u = a->v; int k = nd->k;
        if (k == 0) { r->v = ipt(1.0); t2_zero_derivs(r); break; }
        I f0 = ia_pown(u, k);
        I f1 = ia_scale(ia_pown(u, k - 1), (double)k);
        I f2 = (k >= 2) ? ia_scale(ia_pown(u, k - 2), (double)k * (double)(k - 1)) : ipt(0);
        t2_unary(r, a, f0, f1, f2, hess); break; }
      case OP_MATAN: { const T2 *a = &val[nd->a]; I u = a->v;
        I f0 = matan_val(u), f1, f2;
        matan_derivs(u, &f1, &f2);
        t2_unary(r, a, f0, f1, f2, hess); break; }
      case OP_SIN: { const T2 *a = &val[nd->a]; I u = a->v;
        t2_unary(r, a, ia_sin(u), ia_cos(u), ia_neg(ia_sin(u)), hess); break; }
      case OP_COS: { const T2 *a = &val[nd->a]; I u = a->v;
        t2_unary(r, a, ia_cos(u), ia_neg(ia_sin(u)), ia_neg(ia_cos(u)), hess); break; }
      default: fprintf(stderr, "bad op\n"); exit(2);
    }
    if (CF_VC && hess && !ia_isnan(r->v)) {
      I cv = CF_VC[t].v; double lo = cv.lo, hi = cv.hi;
      int ok = !ia_isnan(cv) && isfinite(lo) && isfinite(hi);
      for (int i = 0; i < P->n && ok; i++) {
        I g = r->g[i];
        if (ia_isnan(g) || !isfinite(g.lo) || !isfinite(g.hi)) { ok = 0; break; }
        double e = up(ia_mag(g) * CF_R[i]);
        lo = dn(lo - e); hi = up(hi + e);
      }
      if (ok && lo <= r->v.hi && hi >= r->v.lo) {
        if (lo > r->v.lo) r->v.lo = lo;
        if (hi < r->v.hi) r->v.hi = hi;
      }
    }
  }
}

/* ---------- bounds ---------- */
typedef struct { double ub, lb; I grad[MAXV]; int ok; } Bnd;

static T2 *VB, *VC;   /* work arrays */

static void bounds(const Prob *P, const I *B, Bnd *bd) {
  I c[MAXV]; double r[MAXV];
  for (int i = 0; i < P->n; i++) {
    double m = B[i].lo + (B[i].hi - B[i].lo) * 0.5;
    if (!(m >= B[i].lo && m <= B[i].hi)) m = B[i].lo;
    c[i] = ipt(m);
    double r1 = up(m - B[i].lo), r2 = up(B[i].hi - m);
    r[i] = r1 > r2 ? r1 : r2;
  }
  if (CFMODE) {
    eval_nodes(P, c, 0, VC);
    for (int i = 0; i < P->n; i++) CF_R[i] = r[i];
    CF_VC = VC; eval_nodes(P, B, 1, VB); CF_VC = NULL;
  } else {
    eval_nodes(P, B, 1, VB);
    eval_nodes(P, c, 0, VC);
  }
  for (int d = 0; d < P->nd; d++) {
    const T2 *fb = &VB[P->out[d]], *fc = &VC[P->out[d]];
    Bnd *b = &bd[d];
    b->ok = !(ia_isnan(fb->v) || ia_isnan(fc->v));
    double ub = fb->v.hi, lb = fb->v.lo;
    /* Taylor bound */
    double tu = fc->v.hi, tl = fc->v.lo, q = 0;
    int tay_ok = !ia_isnan(fc->v) && isfinite(fc->v.hi) && isfinite(fc->v.lo);
    for (int i = 0; i < P->n; i++) {
      double gm = ia_mag(fc->g[i]);
      if (!isfinite(gm)) tay_ok = 0;
      tu = up(tu + up(gm * r[i])); tl = dn(tl - up(gm * r[i]));
    }
    double qu = 0, ql = 0;
    for (int i = 0; i < P->n; i++)
      for (int j = 0; j <= i; j++) {
        I h = fb->h[hidx(i, j)];
        if (ia_isnan(h) || !isfinite(h.lo) || !isfinite(h.hi)) { tay_ok = 0; continue; }
        double rr = up(r[i] * r[j]);
        if (i == j) {
          double hp = h.hi > 0 ? h.hi : 0, hn = h.lo < 0 ? -h.lo : 0;
          qu = up(qu + up(0.5 * up(hp * rr)));
          ql = up(ql + up(0.5 * up(hn * rr)));
        } else {
          double hm = ia_mag(h);
          qu = up(qu + up(hm * rr)); ql = up(ql + up(hm * rr));
        }
      }
    (void)q;
    if (tay_ok) {
      tu = up(tu + qu); tl = dn(tl - ql);
      if (tu < ub) ub = tu;
      if (tl > lb) lb = tl;
    }
    b->ub = ub; b->lb = lb;
    for (int i = 0; i < P->n; i++) b->grad[i] = fb->g[i];
    if (ia_isnan(fb->v)) { b->ub = INFINITY; b->lb = -INFINITY; }
  }
}

static inline int leaf_ok(const Prob *P, const Bnd *b, int d) { return b->ok && (P->strict[d] ? b->ub < 0 : b->ub <= 0); }
static inline int drop_ok(const Prob *P, const Bnd *b, int d) { return b->ok && (P->strict[d] ? b->lb >= 0 : b->lb > 0); }

/* ---------- prover ---------- */
static long NBOX, MAXBOX = 200000000L;
static FILE *CERT;
static int MAXDEPTH = 200;
static int VERBOSE = 0;
static int SPLITMODE = 0;   /* 0: weighted by the gradient of the best disjunct; 1: relatively widest variable */

static int prove(const Prob *P, I *B, unsigned mask, int depth) {
  if (++NBOX > MAXBOX) return 0;
  if (depth > MAXDEPTH) return 0;
  Bnd bd[32];
  bounds(P, B, bd);
  /* leaf */
  int best = -1; double bestub = INFINITY;
  for (int d = 0; d < P->nd; d++) if (mask >> d & 1) {
    if (leaf_ok(P, &bd[d], d)) { if (CERT) fprintf(CERT, "L %d\n", d); return 1; }
    if (bd[d].ub < bestub) { bestub = bd[d].ub; best = d; }
  }
  /* drop disjuncts that are >= 0 on all of B */
  unsigned nm = mask;
  for (int d = 0; d < P->nd; d++) if ((mask >> d & 1) && drop_ok(P, &bd[d], d)) nm &= ~(1u << d);
  if (nm == 0) {
    if (VERBOSE) { fprintf(stderr, "COUNTEREXAMPLE REGION %s:", P->id);
      for (int i = 0; i < P->n; i++) fprintf(stderr, " [%.17g,%.17g]", B[i].lo, B[i].hi); fprintf(stderr, "\n"); }
    return 0;
  }
  if (nm != mask) { if (CERT) fprintf(CERT, "D %u\n", nm); mask = nm; }
  /* monotonicity */
  for (int i = 0; i < P->n; i++) {
    if (B[i].lo == B[i].hi) continue;
    int inc = 1, dec = 1;
    for (int d = 0; d < P->nd; d++) if (mask >> d & 1) {
      if (!bd[d].ok) { inc = dec = 0; break; }
      if (!(bd[d].grad[i].lo >= 0)) inc = 0;
      if (!(bd[d].grad[i].hi <= 0)) dec = 0;
    }
    if (inc || dec) {
      I save = B[i];
      if (inc) B[i] = ipt(save.hi); else B[i] = ipt(save.lo);
      if (CERT) fprintf(CERT, "M %d %d\n", i, inc ? 1 : 0);
      int ok = prove(P, B, mask, depth + 1);
      B[i] = save;
      return ok;
    }
  }
  /* split: if an active disjunct is undefined on B, the relatively widest variable; otherwise the
     variable with largest contribution in the best disjunct */
  int si = -1; double sc = -1, anybad = 0;
  for (int d = 0; d < P->nd; d++) if ((mask >> d & 1) && !bd[d].ok) anybad = 1;
  if (anybad || SPLITMODE == 1)
    for (int i = 0; i < P->n; i++) {
      double w = B[i].hi - B[i].lo; if (w <= 0) continue;
      double rel = w / (P->box[i].hi - P->box[i].lo + 1e-300);
      if (rel > sc) { sc = rel; si = i; }
    }
  if (!anybad && SPLITMODE != 1) for (int i = 0; i < P->n; i++) {
    double w = B[i].hi - B[i].lo;
    if (w <= 0) continue;
    double s = w;
    if (best >= 0 && bd[best].ok) {
      double gm = ia_mag(bd[best].grad[i]);
      if (isfinite(gm)) s = w * (gm + 1e-9);
    }
    double rel = w / (P->box[i].hi - P->box[i].lo + 1e-300);
    s = s * 0.9 + 1e-3 * rel;
    if (s > sc) { sc = s; si = i; }
  }
  if (si < 0) return 0;
  double lo = B[si].lo, hi = B[si].hi, m = lo + (hi - lo) * 0.5;
  if (!(m > lo && m < hi)) return 0;
  if (CERT) fprintf(CERT, "S %d\n", si);
  I save = B[si];
  B[si] = ia(lo, m);
  int ok = prove(P, B, mask, depth + 1);
  if (ok) { B[si] = ia(m, hi); ok = prove(P, B, mask, depth + 1); }
  B[si] = save;
  return ok;
}


/* Search with fallback: first the default split rule with a budget of FB_LIMIT boxes, then the
   other rule with the full budget.  Only the tree of the successful attempt is written to the
   certificate (the checker follows the recorded splits, whatever rule produced them). */
static long FB_LIMIT = 3000000L;
static int prove_with_fallback(const Prob *P, I *B, unsigned mask) {
  long maxbox0 = MAXBOX, total = 0; int mode0 = SPLITMODE, ok = 0;
  for (int att = 0; att < 2 && !ok; att++) {
    FILE *real = CERT, *tmp = real ? tmpfile() : NULL;
    if (real && !tmp) { fprintf(stderr, "tmpfile failed\n"); exit(2); }
    CERT = tmp; NBOX = 0;
    MAXBOX = (att == 0 && FB_LIMIT < maxbox0) ? FB_LIMIT : maxbox0;
    SPLITMODE = att == 0 ? mode0 : 1 - mode0;
    ok = prove(P, B, mask, 0);
    total += NBOX; CERT = real;
    if (ok && tmp) { rewind(tmp); int ch; while ((ch = fgetc(tmp)) != EOF) fputc(ch, real); }
    if (tmp) fclose(tmp);
  }
  MAXBOX = maxbox0; SPLITMODE = mode0; NBOX = total;
  return ok;
}

/* ---------- checker ---------- */
static FILE *CIN;
static int check(const Prob *P, I *B, unsigned mask, int depth) {
  char tag[4]; int a, b; unsigned u;
  if (fscanf(CIN, "%3s", tag) != 1) return 0;
  NBOX++;
  if (tag[0] == 'L') {
    if (fscanf(CIN, "%d", &a) != 1 || a < 0 || a >= P->nd || !(mask >> a & 1)) return 0;
    Bnd bd[32]; bounds(P, B, bd);
    return leaf_ok(P, &bd[a], a);
  }
  if (tag[0] == 'D') {
    if (fscanf(CIN, "%u", &u) != 1) return 0;
    Bnd bd[32]; bounds(P, B, bd);
    for (int d = 0; d < P->nd; d++)
      if ((mask >> d & 1) && !(u >> d & 1)) { if (!drop_ok(P, &bd[d], d)) return 0; }
    if (u & ~mask) return 0;
    return check(P, B, u, depth + 1);
  }
  if (tag[0] == 'M') {
    if (fscanf(CIN, "%d %d", &a, &b) != 2 || a < 0 || a >= P->n) return 0;
    Bnd bd[32]; bounds(P, B, bd);
    for (int d = 0; d < P->nd; d++) if (mask >> d & 1) {
      if (!bd[d].ok) return 0;
      if (b == 1 && !(bd[d].grad[a].lo >= 0)) return 0;
      if (b == 0 && !(bd[d].grad[a].hi <= 0)) return 0;
    }
    I save = B[a]; B[a] = ipt(b ? save.hi : save.lo);
    int ok = check(P, B, mask, depth + 1); B[a] = save; return ok;
  }
  if (tag[0] == 'S') {
    if (fscanf(CIN, "%d", &a) != 1 || a < 0 || a >= P->n) return 0;
    double lo = B[a].lo, hi = B[a].hi, m = lo + (hi - lo) * 0.5;
    if (!(m > lo && m < hi)) return 0;
    I save = B[a];
    B[a] = ia(lo, m); int ok = check(P, B, mask, depth + 1);
    if (ok) { B[a] = ia(m, hi); ok = check(P, B, mask, depth + 1); }
    B[a] = save; return ok;
  }
  return 0;
}


/* ---------- sharp inequalities: monotonicity towards a corner ----------
 * A problem whose id contains "corner f1...fn" (fi = 1: f decreasing in x_i, 0: increasing) with a
 * single output f is proved by showing, on a subdivision of the box, that each partial derivative
 * of f in a variable of positive width has the stated sign.  Then f(x) <= f(c) on the box, where
 * c_i is the lower end of the box (fi = 1) or the upper end (fi = 0); f(c) = 0 is an exact
 * identity proved in the text.  Certificate: preorder tree of "G" (signs verified) and "S i". */
static int corner_flags(const Prob *P, int *fl) {
  const char *q = NULL;   /* last occurrence: the name of an inequality may contain "corner" */
  for (const char *s = strstr(P->id, "corner "); s; s = strstr(s + 7, "corner ")) q = s;
  if (!q || P->nd != 1) return 0;
  q += 7;
  for (int i = 0; i < P->n; i++) { if (q[i] != '0' && q[i] != '1') return 0; fl[i] = q[i] - '0'; }
  return 1;
}
static int corner_bad(const Prob *P, const I *B, const int *fl, int *worst) {
  /* enclosure of each partial derivative over B: the direct interval enclosure, intersected with
     the Taylor enclosure  g_i(c) + sum_j H_ij(B) [-r_j, r_j]  (c the centre, r the half-widths) */
  I c[MAXV]; double r[MAXV];
  for (int i = 0; i < P->n; i++) {
    double m = B[i].lo + (B[i].hi - B[i].lo) * 0.5;
    if (!(m >= B[i].lo && m <= B[i].hi)) m = B[i].lo;
    c[i] = ipt(m);
    double r1 = up(m - B[i].lo), r2 = up(B[i].hi - m);
    r[i] = r1 > r2 ? r1 : r2;
  }
  eval_nodes(P, B, 1, VB);
  eval_nodes(P, c, 0, VC);
  const T2 *fb = &VB[P->out[0]], *fc = &VC[P->out[0]];
  int bad = 0; double ww = -1; *worst = -1;
  for (int i = 0; i < P->n; i++) {
    if (B[i].lo == B[i].hi) continue;
    I g = fb->g[i];
    double tl = fc->g[i].lo, tu = fc->g[i].hi; int tok = isfinite(tl) && isfinite(tu);
    for (int j = 0; j < P->n && tok; j++) {
      I h = fb->h[hidx(i, j)];
      if (ia_isnan(h) || !isfinite(h.lo) || !isfinite(h.hi)) { tok = 0; break; }
      double e = up(ia_mag(h) * r[j]);
      tl = dn(tl - e); tu = up(tu + e);
    }
    if (tok) { if (ia_isnan(g) || tl > g.lo) g.lo = tl; if (ia_isnan(g) || tu < g.hi) g.hi = tu; }
    int ok = !(g.lo != g.lo) && !(g.hi != g.hi) && (fl[i] ? g.hi <= 0 : g.lo >= 0);
    if (!ok) { bad = 1; double w = B[i].hi - B[i].lo; if (w > ww) { ww = w; *worst = i; } }
  }
  return bad;
}
static int prove_corner(const Prob *P, I *B, const int *fl, int depth) {
  if (++NBOX > MAXBOX || depth > MAXDEPTH) return 0;
  int si; if (!corner_bad(P, B, fl, &si)) { if (CERT) fprintf(CERT, "G\n"); return 1; }
  if (si < 0) return 0;
  double lo = B[si].lo, hi = B[si].hi, m = lo + (hi - lo) * 0.5;
  if (!(m > lo && m < hi)) return 0;
  if (CERT) fprintf(CERT, "S %d\n", si);
  I save = B[si];
  B[si] = ia(lo, m); int ok = prove_corner(P, B, fl, depth + 1);
  if (ok) { B[si] = ia(m, hi); ok = prove_corner(P, B, fl, depth + 1); }
  B[si] = save; return ok;
}
static int check_corner(const Prob *P, I *B, const int *fl, int depth) {
  char tag[4]; int a, si;
  if (fscanf(CIN, "%3s", tag) != 1) return 0;
  NBOX++;
  if (tag[0] == 'G') return !corner_bad(P, B, fl, &si);
  if (tag[0] == 'S') {
    if (fscanf(CIN, "%d", &a) != 1 || a < 0 || a >= P->n) return 0;
    double lo = B[a].lo, hi = B[a].hi, m = lo + (hi - lo) * 0.5;
    if (!(m > lo && m < hi)) return 0;
    I save = B[a];
    B[a] = ia(lo, m); int ok = check_corner(P, B, fl, depth + 1);
    if (ok) { B[a] = ia(m, hi); ok = check_corner(P, B, fl, depth + 1); }
    B[a] = save; return ok;
  }
  return 0;
}

/* ---------- input ---------- */
static int read_prob(FILE *f, Prob *P) {
  char tag[8];
  if (fscanf(f, "%7s", tag) != 1) return 0;
  if (strcmp(tag, "P") != 0) { fprintf(stderr, "expected P\n"); exit(2); }
  if (fscanf(f, " %255[^\n]", P->id) != 1) exit(2);
  if (fscanf(f, " N %d", &P->n) != 1 || P->n < 1 || P->n > MAXV) { fprintf(stderr, "bad N\n"); exit(2); }
  if (fscanf(f, " B") != 0) exit(2);
  for (int i = 0; i < P->n; i++) if (fscanf(f, "%la %la", &P->box[i].lo, &P->box[i].hi) != 2) { fprintf(stderr, "bad B\n"); exit(2); }
  if (fscanf(f, " K %d", &P->nn) != 1) { fprintf(stderr, "bad K\n"); exit(2); }
  P->nodes = calloc(P->nn, sizeof(Node));
  for (int t = 0; t < P->nn; t++) {
    char op[4]; Node *nd = &P->nodes[t];
    if (fscanf(f, "%3s", op) != 1) exit(2);
    switch (op[0]) {
      case 'c': nd->op = OP_C; if (fscanf(f, "%la %la", &nd->c.lo, &nd->c.hi) != 2) exit(2); break;
      case 'v': nd->op = OP_V; if (fscanf(f, "%d", &nd->k) != 1) exit(2); break;
      case '+': nd->op = OP_ADD; if (fscanf(f, "%d %d", &nd->a, &nd->b) != 2) exit(2); break;
      case '-': nd->op = OP_SUB; if (fscanf(f, "%d %d", &nd->a, &nd->b) != 2) exit(2); break;
      case '*': nd->op = OP_MUL; if (fscanf(f, "%d %d", &nd->a, &nd->b) != 2) exit(2); break;
      case '/': nd->op = OP_DIV; if (fscanf(f, "%d %d", &nd->a, &nd->b) != 2) exit(2); break;
      case 'n': nd->op = OP_NEG; if (fscanf(f, "%d", &nd->a) != 1) exit(2); break;
      case 's': nd->op = OP_SQRT; if (fscanf(f, "%d", &nd->a) != 1) exit(2); break;
      case 't': nd->op = OP_ATAN; if (fscanf(f, "%d", &nd->a) != 1) exit(2); break;
      case 'q': nd->op = OP_SQR; if (fscanf(f, "%d", &nd->a) != 1) exit(2); break;
      case 'r': nd->op = OP_RECIP; if (fscanf(f, "%d", &nd->a) != 1) exit(2); break;
      case 'p': nd->op = OP_POW; if (fscanf(f, "%d %d", &nd->a, &nd->k) != 2) exit(2); break;
      case 'm': nd->op = OP_MATAN; if (fscanf(f, "%d", &nd->a) != 1) exit(2); break;
      case 'S': nd->op = OP_SIN; if (fscanf(f, "%d", &nd->a) != 1) exit(2); break;
      case 'C': nd->op = OP_COS; if (fscanf(f, "%d", &nd->a) != 1) exit(2); break;
      default: fprintf(stderr, "bad node op %s\n", op); exit(2);
    }
    if (nd->op != OP_C && nd->op != OP_V) {
      if (nd->a < 0 || nd->a >= t) { fprintf(stderr, "bad operand\n"); exit(2); }
      if ((nd->op == OP_ADD || nd->op == OP_SUB || nd->op == OP_MUL || nd->op == OP_DIV) && (nd->b < 0 || nd->b >= t)) { fprintf(stderr, "bad operand\n"); exit(2); }
    }
    if (nd->op == OP_V && (nd->k < 0 || nd->k >= P->n)) { fprintf(stderr, "bad var\n"); exit(2); }
  }
  P->isc = calloc(P->nn, sizeof(int)); P->cval = NULL;
  for (int t = 0; t < P->nn; t++) {
    Node *nd = &P->nodes[t];
    if (nd->op == OP_C) P->isc[t] = 1;
    else if (nd->op == OP_V) P->isc[t] = 0;
    else {
      int c = P->isc[nd->a];
      if (nd->op == OP_ADD || nd->op == OP_SUB || nd->op == OP_MUL || nd->op == OP_DIV) c = c && P->isc[nd->b];
      P->isc[t] = c;
    }
  }
  if (fscanf(f, " O %d", &P->nd) != 1 || P->nd < 1 || P->nd > 31) { fprintf(stderr, "bad O\n"); exit(2); }
  P->out = calloc(P->nd, sizeof(int));
  for (int d = 0; d < P->nd; d++) if (fscanf(f, "%d", &P->out[d]) != 1 || P->out[d] < 0 || P->out[d] >= P->nn) exit(2);
  P->strict = malloc(sizeof(int) * P->nd); for (int d = 0; d < P->nd; d++) P->strict[d] = 1;
  if (fscanf(f, " %7s", tag) != 1) exit(2);
  if (strcmp(tag, "W") == 0) {
    int k; if (fscanf(f, "%d", &k) != 1 || k != P->nd) exit(2);
    for (int d = 0; d < P->nd; d++) if (fscanf(f, "%d", &P->strict[d]) != 1) exit(2);
    if (fscanf(f, " %7s", tag) != 1) exit(2);
  }
  if (strcmp(tag, "E") != 0) { fprintf(stderr, "expected E\n"); exit(2); }
  return 1;
}

int main(int argc, char **argv) {
  /* usage: nlcheck prove <problems> [cert_out] [maxbox]   |   nlcheck check <problems> <cert_in> */
  if (argc < 3) { fprintf(stderr, "usage: nlcheck prove|check problems [cert]\n"); return 2; }
  int mode_check = strcmp(argv[1], "check") == 0;
  FILE *f = fopen(argv[2], "r"); if (!f) { perror("problems"); return 2; }
  if (!mode_check && argc >= 4 && strcmp(argv[3], "-") != 0) CERT = fopen(argv[3], "w");
  if (!mode_check && argc >= 5) MAXBOX = atol(argv[4]);
  if (mode_check) { CIN = fopen(argv[3], "r"); if (!CIN) { perror("cert"); return 2; } }
  if (getenv("NLVERBOSE")) VERBOSE = 1;
  if (!mode_check && getenv("NLCF")) CFMODE = 1;
  if (getenv("NLSPLIT")) SPLITMODE = atoi(getenv("NLSPLIT"));
  Prob P; int nfail = 0, nprob = 0;
  while (read_prob(f, &P)) {
    nprob++;
    NVAR = P.n; NHV = P.n * (P.n + 1) / 2;
    VB = malloc(sizeof(T2) * P.nn); VC = malloc(sizeof(T2) * P.nn);
    I B[MAXV]; for (int i = 0; i < P.n; i++) B[i] = P.box[i];
    { T2 *tmp = malloc(sizeof(T2) * P.nn); eval_nodes(&P, B, 1, tmp);
      P.cval = malloc(sizeof(I) * P.nn); for (int t = 0; t < P.nn; t++) P.cval[t] = tmp[t].v; free(tmp); }
    unsigned mask = (P.nd >= 32) ? 0xffffffffu : ((1u << P.nd) - 1);
    NBOX = 0; clock_t t0 = clock(); int ok;
    if (mode_check) {
      char tag[8], id[256];
      if (fscanf(CIN, "%7s %255s", tag, id) != 2 || (strcmp(tag, "C") != 0 && strcmp(tag, "CF") != 0)) { fprintf(stderr, "cert header missing\n"); return 2; }
      CFMODE = strcmp(tag, "CF") == 0;
      int fl[MAXV]; ok = corner_flags(&P, fl) ? check_corner(&P, B, fl, 0) : check(&P, B, mask, 0);
      char e[8]; if (ok && (fscanf(CIN, "%7s", e) != 1 || strcmp(e, "Z") != 0)) ok = 0;
    } else {
      if (CERT) { char sid[256]; snprintf(sid, sizeof sid, "%s", P.id); for (char *p = sid; *p; p++) if (*p == ' ') *p = '_'; fprintf(CERT, "%s %s\n", CFMODE ? "CF" : "C", sid); }
      int fl[MAXV]; ok = corner_flags(&P, fl) ? prove_corner(&P, B, fl, 0) : prove_with_fallback(&P, B, mask);
      if (CERT) fprintf(CERT, "Z\n");
    }
    double secs = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("%s %s boxes=%ld time=%.2f\n", ok ? "OK" : "FAIL", P.id, NBOX, secs);
    fflush(stdout);
    if (!ok) nfail++;
    free(VB); free(VC); free(P.nodes); free(P.out); free(P.isc); free(P.cval); free(P.strict);
  }
  printf("SUMMARY problems=%d failures=%d\n", nprob, nfail);
  if (CERT) fclose(CERT);
  return nfail ? 1 : 0;
}
