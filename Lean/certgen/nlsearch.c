/* nlsearch.c -- (C1) search for the trees of bisections that the Lean checker tests.
 *
 * NOT a checker.  The program follows the operations of Kepler/Nonlinear/Kernel.lean in floating point:
 * Taylor models of order two in six variables (28 coefficients and an error bound), with the same rules for
 * sums, products, reciprocals (Newton's iteration and its test), square roots (Taylor polynomial and the
 * range of the defect) and arc tangents.  A box is a leaf of the tree if the model of some disjunct is
 * negative with a margin; otherwise the box is bisected.  The Lean code decides whether a tree is valid
 * (first by `#eval`, then in the kernel); a leaf that fails there is bisected further (`-force FILE`).
 *
 * usage: nlsearch PROBLEM.prob [-maxnodes n] [-margin x] [-policy p] [-look k] [-force FILE] [-v]
 * output: one line  C index leaves nodes kernel_ms status   and one line  T tokens  (prefix notation of the
 * tree: S<i> left right, L<d>).
 *
 * policy 0: bisect the variable with the largest influence on the disjunct that is closest to a proof,
 *           weighted by its width relative to the box of the entry;
 * policy 1: try the bisection of every variable and take the one whose two halves are closest to proofs
 *           (the larger distance of the two halves counts most), minus `-lambda` times the relative width;
 * policy 2: the same with the sum of the two distances;
 * policy 3: as policy 1, but a half that is proved counts as distance 0 (not as -1), so that a bisection which
 *           only cuts off a proved slice is not preferred.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>

#define NV 6
#define NM 28
#define UNIT (1.0 / 17592186044416.0)     /* 2^-44 */
#define MSLOTS 28.0

typedef struct { double c[NM]; double e; int ok; } TM;

static int QIDX[NV][NV];          /* index of t_i t_j */
static int MULT[NM][NM];          /* index of the product of two monomials, or -1 */
static int DEG[NM], VAR1[NM], VAR2[NM];

static void init_tables(void) {
  int k = 1 + NV;
  DEG[0] = 0;
  for (int i = 0; i < NV; i++) { DEG[1 + i] = 1; VAR1[1 + i] = i; }
  for (int i = 0; i < NV; i++) for (int j = i; j < NV; j++) { QIDX[i][j] = QIDX[j][i] = k; DEG[k] = 2; VAR1[k] = i; VAR2[k] = j; k++; }
  for (int a = 0; a < NM; a++) for (int b = 0; b < NM; b++) {
    if (DEG[a] + DEG[b] > 2) MULT[a][b] = -1;
    else if (DEG[a] == 0) MULT[a][b] = b;
    else if (DEG[b] == 0) MULT[a][b] = a;
    else MULT[a][b] = QIDX[VAR1[a]][VAR1[b]];
  }
}

/* ---------- the operations of Core.lean ---------- */
static double sumabs(const TM *a) { double s = 0; for (int i = 0; i < NM; i++) s += fabs(a->c[i]); return s; }
static double rangeX(const TM *a) { return sumabs(a) + a->e; }
static void tm_const(TM *r, double v, double dq) { memset(r->c, 0, sizeof r->c); r->c[0] = v; r->e = dq; r->ok = 1; }
static void tm_add(TM *r, const TM *a, const TM *b) {
  TM t; for (int i = 0; i < NM; i++) t.c[i] = a->c[i] + b->c[i];
  t.e = a->e + b->e; t.ok = a->ok && b->ok; *r = t;
}
static void tm_neg(TM *r, const TM *a) { TM t = *a; for (int i = 0; i < NM; i++) t.c[i] = -a->c[i]; *r = t; }
static void tm_addC(TM *r, const TM *a, double v, double dq) { TM t = *a; t.c[0] += v; t.e += dq; *r = t; }
static void tm_smul(TM *r, const TM *a, double q, double dq) {
  TM t; double s = sumabs(a);
  for (int i = 0; i < NM; i++) t.c[i] = a->c[i] * q;
  t.e = fabs(q) * a->e + dq * (s + a->e) + (MSLOTS + 1) * UNIT; t.ok = a->ok; *r = t;
}
static void tm_mul(TM *r, const TM *a, const TM *b) {
  TM t; memset(t.c, 0, sizeof t.c);
  double drop = 0, sa = 0, sb = 0;
  for (int i = 0; i < NM; i++) { sa += fabs(a->c[i]); sb += fabs(b->c[i]); }
  for (int i = 0; i < NM; i++) {
    double ai = a->c[i]; if (ai == 0) continue;
    for (int j = 0; j < NM; j++) {
      double bj = b->c[j]; if (bj == 0) continue;
      int k = MULT[i][j];
      if (k >= 0) t.c[k] += ai * bj; else drop += fabs(ai * bj);
    }
  }
  t.e = sa * b->e + sb * a->e + a->e * b->e + drop + (MSLOTS + 2) * UNIT;
  t.ok = a->ok && b->ok; *r = t;
}
static void tm_polyonly(TM *r, const TM *a) { TM t = *a; t.e = 0; *r = t; }

/* ---------- reciprocals: opInv ---------- */
static void tm_inv(TM *r, const TM *D) {
  if (!D->ok || D->c[0] == 0) { r->ok = 0; return; }
  double m = D->c[0];
  TM dl; memset(dl.c, 0, sizeof dl.c);
  for (int i = 1; i < NM; i++) dl.c[i] = D->c[i] / m;          /* delta = (D - m) / m, polynomial part */
  dl.e = 0; dl.ok = 1;
  TM d2; tm_mul(&d2, &dl, &dl);
  TM R; memset(R.c, 0, sizeof R.c);
  for (int i = 0; i < NM; i++) R.c[i] = (-dl.c[i] + d2.c[i]) / m;
  R.c[0] += 1 / m; R.e = 0; R.ok = 1;
  TM t; tm_mul(&t, &R, D); tm_neg(&t, &t); tm_addC(&t, &t, 1.0, 0);   /* the defect 1 - R D */
  double eps = rangeX(&t);
  if (!(2 * eps < 1)) { r->ok = 0; return; }
  R.e = sumabs(&R) * eps / (1 - eps) + UNIT; *r = R;
}

/* ---------- square roots: opSqrt ---------- */
static void tm_sqrt(TM *r, const TM *u) {
  if (!u->ok) { r->ok = 0; return; }
  double c0 = u->c[0];
  if (!(c0 > 0)) { r->ok = 0; return; }
  TM U = *u; U.c[0] = 0;
  double rho = sumabs(&U) + U.e;
  if (!(rho < c0)) { r->ok = 0; return; }
  double rt = sqrt(c0);
  TM U2; tm_mul(&U2, &U, &U);
  TM V; memset(V.c, 0, sizeof V.c);
  for (int i = 0; i < NM; i++) V.c[i] = U.c[i] / (2 * rt) - U2.c[i] / (8 * rt * rt * rt);
  double vs = sumabs(&V);
  if (!(vs < rt)) { r->ok = 0; return; }
  TM P = V; P.c[0] += rt; P.e = 0; P.ok = 1;
  TM PP; tm_mul(&PP, &P, &P); tm_neg(&PP, &PP);
  TM E; tm_add(&E, u, &PP);
  double eps = rangeX(&E);
  double L = rt * (c0 - rho) / c0 + (rt - vs);
  TM t = P; t.e = eps / L + UNIT; t.ok = 1; *r = t;
}

/* ---------- arc tangents: opAtan ---------- */
static const double PIHALF = 1.57079632679489661923;
static void tm_atan(TM *r, const TM *u) {
  if (u->ok) {
    double m = u->c[0], c0 = fabs(m);
    TM U = *u; U.c[0] = 0;
    double rho = sumabs(&U) + U.e;
    double Q = 1 + m * m, den = Q - c0 * rho;
    if (den > 0) {
      TM U2; tm_mul(&U2, &U, &U);
      TM a, b; tm_smul(&a, &U, 1 / Q, UNIT); tm_smul(&b, &U2, -m / (Q * Q), UNIT);
      TM t; tm_add(&t, &a, &b); tm_addC(&t, &t, atan(m), 100 * UNIT);
      double wb = rho / den;
      t.e += wb * wb * wb / 3 + m * m * rho * rho * rho / (Q * Q * den) + 3 * UNIT;
      *r = t; return;
    }
  }
  tm_const(r, 0, PIHALF + 4 * UNIT);
}

/* ---------- sines, cosines, matan: Kepler/Nonlinear/Ext.lean ---------- */
/* the series altSeries of CAP/TaylorModel/Trig.lean at Z = x^2: 1 - (Z / k_0) (1 - (Z / k_1) (...)), k_j = (2 j + al) (2 j + be), n factors */
static void tm_alt(TM *r, int al, int be, int n, const TM *Z) {
  if (!Z->ok) { r->ok = 0; return; }
  TM H; tm_const(&H, 1.0, 0);
  for (int off = n - 1; off >= 0; off--) {
    TM t; tm_mul(&t, Z, &H); tm_smul(&t, &t, 1.0 / ((2 * off + al) * (2 * off + be)), UNIT);
    tm_neg(&t, &t); tm_addC(&t, &t, 1.0, 0); H = t;
  }
  double rz = sumabs(Z) + Z->e, D = 1;
  for (int j = 0; j <= n; j++) D *= (2 * j + al) * (2 * j + be);
  if (!(2 * rz <= (2 * (n + 1) + al) * (2 * (n + 1) + be))) { r->ok = 0; return; }
  H.e += 2 * pow(rz, n + 1) / D + UNIT; *r = H;
}
static void tm_sin(TM *r, const TM *x) {
  TM z, a; tm_mul(&z, x, x); tm_alt(&a, 2, 3, 9, &z);
  if (!a.ok) { r->ok = 0; return; }
  tm_mul(r, x, &a);
}
static void tm_cos(TM *r, const TM *x) { TM z; tm_mul(&z, x, x); tm_alt(r, 1, 2, 9, &z); }
/* matan: the series with fourteen terms if |u| <= 1/8 on the box, else atan(sqrt u) / sqrt u */
static void tm_matan(TM *r, const TM *u) {
  if (!u->ok) { r->ok = 0; return; }
  TM U = *u; U.c[0] = 0;
  double c0 = fabs(u->c[0]), rho = sumabs(&U) + U.e;
  if (8 * (c0 + rho) <= 1) {
    TM h; tm_const(&h, 1.0 / 27, UNIT);
    for (int i = 12; i >= 0; i--) { TM t; tm_mul(&t, u, &h); tm_neg(&t, &t); tm_addC(&t, &t, 1.0 / (2 * i + 1), UNIT); h = t; }
    h.e += 2 * UNIT; *r = h;
  } else {
    TM sq, a, q; tm_sqrt(&sq, u); if (!sq.ok) { r->ok = 0; return; }
    tm_atan(&a, &sq); tm_inv(&q, &sq); if (!q.ok) { r->ok = 0; return; }
    tm_mul(r, &a, &q);
  }
}

/* ---------- problems ---------- */
enum { I_CST, I_ADDK, I_MULK, I_ADD, I_SUB, I_MUL, I_DIV, I_NEG, I_SQ, I_INV, I_SQRT, I_ATAN, I_SIN, I_COS, I_MATAN };
typedef struct { int op, a, b; double v, dq; } Ins;
typedef struct { int strict, n; Ins *ins; double ms; } Prog;
typedef struct { int index; char id[256]; int64_t lo[NV], hi[NV]; int nd; Prog *pr; } Prob;

static double ins_ms(int op) {
  switch (op) {
    case I_CST: return 0.08; case I_ADDK: return 0.13; case I_MULK: return 0.14; case I_ADD: case I_SUB: return 0.17;
    case I_MUL: case I_SQ: return 0.24; case I_DIV: return 1.1; case I_INV: return 0.85; case I_NEG: return 0.06;
    case I_SQRT: return 0.95; case I_SIN: return 5.0; case I_COS: return 4.7; case I_MATAN: return 6.5; default: return 0.9;
  }
}
static int read_prob(FILE *f, Prob *P) {
  char tag[16];
  if (fscanf(f, "%15s", tag) != 1) return 0;
  if (strcmp(tag, "P") != 0) { fprintf(stderr, "expected P\n"); exit(2); }
  if (fscanf(f, "%d %255[^\n]", &P->index, P->id) != 2) exit(2);
  if (fscanf(f, " B") != 0) exit(2);
  for (int i = 0; i < NV; i++) { long long a, b; if (fscanf(f, "%lld %lld", &a, &b) != 2) exit(2); P->lo[i] = a; P->hi[i] = b; }
  int nk; if (fscanf(f, " K %d", &nk) != 1) exit(2);
  for (int i = 0; i < nk; i++) { long long a, b, c; if (fscanf(f, "%lld %lld %lld", &a, &b, &c) != 3) exit(2); }
  if (fscanf(f, " D %d", &P->nd) != 1 || P->nd < 1 || P->nd > 31) exit(2);
  P->pr = calloc(P->nd, sizeof(Prog));
  for (int d = 0; d < P->nd; d++) {
    int dd; Prog *G = &P->pr[d];
    if (fscanf(f, " F %d %d %d", &dd, &G->strict, &G->n) != 3 || dd != d) exit(2);
    G->ins = calloc(G->n, sizeof(Ins)); G->ms = 0.6;
    for (int t = 0; t < G->n; t++) {
      char op[8]; Ins *I = &G->ins[t];
      if (fscanf(f, "%7s", op) != 1) exit(2);
      long long ng, mag, dq, k;
      if (!strcmp(op, "cst")) { I->op = I_CST; if (fscanf(f, "%lld %lld %lld %lld", &ng, &mag, &dq, &k) != 4) exit(2); I->v = (ng ? -1.0 : 1.0) * (double)mag * UNIT; I->dq = dq * UNIT; }
      else if (!strcmp(op, "addK") || !strcmp(op, "mulK")) { I->op = op[0] == 'a' ? I_ADDK : I_MULK; if (fscanf(f, "%lld %lld %lld %lld %d", &ng, &mag, &dq, &k, &I->a) != 5) exit(2); I->v = (ng ? -1.0 : 1.0) * (double)mag * UNIT; I->dq = dq * UNIT; }
      else {
        int two = 0;
        if (!strcmp(op, "add")) { I->op = I_ADD; two = 1; } else if (!strcmp(op, "sub")) { I->op = I_SUB; two = 1; }
        else if (!strcmp(op, "mul")) { I->op = I_MUL; two = 1; } else if (!strcmp(op, "div")) { I->op = I_DIV; two = 1; }
        else if (!strcmp(op, "neg")) I->op = I_NEG; else if (!strcmp(op, "sq")) I->op = I_SQ;
        else if (!strcmp(op, "inv")) I->op = I_INV; else if (!strcmp(op, "sqrt")) I->op = I_SQRT;
        else if (!strcmp(op, "atan")) I->op = I_ATAN; else if (!strcmp(op, "sin")) I->op = I_SIN;
        else if (!strcmp(op, "cos")) I->op = I_COS; else if (!strcmp(op, "matan")) I->op = I_MATAN;
        else { fprintf(stderr, "bad op %s\n", op); exit(2); }
        if (fscanf(f, "%d", &I->a) != 1) exit(2);
        if (two && fscanf(f, "%d", &I->b) != 1) exit(2);
      }
      G->ms += ins_ms(I->op);
    }
  }
  if (fscanf(f, " %15s", tag) != 1 || strcmp(tag, "E") != 0) { fprintf(stderr, "expected E\n"); exit(2); }
  return 1;
}

static TM *REG; static int REGCAP;
static void eval_prog(const Prog *G, const int64_t *lo, const int64_t *hi, TM *out) {
  if (REGCAP < G->n + NV) { REGCAP = G->n + NV + 64; REG = realloc(REG, sizeof(TM) * REGCAP); }
  for (int i = 0; i < NV; i++) {
    TM *x = &REG[i]; memset(x->c, 0, sizeof x->c);
    x->c[0] = (double)((lo[i] + hi[i]) >> 1) * UNIT; x->c[1 + i] = (double)((hi[i] - lo[i]) >> 1) * UNIT; x->e = 2 * UNIT; x->ok = 1;
  }
  for (int t = 0; t < G->n; t++) {
    const Ins *I = &G->ins[t]; TM *r = &REG[NV + t];
    switch (I->op) {
      case I_CST: tm_const(r, I->v, I->dq); break;
      case I_ADDK: tm_addC(r, &REG[I->a], I->v, I->dq); break;
      case I_MULK: tm_smul(r, &REG[I->a], I->v, I->dq); break;
      case I_ADD: tm_add(r, &REG[I->a], &REG[I->b]); break;
      case I_SUB: { TM n; tm_neg(&n, &REG[I->b]); tm_add(r, &REG[I->a], &n); break; }
      case I_MUL: tm_mul(r, &REG[I->a], &REG[I->b]); break;
      case I_SQ: tm_mul(r, &REG[I->a], &REG[I->a]); break;
      case I_NEG: tm_neg(r, &REG[I->a]); break;
      case I_INV: tm_inv(r, &REG[I->a]); break;
      case I_DIV: { TM q; tm_inv(&q, &REG[I->b]); if (!q.ok) r->ok = 0; else tm_mul(r, &REG[I->a], &q); break; }
      case I_SQRT: tm_sqrt(r, &REG[I->a]); break;
      case I_ATAN: tm_atan(r, &REG[I->a]); break;
      case I_SIN: tm_sin(r, &REG[I->a]); break;
      case I_COS: tm_cos(r, &REG[I->a]); break;
      case I_MATAN: tm_matan(r, &REG[I->a]); break;
    }
    if (r->ok && !(isfinite(r->e) && isfinite(r->c[0]))) r->ok = 0;
  }
  *out = REG[NV + G->n - 1];
}

/* ---------- the search ---------- */
static long MAXNODES = 4000000, NODES, LEAVES; static double KMS;
static double MARGIN = 1e-6;
static int POLICY = 0, VERB = 0;
static double LAMBDA = 0.15;        /* weight of the relative width in the policies with a trial bisection */
static int64_t THIN = 4096;
static char *OUT; static size_t OUTLEN, OUTCAP;
static void put(const char *s) {
  size_t n = strlen(s);
  if (OUTLEN + n + 2 > OUTCAP) { OUTCAP = 2 * OUTCAP + n + 4096; OUT = realloc(OUT, OUTCAP); }
  memcpy(OUT + OUTLEN, s, n); OUTLEN += n; OUT[OUTLEN] = 0;
}
/* the forced bisections: paths of leaves that the Lean code rejected */
static char **FORCE; static int NFORCE; static char PATH[4096]; static int PLEN;
static int forced(void) { PATH[PLEN] = 0; for (int i = 0; i < NFORCE; i++) if (!strcmp(FORCE[i], PATH)) return 1; return 0; }

typedef struct { int leaf; int d; double score; int bestd; TM best; } Eval;
/* score: how far the best disjunct is from a proof, <= 0: proved.  (c0 + rho) / (|c0| + rho) in [-1, 1] */
static void evaluate(const Prob *P, const int64_t *lo, const int64_t *hi, Eval *ev) {
  ev->leaf = 0; ev->d = -1; ev->score = 2; ev->bestd = -1;
  double bestms = 1e300;
  for (int d = 0; d < P->nd; d++) {
    TM T; eval_prog(&P->pr[d], lo, hi, &T);
    if (!T.ok) continue;
    double c0 = T.c[0], rho = rangeX(&T) - fabs(c0);
    double need = rho * (1 + MARGIN) + MARGIN * 1e-3;
    if (c0 < 0 && need < -c0) {
      if (P->pr[d].ms < bestms) { bestms = P->pr[d].ms; ev->leaf = 1; ev->d = d; }
    }
    double sc = (c0 + rho) / (fabs(c0) + rho + 1e-300);
    if (sc < ev->score) { ev->score = sc; ev->bestd = d; ev->best = T; }
  }
}
static int choose_var(const Prob *P, const Eval *ev, const int64_t *lo, const int64_t *hi) {
  double inf[NV], mx = 0; int si = -1; double sc = -1;
  for (int i = 0; i < NV; i++) {
    inf[i] = 0;
    if (ev->bestd >= 0) for (int m = 1; m < NM; m++) {
      if (DEG[m] == 1 && VAR1[m] == i) inf[i] += fabs(ev->best.c[m]);
      if (DEG[m] == 2) inf[i] += fabs(ev->best.c[m]) * ((VAR1[m] == i) + (VAR2[m] == i));
    }
    if (inf[i] > mx) mx = inf[i];
  }
  for (int i = 0; i < NV; i++) {
    if (hi[i] - lo[i] <= THIN) continue;
    double rel = (double)(hi[i] - lo[i]) / ((double)(P->hi[i] - P->lo[i]) + 1e-300);
    double s = rel * (0.25 + (mx > 0 ? inf[i] / mx : 0));
    if (s > sc) { sc = s; si = i; }
  }
  return si;
}
static int prove(const Prob *P, int64_t *lo, int64_t *hi, int depth) {
  if (++NODES > MAXNODES || depth > 300) return 0;
  Eval ev; evaluate(P, lo, hi, &ev);
  if (ev.leaf && !forced()) {
    char b[32]; snprintf(b, sizeof b, " L%d", ev.d); put(b);
    LEAVES++; KMS += P->pr[ev.d].ms; return 1;
  }
  int si = -1;
  if (POLICY >= 1) {
    double bs = 1e300;
    for (int i = 0; i < NV; i++) {
      if (hi[i] - lo[i] <= THIN) continue;
      int64_t l = lo[i], h = hi[i], m = (l + h) >> 1; Eval a, b;
      hi[i] = m; evaluate(P, lo, hi, &a); hi[i] = h;
      lo[i] = m; evaluate(P, lo, hi, &b); lo[i] = l;
      double sa = a.leaf ? -1 : (a.score > 1.2 ? 1.2 : a.score), sb = b.leaf ? -1 : (b.score > 1.2 ? 1.2 : b.score);
      if (POLICY == 3) { if (sa < 0) sa = 0; if (sb < 0) sb = 0; }       /* a half that is proved counts as 0 */
      double rel = (double)(h - l) / ((double)(P->hi[i] - P->lo[i]) + 1e-300);
      double s = (sa > sb ? sa : sb) + 0.25 * (sa + sb) - LAMBDA * rel;
      if (POLICY == 2) s = (sa + sb) - LAMBDA * rel;
      if (s < bs) { bs = s; si = i; }
    }
  } else si = choose_var(P, &ev, lo, hi);
  if (si < 0) return 0;
  char b[32]; snprintf(b, sizeof b, " S%d", si); put(b);
  int64_t l = lo[si], h = hi[si], m = (l + h) >> 1;
  PATH[PLEN++] = 'l'; hi[si] = m; int ok = prove(P, lo, hi, depth + 1); hi[si] = h; PLEN--;
  if (ok) { PATH[PLEN++] = 'r'; lo[si] = m; ok = prove(P, lo, hi, depth + 1); lo[si] = l; PLEN--; }
  return ok;
}

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: nlsearch PROBLEM.prob [-maxnodes n] [-margin x] [-policy p] [-force FILE] [-v]\n"); return 2; }
  for (int i = 2; i < argc; i++) {
    if (!strcmp(argv[i], "-maxnodes")) MAXNODES = atol(argv[++i]);
    else if (!strcmp(argv[i], "-margin")) MARGIN = atof(argv[++i]);
    else if (!strcmp(argv[i], "-policy")) POLICY = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-lambda")) LAMBDA = atof(argv[++i]);
    else if (!strcmp(argv[i], "-v")) VERB = 1;
    else if (!strcmp(argv[i], "-force")) {
      FILE *g = fopen(argv[++i], "r"); char line[4100];
      if (g) { while (fgets(line, sizeof line, g)) { line[strcspn(line, "\r\n")] = 0; if (!strcmp(line, "-")) line[0] = 0; FORCE = realloc(FORCE, sizeof(char *) * (NFORCE + 1)); FORCE[NFORCE++] = strdup(line); } fclose(g); }
    }
  }
  init_tables();
  FILE *f = fopen(argv[1], "r"); if (!f) { perror("problem"); return 2; }
  Prob P;
  while (read_prob(f, &P)) {
    int64_t lo[NV], hi[NV]; for (int i = 0; i < NV; i++) { lo[i] = P.lo[i]; hi[i] = P.hi[i]; }
    NODES = LEAVES = 0; KMS = 0; OUTLEN = 0; PLEN = 0; if (OUT) OUT[0] = 0;
    int ok = prove(&P, lo, hi, 0);
    printf("C %d %ld %ld %.1f %s\n", P.index, LEAVES, NODES, KMS, ok ? "OK" : "FAIL");
    if (ok) printf("T%s\n", OUT);
    fflush(stdout);
  }
  return 0;
}
