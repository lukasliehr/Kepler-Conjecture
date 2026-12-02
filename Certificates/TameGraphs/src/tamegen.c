/* tamegen.c -- enumeration of tame plane graphs.
 *
 * The generation procedure is the one of Nipkow, Bauer, Schultz ("Flyspeck I: Tame graphs"),
 * in the form of the Isabelle theories Plane1.thy / FaceDivision.thy / Enumerator.thy:
 *   Seed_p = the graph with two faces [0..m-1] (final) and its reverse (nonfinal), m = p+3;
 *   next_plane_p(g): f = first nonfinal face of minimal length, v = first vertex of f of minimal
 *   height; successors = generatePolygon n v f g for n = 3..m;
 *   generatePolygon: index lists of Enumerator.thy, minus those creating duplicate edges,
 *   applied with subdivFace (FaceDivision.thy).
 * Every plane graph whose largest face has m vertices is obtained from Seed_{m-3} by finitely many
 * steps (completeness theorem of the Isabelle development).
 *
 * Pruning (all conditions are monotone along the generation, hence sound):
 *   - more than 15 vertices;
 *   - a vertex lying in more than 7 faces;
 *   - a vertex all of whose faces are final ("complete") with fewer than 3 faces, or of a
 *     forbidden type (p+q+r >= 6 and r >= 1 and not (5,0,1)), or of type (p,q,0) with b(p,q)=tgt;
 *   - lower bound of the total admissible weight >= tgt, where the bound is the sum of d(k) over
 *     final faces plus the excesses b(type)-sum d(k) of a set of complete vertices no two of which
 *     share a face.
 * Final graphs are tested for tameness exactly (all conditions of the definition, the weight
 * condition by solving the small linear program in exact rational arithmetic: see weightlp.c).
 *
 * Output: canonical codes of all tame graphs found (one per line), so that the set can be
 * compared with the archive.  Usage:
 *   tamegen p depth nworkers worker  > out     (series p = m-3, work split at the given depth)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "tamecommon.h"

/* ---------------- graph ---------------- */
#define MAXV 18
#define MAXF 40
#define MAXL 18
typedef struct { int len; int fin; int v[MAXL]; } Face;
typedef struct { int nv, nf; Face f[MAXF]; int h[MAXV]; } Graph;

static int M;   /* maxGon */

static int pos_in(const Face *f, int v) { for (int i = 0; i < f->len; i++) if (f->v[i] == v) return i; return -1; }
static int nextv(const Face *f, int v, int k) { int i = pos_in(f, v); return f->v[(i + k) % f->len]; }
static int directed_length(const Face *f, int a, int b) {
  if (a == b) return 0; int i = pos_in(f, a), j = pos_in(f, b); return ((j - i) % f->len + f->len) % f->len; }

/* between: vertices strictly after a and before b, cyclically */
static int between(const Face *f, int a, int b, int *out) {
  int i = pos_in(f, a), n = 0;
  for (int k = 1; k < f->len; k++) { int w = f->v[(i + k) % f->len]; if (w == b) break; out[n++] = w; }
  return n;
}

static int is_neighbor(const Graph *g, int a, int b) {
  for (int t = 0; t < g->nf; t++) { const Face *f = &g->f[t]; int i = pos_in(f, a); if (i >= 0 && f->v[(i + 1) % f->len] == b) return 1; }
  return 0;
}

static int split_face(Graph *g, int fi, int r1, int r2, int nnew) {
  /* returns index of f2 (which replaces fi); f1 appended */
  Face old = g->f[fi];
  int nv0 = g->nv, buf[MAXL], nb;
  Face f1, f2; f1.fin = f2.fin = 0;
  /* f1 = rev newVs @ [r1] @ between r1 r2 @ [r2] */
  f1.len = 0;
  for (int k = nnew - 1; k >= 0; k--) f1.v[f1.len++] = nv0 + k;
  f1.v[f1.len++] = r1;
  nb = between(&old, r1, r2, buf); for (int k = 0; k < nb; k++) f1.v[f1.len++] = buf[k];
  f1.v[f1.len++] = r2;
  /* f2 = [r2] @ between r2 r1 @ [r1] @ newVs */
  f2.len = 0; f2.v[f2.len++] = r2;
  nb = between(&old, r2, r1, buf); for (int k = 0; k < nb; k++) f2.v[f2.len++] = buf[k];
  f2.v[f2.len++] = r1;
  for (int k = 0; k < nnew; k++) f2.v[f2.len++] = nv0 + k;
  if (f1.len > MAXL || f2.len > MAXL || g->nf + 1 > MAXF || nv0 + nnew > MAXV) return -1;
  int h1 = g->h[r1], h2 = g->h[r2];
  for (int k = 0; k < nnew; k++) { int a = h1 + k + 1, b = h2 + nnew - k; g->h[nv0 + k] = a < b ? a : b; }
  g->nv = nv0 + nnew;
  g->f[fi] = f2;
  g->f[g->nf++] = f1;
  return fi;
}

/* subdivFace g f vos ; vos encoded: -1 = None, else vertex. returns 0 on overflow */
static int subdiv_face(Graph *g, int fi, const int *vos, int nvos) {
  int u = vos[0], n = 0;
  for (int k = 1; k < nvos; k++) {
    int vo = vos[k];
    if (vo < 0) { n++; continue; }
    if (nextv(&g->f[fi], u, 1) == vo && n == 0) { u = vo; continue; }
    fi = split_face(g, fi, u, vo, n);
    if (fi < 0) return 0;
    u = vo; n = 0;
  }
  g->f[fi].fin = 1;
  return 1;
}

static int duplicate_edge(const Graph *g, const Face *f, int a, int b) {
  return directed_length(f, a, b) >= 2 && directed_length(f, b, a) >= 2 && is_neighbor(g, a, b);
}
static int contains_duplicate_edge(const Graph *g, const Face *f, int v, const int *is, int n) {
  /* containsUnacceptableEdge of Plane.thy */
  if (n < 2) return 0;
  int x0 = nextv(f, v, is[0]), x1 = nextv(f, v, is[1]);
  if (is[0] < is[1] && duplicate_edge(g, f, x0, x1)) return 1;
  for (int k = 1; k + 1 < n; k++)
    if (is[k - 1] < is[k] && is[k] < is[k + 1] && duplicate_edge(g, f, nextv(f, v, is[k]), nextv(f, v, is[k + 1]))) return 1;
  return 0;
}

/* ---------------- tameness data and pruning ---------------- */
static int count_faces_at(const Graph *g, int v, int *p, int *q, int *r, int *nonfinal) {
  int c = 0; *p = *q = *r = *nonfinal = 0;
  for (int t = 0; t < g->nf; t++) if (pos_in(&g->f[t], v) >= 0) {
    c++;
    if (!g->f[t].fin) { (*nonfinal)++; continue; }
    int L = g->f[t].len; if (L == 3) (*p)++; else if (L == 4) (*q)++; else (*r)++;
  }
  return c;
}

/* lower bound for the admissible weight of every final completion; returns 1e9 if pruned */
static double lower_bound(const Graph *g) {
  double lb = 0; int faceused[MAXF] = {0};
  for (int t = 0; t < g->nf; t++) if (g->f[t].fin) lb += tame_d(g->f[t].len);
  /* complete vertices: excess */
  double ex[MAXV]; int cand[MAXV], nc = 0;
  for (int v = 0; v < g->nv; v++) {
    int p, q, r, nf; int c = count_faces_at(g, v, &p, &q, &r, &nf);
    if (c > 7) return 1e9;
    if (nf) continue;                 /* not complete */
    if (c < 3) return 1e9;
    if (p + q + r >= 6 && r >= 1 && !(p == 5 && q == 0 && r == 1)) return 1e9;
    double b, s = 0;
    if (r == 0) { b = tame_b(p, q); if (b >= TGT) return 1e9;
      for (int t = 0; t < g->nf; t++) if (pos_in(&g->f[t], v) >= 0) s += tame_d(g->f[t].len); }
    else if (p == 5 && q == 0 && r == 1) { b = TAME_A; s = 0; }
    else continue;
    ex[v] = b - s; if (ex[v] > 1e-12) cand[nc++] = v;
  }
  /* greedy face-disjoint selection by decreasing excess */
  for (int i = 0; i < nc; i++) for (int j = i + 1; j < nc; j++) if (ex[cand[j]] > ex[cand[i]]) { int t = cand[i]; cand[i] = cand[j]; cand[j] = t; }
  for (int i = 0; i < nc; i++) {
    int v = cand[i], ok = 1;
    for (int t = 0; t < g->nf; t++) if (pos_in(&g->f[t], v) >= 0 && faceused[t]) { ok = 0; break; }
    if (!ok) continue;
    for (int t = 0; t < g->nf; t++) if (pos_in(&g->f[t], v) >= 0) faceused[t] = 1;
    lb += ex[v];
  }
  return lb;
}

static int prune(const Graph *g) {
  if (g->nv > 15) return 1;
  if (lower_bound(g) >= TGT) return 1;
  return 0;
}

/* final check: exact tameness */
static int final_tame(const Graph *g, int *code, int *codelen) {
  if (g->nv < 13 || g->nv > 15) return 0;
  /* faces simple, sizes 3..6 */
  for (int t = 0; t < g->nf; t++) {
    const Face *f = &g->f[t];
    if (f->len < 3 || f->len > 6) return 0;
    for (int i = 0; i < f->len; i++) for (int j = i + 1; j < f->len; j++) if (f->v[i] == f->v[j]) return 0;
  }
  /* no multiple edges: each directed edge occurs once */
  for (int t = 0; t < g->nf; t++) for (int i = 0; i < g->f[t].len; i++) {
    int a = g->f[t].v[i], b = g->f[t].v[(i + 1) % g->f[t].len];
    for (int s = 0; s < g->nf; s++) for (int j = 0; j < g->f[s].len; j++)
      if ((s != t || j != i) && g->f[s].v[j] == a && g->f[s].v[(j + 1) % g->f[s].len] == b) return 0;
  }
  /* degrees and types */
  int ptype[MAXV], qtype[MAXV], rtype[MAXV];
  for (int v = 0; v < g->nv; v++) {
    int p, q, r, nf; int c = count_faces_at(g, v, &p, &q, &r, &nf);
    if (c < 3 || c > 7) return 0;
    if (p + q + r >= 6 && r >= 1 && !(p == 5 && q == 0 && r == 1)) return 0;
    ptype[v] = p; qtype[v] = q; rtype[v] = r;
  }
  /* admissible weight LP */
  int fsz[MAXF], finc[MAXV][MAXF];
  for (int t = 0; t < g->nf; t++) fsz[t] = g->f[t].len;
  for (int v = 0; v < g->nv; v++) for (int t = 0; t < g->nf; t++) finc[v][t] = pos_in(&g->f[t], v) >= 0;
  if (!weight_lp_below_target(g->nv, g->nf, fsz, (const int (*)[MAXF])finc, ptype, qtype, rtype)) return 0;
  /* canonical code */
  int fl[MAXF][MAXL], fln[MAXF];
  for (int t = 0; t < g->nf; t++) { fln[t] = g->f[t].len; for (int i = 0; i < fln[t]; i++) fl[t][i] = g->f[t].v[i]; }
  *codelen = canonical_code(g->nv, g->nf, (const int (*)[MAXL])fl, fln, code);
  return 1;
}

/* ---------------- search ---------------- */
static long NNODES, NFOUND;
static int DEPTH_SPLIT, NWORK, WORK;
static long FRONTIER_IDX;

static void search(const Graph *g, int depth) {
  NNODES++;
  /* nonfinal faces */
  int fi = -1;
  for (int t = 0; t < g->nf; t++) if (!g->f[t].fin && (fi < 0 || g->f[t].len < g->f[fi].len)) fi = t;
  if (fi < 0) {
    int code[4 * MAXV * 8], cl;
    if (final_tame(g, code, &cl)) {
      NFOUND++;
      for (int i = 0; i < cl; i++) printf("%d%c", code[i], i + 1 < cl ? ' ' : '\n');
    }
    return;
  }
  if (depth == DEPTH_SPLIT) {           /* work splitting */
    long idx = FRONTIER_IDX++;
    if (idx % NWORK != WORK) return;
  }
  const Face *f = &g->f[fi];
  int v = f->v[0];
  for (int i = 1; i < f->len; i++) if (g->h[f->v[i]] < g->h[v]) v = f->v[i];
  double lb = lower_bound(g);
  int outer = f->len;
  for (int n = 3; n <= M; n++) {
    if (lb + tame_d(n) >= TGT) continue;     /* the new face will be final with n vertices */
    /* Enumerator.thy: is = [0, a_1..a_{n-2}, outer-1], 0 <= a_1 <= ... <= a_{n-2} <= outer-2 */
    int k = n - 2, nmax = outer - 2;
    if (nmax < 0) continue;
    int a[MAXL]; for (int t = 0; t < k; t++) a[t] = 0;
    while (1) {
      int is[MAXL]; is[0] = 0; for (int t = 0; t < k; t++) is[1 + t] = a[t]; is[k + 1] = outer - 1;
      if (!contains_duplicate_edge(g, f, v, is, n)) {
        int vos[MAXL], vo2[MAXL];
        for (int t = 0; t < n; t++) vos[t] = nextv(f, v, is[t]);
        vo2[0] = vos[0];
        for (int t = 1; t < n; t++) vo2[t] = (is[t] == is[t - 1]) ? -1 : vos[t];
        Graph h = *g;
        if (subdiv_face(&h, fi, vo2, n) && !prune(&h)) search(&h, depth + 1);
      }
      int t = k - 1; while (t >= 0 && a[t] == nmax) t--;
      if (t < 0) break;
      a[t]++; for (int u = t + 1; u < k; u++) a[u] = a[t];
    }
  }
}

int main(int argc, char **argv) {
  if (argc < 5) { fprintf(stderr, "usage: tamegen p depth nworkers worker\n"); return 2; }
  int p = atoi(argv[1]); DEPTH_SPLIT = atoi(argv[2]); NWORK = atoi(argv[3]); WORK = atoi(argv[4]);
  M = p + 3;
  Graph g; memset(&g, 0, sizeof g);
  g.nv = M; g.nf = 2;
  g.f[0].len = M; g.f[0].fin = 1; g.f[1].len = M; g.f[1].fin = 0;
  for (int i = 0; i < M; i++) { g.f[0].v[i] = i; g.f[1].v[i] = M - 1 - i; g.h[i] = 0; }
  search(&g, 0);
  fprintf(stderr, "series %d worker %d/%d: nodes %ld tame %ld\n", p, WORK, NWORK, NNODES, NFOUND);
  return 0;
}
