/* tamecommon.h -- tame tables, admissible-weight LP, canonical code of plane graphs. */
#ifndef TAMECOMMON_H
#define TAMECOMMON_H
#include <math.h>
#include <string.h>

/* Constants: those used to generate the Flyspeck archive (string_archive.txt header), which are
   at most the constants of the text (Definition tame); hence every graph tame in the sense of the
   text is tame in the sense used here. */
#define TGT 1.5410
#define TAME_A 0.6295
static inline double tame_d(int k) {
  switch (k) { case 3: return 0; case 4: return 0.2058; case 5: return 0.4819; case 6: return 0.7120; default: return TGT; }
}
static inline double tame_b(int p, int q) {
  static const double B[8][5] = {
    /* q=0      1       2       3       4 */
    { TGT,    TGT,    TGT,    0.6177, 0.9696 },  /* p=0 */
    { TGT,    TGT,    0.6557, 0.6176, TGT    },  /* p=1 */
    { TGT,    0.7967, 0.4116, 1.2846, TGT    },  /* p=2 */
    { TGT,    0.3106, 0.8165, TGT,    TGT    },  /* p=3 */
    { 0.3466, 0.3655, TGT,    TGT,    TGT    },  /* p=4 */
    { 0.0395, 1.1354, TGT,    TGT,    TGT    },  /* p=5 */
    { 0.6854, TGT,    TGT,    TGT,    TGT    },  /* p=6 */
    { 1.4493, TGT,    TGT,    TGT,    TGT    }   /* p=7 */
  };
  if (p < 0 || p > 7 || q < 0 || q > 4) return TGT;
  return B[p][q];
}

/* ---- dense simplex: minimize c.x s.t. A x >= b, x >= 0 (via the dual: maximize b.y s.t.
   A^T y <= c, y >= 0, which is feasible at y = 0 because c >= 0). Returns the optimum. ---- */
#define LPMAXR 64
#define LPMAXC 64
static double lp_cover_min(int m, int n, const double A[LPMAXR][LPMAXC], const double *b, const double *c) {
  /* dual: max sum b_i y_i, s.t. sum_i A[i][j] y_i <= c_j (n constraints), y >= 0 (m vars).
     Tableau with slacks; start basis = slacks (c >= 0 so feasible). Bland's rule. */
  static double T[LPMAXC + 1][LPMAXR + LPMAXC + 1];
  int rows = n, cols = m + n;
  int basis[LPMAXC];
  for (int j = 0; j < rows; j++) {
    for (int k = 0; k <= cols; k++) T[j][k] = 0;
    for (int i = 0; i < m; i++) T[j][i] = A[i][j];
    T[j][m + j] = 1; T[j][cols] = c[j]; basis[j] = m + j;
  }
  for (int k = 0; k <= cols; k++) T[rows][k] = 0;
  for (int i = 0; i < m; i++) T[rows][i] = -b[i];     /* objective row: -b (maximize) */
  for (int it = 0; it < 10000; it++) {
    int e = -1;
    for (int k = 0; k < cols; k++) if (T[rows][k] < -1e-12) { e = k; break; }
    if (e < 0) break;
    int l = -1; double best = 0;
    for (int j = 0; j < rows; j++) if (T[j][e] > 1e-12) {
      double r = T[j][cols] / T[j][e];
      if (l < 0 || r < best - 1e-15 || (fabs(r - best) <= 1e-15 && basis[j] < basis[l])) { l = j; best = r; }
    }
    if (l < 0) return INFINITY;    /* unbounded dual: primal infeasible */
    double pv = T[l][e];
    for (int k = 0; k <= cols; k++) T[l][k] /= pv;
    for (int j = 0; j <= rows; j++) if (j != l && T[j][e] != 0) {
      double f = T[j][e]; for (int k = 0; k <= cols; k++) T[j][k] -= f * T[l][k]; }
    basis[l] = e;
  }
  return T[rows][cols];
}

/* tame weight test: is min sum t_F (admissible) < TGT ?  (conservative: accept if < TGT+1e-7) */
#define TMAXV 18
#define TMAXF 40
static int weight_lp_below_target(int nv, int nf, const int *fsz, const int (*finc)[TMAXF],
                                  const int *ptype, const int *qtype, const int *rtype) {
  /* substitute t_F = d(k_F) + s_F, minimize sum s_F subject to node excess constraints */
  static double A[LPMAXR][LPMAXC]; double b[LPMAXR], c[LPMAXC];
  double base = 0; int m = 0;
  for (int t = 0; t < nf; t++) { base += tame_d(fsz[t]); c[t] = 1; }
  for (int v = 0; v < nv; v++) {
    double bv; int only_tri = 0;
    if (rtype[v] == 0) bv = tame_b(ptype[v], qtype[v]);
    else if (ptype[v] == 5 && qtype[v] == 0 && rtype[v] == 1) { bv = TAME_A; only_tri = 1; }
    else continue;
    double s = 0;
    for (int t = 0; t < nf; t++) if (finc[v][t] && (!only_tri || fsz[t] == 3)) s += tame_d(fsz[t]);
    if (bv - s <= 0) continue;
    for (int t = 0; t < nf; t++) A[m][t] = (finc[v][t] && (!only_tri || fsz[t] == 3)) ? 1.0 : 0.0;
    b[m] = bv - s; m++;
  }
  if (base >= TGT + 1e-7) return 0;
  if (m == 0) return base < TGT + 1e-7;
  double val = lp_cover_min(m, nf, (const double (*)[LPMAXC])A, b, c);
  return base + val < TGT + 1e-7;
}

/* ---- canonical code of a connected plane graph given by its oriented faces ---- */
#define CMAXV 18
#define CMAXD 8
static int canonical_code(int nv, int nf, const int (*faces)[18], const int *flen, int *best) {
  int deg[CMAXV] = {0}, nbr[CMAXV][CMAXD], rotn[CMAXV][CMAXD], rotp[CMAXV][CMAXD];
  /* rotation: for a face (... a, u, b ...) put sigma_u(a) = b */
  for (int t = 0; t < nf; t++) for (int i = 0; i < flen[t]; i++) {
    int u = faces[t][i], a = faces[t][(i + flen[t] - 1) % flen[t]], b = faces[t][(i + 1) % flen[t]];
    int ia = -1, ib = -1;
    for (int k = 0; k < deg[u]; k++) { if (nbr[u][k] == a) ia = k; if (nbr[u][k] == b) ib = k; }
    if (ia < 0) { ia = deg[u]; nbr[u][deg[u]++] = a; }
    if (ib < 0) { ib = deg[u]; nbr[u][deg[u]++] = b; }
    rotn[u][ia] = ib; rotp[u][ib] = ia;
  }
  int len = 0, have = 0;
  int code[CMAXV * (CMAXD + 1)];
  for (int dir = 0; dir < 2; dir++)
    for (int u0 = 0; u0 < nv; u0++)
      for (int k0 = 0; k0 < deg[u0]; k0++) {
        int label[CMAXV], startk[CMAXV], queue[CMAXV], qh = 0, qt = 0, next = 1, cl = 0, worse = 0, better = !have;
        for (int i = 0; i < nv; i++) label[i] = -1;
        label[u0] = 0; startk[u0] = k0; queue[qt++] = u0;
        while (qh < qt && !worse) {
          int u = queue[qh++];
          int vals[CMAXD + 1], nvals = 0;
          vals[nvals++] = deg[u];
          int k = startk[u];
          for (int j = 0; j < deg[u]; j++) {
            int w = nbr[u][k];
            if (label[w] < 0) {
              label[w] = next++; queue[qt++] = w;
              for (int kk = 0; kk < deg[w]; kk++) if (nbr[w][kk] == u) startk[w] = kk;
            }
            vals[nvals++] = label[w];
            k = dir ? rotp[u][k] : rotn[u][k];
          }
          for (int j = 0; j < nvals; j++) {
            int x = vals[j];
            if (!better && have) { if (x > best[cl]) { worse = 1; break; } if (x < best[cl]) better = 1; }
            code[cl++] = x;
          }
        }
        if (!worse && better) { memcpy(best, code, sizeof(int) * cl); len = cl; have = 1; }
      }
  return len;
}
#endif
