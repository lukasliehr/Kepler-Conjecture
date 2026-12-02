/* lpsolve.c -- search for Farkas multipliers of an infeasible system
 *     a_i . x >= b_i (i < m),   l_j <= x_j <= u_j (j < n);   row 0 is the row "main".
 * Phase-2 simplex on
 *     min  sum_j (u_j p_j - l_j q_j) - sum_i b_i y_i
 *     s.t. sum_i a_ij y_i - p_j + q_j = d_j  (j < n),   sum_i y_i = 1,   y,p,q >= 0,
 * where d_j are tiny generic perturbations (|d_j| < 1e-9) against degeneracy, starting from the
 * feasible basis {y_0} + {p_j or q_j}.  Stops as soon as the objective is below -1e-7.
 * The output is only a candidate: lpdriver.check_certificate verifies it exactly.
 * Input: m n ; n lines "l u" ; m lines "b k j1 a1 ... jk ak".  Output "INF val" + m lines y_i,
 * or "FEAS val".
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(void) {
  int m, n; if (scanf("%d %d", &m, &n) != 2) return 2;
  double *l = malloc(n * sizeof(double)), *u = malloc(n * sizeof(double)), *b = malloc(m * sizeof(double));
  for (int j = 0; j < n; j++) if (scanf("%lf %lf", &l[j], &u[j]) != 2) return 2;
  int R = n + 1, C = m + 2 * n;
  double *T = calloc((size_t)(R + 1) * (C + 1), sizeof(double));
#define AT(r, c) T[(size_t)(r) * (C + 1) + (c)]
  for (int i = 0; i < m; i++) {
    int k; if (scanf("%lf %d", &b[i], &k) != 2) return 2;
    for (int t = 0; t < k; t++) { int j; double a; if (scanf("%d %lf", &j, &a) != 2) return 2; AT(j, i) += a; }
    AT(n, i) = 1.0;
  }
  unsigned long long s = 88172645463325252ULL;
  for (int j = 0; j < n; j++) {
    AT(j, m + j) = -1.0; AT(j, m + n + j) = 1.0;
    s ^= s << 13; s ^= s >> 7; s ^= s << 17;
    AT(j, C) = 1e-10 * (1.0 + (double)(s % 1000003) / 1000003.0);
  }
  AT(n, C) = 1.0;
  int *basis = malloc(R * sizeof(int));
  /* pivot y_0 into row n */
  {
    int e = 0, lv = n; double pv = AT(lv, e);
    for (int c = 0; c <= C; c++) AT(lv, c) /= pv;
    for (int r = 0; r < R; r++) if (r != lv) { double f = AT(r, e); if (f != 0) for (int c = 0; c <= C; c++) AT(r, c) -= f * AT(lv, c); }
    basis[n] = 0;
  }
  for (int j = 0; j < n; j++) {
    /* row j now reads: (...) - p_j + q_j = d_j - a_0j ; make p_j or q_j basic with positive value */
    int e = (AT(j, C) >= 0) ? m + n + j : m + j;
    double pv = AT(j, e);
    for (int c = 0; c <= C; c++) AT(j, c) /= pv;
    for (int r = 0; r < R; r++) if (r != j) { double f = AT(r, e); if (f != 0) for (int c = 0; c <= C; c++) AT(r, c) -= f * AT(j, c); }
    basis[j] = e;
  }
  /* objective row */
  double *cost = calloc(C, sizeof(double));
  for (int i = 0; i < m; i++) cost[i] = -b[i];
  for (int j = 0; j < n; j++) { cost[m + j] = u[j]; cost[m + n + j] = -l[j]; }
  for (int c = 0; c <= C; c++) AT(R, c) = (c < C) ? cost[c] : 0.0;
  for (int r = 0; r < R; r++) { double cb = cost[basis[r]]; if (cb != 0) for (int c = 0; c <= C; c++) AT(R, c) -= cb * AT(r, c); }
  long it = 0, stall = 0; double last = 1e300;
  for (;;) {
    double obj = -AT(R, C);
    if (obj < -1e-7) break;
    if (++it > 100000) break;
    int e = -1; double best = -1e-11; int bland = stall > 30;
    for (int c = 0; c < C; c++) { double d = AT(R, c); if (d < -1e-11) { if (bland) { e = c; break; } if (d < best) { best = d; e = c; } } }
    if (e < 0) break;
    int lv = -1; double ratio = 0;
    for (int r = 0; r < R; r++) { double a = AT(r, e); if (a > 1e-12) { double q = AT(r, C) / a;
        if (lv < 0 || q < ratio - 1e-15 || (fabs(q - ratio) <= 1e-15 && basis[r] < basis[lv])) { lv = r; ratio = q; } } }
    if (lv < 0) { printf("UNBOUNDED\n"); return 0; }
    double pv = AT(lv, e);
    for (int c = 0; c <= C; c++) AT(lv, c) /= pv;
    for (int r = 0; r <= R; r++) if (r != lv) { double f = AT(r, e); if (f != 0) for (int c = 0; c <= C; c++) AT(r, c) -= f * AT(lv, c); }
    basis[lv] = e;
    double nobj = -AT(R, C);
    if (nobj > last - 1e-14) stall++; else stall = 0;
    last = nobj;
  }
  double val = -AT(R, C);
  if (val < -1e-9) {
    printf("INF %.17g %ld\n", val, it);
    double *y = calloc(m, sizeof(double));
    for (int r = 0; r < R; r++) if (basis[r] < m) y[basis[r]] = AT(r, C);
    for (int i = 0; i < m; i++) printf("%.17g\n", y[i] > 0 ? y[i] : 0.0);
  } else {
    /* primal point from the reduced costs of the p-columns: x_j = u_j - d(p_j) */
    printf("FEAS %.17g %ld\n", val, it);
    for (int j = 0; j < n; j++) { double x = u[j] - AT(R, m + j); if (x < l[j]) x = l[j]; if (x > u[j]) x = u[j]; printf("%.17g\n", x); }
  }
  return 0;
}
