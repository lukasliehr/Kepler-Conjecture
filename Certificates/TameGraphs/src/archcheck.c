/* archcheck.c -- for every archive graph print: hash, n, max face, degree ok, type ok, exact
   minimal admissible weight (LP), canonical code.  Used to explain archive graphs that are not
   produced by tamegen (they must fail some tame condition). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "tamecommon.h"
int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "r"); if (!f) { perror("archive"); return 2; }
  static char line[1 << 16];
  while (fgets(line, sizeof line, f)) {
    if (line[0] != '"') continue;
    char *p = line + 1; char hash[64]; int nf, off;
    if (sscanf(p, "%63s %d%n", hash, &nf, &off) != 2) continue;
    p += off;
    int faces[40][18], flen[40], nv = 0, maxf = 0;
    for (int t = 0; t < nf; t++) {
      int k; sscanf(p, "%d%n", &k, &off); p += off; flen[t] = k; if (k > maxf) maxf = k;
      for (int i = 0; i < k; i++) { sscanf(p, "%d%n", &faces[t][i], &off); p += off; if (faces[t][i] + 1 > nv) nv = faces[t][i] + 1; }
    }
    int finc[18][40], pt[18], qt[18], rt[18], degok = 1, typok = 1;
    for (int v = 0; v < nv; v++) {
      pt[v] = qt[v] = rt[v] = 0; int c = 0;
      for (int t = 0; t < nf; t++) { finc[v][t] = 0; for (int i = 0; i < flen[t]; i++) if (faces[t][i] == v) finc[v][t] = 1;
        if (finc[v][t]) { c++; if (flen[t] == 3) pt[v]++; else if (flen[t] == 4) qt[v]++; else rt[v]++; } }
      if (c < 3 || c > 7) degok = 0;
      if (pt[v] + qt[v] + rt[v] >= 6 && rt[v] >= 1 && !(pt[v] == 5 && qt[v] == 0 && rt[v] == 1)) typok = 0;
    }
    /* minimal admissible weight */
    static double A[LPMAXR][LPMAXC]; double b[LPMAXR], c[LPMAXC]; double base = 0; int m = 0;
    for (int t = 0; t < nf; t++) { base += tame_d(flen[t]); c[t] = 1; }
    for (int v = 0; v < nv; v++) {
      double bv; int only = 0;
      if (rt[v] == 0) bv = tame_b(pt[v], qt[v]); else if (pt[v] == 5 && qt[v] == 0 && rt[v] == 1) { bv = TAME_A; only = 1; } else continue;
      double s = 0; for (int t = 0; t < nf; t++) if (finc[v][t] && (!only || flen[t] == 3)) s += tame_d(flen[t]);
      if (bv - s <= 0) continue;
      for (int t = 0; t < nf; t++) A[m][t] = (finc[v][t] && (!only || flen[t] == 3)) ? 1 : 0;
      b[m] = bv - s; m++;
    }
    double w = base + (m ? lp_cover_min(m, nf, (const double (*)[LPMAXC])A, b, c) : 0);
    printf("%s n=%d maxf=%d deg=%d type=%d weight=%.6f\n", hash, nv, maxf, degok, typok, w);
  }
  return 0;
}
