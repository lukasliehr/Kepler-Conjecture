/* archcanon.c -- read Flyspeck's string_archive.txt (lines "\"hash nf k v1..vk k ...\"") and print
   "hash code" for every graph, code = canonical code of tamecommon.h (both orientations). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "tamecommon.h"
int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "r"); if (!f) { perror("archive"); return 2; }
  static char line[1 << 16]; long n = 0;
  while (fgets(line, sizeof line, f)) {
    if (line[0] != '"') continue;
    char *p = line + 1; char hash[64]; int nf, off;
    if (sscanf(p, "%63s %d%n", hash, &nf, &off) != 2) continue;
    p += off;
    int faces[40][18], flen[40], nv = 0;
    for (int t = 0; t < nf; t++) {
      int k; sscanf(p, "%d%n", &k, &off); p += off; flen[t] = k;
      for (int i = 0; i < k; i++) { sscanf(p, "%d%n", &faces[t][i], &off); p += off; if (faces[t][i] + 1 > nv) nv = faces[t][i] + 1; }
    }
    int code[18 * 9]; int cl = canonical_code(nv, nf, (const int (*)[18])faces, flen, code);
    printf("%s", hash); for (int i = 0; i < cl; i++) printf(" %d", code[i]); printf("\n"); n++;
  }
  fprintf(stderr, "archive graphs: %ld\n", n);
  return 0;
}
