#!/usr/bin/env python3
"""lprun.py archive.txt body.mod tame_hashes.txt nworkers worker outprefix
Certificates (lpdriver.run_graph) for the n-th tame graph, for all n = worker (mod nworkers).
Writes outprefix_wNN.cert (certificates of the finished graphs) and outprefix_wNN.log."""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lpmodel as M, lpbranch as B, lpdriver as D
M.check_constants()
arch = dict(B.read_archive(sys.argv[1])); body = M.load_body(sys.argv[2])
tame = [l.split()[0] for l in open(sys.argv[3]) if l.strip()]
W, w = int(sys.argv[4]), int(sys.argv[5]); pre = sys.argv[6]
with open('%s_w%02d.cert' % (pre, w), 'w') as out, open('%s_w%02d.log' % (pre, w), 'w') as log:
    for n, h in enumerate(tame):
        if n % W != w: continue
        t0 = time.time()
        lines, nlp = D.run_graph(h, arch[h], body, crossdiag=os.environ.get('LP_CROSSDIAG') == '1')
        if lines: out.write('\n'.join(lines) + '\n'); out.flush()
        log.write('%d %s %s lps=%d time=%.1f\n' % (n, h, 'OK' if lines else 'FAIL', nlp, time.time() - t0)); log.flush()
