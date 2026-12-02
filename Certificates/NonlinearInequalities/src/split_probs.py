#!/usr/bin/env python3
"""split a problem file into chunks of k problems: split_probs.py all.prob outdir k"""
import sys, os
src, outdir, k = sys.argv[1], sys.argv[2], int(sys.argv[3])
os.makedirs(outdir, exist_ok=True)
buf = []; n = 0; chunk = 0
def flush():
    global buf, chunk
    if buf:
        with open(os.path.join(outdir, 'c%05d.prob' % chunk), 'w') as g: g.write(''.join(buf))
        chunk += 1; buf = []
with open(src) as f:
    cur = []
    for line in f:
        cur.append(line)
        if line.strip() == 'E':
            buf.extend(cur); cur = []; n += 1
            if n % k == 0: flush()
flush()
print('chunks', chunk, 'problems', n)
