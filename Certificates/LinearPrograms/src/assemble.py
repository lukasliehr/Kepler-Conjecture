#!/usr/bin/env python3
"""assemble.py tame_hashes.txt nparts outprefix cert1 [cert2 ...]
Collects one certificate block ('G hash' ... up to the next 'G') per graph from the given files,
later files taking precedence, and writes them to outprefix_pNN.cert with the matching hash
lists outprefix_pNN.txt (graph n goes to part n mod nparts).  Reports graphs without a block."""
import sys
tame = [l.split()[0] for l in open(sys.argv[1]) if l.strip()]
P = int(sys.argv[2]); pre = sys.argv[3]
blocks = {}
for path in sys.argv[4:]:
    cur = None
    for line in open(path):
        if line.startswith('G '):
            cur = line.split()[1]; blocks[cur] = [line]
        elif cur is not None:
            blocks[cur].append(line)
missing = [h for h in tame if h not in blocks]
for p in range(P):
    with open('%s_p%02d.cert' % (pre, p), 'w') as c, open('%s_p%02d.txt' % (pre, p), 'w') as t:
        for n, h in enumerate(tame):
            if n % P == p and h in blocks:
                c.writelines(blocks[h]); t.write(h + '\n')
print('graphs %d, with certificate %d, missing %d' % (len(tame), len(tame) - len(missing), len(missing)))
for h in missing[:20]: print('missing', h)
