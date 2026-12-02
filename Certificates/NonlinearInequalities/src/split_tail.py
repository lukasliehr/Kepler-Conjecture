#!/usr/bin/env python3
"""split_tail.py chunkdir c1 c2 ...  (run after the provers of these chunks were stopped)
For each chunk: keep the k problems listed as OK in its log (truncate .prob and .cert after the
k-th problem, mark .done), and write each remaining problem to its own chunk <c>_tNN.prob."""
import sys, os
d = sys.argv[1]
for c in sys.argv[2:]:
    base = os.path.join(d, c)
    loglines = [l for l in open(base + '.log') if l.startswith('OK ')]
    certlines = open(base + '.cert').read().split('\n')
    k = min(len(loglines), certlines.count('Z'))     # problems whose certificate is complete
    done_ids = [l.split()[1] for l in loglines[:k]]
    probs, cur = [], None
    for line in open(base + '.prob'):
        if line.startswith('P '): cur = [line]; probs.append(cur)
        else: cur.append(line)
    assert [p[0].split()[1] for p in probs[:k]] == done_ids, c
    zc = 0; cut = None
    for i, l in enumerate(certlines):
        if l == 'Z':
            zc += 1
            if zc == k: cut = i + 1; break
    assert cut is not None or k == 0, c
    os.rename(base + '.prob', base + '.prob.full')
    open(base + '.prob', 'w').write(''.join(''.join(p) for p in probs[:k]))
    open(base + '.cert', 'w').write('\n'.join(certlines[:cut]) + '\n' if k else '')
    open(base + '.log', 'w').write(''.join(loglines[:k]))
    open(base + '.done', 'w').close()
    for j, p in enumerate(probs[k:]):
        open('%s_t%02d.prob' % (base, j), 'w').write(''.join(p))
    print(c, 'kept', k, 'split', len(probs) - k)
