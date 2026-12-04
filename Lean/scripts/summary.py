#!/usr/bin/env python3
"""summary.py [LOG ...] -- the result of the runs of `build.py` on the modules of the nonlinear inequalities:
the numbers of modules by kind (P programs, B the two forms agree, C parts of trees, D groups of parts, T trees,
S the inequality for the programs, I the statement of the entry, K a statement of a corner case, CD and CT the
corner cases) that compiled or failed, the CPU time of the kernel on the parts of the trees (from
build/times.txt), the axioms of the statements, and the modules that failed."""
import sys, re, os, collections
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
logs = sys.argv[1:] or [os.path.join(root, 'work', n) for n in
                        ('build_C1.log', 'build_T2.log', 'build_T3.log', 'build_S.log', 'build_I.log', 'build_CT.log',
                         'build_X.log', 'build_T4.log')]      # the last log with a module decides (T4: repairs)
state = {}; axioms = collections.Counter(); axmods = {}
for log in logs:
    if not os.path.exists(log): continue
    for line in open(log, errors='replace'):
        m = re.match(r'^(OK|FAIL|SKIP|STOP)\s+(\S+)', line)
        if m and m.group(1) != 'STOP': state[m.group(2)] = m.group(1)
        m = re.match(r"^'(Kepler\.Nonlinear\.Gen\.(?:P|Corner)\d+\.ineq)' depends on axioms: \[(.*)\]", line)
        if m: axmods[m.group(1)] = m.group(2)
for v in axmods.values(): axioms[v] += 1
kinds = collections.defaultdict(collections.Counter)
for mod, st in state.items():
    m = re.match(r'Kepler\.Nonlinear\.Gen\.(CD|CT|[PBCDTSIK])\d', mod)
    kinds[m.group(1) if m else 'other'][st] += 1
for k in ('P', 'B', 'C', 'D', 'T', 'S', 'I', 'K', 'CD', 'CT'):
    c = kinds[k]
    print('%-2s modules: %6d compiled, %4d failed, %4d not built (an import failed)' % (k, c['OK'], c['FAIL'], c['SKIP']))
seen = {}
tf = os.path.join(root, 'build', 'times.txt')
if os.path.exists(tf):
    for line in open(tf):
        t = line.split()
        if len(t) >= 5 and '.Gen.C' in t[0] and t[4] == 'rc=0':
            seen[t[0]] = float(t[2].split('=')[1])
print('kernel time of the %d compiled files of parts: %.2f CPU-h (with about 0.2 s a file for the start)' % (len(seen), sum(seen.values()) / 3600))
print('axioms of the statements `ineq` (%d statements, of which %d corner cases):' % (
    len(axmods), sum(1 for m in axmods if '.Corner' in m)))
for v, n in axioms.most_common(): print('  %5d  [%s]' % (n, v))
bad = sorted(m for m, st in state.items() if st == 'FAIL')
print('failed: %d' % len(bad))
for m in bad[:200]: print('  ' + m)
