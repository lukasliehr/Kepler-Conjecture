#!/usr/bin/env python3
"""summary_tame.py -- the result of the runs of `build.py` on the modules of the tame plane graphs (C2): the
numbers of modules that compiled or failed (U<M>: units of the series M, Top<M>: the tree above the units, Link:
the graphs of the linear programs are those of the list), the CPU time of the kernel on the certificates (the
last successful compilation of every module, from build/times.txt), the axioms of the theorems, the failures."""
import re, os, collections
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
state = {}; axioms = {}
for log in ('build_tame_run1.log', 'build_tame.log', 'build_tame_link.log', 'build_tame_final.log'):
    p = os.path.join(root, 'work', log)
    if not os.path.exists(p): continue
    for line in open(p, errors='replace'):
        m = re.match(r'^(OK|FAIL|SKIP)\s+(\S+)', line)
        if m: state[m.group(2)] = m.group(1)
        m = re.match(r"^'(Kepler\.Tame\.\S+)' depends on axioms: \[(.*)\]", line)
        if m: axioms[m.group(1)] = m.group(2)
kinds = collections.defaultdict(collections.Counter)
for mod, st in state.items():
    m = re.match(r'Kepler\.Tame\.Gen\.(U\d|Top\d|Link)', mod)
    kinds[m.group(1) if m else 'other'][st] += 1
for k in sorted(kinds):
    c = kinds[k]
    print('%-6s modules: %5d compiled, %3d failed, %3d not built (an import failed)' % (k, c['OK'], c['FAIL'], c['SKIP']))
last = {}
tf = os.path.join(root, 'build', 'times.txt')
if os.path.exists(tf):
    for line in open(tf):
        t = line.split()
        if len(t) >= 5 and re.match(r'Kepler\.Tame\.Gen\.(U|Top)', t[0]) and t[4] == 'rc=0':
            last[t[0]] = float(t[2].split('=')[1])
print('kernel time of the %d modules of certificates: %.2f CPU-h' % (len(last), sum(last.values()) / 3600))
for name in sorted(axioms): print("axioms of %s: [%s]" % (name, axioms[name]))
bad = sorted(m for m, st in state.items() if st != 'OK')
print('failed or not built: %d' % len(bad))
for m in bad[:100]: print('  ' + m, state[m])
