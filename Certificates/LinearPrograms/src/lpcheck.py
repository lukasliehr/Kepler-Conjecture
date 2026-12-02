#!/usr/bin/env python3
"""lpcheck.py archive.txt body.mod tame_hashes.txt cert1 [cert2 ...]

Checks that every graph listed in tame_hashes.txt has a certificate (format: lpdriver.py) that is
valid: each split rule applies and its children are checked in order; at an 'X' leaf propagation
finds a contradiction; at an 'L' leaf the integer multipliers prove, in exact rational arithmetic,
that the linear program of the branch (lpmodel.build) is infeasible.  Uses only lpmodel.py and
lpbranch.py.  Prints one line per graph and a summary; exit status 0 iff everything is valid."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lpmodel as M, lpbranch as B

def check_tree(br, body, lines, pos, stats, cd=False):
    """checks the certificate of br starting at lines[pos]; returns the next position"""
    if pos >= len(lines): raise ValueError('certificate ends early')
    br = B.propagate(br)
    t = lines[pos].split()
    if br is None:
        if t != ['X']: raise ValueError('expected X at line %d' % pos)
        stats['X'] += 1; return pos + 1
    if t[0] == 'L':
        bounds, rows = M.build(br, body, cd)
        y = {}
        for item in t[1:]:
            i, v = item.split(':'); y[int(i)] = int(v)
        if not B.check_leaf(bounds, rows, y): raise ValueError('invalid Farkas certificate at line %d' % pos)
        stats['L'] += 1; return pos + 1
    if t[0] == 'S':
        kids = B.apply_split(br, ' '.join(t[1:]))
        if kids is None: raise ValueError('inapplicable split at line %d' % pos)
        stats['S'] += 1; pos += 1
        for k in kids: pos = check_tree(k, body, lines, pos, stats, cd)
        return pos
    raise ValueError('bad line %d' % pos)

def main():
    M.check_constants()
    arch = dict(B.read_archive(sys.argv[1])); body = M.load_body(sys.argv[2])
    tame = [l.split()[0] for l in open(sys.argv[3]) if l.strip()]
    certs = {}; flags = {}
    for path in sys.argv[4:]:
        cur = None
        for line in open(path):
            line = line.strip()
            if line.startswith('G '):
                t = line.split(); cur = t[1]
                if cur in certs: raise SystemExit('duplicate certificate for ' + cur)
                certs[cur] = []; flags[cur] = t[2:]
            elif line: certs[cur].append(line)
    bad = 0; tot = {'S': 0, 'L': 0, 'X': 0}
    for h in tame:
        stats = {'S': 0, 'L': 0, 'X': 0}
        try:
            if h not in certs: raise ValueError('no certificate')
            if any(f != 'crossdiag' for f in flags[h]): raise ValueError('unknown flag')
            cd = 'crossdiag' in flags[h]
            end = check_tree(B.initial_branch(h, arch[h]), body, certs[h], 0, stats, cd)
            if end != len(certs[h]): raise ValueError('trailing lines')
            print(h, 'OK', 'splits=%d lps=%d empty=%d%s' % (stats['S'], stats['L'], stats['X'], ' crossdiag' if cd else ''), flush=True)
            for k in tot: tot[k] += stats[k]
        except ValueError as e:
            bad += 1; print(h, 'FAIL', e, flush=True)
    print('SUMMARY graphs=%d failures=%d splits=%d lps=%d empty=%d' % (len(tame), bad, tot['S'], tot['L'], tot['X']))
    sys.exit(1 if bad else 0)

if __name__ == '__main__':
    main()
