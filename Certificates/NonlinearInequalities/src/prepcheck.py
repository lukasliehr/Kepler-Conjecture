#!/usr/bin/env python3
"""prepcheck.py ineqs.txt[.xz] report.txt table.txt

Checks the domain bookkeeping of Flyspeck's prepared inequality list (azure/ineqs.txt), whose
23,237 cases are verified by nlcheck.  Every line of the list has the form
    n: n,(prep-ID,k): ineqm [x1; ...; x6] DOMAIN (BODY)
where DOMAIN is a base box [lo,hi; ...] wrapped in splitting operations
    bisect_left i D, bisect_right i D, frac_left i r D, frac_right i r D
(split variable i of D at the point lo + r (hi - lo), r = 1/2 for bisect; left = lower part).
The program checks, for every identifier ID:
  (1) the case numbers k are 0, 1, ..., m-1;
  (2) all cases have the same BODY and the same base box;
  (3) the splitting paths form a complete binary tree, so the case domains partition the base box;
and, for identifiers of the form 'STEM split(j/n)' (the source domain cut at the points where a
weight function changes its formula):
  (4) the pieces j = 0..n-1 all occur and their base boxes form a product grid that partitions
      the smallest box containing them.
Hence the verified cases of ID imply the statement  'for all x in the base box: BODY'  and those of
a STEM imply that each piece holds on its box.  The report lists the identifiers and the result;
the table lists, for every identifier, its base box and BODY.
"""
import sys, re, lzma
from fractions import Fraction as Fr
sys.path.insert(0, __import__('os').path.dirname(__file__))
import ineqfront as F

AZ = re.compile(r"^(\d+):\s*(\d+),\(prep-(.*),(\d+)\):\s*ineqm\s*\[x1; x2; x3; x4; x5; x6\]\s*(.*)$")
SPLIT = re.compile(r"^(.*) split\((\d+)/(\d+)\)$")

def norm(s): return ' '.join(s.split())

def peel(d):
    """DOMAIN text -> (path from the base box outwards, base text)"""
    d = d.strip()
    path = []
    while True:
        while d.startswith('(') and matching(d, 0) == len(d) - 1:
            d = d[1:-1].strip()
        if d.startswith('['):
            assert matching(d, 0) == len(d) - 1
            return list(reversed(path)), norm(d)
        m = re.match(r"(bisect_left|bisect_right|frac_left|frac_right)\s+(\d+)\s*", d)
        assert m, d[:80]
        kind, i = m.group(1), int(m.group(2)); d = d[m.end():]
        r = Fr(1, 2)
        if kind.startswith('frac'):
            m2 = re.match(r"#?([0-9.]+)\s*", d); r = Fr(m2.group(1)); d = d[m2.end():]
        path.append((i, r, 'L' if kind.endswith('left') else 'R'))

def matching(s, k):
    depth = 0
    for j in range(k, len(s)):
        if s[j] in '([': depth += 1
        elif s[j] in ')]':
            depth -= 1
            if depth == 0: return j
    raise SyntaxError('unbalanced')

def complete(paths):
    """paths: list of tuples of (i, r, side); True iff they are the leaves of a full binary tree"""
    if any(len(p) == 0 for p in paths):
        return len(paths) == 1
    keys = {(p[0][0], p[0][1]) for p in paths}
    if len(keys) != 1: return False
    left = [p[1:] for p in paths if p[0][2] == 'L']
    right = [p[1:] for p in paths if p[0][2] == 'R']
    return bool(left) and bool(right) and complete(left) and complete(right)

def box_of(base):
    d = F.parse_domain(base)
    return [(x[2], x[3]) for x in d]   # per variable: (interval of lo, interval of hi)

def grid_ok(boxes):
    """boxes: list of per-variable [(Llo,Lhi),(Hlo,Hhi)] intervals; check they tile a box as a grid"""
    n = len(boxes[0]); cells = {}
    axes = []
    for v in range(n):
        ends = {}
        for b in boxes:
            for e in b[v]: ends[e] = e
        pts = sorted(ends.values(), key=lambda e: e[0])
        for a, b in zip(pts, pts[1:]):        # distinct endpoints must be separated
            if not (a[1] < b[0]): return False
        segs = sorted({(b[v][0], b[v][1]) for b in boxes}, key=lambda s: s[0][0])
        for s, t in zip(segs, segs[1:]):      # consecutive segments must abut
            if s[1] != t[0]: return False
        axes.append(segs)
    want = 1
    for a in axes: want *= len(a)
    keys = [tuple((b[v][0], b[v][1]) for v in range(n)) for b in boxes]
    return len(set(keys)) == len(keys) == want

def main():
    src, rep, tab = sys.argv[1], sys.argv[2], sys.argv[3]
    op = lzma.open if src.endswith('.xz') else open
    groups = {}
    with op(src, 'rt') as f:
        for line in f:
            if not line.strip(): continue
            m = AZ.match(line.strip())
            if not m: raise SyntaxError('bad line: ' + line[:80])
            pid, k, rest = m.group(3), int(m.group(4)), m.group(5)
            dstr, body = F.split_domain_and_body(rest)
            path, base = peel(dstr)
            groups.setdefault(pid, []).append((k, tuple(path), base, norm(body)))
    bad = []; stems = {}
    out = []
    for pid, cs in sorted(groups.items()):
        ks = sorted(c[0] for c in cs)
        ok1 = ks == list(range(len(cs)))
        ok2 = len({c[3] for c in cs}) == 1 and len({c[2] for c in cs}) == 1
        ok3 = ok2 and complete([c[1] for c in cs])
        st = 'ok' if ok1 and ok2 and ok3 else 'FAIL(%s%s%s)' % ('' if ok1 else 'k', '' if ok2 else 'same', '' if ok3 else 'tree')
        if st != 'ok': bad.append(pid)
        out.append((pid, len(cs), st, cs[0][2], cs[0][3]))
        m = SPLIT.match(pid)
        if m: stems.setdefault(m.group(1), {})[(int(m.group(2)), int(m.group(3)))] = cs[0][2]
    stem_rows = []
    for stem, pieces in sorted(stems.items()):
        ns = {n for (j, n) in pieces}
        ok = len(ns) == 1
        if ok:
            n = ns.pop(); ok = sorted(j for (j, _) in pieces) == list(range(n))
        if ok: ok = grid_ok([box_of(b) for b in pieces.values()])
        stem_rows.append((stem, len(pieces), 'ok' if ok else 'FAIL'))
        if not ok: bad.append(stem + ' (pieces)')
    with open(rep, 'w') as g:
        g.write('identifiers: %d, cases: %d\n' % (len(groups), sum(len(c) for c in groups.values())))
        for pid, n, st, base, body in out: g.write('%-45s cases=%-5d %s\n' % (pid, n, st))
        g.write('split stems: %d\n' % len(stem_rows))
        for stem, n, st in stem_rows: g.write('%-45s pieces=%-3d %s\n' % (stem, n, st))
        g.write('SUMMARY identifiers=%d cases=%d stems=%d failures=%d\n' % (
            len(groups), sum(len(c) for c in groups.values()), len(stem_rows), len(bad)))
    with open(tab, 'w') as g:
        for pid, n, st, base, body in out: g.write('%s | %d | %s | %s\n' % (pid, n, base, body))
    print('identifiers=%d cases=%d stems=%d failures=%d' % (len(groups), sum(len(c) for c in groups.values()), len(stem_rows), len(bad)))
    for b in bad[:30]: print('  bad:', b)

if __name__ == '__main__':
    main()
