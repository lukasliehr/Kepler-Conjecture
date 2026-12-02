#!/usr/bin/env python3
"""ox3q1h.py prep_table.txt

Checks the bookkeeping of item (Q13) of Computation 'cluster' (Section 5 of the text): the entries
'OXLZLEZ 6346351218 i n' (i = 0..4, n = 0..45) of the prepared list, as tabulated by prepcheck.py.
For every record n:
  * entries i = 1..4 have the form  -( gamma4/w_i [+ bump terms if i = 1]
        + p*dih + q_i*y1 + r_i*(y2+y3+y5+y6) + s_i ) < 0   (the linear tail is parsed),
    with the same coefficient p of dih for all four, w_1 = 2 (bump terms present), w_i = 1 else;
    the gamma4 part of the body is one of a few fixed texts (printed for inspection);
  * entry i = 0 is  2*pi*p + (sum q_i)*y1 + sum_j 2*(r_j + r_{j+1})*z_{j,j+1} + sum s_i < 0
    on y1 in the same interval as the entries i = 1..4 and z in [2, 2 hminus];
  * in entries i = 1..4 every variable other than x1 and x4 ranges over [4, (2 hminus)^2].
Finally the boxes of the 46 records, in the variables (x1; x4 of cell 1; x4 of cells 2, 3, 4),
must cover [(2hm)^2,(2hp)^2]^2 x [4,(2hm)^2]^3.
"""
import sys, re, os
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ineqfront as F

def num(t):
    t = t.strip().replace('#', '').replace('&', '')
    neg = t.startswith('--')
    if neg: t = t[2:].strip()
    v = Fr(t)
    return -v if neg else v

TAIL = re.compile(r"^(.*?)\s*\+\s*dihatn_x x1 x2 x3 x4 x5 x6 \* (-- )?#([0-9.]+)\s*"
                  r"\+\s*sqrt_x1 x1 x2 x3 x4 x5 x6 \* (-- )?#([0-9.]+)\s*"
                  r"\+\s*sqrt_x2 x1 x2 x3 x4 x5 x6 \* (-- )?#([0-9.]+)\s*"
                  r"\+\s*sqrt_x3 x1 x2 x3 x4 x5 x6 \* (-- )?#([0-9.]+)\s*"
                  r"\+\s*sqrt_x5 x1 x2 x3 x4 x5 x6 \* (-- )?#([0-9.]+)\s*"
                  r"\+\s*sqrt_x6 x1 x2 x3 x4 x5 x6 \* (-- )?#([0-9.]+)\s*"
                  r"\+\s*unit6 x1 x2 x3 x4 x5 x6 \* (-- )?#([0-9.]+)\s*<\s*&0\)$")

def sgn(m, k): return -Fr(m.group(k + 1)) if m.group(k) else Fr(m.group(k + 1))

def parse_cell(body):
    m = TAIL.match(body)
    if not m: raise ValueError('cell body not of the expected form')
    head = m.group(1)
    a = sgn(m, 2); b = sgn(m, 4)
    cs = [sgn(m, 6), sgn(m, 8), sgn(m, 10), sgn(m, 12)]
    d = sgn(m, 14)
    if len(set(cs)) != 1: raise ValueError('unequal side coefficients')
    # the body is  -(cell + p dih + q y1 + r sigma + s) < 0
    return head, -a, -b, -cs[0], -d

def parse_comb(body):
    """sum of terms  unit6*&2*pi*c, proj_xk*c, proj_xk*&2*c, unit6*c"""
    terms = [t.strip() for t in body.strip()[1:-1].split('<')[0].split(' + ')]
    twopi = None; lin = {k: Fr(0) for k in range(1, 6)}; const = Fr(0)
    for t in terms:
        f = [u.strip() for u in t.split('*')]
        if f[0] == 'unit6 x1 x2 x3 x4 x5 x6' and len(f) == 4 and f[1] == '&2' and f[2] == 'pi':
            assert twopi is None; twopi = num(f[3])
        elif f[0] == 'unit6 x1 x2 x3 x4 x5 x6' and len(f) == 2:
            const += num(f[1])
        elif f[0].startswith('proj_x'):
            k = int(f[0][6]); c = num(f[-1]); fac = num(f[1]) if len(f) == 3 else 1
            lin[k] += fac * c
        else:
            raise ValueError('unexpected term ' + t)
    return twopi, lin, const

def ivals(base):
    d = F.parse_domain(base)
    return [(x[2], x[3]) for x in d]          # per variable (interval of lo, interval of hi)

def main():
    rows = {}
    for line in open(sys.argv[1]):
        pid, n, base, body = [u.strip() for u in line.split(' | ', 3)]
        m = re.match(r"OXLZLEZ 6346351218 (\d) (\d+)$", pid)
        if m: rows[(int(m.group(1)), int(m.group(2)))] = (base, body)
    recs = sorted({n for (i, n) in rows})
    assert recs == list(range(46)) and all((i, n) in rows for i in range(5) for n in recs)
    heads = {}; boxes = []; bad = 0
    full_lo = ivals(rows[(2, 0)][0])           # [4,(2hm)^2] in the other variables
    for n in recs:
        coef = {}
        for i in range(1, 5):
            base, body = rows[(i, n)]
            head, p, q, r, s = parse_cell(body)
            hb = ('halfbump' in head)
            if hb != (i == 1): raise ValueError('bump terms in wrong entry %d %d' % (i, n))
            heads.setdefault(head, []).append((i, n))
            coef[i] = (p, q, r, s)
            iv = ivals(base)
            for v in (1, 2, 4, 5):
                if iv[v] != full_lo[1]: raise ValueError('side variable range %d %d %d' % (i, n, v))
        ps = {coef[i][0] for i in coef}
        if len(ps) != 1: raise ValueError('dih coefficients differ in record %d' % n);
        p = ps.pop()
        twopi, lin, const = parse_comb(rows[(0, n)][1])
        ok = (twopi == p and lin[1] == sum(coef[i][1] for i in coef) and const == sum(coef[i][3] for i in coef))
        for j, k in ((1, 2), (2, 3), (3, 4), (4, 5)):
            a, b = j, (j % 4) + 1
            ok = ok and lin[k] == 2 * (coef[a][2] + coef[b][2])
        if not ok:
            print('record %d: combination entry does not match' % n); bad += 1
        y = [ivals(rows[(i, n)][0])[0] for i in range(1, 5)]
        if len({str(t) for t in y}) != 1: raise ValueError('x1 ranges differ in record %d' % n)
        y0 = ivals(rows[(0, n)][0])[0]           # in y, not x
        sq = lambda I: (I[0] ** 2, I[1] ** 2)
        if not (sq(y0[0])[0] <= y[0][0][1] and y[0][0][0] <= sq(y0[0])[1] and
                sq(y0[1])[0] <= y[0][1][1] and y[0][1][0] <= sq(y0[1])[1]):
            print('record %d: spine interval of the combination entry differs' % n); bad += 1
        boxes.append([y[0]] + [ivals(rows[(i, n)][0])[3] for i in range(1, 5)])
    # coverage of the 5-dimensional box by the record boxes: index the endpoints on each axis
    axes = []
    for v in range(5):
        pts = {}
        for bx in boxes:
            for e in bx[v]: pts[(e[0], e[1])] = e
        P = sorted(pts.values(), key=lambda e: e[0])
        for a, c in zip(P, P[1:]):
            if not a[1] < c[0]: raise ValueError('endpoints not separated')
        axes.append({(e[0], e[1]): k for k, e in enumerate(P)})
    ib = [[(axes[v][(bx[v][0][0], bx[v][0][1])], axes[v][(bx[v][1][0], bx[v][1][1])]) for v in range(5)] for bx in boxes]
    import itertools
    nc = 0; miss = 0
    for cell in itertools.product(*[range(len(axes[v]) - 1) for v in range(5)]):
        nc += 1
        if not any(all(r[v][0] <= cell[v] and cell[v] + 1 <= r[v][1] for v in range(5)) for r in ib):
            miss += 1
    ends = []
    for v in range(5):
        P = sorted(axes[v], key=lambda e: e[0]); ends.append((P[0], P[-1]))
    x1lo, x1hi = ends[0]
    full = (ends[1] == ends[0] and all(ends[v] == ((full_lo[1][0][0], full_lo[1][0][1]), (full_lo[1][1][0], full_lo[1][1][1])) for v in (2, 3, 4)))
    print('x1 range [%.9f, %.9f] = [(2hm)^2, (2hp)^2]: %s' % (float(x1lo[0]), float(x1hi[1]),
          abs(float(x1lo[0]) - 4 * 1.2317544220903044 ** 2) < 1e-9 and abs(float(x1hi[1]) - 4 * 1.3254 ** 2) < 1e-12))
    print('cell texts (gamma4 part):')
    for h, l in heads.items(): print('  %d entries: %s' % (len(l), h[:160] + (' ...' if len(h) > 160 else '')))
    print('elementary cells %d, uncovered %d; c range = x1 range and quarter ranges = [4,(2hm)^2]: %s' % (nc, miss, full))
    print('SUMMARY records=46 combination_mismatch=%d uncovered=%d' % (bad, miss))

if __name__ == '__main__':
    main()
