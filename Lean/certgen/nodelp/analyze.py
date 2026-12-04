#!/usr/bin/env python3
"""Dual certificates for the node bounds of nodelp.py (Computation `table`).

For a multiplier lam and a face kind X, c_X(lam) = min over the angle range of phi_X(z) - lam z (exact in Q(pi)).
For a node type (p,q,r) with m long triangles (t >= 0.04) and p-m short ones:
    sum t >= m c_L + (p-m) c_S + q c_Q + r c_B + 2 pi lam.
The candidate multipliers are the slopes of the linear pieces.  This script picks a multiplier for every
(type, m), checks the bound with Mathlib's enclosure 3.141592 < pi < 3.141593, and checks that the best
multiplier reproduces nodelp's exact minimum (strong duality).
"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../Certificates/TameGraphs/src'))
import nodelp as N
from fractions import Fraction as Fr

Q, PI = N.Q, N.PI
PLO, PHI = Fr(3141592, 10 ** 6), Fr(3141593, 10 ** 6)


def sign6(x):
    x = N.q(x)
    if x.b == 0:
        return (x.a > 0) - (x.a < 0)
    lo = x.a + x.b * (PLO if x.b > 0 else PHI)
    hi = x.a + x.b * (PHI if x.b > 0 else PLO)
    if lo > 0: return 1
    if hi < 0: return -1
    return None


TRI_LO, TRI_HI = Fr('0.852'), Fr('1.893')
KIND = {
    'L': N.Face(N.LONG, TRI_LO, TRI_HI),
    'S': N.Face(N.SHORT, TRI_LO, TRI_HI),
    'Q': N.Face(N.QUAD, Fr('1.15'), PI),
    'B': N.Face(N.OTHER, Fr('1.15'), PI),
    'O': N.Face([(0, 0)], Fr('1.15'), PI),     # a non-triangle whose weight is not counted
}


def points(f):
    pts = {f.lo, f.hi}
    L = f.lines
    for i in range(len(L)):
        for j in range(i + 1, len(L)):
            (a1, c1), (a2, c2) = L[i], L[j]
            if a1 != a2:
                z = (c2 - c1) / (a1 - a2)
                if f.lo < z < f.hi: pts.add(z)
    return pts


def cval(kind, lam):
    f = KIND[kind]
    return min((f.phi(z) - z * lam for z in points(f)), key=lambda v: v)


SLOPES = sorted({a for k in 'LSQB' for _, a in KIND[k].segments()})


def dual(p, q, r, m, lam, counted_other=True):
    other = 'B' if counted_other else 'O'
    qk = 'Q' if counted_other else 'O'
    return cval('L', lam) * m + cval('S', lam) * (p - m) + cval(qk, lam) * q + cval(other, lam) * r + 2 * PI * lam


def primal(p, q, r, m, counted_other=True):
    faces = [N.Face(N.LONG, TRI_LO, TRI_HI) for _ in range(m)] + [N.Face(N.SHORT, TRI_LO, TRI_HI) for _ in range(p - m)]
    faces += [N.Face(N.QUAD, Fr('1.15'), PI, counted_other) for _ in range(q)]
    faces += [N.Face(N.OTHER, Fr('1.15'), PI, counted_other) for _ in range(r)]
    return N.min_sum(faces)


def fmt(x):
    x = N.q(x)
    return '%.6f%+.6fpi(=%.6f)' % (float(x.a), float(x.b), float(x))


def feasible_int(p, q, r):
    return 852 * p + 1150 * (q + r) < 6284 and 628318 < 189300 * p + 314160 * (q + r)


def types():
    out = []
    for p in range(8):
        for q in range(6):
            if p + q >= 3 and feasible_int(p, q, 0):
                out.append((1, p, q, 0))
    out.append((2, 5, 0, 1))
    for p in range(8):
        for q in range(6):
            for r in range(1, 6):
                if p + q + r >= 6 and (p, q, r) != (5, 0, 1) and feasible_int(p, q, r):
                    out.append((3, p, q, r))
    return out


def choose():
    """(stmt, p, q, r) -> list over m of (lam, value, bound, margin)"""
    res = {}
    for st, p, q, r in types():
        if st == 1:
            b = N.B.get((p, q), N.TGT)
        elif st == 2:
            b = Q(Fr('0.63'))
        else:
            b = N.TGT
        rows = []
        for m in range(p + 1):
            cand = []
            for lam in SLOPES:
                v = dual(p, q, r, m, lam, st != 2)
                cand.append((v, lam))
            best = max(cand, key=lambda t: t[0])
            pv = primal(p, q, r, m, st != 2)
            assert pv is not None
            if not (best[0] == pv):
                print('duality gap?', st, p, q, r, m, fmt(best[0]), fmt(pv))
            # among the multipliers that prove the bound, take the best one
            ok = []
            for v, lam in cand:
                d = v - b
                s = sign6(d)
                if (st == 3 and s == 1) or (st != 3 and (s == 1 or (d.b == 0 and d.a >= 0))):
                    ok.append((v, lam))
            assert ok, (st, p, q, r, m)
            v, lam = max(ok, key=lambda t: t[0])
            rows.append((lam, v, b))
        res[(st, p, q, r)] = rows
    return res


if __name__ == '__main__':
    print('slopes', [str(s) for s in SLOPES])
    for k in 'LSQBO':
        for lam in SLOPES:
            print(k, str(lam), fmt(cval(k, lam)))
    res = choose()
    for key, rows in res.items():
        print(key)
        for m, (lam, v, b) in enumerate(rows):
            print('   m=%d lam=%s  value %s  bound %.4f  exact=%s' % (m, lam, fmt(v), float(b), (v - b).b == 0 and (v - b).a == 0))
