#!/usr/bin/env python3
"""nodelp.py : verifies the node bounds of Computation 'table' (Section 8 of the text).

For a node of type (p,q,r) let the faces around it have angles z_F and weights t_F = tau(F).
Known constraints (Computations 'azim' and 'table', Theorem 'main-local'(1)):
  triangle:       0.852 <= z <= 1.893,  t >= max(0, -0.626 z + 0.77, 0.259 z - 0.32, 0.507 z - 0.724)
                  and, according as the edge opposite the node is >= 2.1771 or <= 2.1771,
                  t >= 0.04  or  t >= 0.04/5 + 0.312 (z - 2 pi/5)
  quadrilateral:  1.15 <= z <= pi,      t >= max(0.206, 1.433 - 0.7573 z, 0.453 z - 0.777)
  other (k>=5):   1.15 <= z <= pi,      t >= 0.4819
  sum of z = 2 pi.
The program computes the exact minimum of sum t (over the counted faces), for every choice of the
triangle alternatives, and checks
  (1) min sum t >= b(p,q) for every angle-feasible type (p,q,0)  (b = tgt off the table);
  (2) for type (5,0,1): min of the sum over the five triangles >= 0.63;
  (3) min sum t > tgt for every angle-feasible type with p+q+r >= 6, r >= 1, other than (5,0,1).
The objective is a sum of convex piecewise-linear functions of single variables under one linear
equation, so filling the linear pieces in order of increasing slope is optimal.  All numbers are
exact elements a + b*pi of Q(pi) (a, b rational); a comparison of two of them is decided exactly
when their pi-parts agree, and otherwise from the enclosure of pi below (the program stops if that
does not decide it).
"""
from fractions import Fraction as Fr
from itertools import product

PI_LO = Fr(3141592653589793, 10 ** 15)
PI_HI = Fr(3141592653589794, 10 ** 15)

class Q:
    __slots__ = ('a', 'b')
    def __init__(self, a, b=0): self.a = Fr(a); self.b = Fr(b)
    def __add__(s, o): o = q(o); return Q(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __sub__(s, o): o = q(o); return Q(s.a - o.a, s.b - o.b)
    def __rsub__(s, o): return q(o) - s
    def __neg__(s): return Q(-s.a, -s.b)
    def __mul__(s, r):
        if isinstance(r, Q):
            if r.b == 0: r = r.a
            elif s.b == 0: return r * s.a
            else: raise ValueError('pi^2')
        return Q(s.a * r, s.b * r)
    __rmul__ = __mul__
    def __truediv__(s, r):
        if isinstance(r, Q):
            if r.b != 0: raise ValueError('division by pi')
            r = r.a
        return Q(s.a / r, s.b / r)
    def sign(s):
        if s.b == 0: return (s.a > 0) - (s.a < 0)
        lo = s.a + s.b * (PI_LO if s.b > 0 else PI_HI)
        hi = s.a + s.b * (PI_HI if s.b > 0 else PI_LO)
        if lo > 0: return 1
        if hi < 0: return -1
        raise ValueError('undecided sign')
    def __lt__(s, o): return (s - o).sign() < 0
    def __le__(s, o): return (s - o).sign() <= 0
    def __gt__(s, o): return (s - o).sign() > 0
    def __ge__(s, o): return (s - o).sign() >= 0
    def __eq__(s, o): o = q(o); return s.a == o.a and s.b == o.b
    def __hash__(s): return hash((s.a, s.b))
    def __float__(s): return float(s.a) + float(s.b) * 3.141592653589793

def q(x): return x if isinstance(x, Q) else Q(x)
PI = Q(0, 1)
F = Fr
TGT = Q(F('1.541'))
B = {(0, 3): '0.618', (0, 4): '0.97', (1, 2): '0.656', (1, 3): '0.618', (2, 1): '0.797',
     (2, 2): '0.412', (2, 3): '1.2851', (3, 1): '0.311', (3, 2): '0.817', (4, 0): '0.347',
     (4, 1): '0.366', (5, 0): '0.04', (5, 1): '1.136', (6, 0): '0.686', (7, 0): '1.450'}
B = {k: Q(F(v)) for k, v in B.items()}

class Face:
    """t >= max of lines a z + c (a rational, c in Q(pi)); z in [lo, hi]"""
    def __init__(self, lines, lo, hi, count=True):
        self.lines = [(F(a), q(c)) for a, c in lines]; self.lo = q(lo); self.hi = q(hi); self.count = count
    def phi(self, z): return max((c + z * a for a, c in self.lines), key=lambda v: v)
    def segments(self):
        """(length, slope) of the linear pieces of phi on [lo, hi], slopes increasing"""
        if not self.count: return [(self.hi - self.lo, F(0))]
        pts = {self.lo, self.hi}
        L = self.lines
        for i in range(len(L)):
            for j in range(i + 1, len(L)):
                (a1, c1), (a2, c2) = L[i], L[j]
                if a1 != a2:
                    z = (c2 - c1) / (a1 - a2)
                    if self.lo < z < self.hi: pts.add(z)
        pts = sorted(pts, key=lambda v: v)
        out = []
        for z0, z1 in zip(pts, pts[1:]):
            m = (z0 + z1) / 2       # the active line in the interior of the piece gives its slope
            a = max(L, key=lambda ac: ac[1] + m * ac[0])[0]
            out.append((z1 - z0, a))
        return out

TRI = [(0, 0), ('-0.626', F('0.77')), ('0.259', F('-0.32')), ('0.507', F('-0.724'))]
LONG = TRI + [(0, F('0.04'))]
SHORT = TRI + [('0.312', Q(F('0.04') / 5, F('-0.312') * 2 / 5))]
QUAD = [(0, F('0.206')), ('-0.7573', F('1.433')), ('0.453', F('-0.777'))]
OTHER = [(0, F('0.4819'))]

def min_sum(faces):
    if sum((f.lo for f in faces), Q(0)) > 2 * PI or sum((f.hi for f in faces), Q(0)) < 2 * PI:
        return None
    segs = sorted([sg for f in faces for sg in f.segments()], key=lambda t: t[1])
    v = sum((f.phi(f.lo) for f in faces if f.count), Q(0))
    R = 2 * PI - sum((f.lo for f in faces), Q(0))
    for length, slope in segs:
        if R.sign() <= 0: break
        take = length if length <= R else R
        v = v + take * slope; R = R - take
    return v

def lower_bound(p, q_, r, count_tri=True, count_other=True):
    vals = []
    for choice in product((0, 1), repeat=p):
        faces = [Face(LONG if c == 0 else SHORT, F('0.852'), F('1.893'), count_tri) for c in choice]
        faces += [Face(QUAD, F('1.15'), PI) for _ in range(q_)]
        faces += [Face(OTHER, F('1.15'), PI, count_other) for _ in range(r)]
        v = min_sum(faces)
        if v is not None: vals.append(v)
    return min(vals, key=lambda v: v) if vals else None

def feasible(p, q_, r):
    return Q(F('0.852') * p + F('1.15') * (q_ + r)) <= 2 * PI and Q(F('1.893') * p) + PI * (q_ + r) >= 2 * PI

def main():
    fails = 0
    print('(1) types (p,q,0): minimum of sum tau vs b(p,q)')
    for p in range(0, 8):
        for q_ in range(0, 7):
            if p + q_ < 3 or not feasible(p, q_, 0): continue
            b = B.get((p, q_), TGT)
            v = lower_bound(p, q_, 0)
            ok = v >= b; fails += not ok
            print('  (%d,%d,0)  min = %.6f   b = %.4f   %s' % (p, q_, float(v), float(b), 'ok' if ok else 'FAIL'))
    v = lower_bound(5, 0, 1, count_other=False)
    ok = v >= Q(F('0.63')); fails += not ok
    print('(2) type (5,0,1): five triangles, min = %.6f  vs 0.63  %s' % (float(v), 'ok' if ok else 'FAIL'))
    print('(3) types with p+q+r >= 6, r >= 1, other than (5,0,1): min > tgt')
    for p in range(0, 8):
        for q_ in range(0, 7):
            for r in range(1, 7):
                if p + q_ + r < 6 or (p, q_, r) == (5, 0, 1) or not feasible(p, q_, r): continue
                v = lower_bound(p, q_, r)
                ok = v > TGT; fails += not ok
                print('  (%d,%d,%d)  min = %.6f   %s' % (p, q_, r, float(v), 'ok' if ok else 'FAIL'))
    print('SUMMARY failures=%d' % fails)

if __name__ == '__main__':
    main()
