#!/usr/bin/env python3
"""ineqfront.py -- front end for nlcheck: builds expression DAGs for nonlinear inequalities.

It provides
  * an expression class with operator overloading (DAG with common-subexpression sharing),
  * the function library of the Kepler proof (Cayley--Menger determinant, dihedral angles,
    solid angles, volumes, the Marchal/Hales weight functions, ...), written from the
    definitions in Flyspeck's azure/flyspeck-nat/definitions.hl,
  * a parser for the case format of Flyspeck's azure/ineqs.txt,
  * emission of nlcheck problem files.

Rigor of constants: rational constants are enclosed by the two adjacent doubles
(outward rounding, exact Fraction arithmetic); irrational constants (pi, sqrt 2, sol0, ...)
are built as expression nodes and enclosed by nlcheck's interval kernel.  Domain boxes are
computed with exact rational interval arithmetic and rounded outward, so every verified box
contains the intended box.
"""
import sys, math, re
from fractions import Fraction as Fr

# ---------------------------------------------------------------- outward rounding
def _down(fr):
    """largest double <= fr"""
    d = float(fr)
    if Fr(d) > fr:
        d = math.nextafter(d, -math.inf)
    return d
def _up(fr):
    d = float(fr)
    if Fr(d) < fr:
        d = math.nextafter(d, math.inf)
    return d

# ---------------------------------------------------------------- expressions
class E:
    __slots__ = ('op', 'args', 'val', 'key', '_h')
    def __init__(self, op, args=(), val=None):
        self.op = op; self.args = tuple(args); self.val = val
        self.key = (op, tuple(id(a) for a in self.args), val)
        self._h = None
    # arithmetic
    def __add__(s, o): return add(s, lift(o))
    def __radd__(s, o): return add(lift(o), s)
    def __sub__(s, o): return sub(s, lift(o))
    def __rsub__(s, o): return sub(lift(o), s)
    def __mul__(s, o): return mul(s, lift(o))
    def __rmul__(s, o): return mul(lift(o), s)
    def __truediv__(s, o): return div(s, lift(o))
    def __rtruediv__(s, o): return div(lift(o), s)
    def __neg__(s): return neg(s)
    def __pow__(s, k): return powk(s, k)

_cache = {}
def mk(op, args=(), val=None):
    e = E(op, args, val)
    k = e.key
    if k in _cache:
        return _cache[k]
    _cache[k] = e
    return e

def const(q):
    """exact rational constant"""
    q = Fr(q)
    return mk('c', (), (q, q))
def iconst(lo, hi):
    """interval constant given by rational bounds"""
    return mk('c', (), (Fr(lo), Fr(hi)))
def lift(x):
    if isinstance(x, E): return x
    return const(Fr(x))
def var(k): return mk('v', (), k)

def is_c(e): return e.op == 'c' and e.val[0] == e.val[1]
def cval(e): return e.val[0]

def add(a, b):
    if is_c(a) and is_c(b): return const(cval(a) + cval(b))
    if is_c(a) and cval(a) == 0: return b
    if is_c(b) and cval(b) == 0: return a
    return mk('+', (a, b))
def sub(a, b):
    if is_c(a) and is_c(b): return const(cval(a) - cval(b))
    if is_c(b) and cval(b) == 0: return a
    return mk('-', (a, b))
def mul(a, b):
    if is_c(a) and is_c(b): return const(cval(a) * cval(b))
    if is_c(a) and cval(a) == 1: return b
    if is_c(b) and cval(b) == 1: return a
    if (is_c(a) and cval(a) == 0) or (is_c(b) and cval(b) == 0): return const(0)
    return mk('*', (a, b))
def div(a, b):
    if is_c(a) and is_c(b): return const(cval(a) / cval(b))
    if is_c(b) and cval(b) == 1: return a
    if is_c(b): return mul(a, const(1 / cval(b)))
    return mk('/', (a, b))
def neg(a):
    if is_c(a): return const(-cval(a))
    return mk('n', (a,))
def powk(a, k):
    k = int(k)
    assert k >= 0
    if is_c(a): return const(cval(a) ** k)
    if k == 0: return const(1)
    if k == 1: return a
    if k == 2: return mk('q', (a,))
    return mk('p', (a,), k)
def sqrt(a):
    if is_c(a):
        q = cval(a)
        if q >= 0:
            n, d = q.numerator, q.denominator
            rn, rd = math.isqrt(n), math.isqrt(d)
            if rn * rn == n and rd * rd == d: return const(Fr(rn, rd))
    return mk('s', (a,))
def atan(a):
    if is_c(a) and cval(a) == 0: return const(0)
    return mk('t', (a,))
def matan(a): return mk('m', (a,))
def sin(a): return mk('S', (a,))
def cos(a): return mk('C', (a,))

# ---------------------------------------------------------------- constants
PI = mk('pi')
SQRT2 = sqrt(const(2))
SQRT8 = sqrt(const(8))
SQRT3 = sqrt(const(3))
SOL0 = 3 * atan(SQRT8) - PI          # 3 arccos(1/3) - pi, since tan(arccos(1/3)) = sqrt 8
TAU0 = 4 * PI - 20 * SOL0
MM1 = SOL0 * SQRT8 / TAU0
MM2 = (6 * SOL0 - PI) * SQRT2 / (6 * TAU0)
CONST1 = SOL0 / PI
H0 = Fr(126, 100)
HPLUS = Fr(13254, 10000)
HMINUS = iconst(Fr('1.2317544220903043901'), Fr('1.2317544220903043906'))

def acs(z):    # arccos z for |z|<1, as pi/2 - atan(z/sqrt(1-z^2))
    return PI / 2 - atan(z / sqrt(1 - z * z))
def asn(z):
    return atan(z / sqrt(1 - z * z))

# ---------------------------------------------------------------- library (x = squared lengths)
def delta_x(x1, x2, x3, x4, x5, x6):
    return (x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6) + x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6)
            + x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6) - x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6)
def delta_x4(x1, x2, x3, x4, x5, x6):
    return -x2 * x3 - x1 * x4 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 - x4 + x5 + x6)
def delta_x6(x1, x2, x3, x4, x5, x6):
    return -x1 * x2 - x3 * x6 + x1 * x4 + x2 * x5 - x4 * x5 + x3 * (-x3 + x1 + x2 - x6 + x4 + x5)
def delta_x1(x1, x2, x3, x4, x5, x6):
    return -x1 * x4 + x2 * x5 - x3 * x5 - x2 * x6 + x3 * x6 + x4 * (-x1 + x2 + x3 - x4 + x5 + x6)
def ups_x(x1, x2, x6):
    return -x1 * x1 - x2 * x2 - x6 * x6 + 2 * x1 * x6 + 2 * x1 * x2 + 2 * x2 * x6
def rho_x(x1, x2, x3, x4, x5, x6):
    return (-x1 * x1 * x4 * x4 - x2 * x2 * x5 * x5 - x3 * x3 * x6 * x6
            + 2 * x1 * x2 * x4 * x5 + 2 * x1 * x3 * x4 * x6 + 2 * x2 * x3 * x5 * x6)
def lfun(h): return (const(H0) - h) / (const(H0) - 1)
def gchi(y): return (4 * MM1 / PI) - (504 * (MM2 / PI)) / 13 + (200 * y * (MM2 / PI)) / 13
def bump(h): return Fr('0.005') * (1 - ((h - const(H0)) ** 2) / const((HPLUS - H0) ** 2))
def rad2_x(*x): return rho_x(*x) / (delta_x(*x) * 4)
def dnum1(e1, e2, e3, x4, x5, x6): return (16 - 2 * x4) * e1 + (x5 - 8) * e2 + (x6 - 8) * e3
def num1(e1, e2, e3, a2, b2, c2):
    return -4 * ((a2 ** 2) * e1 + 8 * (b2 - c2) * (e2 - e3) - a2 * (16 * e1 + (b2 - 8) * e2 + (c2 - 8) * e3))
def mu_y(y1, y2, y3):
    return Fr('0.012') + Fr('0.07') * (Fr('2.52') - y1) + Fr('0.01') * (Fr('2.52') * 2 - y2 - y3)
def eulerA_x(x1, x2, x3, x4, x5, x6):
    return (sqrt(x1) * sqrt(x2) * sqrt(x3) + sqrt(x1) * (x2 + x3 - x4) / 2 + sqrt(x2) * (x1 + x3 - x5) / 2
            + sqrt(x3) * (x1 + x2 - x6) / 2)
def vol_x(*x): return sqrt(delta_x(*x)) / 12
def eta_x(x1, x2, x3): return sqrt((x1 * x2 * x3) / ups_x(x1, x2, x3))
def rho_fun(y): return 1 + CONST1 * (y - 2) / Fr('0.52')
def flat_term(y): return SOL0 * (y - 2 * const(H0)) / (2 * const(H0) - 2)

# rotations of the six edge variables (Flyspeck rotate2..rotate6)
def rot(k, x):
    x1, x2, x3, x4, x5, x6 = x
    return {1: (x1, x2, x3, x4, x5, x6), 2: (x2, x3, x1, x5, x6, x4), 3: (x3, x1, x2, x6, x4, x5),
            4: (x4, x2, x6, x1, x5, x3), 5: (x5, x3, x4, x2, x6, x1), 6: (x6, x1, x5, x3, x4, x2)}[k]

def dihatn_x(*x):
    x1 = x[0]
    return PI / 2 + atan(-delta_x4(*x) / sqrt(4 * x1 * delta_x(*x)))
def dihk_atn(k, x): return dihatn_x(*rot(k, x))
def dih_div_pos(*x):   # dih_x_div_sqrtdelta_posbranch
    d4 = delta_x4(*x)
    return (sqrt(4 * x[0]) / d4) * matan((4 * x[0] * delta_x(*x)) / (d4 ** 2))
def sol_euler_div(*x):  # sol_euler_x_div_sqrtdelta
    x1, x2, x3, x4, x5, x6 = x
    a = (sqrt(x1 * x2 * x3) + sqrt(x1) * (x2 + x3 - x4) / 2 + sqrt(x2) * (x1 + x3 - x5) / 2
         + sqrt(x3) * (x1 + x2 - x6) / 2)
    return matan(delta_x(*x) / (4 * a ** 2)) / a
def edge2_flatD_x1(d, x2, x3, x4, x5, x6):
    z = const(0)
    b = delta_x1(z, x2, x3, x4, x5, x6)
    return (b + sqrt(b ** 2 - 4 * x4 * (d - delta_x(z, x2, x3, x4, x5, x6)))) / (2 * x4)
def flat_term_x(x): return flat_term(sqrt(x))
def mu6_x(x1, x2, x3, *rest): return mu_y(sqrt(x1), sqrt(x2), sqrt(x3))

def gamma3f_div(m4, m5, m6, x):
    x1, x2, x3, x4, x5, x6 = x
    t = const(2)
    sols = sol_euler_div(x5, t, x4, t, x6, t) + sol_euler_div(x6, t, x5, t, x4, t) + sol_euler_div(x4, t, x6, t, x5, t)
    ld = (lfun(sqrt(x4) * Fr('0.5')) * m4 * dih_div_pos(x4, t, x6, t, x5, t)
          + lfun(sqrt(x5) * Fr('0.5')) * m5 * dih_div_pos(x5, t, x4, t, x6, t)
          + lfun(sqrt(x6) * Fr('0.5')) * m6 * dih_div_pos(x6, t, x5, t, x4, t))
    return Fr(1, 12) - (sols * (2 * MM1 / PI) - ld * (8 * MM2 / PI))

def gamma3atn_x(m1, x4, x5, x6):
    t = const(2)
    X = (t, t, t, x4, x5, x6)
    d = {k: dihk_atn(k, X) for k in range(1, 7)}
    return (vol_x(*X) - (2 * MM1 / PI * (2 * d[4] + 2 * d[5] + 2 * d[6] + d[1] + d[2] + d[3] - 3 * PI)
            - ((lfun(sqrt(x4) * Fr('0.5')) * m1) * d[4] + lfun(sqrt(x5) * Fr('0.5')) * d[5]
               + lfun(sqrt(x6) * Fr('0.5')) * d[6]) * 8 * MM2 / PI))

def gamma2_x_div_azim_v2(m, x):
    return (8 - x) * sqrt(x) / 24 - (2 * (2 * MM1 / PI) * (1 - sqrt(x) / SQRT8) - (8 * MM2 / PI) * m * lfun(sqrt(x) / 2))

def cayleyR6u(x1, x2, x3, x4, x5, x6):
    c4 = Fr('4.0'); c3 = Fr('3.01')
    return (-(x1*x1*x4*x4) + 2*x1*x6*x4*x4 - x6*x6*x4*x4 + 2*x2*x1*x4*x5 - 2*x2*x6*x4*x5 - 2*x1*x6*x4*x5
      + 2*x6*x6*x4*x5 - x2*x2*x5*x5 + 2*x2*x6*x5*x5 - x6*x6*x5*x5 - 2*x2*x1*x4*c4 + 2*x1*x1*x4*c4
      + 2*x2*x6*x4*c4 - 2*x1*x6*x4*c4 + 2*x2*x2*x5*c4 - 2*x2*x1*x5*c4 - 2*x2*x6*x5*c4 + 2*x1*x6*x5*c4
      - x2*x2*c4*c4 + 2*x2*x1*c4*c4 - x1*x1*c4*c4 + 2*x3*x1*x4*c4 - 2*x3*x6*x4*c4 - 2*x1*x6*x4*c4
      + 2*x6*x6*x4*c4 + 2*x3*x2*x5*c4 - 2*x3*x6*x5*c4 - 2*x2*x6*x5*c4 + 2*x6*x6*x5*c4 + 4*x6*x4*x5*c4
      - 2*x3*x2*c4*c4 - 2*x3*x1*c4*c4 + 4*x2*x1*c4*c4 + 4*x3*x6*c4*c4 - 2*x2*x6*c4*c4 - 2*x1*x6*c4*c4
      - 2*x1*x4*c4*c4 - 2*x6*x4*c4*c4 - 2*x2*x5*c4*c4 - 2*x6*x5*c4*c4 + 2*x2*c4*c4*c4 + 2*x1*c4*c4*c4
      - x3*x3*c4*c4 + 2*x3*x6*c4*c4 - x6*x6*c4*c4 + 2*x3*c4*c4*c4 + 2*x6*c4*c4*c4 - c4*c4*c4*c4
      - 2*x3*x1*x4*c3*c3 + 2*x1*x1*x4*c3*c3 + 2*x3*x6*x4*c3*c3 - 2*x1*x6*x4*c3*c3 - 2*x3*x2*x5*c3*c3
      + 4*x3*x1*x5*c3*c3 - 2*x2*x1*x5*c3*c3 - 2*x3*x6*x5*c3*c3 + 4*x2*x6*x5*c3*c3 - 2*x1*x6*x5*c3*c3
      - 2*x1*x4*x5*c3*c3 - 2*x6*x4*x5*c3*c3 + 2*x2*x5*x5*c3*c3 + 2*x6*x5*x5*c3*c3 + 2*x3*x2*c4*c3*c3
      - 2*x3*x1*c4*c3*c3 - 2*x2*x1*c4*c3*c3 + 2*x1*x1*c4*c3*c3 + 4*x1*x4*c4*c3*c3 - 2*x2*x5*c4*c3*c3
      - 2*x1*x5*c4*c3*c3 + 2*x3*x3*c4*c3*c3 - 2*x3*x1*c4*c3*c3 - 2*x3*x6*c4*c3*c3 + 2*x1*x6*c4*c3*c3
      - 2*x3*x5*c4*c3*c3 - 2*x6*x5*c4*c3*c3 - 2*x3*c4*c4*c3*c3 - 2*x1*c4*c4*c3*c3 + 2*x5*c4*c4*c3*c3
      - x3*x3*(c3*c3)*c3*c3 + 2*x3*x1*(c3*c3)*c3*c3 - x1*x1*(c3*c3)*c3*c3 + 2*x3*x5*(c3*c3)*c3*c3
      + 2*x1*x5*(c3*c3)*c3*c3 - x5*x5*(c3*c3)*c3*c3 + 4*x3*x2*x4*c3*c3 - 2*x3*x1*x4*c3*c3
      - 2*x2*x1*x4*c3*c3 - 2*x3*x6*x4*c3*c3 - 2*x2*x6*x4*c3*c3 + 4*x1*x6*x4*c3*c3 + 2*x1*x4*x4*c3*c3
      + 2*x6*x4*x4*c3*c3 - 2*x3*x2*x5*c3*c3 + 2*x2*x2*x5*c3*c3 + 2*x3*x6*x5*c3*c3 - 2*x2*x6*x5*c3*c3
      - 2*x2*x4*x5*c3*c3 - 2*x6*x4*x5*c3*c3 - 2*x3*x2*c4*c3*c3 + 2*x2*x2*c4*c3*c3 + 2*x3*x1*c4*c3*c3
      - 2*x2*x1*c4*c3*c3 - 2*x2*x4*c4*c3*c3 - 2*x1*x4*c4*c3*c3 + 4*x2*x5*c4*c3*c3 + 2*x3*x3*c4*c3*c3
      - 2*x3*x2*c4*c3*c3 - 2*x3*x6*c4*c3*c3 + 2*x2*x6*c4*c3*c3 - 2*x3*x4*c4*c3*c3 - 2*x6*x4*c4*c3*c3
      - 2*x3*c4*c4*c3*c3 - 2*x2*c4*c4*c3*c3 + 2*x4*c4*c4*c3*c3 + 2*x3*x3*(c3*c3)*c3*c3
      - 2*x3*x2*(c3*c3)*c3*c3 - 2*x3*x1*(c3*c3)*c3*c3 + 2*x2*x1*(c3*c3)*c3*c3 - 2*x3*x4*(c3*c3)*c3*c3
      - 2*x1*x4*(c3*c3)*c3*c3 - 2*x3*x5*(c3*c3)*c3*c3 - 2*x2*x5*(c3*c3)*c3*c3 + 2*x4*x5*(c3*c3)*c3*c3
      + 4*x3*c4*(c3*c3)*c3*c3 - x3*x3*(c3*c3)*c3*c3 + 2*x3*x2*(c3*c3)*c3*c3 - x2*x2*(c3*c3)*c3*c3
      + 2*x3*x4*(c3*c3)*c3*c3 + 2*x2*x4*(c3*c3)*c3*c3 - x4*x4*(c3*c3)*c3*c3)

def cayleytr6u(x1, x2, x3, x4, x5, x6):
    c4 = Fr('4.0'); c3 = Fr('3.01')
    return (2*x4*c4*c4 + 2*x4*x5*c3*c3 + -1*x4**2*0 + -2*x6*x4*c4 + -2*x6*x4*x5 + 2*x6*x4**2
      + -2*x1*x4*c3*c3 + -2*x1*x4*c4 + 2*x1*x4**2 + 4*x1*x6*x4 + -2*x2*c4*c4 + -2*x2*x5*c3*c3
      + 4*x2*x5*c4 + 2*x2*x4*0 + -2*x2*x4*c4 + -2*x2*x4*x5 + 2*x2*x6*c4 + -2*x2*x6*x5 + -2*x2*x6*x4
      + 2*x2*x1*c3*c3 + -2*x2*x1*c4 + -2*x2*x1*x4 + -1*x2**2*0 + 2*x2**2*c4 + 2*x2**2*x5
      + 4*x3*c4*c3*c3 + -2*x3*c4*c4 + -2*x3*x5*c3*c3 + 2*x3*x4*0 + -2*x3*x4*c3*c3 + -2*x3*x4*c4
      + -2*x3*x6*c4 + 2*x3*x6*x5 + -2*x3*x6*x4 + -2*x3*x1*c3*c3 + 2*x3*x1*c4 + -2*x3*x1*x4
      + 2*x3*x2*0 + -2*x3*x2*c3*c3 + -2*x3*x2*c4 + -2*x3*x2*c4 + -2*x3*x2*x5 + 4*x3*x2*x4
      + -1*x3**2*0 + 2*x3**2*c3*c3 + 2*x3**2*c4)

# ---------------------------------------------------------------- functions callable from the parser
def _six(f):  # f takes six x's
    return lambda *a: f(*a[-6:])

def L6(f): return f

LIB = {}
def reg(name, nargs, fn): LIB[name] = (nargs, fn)

reg('delta_x', 6, delta_x)
reg('delta_x4', 6, delta_x4)
reg('delta_x6', 6, delta_x6)
reg('delta_x1', 6, delta_x1)
reg('ups_x', 3, ups_x)
reg('rho_x', 6, rho_x)
reg('lfun', 1, lfun)
reg('num1', 6, num1)
reg('gchi', 1, gchi)
reg('delta4_squared_x', 6, lambda *x: delta_x4(*x) ** 2)
reg('x1_delta_x', 6, lambda *x: x[0] * delta_x(*x))
reg('lfun_y1', 6, lambda *x: lfun(x[0]))
reg('norm2hh_x', 6, lambda *x: (sqrt(x[0]) - HMINUS - const(HPLUS)) ** 2 + sum(((sqrt(t) - 2) ** 2 for t in x[1:]), const(0)))
reg('bump', 1, bump)
reg('rad2_x', 6, rad2_x)
for k in range(1, 7):
    reg('proj_x%d' % k, 6, (lambda k: lambda *x: x[k - 1])(k))
    reg('proj_y%d' % k, 6, (lambda k: lambda *x: sqrt(x[k - 1]))(k))
    reg('sqrt_x%d' % k, 6, (lambda k: lambda *x: sqrt(x[k - 1]))(k))
reg('unit6', 6, lambda *x: const(1))
reg('dnum1', 6, dnum1)
reg('delta_126_x', 9, lambda a, b, c, x1, x2, x3, x4, x5, x6: delta_x(x1, x2, a, b, c, x6))
reg('delta_135_x', 9, lambda a, b, c, x1, x2, x3, x4, x5, x6: delta_x(x1, a, x3, b, x5, c))
reg('delta_234_x', 9, lambda a, b, c, x1, x2, x3, x4, x5, x6: delta_x(a, x2, x3, x4, b, c))
reg('mu_y', 3, mu_y)
reg('cayleyR6u', 6, cayleyR6u)
reg('cayleytr6u', 6, cayleytr6u)
reg('deltaL_x', 7, lambda m6, x1, x2, x3, x4, x5, x6: delta_x(x1, x2, x3, x4, x5, m6))
reg('deltaL_x4', 7, lambda m6, x1, x2, x3, x4, x5, x6: delta_x4(x1, x2, x3, x4, x5, m6))
reg('ups234_x', 6, lambda *x: ups_x(x[1], x[2], x[3]))
reg('eulerA_x', 6, eulerA_x)
reg('halfbump_x', 1, lambda x: bump(sqrt(x) / 2))
reg('halfbump_x1', 6, lambda *x: bump(sqrt(x[0]) / 2))
reg('halfbump_x4', 6, lambda *x: bump(sqrt(x[3]) / 2))
reg('mu6_x', 6, lambda *x: mu6_x(*x))
reg('taud_D2_num_x', 6, lambda *x: (-Fr('0.07') * delta_x(*x) * delta_x1(*x) * 2 * sqrt(x[0])
                                    - Fr(1, 4) * mu6_x(*x) * (delta_x1(*x) * 2 * sqrt(x[0])) ** 2
                                    + Fr(1, 2) * mu6_x(*x) * delta_x(*x) * (-8 * x[0] * x[3] + delta_x1(*x) * 2)))
reg('taud_D1_num_x', 6, lambda *x: (-Fr('0.07') * delta_x(*x) + Fr(1, 2) * mu6_x(*x) * delta_x1(*x) * 2 * sqrt(x[0])
                                    + SOL0 / Fr('0.52') * sqrt(delta_x(*x))))
reg('taud_x', 6, lambda *x: flat_term_x(x[0]) + sqrt(delta_x(*x)) * mu6_x(*x))
reg("taud_x'", 6, lambda *x: flat_term_x(x[0]) + sqrt(delta_x(*x)) * mu6_x(*x))
reg('vol_x', 6, vol_x)
reg('eta_x', 3, eta_x)
reg('gamma2_x_div_azim_v2', 2, gamma2_x_div_azim_v2)
reg('gamma2_x1_div_a_v2', 7, lambda m, *x: gamma2_x_div_azim_v2(m, x[0]))
reg('edge2_flatD_x1', 6, edge2_flatD_x1)
reg('edge2_126_x', 9, lambda d, a, b, *x: edge2_flatD_x1(d, x[0], x[1], x[5], a, b))
reg('edge2_135_x', 9, lambda d, a, b, *x: edge2_flatD_x1(d, x[0], x[2], x[4], a, b))
reg('edge2_234_x', 9, lambda d, a, b, *x: edge2_flatD_x1(d, x[1], x[2], x[3], a, b))
reg('flat_term', 1, flat_term)
reg('flat_term_x', 1, flat_term_x)
reg('flat_term2_126_x', 9, lambda d, a, b, *x: flat_term_x(edge2_flatD_x1(d, x[0], x[1], x[5], a, b)))
reg('flat_term2_135_x', 9, lambda d, a, b, *x: flat_term_x(edge2_flatD_x1(d, x[0], x[2], x[4], a, b)))
reg('flat_term2_234_x', 9, lambda d, a, b, *x: flat_term_x(edge2_flatD_x1(d, x[1], x[2], x[3], a, b)))
def _mudLs(which):
    def f(a, b, c, d, e, *x):
        x1, x2, x3, x4, x5, x6 = x
        z = const(0)
        if which == 135:
            m = mu6_x(c * c, x1, x3); dl = delta_x(x1, c * c, x3, d * d, x5, e * e)
        elif which == 126:
            m = mu6_x(c * c, x1, x2); dl = delta_x(x1, x2, c * c, d * d, e * e, x6)
        else:
            m = mu6_x(c * c, x2, x3); dl = delta_x(c * c, x2, x3, x4, d * d, e * e)
        return m * (1 / (a + b) * (dl - a * a) + a)
    return f
reg('mudLs_135_x', 11, _mudLs(135))
reg('mudLs_126_x', 11, _mudLs(126))
reg('mudLs_234_x', 11, _mudLs(234))
reg('matan', 1, matan)
reg('dihatn_x', 6, lambda *x: dihk_atn(1, x))
for k in range(2, 7):
    reg('dih%datn_x' % k, 6, (lambda k: lambda *x: dihk_atn(k, x))(k))
reg('ldihatn_x', 6, lambda *x: lfun(sqrt(x[0]) / 2) * dihk_atn(1, x))
for k in range(2, 7):
    reg('ldih%datn_x' % k, 6, (lambda k: lambda *x: lfun(sqrt(x[k - 1]) / 2) * dihk_atn(k, x))(k))
reg('rhazimatn_x', 6, lambda *x: rho_fun(sqrt(x[0])) * dihk_atn(1, x))
reg('rhazim2atn_x', 6, lambda *x: rho_fun(sqrt(x[1])) * dihk_atn(2, x))
reg('rhazim3atn_x', 6, lambda *x: rho_fun(sqrt(x[2])) * dihk_atn(3, x))
reg('asn797k', 6, lambda *x: x[0] * asn(cos(const(Fr('0.797'))) * sin(PI / x[0])))
reg('asnFnhk', 6, lambda *x: x[1] * asn((x[0] * SQRT3 / Fr('4.0') + sqrt(1 - (x[0] / 2) ** 2) / 2) * sin(PI / x[1])))
reg("arclength_x_123'", 6, lambda *x: acs((x[0] + x[1] - x[2]) / sqrt((x[0] * x[1]) * 4)))
reg("arclength_x1'", 8, lambda a, b, *x: acs((x[0] + a * a - b * b) / sqrt((x[0] * a * a) * 4)))
reg('sol_euler_x_div_sqrtdelta', 6, lambda *x: sol_euler_div(*x))
reg('sol_euler246_x_div_sqrtdelta', 6, lambda *x: sol_euler_div(*rot(4, x)))
reg('sol_euler345_x_div_sqrtdelta', 6, lambda *x: sol_euler_div(*rot(5, x)))
reg('sol_euler156_x_div_sqrtdelta', 6, lambda *x: sol_euler_div(*rot(6, x)))
reg('acs_sqrt_x1_d4', 6, lambda *x: acs(sqrt(x[0]) / 4))
reg('dih_x_div_sqrtdelta_posbranch', 6, lambda *x: dih_div_pos(*x))
reg('dih4_x_div_sqrtdelta_posbranch', 6, lambda *x: dih_div_pos(*rot(4, x)))
reg('ldih_x_div_sqrtdelta_posbranch', 6, lambda *x: lfun(sqrt(x[0]) / 2) * dih_div_pos(*x))
for k in (2, 3, 5, 6):
    reg('ldih%d_x_div_sqrtdelta_posbranch' % k, 6,
        (lambda k: lambda *x: lfun(sqrt(rot(k, x)[0]) / 2) * dih_div_pos(*rot(k, x)))(k))
reg('rhazim_x_div_sqrtdelta_posbranch', 6, lambda *x: rho_fun(sqrt(x[0])) * dih_div_pos(*x))
reg('rhazim2_x_div_sqrtdelta_posbranch', 6, lambda *x: rho_fun(sqrt(x[1])) * dih_div_pos(*rot(2, x)))
reg('rhazim3_x_div_sqrtdelta_posbranch', 6, lambda *x: rho_fun(sqrt(x[2])) * dih_div_pos(*rot(3, x)))
reg('tau_residual_x', 6, lambda *x: (rho_fun(sqrt(x[0])) * dih_div_pos(*x) + rho_fun(sqrt(x[1])) * dih_div_pos(*rot(2, x))
                                     + rho_fun(sqrt(x[2])) * dih_div_pos(*rot(3, x))))
reg('gamma3f_x_div_sqrtdelta', 9, lambda a, b, c, *x: gamma3f_div(a, b, c, x))
reg('gamma3atn_x', 4, gamma3atn_x)

CONSTS = {'pi': PI, 'sqrt8': SQRT8, 'sqrt2': SQRT2, 'sqrt3': SQRT3, 'sol0': SOL0, 'tau0': TAU0,
          'mm1': MM1, 'mm2': MM2, 'const1': CONST1, 'h0': const(H0), 'hplus': const(HPLUS),
          'hminus': HMINUS,
          'arc_hhn': PI / 2 + atan((Fr(-5438, 625)) / sqrt(const(Fr(53504, 625))))}

# ---------------------------------------------------------------- parser for HOL-style expressions
TOK = re.compile(r"\s*(?:(==>)|(\\/)|(<=|>=|<|>)|(--)|(&\d+)|(#\d+(?:\.\d+)?(?:[eE]-?\d+)?)|([A-Za-z_][A-Za-z0-9_']*)|(\d+(?:\.\d+)?)|([()\[\];,+\-*/]))")

def tokenize(s):
    pos = 0; out = []
    s = s.strip()
    while pos < len(s):
        m = TOK.match(s, pos)
        if not m or m.end() == pos:
            raise SyntaxError('cannot tokenize at: ' + s[pos:pos + 40])
        pos = m.end()
        g = m.groups()
        if g[0]: out.append(('imp', '==>'))
        elif g[1]: out.append(('or', '\\/'))
        elif g[2]: out.append(('cmp', g[2]))
        elif g[3]: out.append(('neg', '--'))
        elif g[4]: out.append(('num', Fr(int(g[4][1:]))))
        elif g[5]: out.append(('num', Fr(g[5][1:])))
        elif g[6]:
            if g[6] == 'pow': out.append(('op', 'pow'))
            else: out.append(('id', g[6]))
        elif g[7]: out.append(('nat', int(g[7]) if '.' not in g[7] else Fr(g[7])))
        elif g[8]: out.append(('op', g[8]))
    return out

class Parser:
    def __init__(s, toks, env):
        s.t = toks; s.i = 0; s.env = env
    def peek(s, k=0): return s.t[s.i + k] if s.i + k < len(s.t) else (None, None)
    def eat(s, typ=None, val=None):
        tok = s.peek()
        if (typ and tok[0] != typ) or (val and tok[1] != val):
            raise SyntaxError('expected %s %s got %s' % (typ, val, tok))
        s.i += 1; return tok
    # disjunction of comparisons  e1 < e2 \/ ...   -> list of expressions f with claim f<0
    def disj(s):
        out = [s.comp()]
        while s.peek()[0] == 'or':
            s.eat('or'); out.append(s.comp())
        if s.peek()[0] == 'imp':
            s.eat('imp')
            hyp = flatten_disj(out)
            if len(hyp) != 1: raise SyntaxError('implication with disjunctive hypothesis')
            kind, e = hyp[0]
            neg_h = ('<=', -e) if kind == '<' else ('<', -e)
            return [neg_h] + s.disj()
        return out
    def comp(s):
        if s.peek() == ('op', '('):
            # could be parenthesised disjunction
            save = s.i
            try:
                s.eat('op', '(')
                d = s.disj()
                s.eat('op', ')')
                if len(d) >= 1 and s.peek()[0] in ('or', 'imp', None) or s.peek() == ('op', ')'):
                    return ('D', d)
            except SyntaxError:
                pass
            s.i = save
        a = s.expr()
        op = s.eat('cmp')[1]
        b = s.expr()
        if op == '<': return ('<', a - b)
        if op == '>': return ('<', b - a)
        if op == '<=': return ('<=', a - b)
        if op == '>=': return ('<=', b - a)
    def expr(s): return s.add()
    def add(s):
        a = s.sub()
        while s.peek() == ('op', '+'):
            s.eat(); a = a + s.sub()
        return a
    def sub(s):
        a = s.mul()
        while s.peek() == ('op', '-'):
            s.eat(); a = a - s.mul()
        return a
    def mul(s):
        a = s.divi()
        while s.peek() == ('op', '*'):
            s.eat(); a = a * s.divi()
        return a
    def divi(s):
        a = s.powe()
        while s.peek() == ('op', '/'):
            s.eat(); a = a / s.powe()
        return a
    def powe(s):
        a = s.unary()
        while s.peek() == ('op', 'pow'):
            s.eat(); k = s.eat()[1]
            a = a ** int(k)
        return a
    def unary(s):
        if s.peek()[0] == 'neg':
            s.eat(); return -s.unary()
        return s.app()
    def atom_start(s):
        t = s.peek()
        return t[0] in ('num', 'id', 'nat') or t == ('op', '(')
    def atom(s):
        t = s.peek()
        if t[0] == 'num': s.eat(); return const(t[1])
        if t[0] == 'nat': s.eat(); return const(Fr(t[1]))
        if t == ('op', '('):
            s.eat(); e = s.expr(); s.eat('op', ')'); return e
        if t[0] == 'id':
            s.eat(); name = t[1]
            if name in s.env: return s.env[name]
            if name in CONSTS: return CONSTS[name]
            if name in LIB: return ('FN', name)
            if name in ('sqrt', 'atn', 'acs', 'asn', 'sin', 'cos', 'matan'): return ('FN', name)
            raise SyntaxError('unknown identifier ' + name)
        raise SyntaxError('bad atom %s' % (t,))
    def app(s):
        a = s.atom()
        if isinstance(a, tuple) and a[0] == 'FN':
            name = a[1]
            if name in ('sqrt', 'atn', 'acs', 'asn', 'sin', 'cos', 'matan'):
                arg = s.atom()
                if isinstance(arg, tuple): raise SyntaxError('function as argument')
                return {'sqrt': sqrt, 'atn': atan, 'acs': acs, 'asn': asn, 'sin': sin, 'cos': cos, 'matan': matan}[name](arg)
            n, fn = LIB[name]
            args = []
            for _ in range(n):
                arg = s.atom()
                if isinstance(arg, tuple): raise SyntaxError('function as argument')
                args.append(arg)
            return fn(*args)
        return a

def flatten_disj(items):
    out = []
    for it in items:
        if it[0] == 'D': out.extend(flatten_disj(it[1]))
        else: out.append(it)
    return out


# ---------------------------------------------------------------- high-precision rational enclosures
from decimal import Decimal as _D, getcontext as _gc
def _atan_dec(x, prec=70):
    """atan of a Decimal x >= 0 to about prec digits (error far below 10^-50)"""
    _gc().prec = prec
    if x > 1:
        return _pi_dec(prec) / 2 - _atan_dec(1 / x, prec)
    k = 0
    while x > _D('0.1'):
        x = x / (1 + (1 + x * x).sqrt()); k += 1
    s = _D(0); t = x; n = 0; x2 = x * x
    while abs(t) > _D(10) ** (-(prec + 5)):
        s += t / (2 * n + 1) if n % 2 == 0 else -t / (2 * n + 1)
        t *= x2; n += 1
    return s * (2 ** k)
def _pi_dec(prec=70):
    _gc().prec = prec
    def at(inv):
        x = _D(1) / inv; s = _D(0); t = x; n = 0; x2 = x * x
        while abs(t) > _D(10) ** (-(prec + 5)):
            s += t / (2 * n + 1) if n % 2 == 0 else -t / (2 * n + 1)
            t *= x2; n += 1
        return s
    return 16 * at(5) - 4 * at(239)
_EPS = Fr(1, 10 ** 45)
def _dec_to_fr(d): return Fr(str(d))
PI_INT = (_dec_to_fr(_pi_dec()) - _EPS, _dec_to_fr(_pi_dec()) + _EPS)
def atan_interval(lo, hi):
    """rational enclosure of atan on [lo,hi] (monotone)"""
    def at(q):
        if q >= 0: return _dec_to_fr(_atan_dec(_D(q.numerator) / _D(q.denominator)))
        return -_dec_to_fr(_atan_dec(_D(-q.numerator) / _D(q.denominator)))
    return (at(lo) - _EPS, at(hi) + _EPS)

# ---------------------------------------------------------------- rational interval domain arithmetic
def eval_const_interval(e):
    """enclose a constant expression built from rationals, hminus, sqrt by rational bounds"""
    if e.op == 'c': return e.val
    if e.op == 'pi': return PI_INT
    if e.op == 't':
        a = eval_const_interval(e.args[0]); return atan_interval(a[0], a[1])
    if e.op == '+':
        a, b = eval_const_interval(e.args[0]), eval_const_interval(e.args[1]); return (a[0] + b[0], a[1] + b[1])
    if e.op == '-':
        a, b = eval_const_interval(e.args[0]), eval_const_interval(e.args[1]); return (a[0] - b[1], a[1] - b[0])
    if e.op == 'n':
        a = eval_const_interval(e.args[0]); return (-a[1], -a[0])
    if e.op in ('*', 'q'):
        a = eval_const_interval(e.args[0]); b = a if e.op == 'q' else eval_const_interval(e.args[1])
        p = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]; return (min(p), max(p))
    if e.op == 'p':
        a = eval_const_interval(e.args[0]); assert a[0] >= 0; return (a[0] ** e.val, a[1] ** e.val)
    if e.op == '/':
        a, b = eval_const_interval(e.args[0]), eval_const_interval(e.args[1]); assert b[0] > 0 or b[1] < 0
        p = [a[0] / b[0], a[0] / b[1], a[1] / b[0], a[1] / b[1]]; return (min(p), max(p))
    if e.op == 's':
        a = eval_const_interval(e.args[0]); assert a[0] >= 0
        def sq_lo(q):
            # largest rational with 60 bits below sqrt(q)
            n = q.numerator * (1 << 120) // q.denominator
            return Fr(math.isqrt(n), 1 << 60)
        lo = sq_lo(a[0]); hi = sq_lo(a[1]) + Fr(1, 1 << 59)
        return (lo, hi)
    raise ValueError('non-rational constant in domain: ' + e.op)

def parse_domain(s):
    """parse a Flyspeck domain term into a list of rational intervals (outer bounds)."""
    toks = tokenize(s)
    p = Parser(toks, {})
    def dom():
        t = p.peek()
        if t == ('op', '('):
            p.eat(); d = dom(); p.eat('op', ')'); return d
        if t == ('op', '['):
            p.eat(); out = []
            while True:
                lo = p.expr(); p.eat('op', ',')
                hi = p.expr()
                L = eval_const_interval(lo); H = eval_const_interval(hi)
                out.append((L[0], H[1], L, H))
                if p.peek() == ('op', ';'): p.eat(); continue
                p.eat('op', ']'); break
            return out
        if t[0] == 'id' and t[1] in ('bisect_left', 'bisect_right', 'frac_left', 'frac_right'):
            p.eat(); i = p.eat()[1]; i = int(i)
            r = None
            if t[1].startswith('frac'):
                r = p.eat()[1]; r = Fr(r)
            d = dom()
            lo, hi, L, H = d[i]
            if r is None: r = Fr(1, 2)
            # split point m = lo*(1-r) + hi*r, enclosed using the interval endpoints
            mlo = L[0] * (1 - r) + H[0] * r
            mhi = L[1] * (1 - r) + H[1] * r
            if t[1] in ('bisect_left', 'frac_left'):
                d = list(d); d[i] = (lo, mhi, L, (mlo, mhi))
            else:
                d = list(d); d[i] = (mlo, hi, (mlo, mhi), H)
            return d
        raise SyntaxError('bad domain at %s' % (t,))
    return dom()

# ---------------------------------------------------------------- emission
def emit_problem(f, pid, dom, disj_exprs, strict=None):
    """dom: list of (lo_rational, hi_rational); disj_exprs: list of E with claim e < 0
    (or e <= 0 where strict[k] is False)"""
    nodes = []; index = {}
    def visit(e):
        k = id(e)
        if k in index: return index[k]
        if e.op == 'pi':
            line = 'c %s %s' % (float.hex(float.fromhex('0x1.921fb54442d18p+1')), float.hex(float.fromhex('0x1.921fb54442d19p+1')))
        elif e.op == 'c':
            line = 'c %s %s' % (float.hex(_down(e.val[0])), float.hex(_up(e.val[1])))
        elif e.op == 'v':
            line = 'v %d' % e.val
        else:
            ids = [visit(a) for a in e.args]
            opmap = {'+': '+', '-': '-', '*': '*', '/': '/', 'n': 'n', 's': 's', 't': 't', 'q': 'q',
                     'p': 'p', 'm': 'm', 'S': 'S', 'C': 'C'}
            o = opmap[e.op]
            if o == 'p': line = 'p %d %d' % (ids[0], e.val)
            else: line = o + ' ' + ' '.join(str(i) for i in ids)
        index[k] = len(nodes); nodes.append(line)
        return index[k]
    outs = [visit(e) for e in disj_exprs]
    f.write('P %s\nN %d\nB' % (pid, len(dom)))
    for lo, hi in dom:
        f.write(' %s %s' % (float.hex(_down(lo)), float.hex(_up(hi))))
    f.write('\nK %d\n' % len(nodes))
    f.write('\n'.join(nodes))
    f.write('\nO %d %s\n' % (len(outs), ' '.join(map(str, outs))))
    if strict is not None and not all(strict):
        f.write('W %d %s\n' % (len(outs), ' '.join('1' if t else '0' for t in strict)))
    f.write('E\n')

VARS = {'x%d' % (k + 1): var(k) for k in range(6)}

AZ = re.compile(r"^(\d+):\s*\d+,\((.*?)\):\s*ineqm\s*\[x1; x2; x3; x4; x5; x6\]\s*(.*)$")

def split_domain_and_body(rest):
    """rest = '(DOMAIN) (BODY)' or '[LIST] (BODY)'; find the end of the first group"""
    assert rest[0] in '(['
    depth = 0
    for i, ch in enumerate(rest):
        if ch in '([': depth += 1
        elif ch in ')]':
            depth -= 1
            if depth == 0:
                return rest[:i + 1], rest[i + 1:].strip()
    raise SyntaxError('unbalanced')

def convert_azure_line(line):
    m = AZ.match(line.strip())
    if not m: raise SyntaxError('bad line')
    num, pid, rest = m.group(1), m.group(2), m.group(3)
    dstr, body = split_domain_and_body(rest)
    dom = parse_domain(dstr)
    p = Parser(tokenize(body), VARS)
    items = flatten_disj(p.disj())
    if p.i != len(p.t): raise SyntaxError('trailing tokens in body')
    exprs = [e for kind, e in items]
    strict = [kind == '<' for kind, e in items]
    return int(num), pid, [(d[0], d[1]) for d in dom], exprs, strict

if __name__ == '__main__':
    # usage: ineqfront.py azure <ineqs.txt> <out.prob> [first last]
    if sys.argv[1] == 'azure':
        src, out = sys.argv[2], sys.argv[3]
        first = int(sys.argv[4]) if len(sys.argv) > 4 else 0
        last = int(sys.argv[5]) if len(sys.argv) > 5 else 10 ** 9
        nerr = 0; nout = 0
        with open(src) as f, open(out, 'w') as g:
            for line in f:
                if not line.strip(): continue
                k = int(line.split(':', 1)[0])
                if k < first or k > last: continue
                _cache.clear()
                # rebuild constants after cache clear (they are module globals; keep them valid)
                try:
                    num, pid, dom, exprs, strict = convert_azure_line(line)
                    emit_problem(g, '%d %s' % (num, pid), dom, exprs, strict)
                    nout += 1
                except Exception as ex:
                    nerr += 1
                    sys.stderr.write('ERROR line %d: %s\n' % (k, ex))
        sys.stderr.write('converted %d, errors %d\n' % (nout, nerr))
