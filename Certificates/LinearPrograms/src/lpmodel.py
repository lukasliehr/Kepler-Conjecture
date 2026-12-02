#!/usr/bin/env python3
"""lpmodel.py -- the linear programs of Section 9, built from Flyspeck's MathProg model
(head.mod: index sets and basic constraints, transcribed here; body.mod: the inequality families,
parsed automatically) for a tame graph and a branch.

A branch is a list of faces, each a tuple of node ids (cyclic, in the orientation of the graph)
with a kind, plus classifications of nodes and directed edges.  All constraints are produced as
    sum_j a_j x_j >= b          (a_j, b exact rationals)
valid for every contravening packing realising the branch; irrational constants are replaced by
rational enclosures in the direction that keeps the constraint valid (see rel()).
"""
import re, sys, os
from fractions import Fraction as Fr

# ---------------------------------------------------------------- constants (rational enclosures)
PI_L, PI_U = Fr(314159265358979, 10**14), Fr(314159265358980, 10**14)
SOL0_L, SOL0_U = Fr(551285598432530, 10**15), Fr(551285598432531, 10**15)   # 3 acos(1/3) - pi
SQRT8_L, SQRT8_U = Fr(282842712474619, 10**14), Fr(282842712474620, 10**14)
TGT = Fr(1541, 1000)
# const1 = sol0/pi and rho(2.18) = 1 + const1*(2.18-2)/0.52
C1_L, C1_U = SOL0_L / PI_U, SOL0_U / PI_L
RHO218_L, RHO218_U = 1 + C1_L * Fr(18, 52), 1 + C1_U * Fr(18, 52)

def check_constants():
    """verify the enclosures with 60-digit decimal arithmetic (Machin's formula for pi, the
    alternating series for atan; acos(1/3) = atan(sqrt 8))"""
    from decimal import Decimal as D, getcontext
    getcontext().prec = 60
    def atan_small(x):
        s = D(0); t = x; n = 0; x2 = x * x
        while abs(t) > D(10) ** -58:
            s += t / (2 * n + 1) if n % 2 == 0 else -t / (2 * n + 1); t *= x2; n += 1
        return s
    pi = 16 * atan_small(D(1) / 5) - 4 * atan_small(D(1) / 239)
    r8 = D(8).sqrt()
    # atan(r8) = pi/2 - atan(1/r8), 1/r8 < 0.36: reduce once more by atan(x)=2atan(x/(1+sqrt(1+x^2)))
    x = 1 / r8; x = x / (1 + (1 + x * x).sqrt())
    acos13 = pi / 2 - 2 * atan_small(x)
    sol0 = 3 * acos13 - pi
    F = lambda q: D(q.numerator) / D(q.denominator)
    assert F(PI_L) < pi < F(PI_U), pi
    assert F(SOL0_L) < sol0 < F(SOL0_U), sol0
    assert F(SQRT8_L) < r8 < F(SQRT8_U), r8

# ---------------------------------------------------------------- linear forms
class Lin:
    """sum c_v v + k + s*sqrt8, exact (s is the coefficient of the irrational constant sqrt 8)."""
    __slots__ = ('c', 'k', 's')
    def __init__(self, c=None, k=Fr(0), s=Fr(0)): self.c = dict(c or {}); self.k = Fr(k); self.s = Fr(s)
    def __add__(self, o):
        o = lin(o); r = Lin(self.c, self.k + o.k, self.s + o.s)
        for v, a in o.c.items(): r.c[v] = r.c.get(v, 0) + a
        return r
    def __neg__(self): return Lin({v: -a for v, a in self.c.items()}, -self.k, -self.s)
    def __sub__(self, o): return self + (-lin(o))
    def scale(self, f): return Lin({v: a * f for v, a in self.c.items()}, self.k * f, self.s * f)
    def const_upper(self):
        """an upper bound for the constant part k + s sqrt8"""
        return self.k + self.s * (SQRT8_U if self.s > 0 else SQRT8_L)
def lin(x): return x if isinstance(x, Lin) else Lin({}, Fr(x))
def V(name): return Lin({name: Fr(1)})

# ---------------------------------------------------------------- body.mod parser
TOK = re.compile(r"\s*(?:([A-Za-z_][A-Za-z0-9_]*)\[([ij](?:,[ij])?)\]|(\d+\.?\d*(?:[eE][-+]?\d+)?)|(sqrt8)|([()+\-*/]))")
def parse_expr(s, env):
    toks = []; pos = 0
    while pos < len(s):
        m = TOK.match(s, pos)
        if not m: raise SyntaxError(s[pos:pos + 30])
        pos = m.end()
        if m.group(1): toks.append(('var', m.group(1), m.group(2)))
        elif m.group(3): toks.append(('num', Fr(m.group(3))))
        elif m.group(4): toks.append(('sqrt8',))
        else: toks.append(('op', m.group(5)))
    i = [0]
    def peek(): return toks[i[0]] if i[0] < len(toks) else ('eof',)
    def eat(): t = toks[i[0]]; i[0] += 1; return t
    def expr():
        a = term()
        while peek()[0] == 'op' and peek()[1] in '+-':
            op = eat()[1]; b = term(); a = a + b if op == '+' else a - b
        return a
    def isconst(x): return not x.c and x.s == 0
    def term():
        a = factor()
        while peek()[0] == 'op' and peek()[1] in '*/':
            op = eat()[1]; b = factor()
            if op == '/':
                if not isconst(b): raise SyntaxError('division by non-constant')
                a = a.scale(1 / b.k); continue
            if isconst(a): a = b.scale(a.k)
            elif isconst(b): a = a.scale(b.k)
            else: raise SyntaxError('nonlinear product')
        return a
    def factor():
        t = eat()
        if t[0] == 'num': return Lin({}, t[1])
        if t[0] == 'sqrt8': return Lin({}, Fr(0), Fr(1))
        if t[0] == 'var': return env(t[1], t[2])
        if t == ('op', '('): e = expr(); assert eat() == ('op', ')'); return e
        if t == ('op', '-'): return -factor()
        raise SyntaxError(str(t))
    e = expr()
    if peek()[0] != 'eof': raise SyntaxError('trailing')
    return e

# The family 9563139965D of body.mod (tau >= 0.467 for quadrilaterals with both diagonals >= 3) is
# Theorem main-local(5) of the text.  The family '3862621143 revised' (derived by hand in Flyspeck)
# is not used; the head constraint 'crossdiag' (Lemma crossdiag of the text) only if requested.  Every other family carries
# the ID of an inequality of the verified list.
EXCLUDED = {'3862621143 revised'}

def load_body(path):
    """returns list of (name, id, setname, template); the constraint is  template >= 0, where the
    template is a linear form in the symbolic per-dart quantities '@y1', '@azim2', ..."""
    txt = open(path).read()
    txt = re.sub(r"#[^\n]*", "", txt)
    out = []
    for m in re.finditer(r"([A-Za-z_][A-Za-z0-9_]*)\s*'ID\[([^\]]*)\][^']*'\s*\{\s*(\([^)]*\)|[ij])\s*in\s*([A-Za-z_0-9]+)\s*\}\s*:(.*?)>=\s*0\.0\s*;", txt, re.S):
        name, ident, idx, setname, ex = m.groups()
        if ident.strip() in EXCLUDED: continue
        tpl = parse_expr(' '.join(ex.split()), lambda nm, ix: V('@' + nm))
        out.append((name, ident, setname, tpl))
    return out

def instantiate(tpl, env):
    r = Lin({}, tpl.k, tpl.s)
    for sym, a in tpl.c.items(): r = r + env(sym[1:], '').scale(a)
    return r

# ---------------------------------------------------------------- branch data
class Branch:
    def __init__(s, hid, faces):
        s.hid = hid
        s.faces = [(tuple(f), 'std') for f in faces]   # kinds: std, flat_free, diag3, ff, sf, af, apex4, apex5
        s.std3_big = set(); s.std3_small = set()       # sets of faces (as rotation-normalised tuples)
        s.node = {'200_218': set(), '218_252': set(), '218_236': set(), '236_252': set()}
        s.edge = {'225_252': set(), '200_225': set()}  # sets of directed edges (a,b)
    def copy(s):
        b = Branch.__new__(Branch); b.hid = s.hid; b.faces = list(s.faces)
        b.std3_big = set(s.std3_big); b.std3_small = set(s.std3_small)
        b.node = {k: set(v) for k, v in s.node.items()}; b.edge = {k: set(v) for k, v in s.edge.items()}
        return b

def rot_norm(f):
    k = f.index(min(f)); return tuple(f[k:] + f[:k])

def build(br, body, crossdiag=False):
    """build the constraint list for branch br; returns (bounds, rows) with rows (dict, rhs) meaning
    sum a_v v >= rhs, and bounds {var: (lo, hi)}"""
    faces = [f for f, k in br.faces]
    kinds = [k for f, k in br.faces]
    nodes = sorted({v for f in faces for v in f})
    # e_dart: (i3, i1, i2, j) with i3 -> i1 -> i2 consecutive in face j; dart (i1, j)
    succ = {}; pred = {}
    for j, f in enumerate(faces):
        k = len(f)
        for t in range(k):
            succ[(f[t], j)] = f[(t + 1) % k]; pred[(f[t], j)] = f[(t - 1) % k]
    darts = sorted(succ)
    flen = {j: len(f) for j, f in enumerate(faces)}
    # undirected edge variable: ye(a,b) with a<b
    def ye(a, b): return V('ye_%d_%d' % (min(a, b), max(a, b)))
    def yn(i): return V('yn_%d' % i)
    def azim(i, j): return V('az_%d_%d' % (i, j))
    def rhazim(i, j): return V('rh_%d_%d' % (i, j))
    def sol(j): return V('sol_%d' % j)
    def tau(j): return V('tau_%d' % j)
    # face classes
    std = [j for j in range(len(faces)) if kinds[j] in ('std', 'flat_free', 'diag3')]
    std3 = [j for j in std if flen[j] == 3]; std4 = [j for j in std if flen[j] == 4]
    std5 = [j for j in std if flen[j] == 5]; std6 = [j for j in std if flen[j] == 6]
    std56_flat_free = [j for j in std if kinds[j] == 'flat_free']
    std4_diag3 = [j for j in std if kinds[j] == 'diag3']
    std3_big = [j for j in std3 if rot_norm(faces[j]) in br.std3_big]
    std3_small = [j for j in std3 if rot_norm(faces[j]) in br.std3_small]
    apex_of = {}  # face -> apex dart node (first element of the face tuple)
    def apexes(kind): return [(faces[j][0], j) for j in range(len(faces)) if kinds[j] == kind]
    apex_flat, apex_sup_flat, apex_A = apexes('ff'), apexes('sf'), apexes('af')
    apex4, apex5 = apexes('apex4'), apexes('apex5')
    n218_252 = br.node['218_252']; n236_252 = br.node['236_252']; n218_236 = br.node['218_236']; n200_218 = br.node['200_218']
    e225 = {(a, j) for (a, j) in darts if (a, succ[(a, j)]) in br.edge['225_252'] or (succ[(a, j)], a) in br.edge['225_252']}
    e200 = {(a, j) for (a, j) in darts if (a, succ[(a, j)]) in br.edge['200_225'] or (succ[(a, j)], a) in br.edge['200_225']}
    dart3 = [(i, j) for (i, j) in darts if flen[j] == 3]
    S = {}
    S['dart_std3'] = [(i, j) for (i, j) in darts if j in std3]
    S['dart_std3_big'] = [(i, j) for (i, j) in darts if j in std3_big]
    S['dart_std3_small'] = [(i, j) for (i, j) in darts if j in std3_small]
    S['dart_std4'] = [(i, j) for (i, j) in darts if j in std4]
    S['dart3'] = dart3
    S['apex_flat'] = apex_flat; S['apex_sup_flat'] = apex_sup_flat; S['apex_A'] = apex_A
    S['apex4'] = apex4; S['apex5'] = apex5
    # triple (i1,i2,i3,j): dart at i2 with pred i1 and succ i3  (head.mod convention for apex sets)
    def triple_of(i2, j): return (pred[(i2, j)], i2, succ[(i2, j)], j)
    apex5_set = set(apex5); apex4_set = set(apex4)
    # setof{(i1,i2,i3,j): (i3,j) in apex5}(i1,j): i3 = succ of i2 ... (i1,j) where i3 two steps after i1
    S['dartX'] = sorted(set(apex5)
                        | {(pred[(pred[(i, j)], j)], j) for (i, j) in apex5}
                        | {(pred[(i, j)], j) for (i, j) in apex5}
                        | {(i, j) for (i, j) in darts if j in std4 + std5 + std6})
    S['dartY'] = sorted(set(apex_sup_flat) | set(apex4) | {(pred[(i, j)], j) for (i, j) in apex4})
    S['dart4_diag3'] = [(i, j) for (i, j) in darts if j in std4_diag3]
    S['dart4_diag3_b'] = S['dart4_diag3']
    def tri_nodes(i, j): return pred[(i, j)], i, succ[(i, j)]
    S['dart_std3_200_218'] = [(i, j) for (i, j) in darts if j in std3 and all(x in n200_218 for x in tri_nodes(i, j))]
    S['apex_std3_hll'] = [(i, j) for (i, j) in darts if j in std3 and pred[(i, j)] in n200_218 and i in n218_252 and succ[(i, j)] in n200_218]
    S['apex_std3_lhh'] = [(i, j) for (i, j) in darts if j in std3 and pred[(i, j)] in n218_252 and i in n200_218 and succ[(i, j)] in n218_252]
    S['dart_std3_small_200_218'] = sorted(set(S['dart_std3_200_218']) & set(S['dart_std3_small']))
    S['dart_std3_big_200_218'] = sorted(set(S['dart_std3_200_218']) & set(S['dart_std3_big']))
    S['apex_std3_small_hll'] = sorted(set(S['apex_std3_hll']) & set(S['dart_std3_small']))
    S['apex_flat_hll'] = [(i, j) for (i, j) in apex_flat if pred[(i, j)] in n200_218 and i in n218_252 and succ[(i, j)] in n200_218]
    # (i,i2,i3,j) in e_dart: i -> i2 -> i3, dart (i,j); (i2,j) is the dart at succ, d_edge (i2,j) is edge i2->succ(i2)
    def nxt(i, j): return succ[(i, j)]
    S['dart_mll_w'] = [(i, j) for (i, j) in S['apex_std3_hll'] if (nxt(i, j), j) in e225 and i in n218_236]
    S['dart_mll_n'] = [(i, j) for (i, j) in S['apex_std3_hll'] if (nxt(i, j), j) in e200 and i in n218_236]
    S['dart_Hll_n'] = [(i, j) for (i, j) in S['apex_std3_hll'] if (nxt(i, j), j) in e200 and i in n236_252]
    S['dart_Hll_w'] = [(i, j) for (i, j) in S['apex_std3_hll'] if (nxt(i, j), j) in e225 and i in n236_252]
    S['apexf4'] = [(succ[(i, j)], j) for (i, j) in apex4]
    S['apexff4'] = [(succ[(succ[(i, j)], j)], j) for (i, j) in apex4]
    S['apexf5'] = [(succ[(i, j)], j) for (i, j) in apex5]
    S['apexff5'] = [(succ[(succ[(i, j)], j)], j) for (i, j) in apex5]
    S['apexfA'] = [(succ[(i, j)], j) for (i, j) in apex_A]
    S['apexffA'] = [(succ[(succ[(i, j)], j)], j) for (i, j) in apex_A]
    S['dart_std3_lw'] = [(i, j) for (i, j) in S['dart_std3_big'] if (nxt(i, j), j) in e225 and i in n200_218]
    mini = set(S['dart_std3_small_200_218'])
    for (i1, j) in darts:
        if j in std3:
            i2 = nxt(i1, j); i3 = nxt(i2, j)
            if (i1, j) in e200 and (i2, j) in e200 and (i3, j) in e200 and i1 in n200_218 and i2 in n200_218 and i3 in n200_218:
                mini.add((i1, j))
    S['dart_std3_mini'] = sorted(mini)
    S['apex_flat_l'] = [(i, j) for (i, j) in apex_flat if i in n200_218]
    S['apex_flat_h'] = [(i, j) for (i, j) in apex_flat if i in n218_252]
    S['apex_std3_lll_xww'] = [(i, j) for (i, j) in S['dart_std3_200_218'] if (i, j) in e225 and (succ[(nxt(i, j), j)], j) in e225]
    S['apex_std3_lll_wxx'] = [(i, j) for (i, j) in S['dart_std3_200_218'] if (nxt(i, j), j) in e225]
    # per-dart variable environment
    def env_dart(i, j):
        i2 = succ[(i, j)]; i3 = pred[(i, j)]
        def env(name, idx):
            if name == 'azim': return azim(i, j)
            if name == 'azim2': return azim(i2, j)
            if name == 'azim3': return azim(i3, j)
            if name == 'rhazim': return rhazim(i, j)
            if name == 'rhazim2': return rhazim(i2, j)
            if name == 'rhazim3': return rhazim(i3, j)
            if name == 'y1': return yn(i)
            if name == 'y2': return yn(i2)
            if name == 'y3': return yn(i3)
            if name == 'y4': return ye(i2, succ[(i2, j)])
            if name == 'y5': return ye(i3, i)
            if name == 'y6': return ye(i, i2)
            if name == 'y8': return ye(pred[(i3, j)], i3)     # y8 = y5 at i3
            if name == 'y9': return ye(i2, succ[(i2, j)])
            if name == 'tau': return tau(j)
            if name == 'sol': return sol(j)
            if name == 'ln': return (Lin({}, Fr(252, 100)) - yn(i)).scale(Fr(100, 52))
            if name == 'yn': return yn(i)
            raise KeyError(name)
        return env
    rows = []
    def ge(e, name):  # e >= 0 ; weakened to  sum c_v v >= -(upper bound of the constant part)
        rows.append(({v: a for v, a in e.c.items() if a != 0}, -e.const_upper(), name))
    # ---- body.mod families
    for (name, ident, setname, tpl) in body:
        if setname not in S: raise KeyError('set ' + setname)
        for (i, j) in S[setname]:
            ge(instantiate(tpl, env_dart(i, j)), '%s[%s](%d,%d)' % (name, ident, i, j))
    # ---- head.mod constraints (with rational enclosures of the constants)
    for i in nodes:
        s = Lin()
        for (a, j) in darts:
            if a == i: s = s + azim(a, j)
        ge(s - 2 * PI_L, 'azim_sum_lo(%d)' % i); ge(lin(2 * PI_U) - s, 'azim_sum_hi(%d)' % i)
        # rhazim_sum: sum rhazim = 2 pi rho, rho = 1 + c1 (yn-2)/0.52 , monotone increasing in yn>=2
        r = Lin()
        for (a, j) in darts:
            if a == i: r = r + rhazim(a, j)
        t = (yn(i) - 2).scale(Fr(100, 52))        # in [0,1]
        # 2 pi rho in [2 PI_L (1 + C1_L t), 2 PI_U (1 + C1_U t)] since t >= 0
        ge(r - (t.scale(2 * PI_L * C1_L) + 2 * PI_L), 'rhazim_sum_lo(%d)' % i)
        ge((t.scale(2 * PI_U * C1_U) + 2 * PI_U) - r, 'rhazim_sum_hi(%d)' % i)
    for j in range(len(faces)):
        k = flen[j]
        az = Lin(); rh = Lin()
        for (a, jj) in darts:
            if jj == j: az = az + azim(a, jj); rh = rh + rhazim(a, jj)
        # sol = sum azim - (k-2) pi ; tau = sum rhazim - (k-2)(pi + sol0)
        ge(sol(j) - az + (k - 2) * PI_U, 'sol_lo(%d)' % j); ge(az - (k - 2) * PI_L - sol(j), 'sol_hi(%d)' % j)
        ge(tau(j) - rh + (k - 2) * (PI_U + SOL0_U), 'tau_lo(%d)' % j); ge(rh - (k - 2) * (PI_L + SOL0_L) - tau(j), 'tau_hi(%d)' % j)
    lnsum = Lin()
    for i in nodes: lnsum = lnsum + (Lin({}, Fr(252, 100)) - yn(i)).scale(Fr(100, 52))
    ge(lnsum - 12, 'main')
    for (i, j) in darts:
        ge(rhazim(i, j) - azim(i, j), 'RHA(%d,%d)' % (i, j))
        ge(azim(i, j).scale(1 + C1_U) - rhazim(i, j), 'RHB(%d,%d)' % (i, j))
        if i in n200_218: ge(azim(i, j).scale(RHO218_U) - rhazim(i, j), 'RHBLO(%d,%d)' % (i, j))
        if i in n218_252: ge(rhazim(i, j) - azim(i, j).scale(RHO218_L), 'RHBHI(%d,%d)' % (i, j))
    env = env_dart
    for (i, j) in S['dart_std3_big']:
        e = env(i, j); ge(e('y4', '') + e('y5', '') + e('y6', '') - Fr(625, 100), 'yy1(%d,%d)' % (i, j))
    for (i, j) in S['dart_std3_small']:
        e = env(i, j); ge(Lin({}, Fr(625, 100)) - e('y4', '') - e('y5', '') - e('y6', ''), 'yy2(%d,%d)' % (i, j))
    for i in n218_252: ge(yn(i) - Fr(218, 100), 'yy3(%d)' % i)
    for i in n200_218: ge(Lin({}, Fr(218, 100)) - yn(i), 'yy4(%d)' % i)
    for i in n236_252: ge(yn(i) - Fr(236, 100), 'yy5(%d)' % i)
    for i in n218_236: ge(Lin({}, Fr(236, 100)) - yn(i), 'yy6(%d)' % i); ge(yn(i) - Fr(218, 100), 'yy7(%d)' % i)
    for (i, j) in e225: ge(ye(i, succ[(i, j)]) - Fr(225, 100), 'yy8(%d,%d)' % (i, j))
    for (i, j) in e200: ge(Lin({}, Fr(225, 100)) - ye(i, succ[(i, j)]), 'yy9(%d,%d)' % (i, j))
    for (i, j) in darts:
        if j in std: ge(Lin({}, Fr(252, 100)) - ye(i, succ[(i, j)]), 'yy10(%d,%d)' % (i, j))
    for (i, j) in apex_flat:
        e = env(i, j); ge(e('y4', '') - Fr(252, 100), 'yy11(%d,%d)' % (i, j))
    for (i, j) in apex_sup_flat:
        e = env(i, j); ge(e('y4', '') - SQRT8_L, 'yy12(%d,%d)' % (i, j))
    for (i, j) in apex_flat + apex_sup_flat:
        e = env(i, j); ge(Lin({}, Fr(252, 100)) - e('y5', ''), 'yy13(%d,%d)' % (i, j)); ge(Lin({}, Fr(252, 100)) - e('y6', ''), 'yy14(%d,%d)' % (i, j))
    asf = set(apex_sup_flat)
    for (i, j) in dart3:
        if (i, j) not in asf:
            e = env(i, j); ge(lin(SQRT8_U) - e('y4', ''), 'yy15(%d,%d)' % (i, j))
    for (i, j) in apex_A:
        e = env(i, j); ge(Lin({}, Fr(252, 100)) - e('y4', ''), 'yy16(%d,%d)' % (i, j))
    dk = {3: Fr(0), 4: Fr(206, 1000), 5: Fr(4819, 10000), 6: Fr(712, 1000)}
    for j in std: ge(tau(j) - dk[flen[j]], 'tau%d(%d)' % (flen[j], j))
    for (i, j) in apex5: ge(tau(j) - Fr(616, 1000), 'tauB5h(%d)' % j)
    for (i, j) in apex4: ge(tau(j) - Fr(477, 1000), 'tauB4h(%d)' % j)
    for j in std5:
        if j in std56_flat_free: ge(tau(j) - Fr(616, 1000), 'tau5h(%d)' % j)
    for (i1, j) in darts:
        if j in std4_diag3:
            i3 = succ[(succ[(i1, j)], j)]; e1 = env(i1, j); e3 = env(i3, j)
            ge(e1('y5', '') + e1('y6', '') + e3('y5', '') + e3('y6', '') - Fr(8472, 1000), 'perimZ(%d,%d)' % (i1, j))
    # apex_sup_flat pairs: the two halves of a split quad share the diagonal
    sf = [(i, j) for (i, j) in apex_sup_flat]
    pairs = []
    for (i1, j1) in sf:
        for (i4, j2) in sf:
            if j1 == j2: continue
            # (i1,i2,i3,j1) and (i4,k3,k2,j2) with i2=k2, i3=k3: dart i1 of j1 has succ i2, succ succ i3;
            # dart i4 of j2 has succ k3=i3 and succ succ k2=i2
            i2 = succ[(i1, j1)]; i3 = succ[(i2, j1)]
            if succ[(i4, j2)] == i3 and succ[(i3, j2)] == i2: pairs.append((i1, j1, i4, j2))
    for (i1, j1, i2, j2) in pairs:
        a = env(i1, j1); b = env(i2, j2)
        ge((a('y5', '') + a('y6', '') + b('y5', '') + b('y6', '') - Fr(799, 100)) - (a('y4', '') - SQRT8_U).scale(Fr(275, 100)),
           'yapex_sup_flat(%d,%d)' % (i1, j1))
    if crossdiag:
        # 'crossdiag' (head.mod; Lemma crossdiag of the text): at an end point i of the diagonal of a
        # super-flat pair, inequality 1085358243 for the simplex across the other diagonal
        for (i1, j1, k1, j2) in pairs:
            i = succ[(i1, j1)]
            a = env(i, j1); b = env(i, j2)
            expr = (azim(i, j1) + azim(i, j2)) - Fr(1903, 1000) - (a('y1', '') - 2).scale(Fr(4, 10)) \
                + (b('y2', '') + a('y3', '') + a('y5', '') + b('y6', '') - 8).scale(Fr(49688, 100000)) \
                - (env(i1, j1)('y4', '') - SQRT8_U)
            ge(expr, 'crossdiag(%d,%d)' % (i1, j1))
    # bounds
    bounds = {}
    for (i, j) in darts:
        bounds['az_%d_%d' % (i, j)] = (Fr(0), PI_U); bounds['rh_%d_%d' % (i, j)] = (Fr(0), PI_U + SOL0_U)
    for i in nodes: bounds['yn_%d' % i] = (Fr(2), Fr(252, 100))
    for j in range(len(faces)):
        bounds['sol_%d' % j] = (Fr(0), 4 * PI_U); bounds['tau_%d' % j] = (Fr(0), TGT)
    for (i, j) in darts:
        bounds['ye_%d_%d' % (min(i, succ[(i, j)]), max(i, succ[(i, j)]))] = (Fr(2), Fr(3))
    return bounds, rows

if __name__ == '__main__':
    check_constants()
    body = load_body(sys.argv[1])
    print(len(body), 'families')
