#!/usr/bin/env python3
"""gen_q13.py -- writes the Lean files of (Q13) from the entries `OXLZLEZ 6346351218 i n` (indices 338..567).

  Cells/OpenQ13Cells.lean  the six helper lemmas: the body of a cell entry (one of six fixed `gamma4` texts with the
                           linear tail `p dih + q y1 + r_j y_j + s`) as an inequality for `g`;
  Cells/OpenQ13R<k>.lean   the 46 record lemmas (four files): on the box of record n, the four cell entries and the
                           combination entry give `sum g > 0`;
  Cells/OpenQ13.lean       the structure `EntriesOX`, the decision tree of the 46 boxes (they are the leaves of a tree
                           of cuts of `[2h-, 2h+]^2 x [2, 2h-]^3`, checked here) and `claimQ13_of`.

This replaces the coverage check of `ox3q1h.py`: every leaf of the tree is the box of exactly one record, and the
record lemma checks the coefficients (by `linarith`).  Run with `python3 -I gen_q13.py`.
"""
import os, re, sys
from fractions import Fraction as Fr

STMT = '/home/lukas_lean/Desktop/Hales/Lean/Kepler/Ineq/Statements.lean'
CELLS = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

src = open(STMT).read()
parts = re.split(r'/-- The entry `([^`]*)` \(index (\d+)\)\. -/\n', src)
ENT = {}
for k in range(1, len(parts), 3):
    ENT[int(parts[k + 1])] = (parts[k], parts[k + 2])

HM = Fr('1.2317544220903043901')

def ev(e):
    e = e.replace(': ℝ', '').replace('hminus', 'HM')
    e = re.sub(r'(\d+\.\d+|\d+)', lambda m: 'Fr("%s")' % m.group(1), e)
    return eval(e)

BOXRE = re.compile(r'\s*\((.*) ≤ x(\d) ∧ x\d ≤ (.*)\) →\s*$')
recs = {}
for idx in range(338, 568):
    name, body = ENT[idx]
    m = re.match(r'OXLZLEZ 6346351218 (\d) (\d+)$', name)
    i, n = int(m.group(1)), int(m.group(2))
    lines = body.split('\n')
    box = []
    for l in lines[2:8]:
        mm = BOXRE.match(l)
        box.append((mm.group(1), mm.group(3)))
    bod = ' '.join(l.strip() for l in lines[8:] if l.strip())
    recs.setdefault(n, {})[i] = (idx, box, bod)
assert sorted(recs) == list(range(46)) and all(len(recs[n]) == 5 for n in recs)

# ---------------------------------------------------------------- x-forms and y-forms of the endpoints
X_HM = '((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus)'
X_252 = '((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ))'
X_HP = '((((2 : ℝ) * (1.3254 : ℝ)) * (2 : ℝ)) * (1.3254 : ℝ))'
X_4 = '(4 : ℝ)'
SPECIAL = {X_4: '(2 : ℝ)', X_HM: '((2 : ℝ) * hminus)', X_252: '((2 : ℝ) * (1.26 : ℝ))',
           X_HP: '((2 : ℝ) * (1.3254 : ℝ))'}

def ystr(x):
    if x in SPECIAL:
        return SPECIAL[x]
    assert x[0] == '(' and x[-1] == ')'
    inner = x[1:-1]
    depth = 0
    for i, ch in enumerate(inner):
        if ch == '(':
            depth += 1
        elif ch == ')':
            depth -= 1
        elif depth == 0 and inner[i:i + 3] == ' * ':
            l, r = inner[:i], inner[i + 3:]
            assert l == r, (l, r)
            return l
    raise ValueError(x)

def lo_term(x, hyp):
    if x == X_HM: return f'xlo_hm {hyp}'
    if x == X_252: return f'xlo_252 {hyp}'
    if x == X_4: return f'xlo_2 {hyp}'
    assert x not in (X_HP,)
    return f'xlo_dy (by norm_num [hminus]) {hyp}'

def hi_term(x, nn, hyp):
    if x == X_HM: return f'xhi_hm {nn} {hyp}'
    if x == X_252: return f'xhi_252 {nn} {hyp}'
    if x == X_HP: return f'xhi_hp {nn} {hyp}'
    assert x != X_4
    return f'xhi_dy {nn} {hyp}'

Y252 = '((2 : ℝ) * (1.26 : ℝ))'

# ---------------------------------------------------------------- the cell entries: heads and tails
COEF = r'(\(-?\(?[0-9.]+ : ℝ\)\)?)'
TAILRE = re.compile(r'^(?P<head>.*) \+ \(\(dihatn_x x1 x2 x3 x4 x5 x6\) \* ' + COEF + r'\)\) \+ \(\(sqrt_x1 x1 x2 x3 x4 x5 x6\) \* '
                    + COEF + r'\)\) \+ \(\(sqrt_x2 x1 x2 x3 x4 x5 x6\) \* ' + COEF + r'\)\) \+ \(\(sqrt_x3 x1 x2 x3 x4 x5 x6\) \* '
                    + COEF + r'\)\) \+ \(\(sqrt_x5 x1 x2 x3 x4 x5 x6\) \* ' + COEF + r'\)\) \+ \(\(sqrt_x6 x1 x2 x3 x4 x5 x6\) \* '
                    + COEF + r'\)\) \+ \(\(unit6 x1 x2 x3 x4 x5 x6\) \* ' + COEF + r'\)\) < \(0 : ℝ\)\)$')

def is_low(lo, hi):
    """a range of y1 or c0: below 2.52 (True) or above (False)"""
    if hi == X_252: return True
    assert ev(lo) >= ev(X_252), (lo, hi)
    return False

def ctype(n, i):
    idx, box, bod = recs[n][i]
    yl = is_low(*box[0])
    if i == 1:
        cl = is_low(*box[3])
        return 'oxB_' + ('L' if yl else 'H') + ('L' if cl else 'H')
    return 'oxQ_' + ('L' if yl else 'H')

heads = {}
for n in range(46):
    for i in range(1, 5):
        idx, box, bod = recs[n][i]
        m = TAILRE.match(bod)
        assert m, (n, i)
        heads.setdefault(ctype(n, i), set()).add(m.group('head'))
assert all(len(v) == 1 for v in heads.values()) and len(heads) == 6, {k: len(v) for k, v in heads.items()}

Y6 = '(y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)'

def subst(h):
    h = h.replace(' x1 x2 x3 x4 x5 x6', ' ' + Y6)
    for k in range(1, 7):
        h = h.replace(f'Real.sqrt x{k})', f'Real.sqrt (y{k} ^ 2))')
    assert not re.search(r'\bx[1-6]\b', h), h
    return h

def balance(h):
    k = h.count('(') - h.count(')')
    assert k > 0 and h[:k] == '(' * k
    return h[k:]

# ---------------------------------------------------------------- OpenQ13Cells.lean
def cells_file():
    out = []
    w = out.append
    w('import Kepler.Analytic.Cells.OpenQ13Base')
    w('')
    w('/-!')
    w('# (Q13): the cell entries of `OXLZLEZ 6346351218 i n` as inequalities for `g`')
    w('')
    w('Written by `gen/gen_q13.py`. The body of each of the 184 cell entries is one of six texts for `γ₄` (the')
    w('`β`-cell `i = 1`, with the bump terms, or a quarter `i = 2, 3, 4`; the spine `y₁` and, for the `β`-cell, the')
    w('opposite edge `y₄` below or above `2 h₀ = 2.52`) followed by the linear tail')
    w('`p dih + q √x₁ + r₂ √x₂ + r₃ √x₃ + r₅ √x₅ + r₆ √x₆ + s`. The lemmas below take the body for `xᵢ = yᵢ²` with')
    w('the coefficients as variables and give `p dih + q y₁ + … + s < γ₄/2 + β` (`β`-cell) or `< γ₄` (quarter).')
    w('-/')
    w('')
    w('namespace Kepler')
    w('')
    w('open scoped Real')
    w('')
    w('namespace Cells')
    w('')
    w('open Ineq Kepler.Nonlinear')
    w('')
    for name in ['oxB_LH', 'oxB_LL', 'oxB_HH', 'oxB_HL', 'oxQ_L', 'oxQ_H']:
        head = balance(subst(next(iter(heads[name]))))
        beta = name.startswith('oxB')
        ylow = name[4] == 'L'
        clow = beta and name[5] == 'L'
        c1 = 'y1 ≤ 2 * 1.26' if ylow else '2 * 1.26 ≤ y1'
        c4 = ('y4 ≤ 2 * 1.26' if clow else '2 * 1.26 ≤ y4') if beta else 'y4 ≤ 2 * 1.26'
        tail = (' + dihatn_x ' + Y6 + ' * P + sqrt_x1 ' + Y6 + ' * Q + sqrt_x2 ' + Y6 + ' * R2 + sqrt_x3 ' + Y6 +
                ' * R3 + sqrt_x5 ' + Y6 + ' * R5 + sqrt_x6 ' + Y6 + ' * R6 + unit6 ' + Y6 + ' * S < 0')
        concl = ('gamma4 y1 y2 y3 y4 y5 y6 / 2 + (bump (y1 / 2) - bump (y4 / 2))' if beta
                 else 'gamma4 y1 y2 y3 y4 y5 y6')
        w(f'/-- A cell entry of type `{name}`. -/')
        w(f'theorem {name} {{y1 y2 y3 y4 y5 y6 P Q R2 R3 R5 R6 S : ℝ}} (n1 : 0 ≤ y1) (n2 : 0 ≤ y2) (n3 : 0 ≤ y3)')
        w(f'    (n4 : 0 ≤ y4) (n5 : 0 ≤ y5) (n6 : 0 ≤ y6) (c1 : {c1}) (c4 : {c4}) (c2 : y2 ≤ 2 * 1.26)')
        w(f'    (c3 : y3 ≤ 2 * 1.26) (c5 : y5 ≤ 2 * 1.26) (c6 : y6 ≤ 2 * 1.26)')
        w(f'    (H : {head}{tail}) :')
        w(f'    dihatn_x {Y6} * P + y1 * Q + y2 * R2 + y3 * R3 + y5 * R5 + y6 * R6 + S <')
        w(f'      {concl} := by')
        simp = ['unit6', 'sqrt_x1', 'sqrt_x2', 'sqrt_x3', 'sqrt_x5', 'sqrt_x6']
        if beta:
            simp += ['halfbump_x1', 'halfbump_x4', 'ox8h'] + (['ox4h'] if (not ylow or not clow) else [])
        else:
            simp += ['ox8q'] + (['ox4q'] if not ylow else [])
        simp += [f'Real.sqrt_sq n{k}' for k in range(1, 7)]
        w('  simp only [' + ', '.join(simp[:8]) + ',')
        w('    ' + ', '.join(simp[8:]) + '] at H')
        lows = ['c2', 'c3', 'c5', 'c6']
        if ylow: lows = ['c1'] + lows
        if (not beta) or clow: lows.append('c4')
        w('  rw [' + ', '.join(f'← cf_low {c}' for c in lows) + '] at H')
        highs = []
        if not ylow: highs.append('cf_high c1')
        if beta and not clow: highs.append('cf_high c4')
        w('  rw [gamma4_eq' + ''.join(', ' + h for h in highs) + ']')
        w('  linarith')
        w('')
    w('end Cells')
    w('')
    w('end Kepler')
    return '\n'.join(out) + '\n'

# ---------------------------------------------------------------- the records
def rec_data(n):
    r = recs[n]
    comb = r[0]
    ylo, yhi = comb[1][0]
    # cell entries: x1 box consistent with the y1 range of the combination entry
    for i in range(1, 5):
        assert ystr(r[i][1][0][0]) == ylo and ystr(r[i][1][0][1]) == yhi, (n, i)
        for v in (1, 2, 4, 5):
            assert r[i][1][v] == (X_4, X_HM), (n, i, v)
    for v in (1, 2, 3, 4):
        assert comb[1][v] == ('(2 : ℝ)', '((2 : ℝ) * hminus)'), (n, v)
    assert comb[1][5] == ('(1 : ℝ)', '(1 : ℝ)')
    cs = [r[i][1][3] for i in range(1, 5)]
    return dict(idx=[r[i][0] for i in range(5)], ylo=ylo, yhi=yhi, xy=r[1][1][0],
                cx=cs, cy=[(ystr(a), ystr(b)) for a, b in cs], types=[ctype(n, i) for i in range(1, 5)])

D = {n: rec_data(n) for n in range(46)}

# cell j (0..3) = entry i = j + 1, applied to (y1, a_j, a_{j+1}, c_j, b_{j+1}, b_j)
CELL = [('a0', 'a1', 'c0', 'b1', 'b0'), ('a1', 'a2', 'c1', 'b2', 'b1'), ('a2', 'a3', 'c2', 'b3', 'b2'),
        ('a3', 'a0', 'c3', 'b0', 'b3')]
SUM = ('g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3')
VARS = 'y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3'

def cond_y1(typ, d):
    ylow = typ[4] == 'L'
    if ylow:
        assert d['yhi'] == Y252
        return 'yh'
    return 'yl' if d['ylo'] == Y252 else '(le_trans (by norm_num) yl)'

def cond_c0(d):
    lo, hi = d['cy'][0]
    if ev(hi) <= ev(Y252):
        return 'v0' if hi == Y252 else '(le_trans v0 (by norm_num [hminus]))'
    return 'u0' if lo == Y252 else '(le_trans (by norm_num) u0)'

def record(n):
    d = D[n]
    i0, i1, i2, i3, i4 = d['idx']
    L = []
    w = L.append
    w(f'/-- The record {n}: entries {i0} (combination), {i1}, {i2}, {i3}, {i4} (the cells). -/')
    w(f'theorem oxRec{n} (e0 : Entry0{i0}) (e1 : Entry0{i1}) (e2 : Entry0{i2}) (e3 : Entry0{i3}) (e4 : Entry0{i4})')
    w(f'    {{{VARS} : ℝ}} (hq : Q13Hyp {VARS})')
    w(f'    (yl : {d["ylo"]} ≤ y1) (yh : y1 ≤ {d["yhi"]})')
    for j in range(4):
        lo, hi = d['cy'][j]
        w(f'    (u{j} : {lo} ≤ c{j}) (v{j} : c{j} ≤ {hi})' + (' :' if j == 3 else ''))
    w(f'    0 < {SUM} := by')
    xlo, xhi = d['xy']
    w(f'  have bY : {xlo} ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ {xhi} := ⟨{lo_term(xlo, "yl")}, {hi_term(xhi, "hq.ny1", "yh")}⟩')
    for j in range(4):
        clo, chi = d['cx'][j]
        w(f'  have bc{j} : {clo} ≤ c{j} ^ 2 ∧ c{j} ^ 2 ≤ {chi} :=')
        w(f'    ⟨{lo_term(clo, f"u{j}")}, {hi_term(chi, f"hq.nc{j}", f"v{j}")}⟩')
    for j in range(4):
        typ = d['types'][j]
        y2, y3, y4, y5, y6 = CELL[j]
        nn = f'hq.ny1 hq.n{y2} hq.n{y3} hq.n{y4} hq.n{y5} hq.n{y6}'
        c1 = cond_y1(typ, d)
        c4 = cond_c0(d) if j == 0 else f'hq.t{y4}'
        args = f'(y1 ^ 2) ({y2} ^ 2) ({y3} ^ 2) ({y4} ^ 2) ({y5} ^ 2) ({y6} ^ 2) bY hq.s{y2} hq.s{y3} bc{j} hq.s{y5} hq.s{y6}'
        m = TAILRE.match(recs[n][j + 1][2])
        co = m.groups()[1:]
        names = ['P', 'Q', 'R2', 'R3', 'R5', 'R6', 'S']
        w(f'  have I{j} := e{j + 1} {args}')
        w(f'  have C{j} := {typ} ' + ' '.join(f'({a} := {b})' for a, b in zip(names, co)))
        w(f'    {nn} {c1} {c4}')
        w(f'    hq.t{y2} hq.t{y3} hq.t{y5} hq.t{y6} I{j}')
    w('  have C := e0 y1 ((a1 + b1) / 2) ((a2 + b2) / 2) ((a3 + b3) / 2) ((a0 + b0) / 2) 1 ⟨yl, yh⟩ hq.z1 hq.z2 hq.z3')
    w('    hq.z0 ⟨le_refl _, le_refl _⟩')
    w('  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5] at C')
    w('  rw [hq.g0, hq.g1, hq.g2, hq.g3]')
    w('  linarith [hq.hsum]')
    w('')
    return L

def rec_file(k, ns):
    out = []
    w = out.append
    prev = 'OpenQ13Cells'
    w(f'import Kepler.Analytic.Cells.{prev}')
    w('')
    w('/-!')
    w(f'# (Q13): the records {ns[0]} to {ns[-1]} of `OXLZLEZ 6346351218 i n`')
    w('')
    w('Written by `gen/gen_q13.py`. On the box of a record (the spine `y₁`, the edge `c₀` of the `β`-cell opposite the')
    w('spine and the edges `c₁, c₂, c₃` of the quarters opposite the spine), the four cell entries give')
    w('`gⱼ > -(p αⱼ + qⱼ y₁ + rⱼ σⱼ + sⱼ)` and the combination entry, at `z = (a + b)/2` for the four leaves, gives')
    w('`2π p + Σ qⱼ y₁ + Σ rⱼ σⱼ + Σ sⱼ < 0`; with `Σ αⱼ = 2π`, `Σ gⱼ > 0`.')
    w('-/')
    w('')
    w('namespace Kepler')
    w('')
    w('open scoped Real')
    w('')
    w('namespace Cells')
    w('')
    w('open Ineq Kepler.Nonlinear')
    w('')
    for n in ns:
        out.extend(record(n))
    w('end Cells')
    w('')
    w('end Kepler')
    return '\n'.join(out) + '\n'

# ---------------------------------------------------------------- the decision tree
AX = ['y1', 'c0', 'c1', 'c2', 'c3']
boxes = []
for n in range(46):
    d = D[n]
    boxes.append([(d['ylo'], d['yhi'])] + d['cy'])
axes = []
for v in range(5):
    pts = {}
    for b in boxes:
        for s in b[v]:
            pts[s] = ev(s)
    P = sorted(pts.items(), key=lambda t: t[1])
    for (s1, v1), (s2, v2) in zip(P, P[1:]):
        assert v1 < v2
    axes.append([s for s, _ in P])
assert axes[0][0] == '((2 : ℝ) * hminus)' and axes[0][-1] == '((2 : ℝ) * (1.3254 : ℝ))'
assert axes[1][0] == '((2 : ℝ) * hminus)' and axes[1][-1] == '((2 : ℝ) * (1.3254 : ℝ))'
for v in (2, 3, 4):
    assert axes[v][0] == '(2 : ℝ)' and axes[v][-1] == '((2 : ℝ) * hminus)'
IDX = [{s: k for k, s in enumerate(axes[v])} for v in range(5)]
IB = [[(IDX[v][b[v][0]], IDX[v][b[v][1]]) for v in range(5)] for b in boxes]

def build(region, cand):
    cs = [n for n in cand if all(IB[n][v][0] < region[v][1] and region[v][0] < IB[n][v][1] for v in range(5))]
    for n in cs:
        if all(IB[n][v][0] <= region[v][0] and region[v][1] <= IB[n][v][1] for v in range(5)):
            # the leaf is exactly the box of the record
            assert all(IB[n][v] == tuple(region[v]) for v in range(5)), (n, region)
            assert len(cs) == 1
            return ('leaf', n)
    for v in range(5):
        for k in range(region[v][0] + 1, region[v][1]):
            if all(IB[n][v][1] <= k or IB[n][v][0] >= k for n in cs):
                Lr = list(region); Lr[v] = (region[v][0], k)
                Rr = list(region); Rr[v] = (k, region[v][1])
                return ('split', v, k, build(Lr, cs), build(Rr, cs))
    raise ValueError(('no cut', region, cs))

FULL = [(0, len(axes[v]) - 1) for v in range(5)]
TREE = build(FULL, list(range(46)))

def leaves(t):
    return [t[1]] if t[0] == 'leaf' else leaves(t[3]) + leaves(t[4])
assert sorted(leaves(TREE)) == list(range(46))

GLO = ['hq.y1lo', 'hq.c0lo', 'hq.c1lo', 'hq.c2lo', 'hq.c3lo']
GHI = ['hq.y1hi', 'hq.c0hi', 'hq.c1hi', 'hq.c2hi', 'hq.c3hi']
cnt = [0]

def emit(t, bounds, ind, out):
    sp = ' ' * ind
    if t[0] == 'leaf':
        n = t[1]
        args = []
        for v in range(5):
            args += [bounds[v][0], bounds[v][1]]
        es = ' '.join(f'E.e{i}' for i in D[n]['idx'])
        out.append(f'{sp}exact oxRec{n} {es} hq {" ".join(args)}')
        return
    _, v, k, l, r = t
    cnt[0] += 1
    h = f't{cnt[0]}'
    out.append(f'{sp}rcases le_total {AX[v]} {axes[v][k]} with {h} | {h}')
    bl = list(bounds); bl[v] = (bounds[v][0], h)
    out.append(f'{sp}· ')
    sub = []
    emit(l, bl, ind + 2, sub)
    out[-1] = out[-1] + sub[0].lstrip()
    out.extend(sub[1:])
    br = list(bounds); br[v] = (h, bounds[v][1])
    out.append(f'{sp}· ')
    sub = []
    emit(r, br, ind + 2, sub)
    out[-1] = out[-1] + sub[0].lstrip()
    out.extend(sub[1:])

def main_file():
    out = []
    w = out.append
    w('import Kepler.Analytic.Cells.OpenQ13R3')
    w('')
    w('/-!')
    w('# (Q13) from the 230 entries `OXLZLEZ 6346351218 i n`')
    w('')
    w('Written by `gen/gen_q13.py`. The boxes of the 46 records, in the variables `(y₁, c₀, c₁, c₂, c₃)` (the spine, the')
    w('edge of the `β`-cell opposite the spine, the edges of the three quarters opposite the spine; dyadic subintervals')
    w('in the edge lengths), are the leaves of a tree of cuts of `[2h₋, 2h₊] × [2h₋, 2h₊] × [2, 2h₋]³` (checked by the')
    w('script: every leaf is the box of exactly one record). `q13_cover` follows the tree with `le_total` and applies')
    w('the record lemma at each leaf. This is the coverage check of `ox3q1h.py`; the matching of the coefficients is')
    w('checked by `linarith` in the record lemmas.')
    w('-/')
    w('')
    w('namespace Kepler')
    w('')
    w('open scoped Real')
    w('')
    w('namespace Cells')
    w('')
    w('open Ineq Kepler.Nonlinear')
    w('')
    w('/-- The entries `OXLZLEZ 6346351218 i n` (`i = 0, …, 4`, `n = 0, …, 45`). -/')
    w('structure EntriesOX : Prop where')
    for idx in range(338, 568):
        w(f'  e{idx} : Entry0{idx}')
    w('')
    w('set_option maxHeartbeats 4000000 in')
    w('/-- The 46 records cover the configurations of (Q13). -/')
    w(f'theorem q13_cover (E : EntriesOX) {{{VARS} : ℝ}}')
    w(f'    (hq : Q13Hyp {VARS}) :')
    w(f'    0 < {SUM} := by')
    body = []
    emit(TREE, [(GLO[v], GHI[v]) for v in range(5)], 2, body)
    out.extend(body)
    w('')
    w('/-- **(Q13)** from the entries `OXLZLEZ 6346351218 i n`. -/')
    w('theorem claimQ13_of (E : EntriesOX) : ClaimQ13 := by')
    w('  intro y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 h0 h1 h2 h3 hs s0 s1 hc0 nq q1 q2 q3')
    w('  exact q13_cover E (q13hyp_of h0 h1 h2 h3 hs s0 s1 hc0 nq q1 q2 q3)')
    w('')
    w('end Cells')
    w('')
    w('end Kepler')
    return '\n'.join(out) + '\n'

if __name__ == '__main__':
    only = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if only in ('all', 'cells'):
        open(os.path.join(CELLS, 'OpenQ13Cells.lean'), 'w').write(cells_file())
    groups = [list(range(0, 12)), list(range(12, 24)), list(range(24, 35)), list(range(35, 46))]
    if only in ('all', 'recs'):
        for k, ns in enumerate(groups):
            txt = rec_file(k, ns)
            if k > 0:
                txt = txt.replace('import Kepler.Analytic.Cells.OpenQ13Cells',
                                  f'import Kepler.Analytic.Cells.OpenQ13R{k - 1}')
            open(os.path.join(CELLS, f'OpenQ13R{k}.lean'), 'w').write(txt)
    if only == 'test':
        txt = rec_file(0, [0, 8, 33, 4])
        open(os.path.join(CELLS, 'OpenQ13RT.lean'), 'w').write(txt)
    if only in ('all', 'main'):
        open(os.path.join(CELLS, 'OpenQ13.lean'), 'w').write(main_file())
    print('leaves', len(leaves(TREE)), 'splits', cnt[0])
