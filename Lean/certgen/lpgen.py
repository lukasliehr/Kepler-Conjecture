#!/usr/bin/env python3
"""lpgen.py -- (C3) the linear programs of Section 9 for the Lean checker.

  lpgen.py data OUT.lean                     Kepler/LP/Data.lean: the constants of the model as natural numbers
                                             (times the common denominator), the inequality families of
                                             `flyspeck_model/body.mod`, the numbers of the row names
  lpgen.py certs OUTDIR [FIRST LAST [TAG]]   the modules `G<TAG>_<n>` of the graphs FIRST..LAST-1 of
                                             `data/tame_hashes.txt` (default: all) with their certificates
  lpgen.py all OUTDIR                        the module `All` for the ranges written to OUTDIR
  lpgen.py rowtest OUT.lean N                a test module: for branches of N graphs, every row of `lpmodel.build`
                                             equals the row of the Lean model with its name, and the Lean model
                                             has no other row
  lpgen.py stat                              sizes

The model is `Certificates/LinearPrograms/src/lpmodel.py` (rows) and `lpbranch.py` (branches).  This script
translates only: a row of `lpmodel.build` is named as `Kepler/LP/Model.lean` names it, a branch is written as a
Lean term.  Nothing here is trusted: the kernel evaluates the Lean model and the Lean rules.
"""
import sys, os, re, math, lzma, glob
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.environ.get('KEPLER_REPO', os.path.dirname(os.path.dirname(HERE)))
LPDIR = os.path.join(REPO, 'Certificates', 'LinearPrograms')
ARCHIVE = os.path.join(REPO, 'Certificates', 'TameGraphs', 'data', 'string_archive_flyspeck.txt')
sys.path.insert(0, os.path.join(LPDIR, 'src'))
import lpmodel as M, lpbranch as B

BODY = M.load_body(os.path.join(LPDIR, 'flyspeck_model', 'body.mod'))
SYMS = ['azim', 'azim2', 'azim3', 'rhazim', 'rhazim2', 'rhazim3', 'y1', 'y2', 'y3', 'y4', 'y5', 'y6', 'tau', 'sol']
HEADS = ['azimSumLo', 'azimSumHi', 'rhazimSumLo', 'rhazimSumHi', 'solLo', 'solHi', 'tauLo', 'tauHi', 'main',
         'RHA', 'RHB', 'RHBLO', 'RHBHI', 'yy1', 'yy2', 'yy3', 'yy4', 'yy5', 'yy6', 'yy7', 'yy8', 'yy9', 'yy10',
         'yy11', 'yy12', 'yy13', 'yy14', 'yy15', 'yy16', 'tauStd', 'tauB5h', 'tauB4h', 'tau5h', 'perimZ',
         'yapexSupFlat', 'crossdiag']
NFAM = len(BODY)
HEAD0 = 120                      # the number of the first head row
assert NFAM <= HEAD0
HEADNO = {h: HEAD0 + i for i, h in enumerate(HEADS)}
FAMNO = {name: i for i, (name, ident, setname, tpl) in enumerate(BODY)}
assert len(FAMNO) == NFAM

# ---------------------------------------------------------------- the constants of the model
CL = 2 * M.PI_L * M.C1_L * Fr(100, 52)       # the coefficient of yn in rhazim_sum_lo
CU = 2 * M.PI_U * M.C1_U * Fr(100, 52)
def pn(q): return (q, Fr(0)) if q >= 0 else (Fr(0), -q)
CONSTS = [
    ('cD', Fr(1), 'the common denominator of the model: every coefficient and right side below is the number of `lpmodel.py` times `cD`'),
    ('cRhb', 1 + M.C1_U, '`1 + c₁` (upper), `c₁ = sol₀ / π`: `ρ(2.52)`'),
    ('cRhoU', M.RHO218_U, '`ρ(2.18)` (upper)'), ('cRhoL', M.RHO218_L, '`ρ(2.18)` (lower)'),
    ('cRhzLo', CL, '`2π c₁ / 0.52` (lower)'), ('cRhzLoRp', pn(2 * M.PI_L - 2 * CL)[0], ''), ('cRhzLoRn', pn(2 * M.PI_L - 2 * CL)[1], ''),
    ('cRhzHi', CU, '`2π c₁ / 0.52` (upper)'), ('cRhzHiRp', pn(2 * CU - 2 * M.PI_U)[0], ''), ('cRhzHiRn', pn(2 * CU - 2 * M.PI_U)[1], ''),
    ('c2PiL', 2 * M.PI_L, '`2π` (lower)'), ('c2PiU', 2 * M.PI_U, '`2π` (upper)'),
    ('cPiL', M.PI_L, '`π` (lower)'), ('cPiU', M.PI_U, '`π` (upper)'),
    ('cPiSolL', M.PI_L + M.SOL0_L, '`π + sol₀` (lower)'), ('cPiSolU', M.PI_U + M.SOL0_U, '`π + sol₀` (upper)'),
    ('cLn', Fr(100, 52), '`1 / 0.52`'), ('c12', Fr(12), ''), ('c252Ln', Fr(252, 100) * Fr(100, 52), '`2.52 / 0.52`'),
    ('c625', Fr(625, 100), ''), ('c218', Fr(218, 100), ''), ('c236', Fr(236, 100), ''), ('c225', Fr(225, 100), ''),
    ('c252', Fr(252, 100), ''), ('cSqrt8L', M.SQRT8_L, '`√8` (lower)'), ('cSqrt8U', M.SQRT8_U, '`√8` (upper)'),
    ('c206', Fr(206, 1000), ''), ('c4819', Fr(4819, 10000), ''), ('c712', Fr(712, 1000), ''), ('c616', Fr(616, 1000), ''),
    ('c477', Fr(477, 1000), ''), ('c8472', Fr(8472, 1000), ''), ('c275', Fr(275, 100), ''),
    ('cYapex', Fr(799, 100) - Fr(275, 100) * M.SQRT8_U, '`7.99 - 2.75 √8`'),
    ('c49688', Fr(49688, 100000), ''), ('c04', Fr(4, 10), ''),
    ('cCross', Fr(1903, 1000) - Fr(8, 10) + 8 * Fr(49688, 100000) - M.SQRT8_U, '`1.903 - 0.8 + 8 · 0.49688 - √8`'),
]
assert all(q >= 0 for _, q, _ in CONSTS)
CVAL = {n: q for n, q, _ in CONSTS}

def tpl_parts(tpl):
    """the terms with positive and with negative coefficients, and the right side of `sum >= rhs`"""
    pos = [(SYMS.index(s[1:]), a) for s, a in tpl.c.items() if a > 0]
    neg = [(SYMS.index(s[1:]), -a) for s, a in tpl.c.items() if a < 0]
    return sorted(pos), sorted(neg), -tpl.const_upper()

def common_den():
    dens = [q.denominator for _, q, _ in CONSTS]
    for name, ident, setname, tpl in BODY:
        pos, neg, rhs = tpl_parts(tpl)
        dens += [a.denominator for _, a in pos + neg] + [rhs.denominator]
    D = 1
    for d in dens: D = D * d // math.gcd(D, d)
    return D
D = common_den()
def I(q):
    v = Fr(q) * D
    assert v.denominator == 1, q
    return v.numerator

S15 = 10 ** 15
BOUNDS = [('bYnLo', 2), ('bYnHi', Fr(252, 100)), ('bYeHi', 3), ('bAz', M.PI_U), ('bRh', M.PI_U + M.SOL0_U),
          ('bSol', 4 * M.PI_U), ('bTau', M.TGT)]

def tree(lo, hi, leaf):
    """a table `BT` with the keys lo..hi-1"""
    if hi - lo == 1: return '(.leaf %s)' % leaf(lo)
    mid = (lo + hi) // 2
    return '(.node %d %s %s)' % (mid, tree(lo, mid, leaf), tree(mid, hi, leaf))

def set_ctor(setname): return 'dart4_diag3' if setname == 'dart4_diag3_b' else setname

def write_data(out):
    w = ['import Kepler.LP.Basic\n\n/-!\n# (C3) Linear programs: the data of the model\n\n'
         'Written by `certgen/lpgen.py data` from `Certificates/LinearPrograms/src/lpmodel.py` and\n'
         '`flyspeck_model/body.mod`. Every number of the model is a natural number after multiplication by the common\n'
         'denominator `cD`: a row `Σ a_v z_v ≥ b` of the model is stored as `Σ (cD a_v) z_v ≥ cD b`, with the positive\n'
         'and the negative coefficients in two lists. The irrational constants `π`, `sol₀ = 3 arccos(1/3) - π` and\n'
         '`√8` are replaced by the rational bounds of `lpmodel.py`, in the direction that keeps a row valid.\n\n'
         '* the constants of the rows of `head.mod`;\n'
         '* the bounds of the variables in units of `10⁻¹⁵`;\n'
         '* `fam0`, ..., `fam%d`: the inequality families of `body.mod`, and `family`;\n'
         '* `decodeId`: the row name of a number of a certificate (numbers below %d: families).\n-/\n\n'
         'namespace Kepler.LP\n\n' % (NFAM - 1, HEAD0)]
    for name, q, doc in CONSTS:
        if doc: w.append('/-- %s%s -/\n' % (doc[0].upper() + doc[1:], '' if doc.endswith('`') or doc.endswith(')') else '.'))
        w.append('def %s : Nat := %d\n' % (name, I(q)))
    w.append('\n/-- The unit of the bounds of the variables: `10¹⁵`. -/\ndef S15 : Nat := %d\n' % S15)
    for name, q in BOUNDS:
        v = Fr(q) * S15; assert v.denominator == 1
        w.append('def %s : Nat := %d\n' % (name, v.numerator))
    w.append('\n')
    for f, (name, ident, setname, tpl) in enumerate(BODY):
        pos, neg, rhs = tpl_parts(tpl)
        rp, rn = pn(rhs)
        w.append('/-- `%s`, ID `%s`, darts `%s`. -/\ndef fam%d : Fam :=\n  ⟨.%s, [%s], [%s], %d, %d⟩\n' % (
            name, ident.strip(), setname, f, set_ctor(setname),
            ', '.join('(.%s, %d)' % (SYMS[s], I(a)) for s, a in pos),
            ', '.join('(.%s, %d)' % (SYMS[s], I(a)) for s, a in neg), I(rp), I(rn)))
    w.append('\n/-- The table of the inequality families. -/\ndef famTable : BT (Option Fam) :=\n  %s\n' % tree(0, NFAM, lambda i: '(some fam%d)' % i)[1:-1])
    w.append('\n/-- The inequality family with the number `f`. -/\nnoncomputable def family (f : Nat) : Option Fam :=\n'
             '  sel (Nat.blt f %d) (famTable.get f) none\n' % NFAM)
    w.append('\n/-- The table of the other rows, with the numbers from %d on. -/\ndef headTable : BT Head :=\n  %s\n' % (
        HEAD0, tree(HEAD0, HEAD0 + len(HEADS), lambda i: '.' + HEADS[i - HEAD0])[1:-1]))
    w.append('\n/-- The row name with the number `k` and the numbers `a`, `b`. -/\n'
             'noncomputable def decodeId (k a b : Nat) : RowId :=\n  sel (Nat.blt k %d) (.fam k a b)\n'
             '    (sel (Nat.blt k %d) (.head (headTable.get k) a b) (.fam k a b))\n' % (HEAD0, HEAD0 + len(HEADS)))
    w.append('\nend Kepler.LP\n')
    open(out, 'w').write(''.join(w))
    print('cD has %d bits; %d families; largest coefficient %d bits' % (
        D.bit_length(), NFAM, max(I(a).bit_length() for _, _, _, t in BODY for a in [abs(x) for x in t.c.values()])))

# ---------------------------------------------------------------- the mirror of the Lean data
KIND = {'std': 'std', 'flat_free': 'flatFree', 'diag3': 'diag3', 'ff': 'ff', 'sf': 'sf', 'af': 'af', 'apex4': 'apex4', 'apex5': 'apex5'}
def ecode(a, b): return 16 * min(a, b) + max(a, b)
def mask(xs): return sum(1 << x for x in set(xs))

def lean_branch(br):
    """the Lean term of the branch (`Kepler.LP.Branch`)"""
    fs = []
    for f, k in br.faces:
        t3 = (k == 'std' and len(f) == 3)
        big = t3 and M.rot_norm(f) in br.std3_big
        small = t3 and M.rot_norm(f) in br.std3_small
        fs.append('⟨[%s], .%s, %s, %s⟩' % (', '.join(map(str, f)), KIND[k], 'true' if big else 'false', 'true' if small else 'false'))
    for t in list(br.std3_big) + list(br.std3_small):
        assert any(k == 'std' and len(f) == 3 and M.rot_norm(f) == t for f, k in br.faces), t
    return '⟨[%s], %d, %d, %d, %d, %d, %d⟩' % (
        ', '.join(fs), mask(br.node['200_218']), mask(br.node['218_252']), mask(br.node['218_236']), mask(br.node['236_252']),
        mask(ecode(a, b) for a, b in br.edge['200_225']), mask(ecode(a, b) for a, b in br.edge['225_252']))

NSLOT = 1032
def slot(v):
    k = v[0]
    if k == 'yn': assert v[1] < 16; return v[1]
    if k == 'ye': a, b = v[1], v[2]; assert a < b < 16; return 16 + b * (b - 1) // 2 + a
    if k == 'az': j, t = v[1], v[2]; assert j < 64 and t < 6; return 136 + 14 * j + t
    if k == 'rh': j, t = v[1], v[2]; assert j < 64 and t < 6; return 142 + 14 * j + t
    if k == 'sol': assert v[1] < 64; return 148 + 14 * v[1]
    if k == 'tau': assert v[1] < 64; return 149 + 14 * v[1]
    raise KeyError(v)

class Ctx:
    """the names of the rows and variables of `lpmodel.build` for a branch, in the naming of Lean"""
    def __init__(s, br):
        s.br = br; s.faces = [f for f, k in br.faces]; s.kinds = [k for f, k in br.faces]
        for f in s.faces: assert len(set(f)) == len(f)
        # the pairs of super-flat triangles, as in lpmodel.build
        succ = {}
        for j, f in enumerate(s.faces):
            for t in range(len(f)): succ[(f[t], j)] = f[(t + 1) % len(f)]
        sf = [(s.faces[j][0], j) for j in range(len(s.faces)) if s.kinds[j] == 'sf']
        s.partner = {}
        for (i1, j1) in sf:
            for (i4, j2) in sf:
                if j1 == j2: continue
                i2 = succ[(i1, j1)]; i3 = succ[(i2, j1)]
                if succ[(i4, j2)] == i3 and succ[(i3, j2)] == i2:
                    assert (i1, j1) not in s.partner; s.partner[(i1, j1)] = j2
    def pos(s, i, j): return s.faces[j].index(i)
    def var(s, name):
        t = name.split('_')
        if t[0] == 'yn': return ('yn', int(t[1]))
        if t[0] == 'ye': return ('ye', int(t[1]), int(t[2]))
        if t[0] == 'az': return ('az', int(t[2]), s.pos(int(t[1]), int(t[2])))
        if t[0] == 'rh': return ('rh', int(t[2]), s.pos(int(t[1]), int(t[2])))
        if t[0] == 'sol': return ('sol', int(t[1]))
        if t[0] == 'tau': return ('tau', int(t[1]))
        raise KeyError(name)
    NAME = re.compile(r'^([A-Za-z_0-9]+)(?:\[[^\]]*\])?(?:\(([0-9,]*)\))?$')
    DART = {'RHA', 'RHB', 'RHBLO', 'RHBHI', 'yy1', 'yy2', 'yy8', 'yy9', 'yy10', 'yy11', 'yy12', 'yy13', 'yy14', 'yy15', 'yy16', 'perimZ'}
    ONE = {'azim_sum_lo': 'azimSumLo', 'azim_sum_hi': 'azimSumHi', 'rhazim_sum_lo': 'rhazimSumLo', 'rhazim_sum_hi': 'rhazimSumHi',
           'sol_lo': 'solLo', 'sol_hi': 'solHi', 'tau_lo': 'tauLo', 'tau_hi': 'tauHi', 'yy3': 'yy3', 'yy4': 'yy4', 'yy5': 'yy5',
           'yy6': 'yy6', 'yy7': 'yy7', 'tau3': 'tauStd', 'tau4': 'tauStd', 'tau5': 'tauStd', 'tau6': 'tauStd',
           'tauB5h': 'tauB5h', 'tauB4h': 'tauB4h', 'tau5h': 'tau5h'}
    def rowid(s, name):
        """(number of the kind, a, b) of the row with the name of lpmodel.build"""
        m = s.NAME.match(name)
        if not m: raise KeyError(name)
        nm = m.group(1); args = [int(x) for x in m.group(2).split(',')] if m.group(2) else []
        if nm in FAMNO and '[' in name:
            i, j = args; return (FAMNO[nm], j, s.pos(i, j))
        if nm == 'main': return (HEADNO['main'], 0, 0)
        if nm in s.DART:
            i, j = args; return (HEADNO[nm], j, s.pos(i, j))
        if nm in s.ONE:
            return (HEADNO[s.ONE[nm]], args[0], 0)
        if nm == 'yapex_sup_flat':
            i1, j1 = args; return (HEADNO['yapexSupFlat'], j1, s.partner[(i1, j1)])
        if nm == 'crossdiag':
            i1, j1 = args; return (HEADNO['crossdiag'], j1, s.partner[(i1, j1)])
        raise KeyError(name)
    def packed(s, row, w):
        """the packed positive and negative parts of a row of lpmodel.build, its right side and its weight"""
        coef, rhs, name = row
        p = n = wt = 0
        for v, a in coef.items():
            c = I(a); sl = slot(s.var(v)); wt += abs(c)
            if c > 0: p += c << (w * sl)
            else: n += (-c) << (w * sl)
        return p, n, I(rhs), wt

# ---------------------------------------------------------------- certificates
def read_certs(first, last, hashes, want=None):
    """the certificate lines and the flags of the graphs hashes[first:last] (or of the set `want`)"""
    want = set(hashes[first:last]) if want is None else set(want); certs = {}; flags = {}
    for path in sorted(glob.glob(os.path.join(LPDIR, 'certs', '*.cert.xz'))):
        cur = None
        for line in lzma.open(path, 'rt'):
            line = line.strip()
            if line.startswith('G '):
                t = line.split(); cur = t[1] if t[1] in want else None
                if cur is not None:
                    assert cur not in certs; certs[cur] = []; flags[cur] = t[2:]
            elif line and cur is not None: certs[cur].append(line)
        if len(certs) == len(want): break
    return certs, flags

class Node:
    __slots__ = ('kind', 'br0', 'br', 'items', 'rule', 'kids', 'leaves', 'height', 'w')

def rule_lean(br, rule):
    t = rule.split()
    if t[0] == 'F': return '.face'
    a = tuple(int(x) for x in t[1].split(','))
    if t[0] == 'T':
        js = [j for j, (f, k) in enumerate(br.faces) if k == 'std' and len(f) == 3 and M.rot_norm(f) == a]
        assert len(js) == 1, (rule, js)
        return '(.tri %d)' % js[0]
    if t[0] == 'N': return '(.node %d)' % a[0]
    if t[0] == 'M': return '(.mid %d)' % a[0]
    if t[0] == 'E': return '(.edge %d %d)' % a
    raise ValueError(rule)

def build_tree(br0, lines, pos, cd):
    """the tree of the certificate of the branch br0 from lines[pos]; returns (node, next position)"""
    nd = Node(); nd.br0 = br0; nd.kids = []; nd.items = None; nd.rule = None; nd.w = 0
    br = B.propagate(br0); nd.br = br
    t = lines[pos].split()
    if br is None:
        assert t == ['X']; nd.kind = 'X'; nd.leaves = 1; nd.height = 1; return nd, pos + 1
    if t[0] == 'L':
        bounds, rows = M.build(br, BODY, cd)
        cx = Ctx(br); items = []; wt = 0
        for item in t[1:]:
            i, v = item.split(':'); i = int(i); v = int(v); assert 0 < v < 2 ** 32
            k, a, b = cx.rowid(rows[i][2]); assert k < 256 and a < 64 and b < 64
            items.append((k, a, b, v))
            wt += v * sum(abs(I(c)) for c in rows[i][0].values())
        nd.kind = 'L'; nd.items = items; nd.leaves = 1; nd.height = 1
        nd.w = 32 * ((wt.bit_length() + 2 + 31) // 32)
        return nd, pos + 1
    if t[0] == 'S':
        rule = ' '.join(t[1:]); kids = B.apply_split(br, rule); assert kids is not None
        nd.kind = 'S'; nd.rule = rule_lean(br, rule); pos += 1
        for k in kids:
            c, pos = build_tree(k, lines, pos, cd); nd.kids.append(c)
        nd.leaves = sum(c.leaves for c in nd.kids); nd.height = 1 + max(c.height for c in nd.kids)
        return nd, pos
    raise ValueError(lines[pos])

def leaf_lean(nd):
    data = 0
    for n, (k, a, b, y) in enumerate(nd.items):
        data |= (k | (a << 8) | (b << 14) | (y << 20)) << (52 * n)
    return '.L %d %d 0x%x' % (nd.w, len(nd.items), data)

def cert_lean(nd, holes, out):
    """the preorder list of the nodes of a tree; a node of `holes` becomes `.H`"""
    if id(nd) in holes: out.append('.H'); return
    if nd.kind == 'X': out.append('.X')
    elif nd.kind == 'L': out.append(leaf_lean(nd))
    else:
        out.append('.S %s' % nd.rule)
        for c in nd.kids: cert_lean(c, holes, out)

def height_cut(nd, holes):
    if id(nd) in holes or nd.kind != 'S': return 1
    return 1 + max(height_cut(c, holes) for c in nd.kids)

WLEAF = 30                                               # the weight of a leaf; a split and an open branch weigh 1
BUDGET = int(os.environ.get('LP_BUDGET', '180'))         # the weight of a theorem
MODW = int(os.environ.get('LP_MODW', '12000'))           # the weight of a module

def partition(root):
    """parts of weight at most BUDGET: returns the list of (node, holes) in an order in which every part comes
    after the parts of its holes; the last one is the root"""
    parts = []
    def rec(nd):
        """the weight of the subtree of nd inside its part, and the holes of that part below nd"""
        if nd.kind != 'S': return (WLEAF if nd.kind == 'L' else 1), []
        sub = [rec(c) for c in nd.kids]
        ws = [w for w, h in sub]; hs = [h for w, h in sub]; cut = [False] * len(sub)
        while 1 + sum(1 if cut[i] else ws[i] for i in range(len(sub))) > BUDGET:
            i = max((i for i in range(len(sub)) if not cut[i]), key=lambda i: ws[i])
            if ws[i] <= 1: break
            cut[i] = True; parts.append((nd.kids[i], hs[i]))
        holes = []
        for i in range(len(sub)): holes += [nd.kids[i]] if cut[i] else hs[i]
        return 1 + sum(1 if cut[i] else ws[i] for i in range(len(sub))), holes
    w, holes = rec(root)
    parts.append((root, holes))
    return parts

def part_weight(nd, holes):
    if id(nd) in holes: return 1
    if nd.kind != 'S': return WLEAF if nd.kind == 'L' else 1
    return 1 + sum(part_weight(c, holes) for c in nd.kids)

def graph_lean(br0): return '[%s]' % ', '.join('[%s]' % ', '.join(map(str, f)) for f, k in br0.faces)

def all_term(names): return ''.join('all_cons %s (' % n for n in names) + 'all_nil' + ')' * len(names)

class Writer:
    """the modules G0000, G0001, ...: blocks of text with weights; a graph that continues in the next module
    makes that module import the previous one"""
    def __init__(s, outdir, tag):
        s.outdir = outdir; s.tag = tag; s.mods = []; s.buf = []; s.w = 0; s.done = []; s.open_graph = False; s.chain = False
        os.makedirs(outdir, exist_ok=True)
    def name(s): return 'G%s_%04d' % (s.tag, len(s.mods))
    def flush(s):
        if not s.buf: return
        name = s.name()
        imp = 'import Kepler.LP.Check\n' + ('import Kepler.LP.Gen.%s\n' % s.mods[-1][0] if s.chain else '')
        # the theorems are elaborated one after the other: the memory of a test in the kernel is then used again
        txt = imp + '\nset_option maxRecDepth 100000\nset_option Elab.async false\n\nnamespace Kepler.LP.Gen\n\n' + ''.join(s.buf)
        txt += 'theorem all_%s : ∀ g, g ∈ [%s] → Checked g :=\n  %s\n\nend Kepler.LP.Gen\n' % (
            name, ', '.join('g%d' % i for i in s.done), all_term(['c%d' % i for i in s.done]))
        open(os.path.join(s.outdir, name + '.lean'), 'w').write(txt)
        s.mods.append((name, list(s.done)))
        s.buf = []; s.w = 0; s.done = []; s.chain = s.open_graph
    def add(s, txt, w, last, gi):
        if s.buf and s.w + w > MODW: s.flush()
        s.buf.append(txt); s.w += w
        s.open_graph = not last
        if last: s.done.append(gi)

def write_certs(outdir, first=None, last=None, tag='00'):
    hashes = [l.split()[0] for l in open(os.path.join(LPDIR, 'data', 'tame_hashes.txt')) if l.strip()]
    first = 0 if first is None else first; last = len(hashes) if last is None else min(last, len(hashes))
    arch = dict(B.read_archive(ARCHIVE))
    certs, flags = read_certs(first, last, hashes)
    wr = Writer(outdir, tag)
    stat = {'graphs': 0, 'leaves': 0, 'parts': 0, 'items': 0, 'maxw': 0}
    for gi in range(first, last):
        h = hashes[gi]
        assert all(f == 'crossdiag' for f in flags[h])
        br0 = B.initial_branch(h, arch[h])
        root, end = build_tree(br0, certs[h], 0, 'crossdiag' in flags[h])
        assert end == len(certs[h])
        stat['graphs'] += 1; stat['leaves'] += root.leaves
        parts = partition(root)
        stat['parts'] += len(parts)
        num = {id(nd): n for n, (nd, holes) in enumerate(parts)}
        for n, (nd, holes) in enumerate(parts):
            hs = {id(x) for x in holes}
            c = []; cert_lean(nd, hs, c)
            obl = holes[::-1]                              # the open branches are collected in reverse
            f = height_cut(nd, hs); w = part_weight(nd, hs)
            stat['maxw'] = max(stat['maxw'], w)
            isroot = (n == len(parts) - 1)
            txt = ''
            if n == 0:
                txt += '/-- The graph `%s` (number %d of the list). -/\ndef g%d : List (List Nat) :=\n  %s\n' % (h, gi, gi, graph_lean(br0))
            if isroot:
                txt += 'theorem c%d : Checked g%d :=\n  checked_of_checkP (f := %d) (c := [%s]) (obls := [%s]) (by decide +kernel)\n    (%s)\n\n' % (
                    gi, gi, f, ', '.join(c), ', '.join('b%d_%d' % (gi, num[id(x)]) for x in obl),
                    all_term(['p%d_%d' % (gi, num[id(x)]) for x in obl]))
            else:
                txt += 'def b%d_%d : Branch :=\n  %s\ntheorem k%d_%d : checkP %d b%d_%d [%s] [%s] = true := by decide +kernel\n' % (
                    gi, n, lean_branch(nd.br0), gi, n, f, gi, n, ', '.join(c), ', '.join('b%d_%d' % (gi, num[id(x)]) for x in obl))
                txt += 'theorem p%d_%d : PartOK b%d_%d :=\n  partOK_of_checkP k%d_%d (%s)\n\n' % (
                    gi, n, gi, n, gi, n, all_term(['p%d_%d' % (gi, num[id(x)]) for x in obl]))
            wr.add(txt, w, isroot, gi)
        def cnt(nd):
            if nd.kind == 'L': stat['items'] += len(nd.items)
            for c in nd.kids: cnt(c)
        cnt(root)
    wr.flush()
    with open(os.path.join(outdir, 'index_%s.txt' % tag), 'w') as f:
        for m, ids in wr.mods: f.write(m + ' ' + ' '.join(map(str, ids)) + '\n')
    print('range %s: graphs %d..%d' % (tag, first, last - 1),
          'graphs %(graphs)d leaves %(leaves)d parts %(parts)d items %(items)d largest part %(maxw)d' % stat, 'modules', len(wr.mods))

def write_all(outdir):
    """the module All from the index files of the ranges"""
    mods = []
    for path in sorted(glob.glob(os.path.join(outdir, 'index_*.txt'))):
        for line in open(path):
            t = line.split(); mods.append((t[0], [int(x) for x in t[1:]]))
    ng = sum(len(ids) for m, ids in mods)
    w = [''.join('import Kepler.LP.Gen.%s\n' % m for m, _ in mods), '\n/-!\n# (C3) Linear programs: all graphs\n\n'
         'Written by `certgen/lpgen.py all`. `archive` is the list of the %d graphs (the faces in the order of the\n'
         'initial branch: hexagons, quadrilaterals, pentagons, triangles), in the parts of the modules, and every\n'
         'graph of the list is checked.\n-/\n\nset_option maxRecDepth 100000\n\nnamespace Kepler.LP.Gen\n\n' % ng]
    w.append('/-- The graphs of the list, in %d parts. -/\ndef archive : List (List (List (List Nat))) :=\n  [%s]\n\n' % (
        len(mods), ',\n   '.join('[%s]' % ', '.join('g%d' % i for i in ids) for m, ids in mods)))
    w.append('/-- **Every graph of the list is checked.** -/\ntheorem archive_checked : ∀ l, l ∈ archive → ∀ g, g ∈ l → Checked g :=\n  %s\n\n' % all_term(['all_%s' % m for m, _ in mods]))
    w.append('end Kepler.LP.Gen\n')
    open(os.path.join(outdir, 'All.lean'), 'w').write(''.join(w))
    print('All: %d graphs in %d modules' % (ng, len(mods)))

# ---------------------------------------------------------------- the test of the rows
FLAGGED = ['75641658977', '154005963125', '223336279535', '65974205892', '34970074286']
WT = 168          # the digits of the test

ROWTEST_DEFS = """/-- The packed number of a list of slots with coefficients. -/
noncomputable def packS (w : Nat) : List (Nat × Nat) → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun sc _ ih => Nat.add (Nat.shiftLeft sc.2 (Nat.mul w sc.1)) ih)

/-- The row with the number `k x y` of the branch is the row with the positive terms `ep`, the negative terms
`en` and the right side `erp - ern`. -/
noncomputable def rowMatch (b : Branch) (k x y : Nat) (ep en : List (Nat × Nat)) (erp ern : Nat) : Bool :=
  Option.rec (motive := fun _ => Bool) false
    (fun r => band (Nat.beq (Nat.add (packN WT r.pos) (packS WT en)) (Nat.add (packN WT r.neg) (packS WT ep)))
      (Nat.beq (Nat.add r.rp ern) (Nat.add r.rn erp)))
    (rowAt b (decodeId k x y))

noncomputable def rowsMatch (b : Branch) :
    List (Nat × Nat × Nat × List (Nat × Nat) × List (Nat × Nat) × Nat × Nat) → Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun r _ ih => band (rowMatch b r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2) ih)

noncomputable def isRow (b : Branch) (k x y : Nat) : Nat :=
  Option.rec (motive := fun _ => Nat) 0 (fun _ => 1) (rowAt b (decodeId k x y))

/-- The number of the names `k x y` with `x, y < 32` that are rows of the branch. -/
noncomputable def countKind (b : Branch) (k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun x ih => Nat.add (Nat.rec (motive := fun _ => Nat) 0 (fun y ih2 => Nat.add (isRow b k x y) ih2) 32) ih) 32

/-- The numbers of rows of the kinds from `k` on are those of the list. -/
noncomputable def countsMatch (b : Branch) : List Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun n _ ih k => band (Nat.beq (countKind b k) n) (ih (Nat.add k 1)))

""".replace('WT', str(WT))

def write_rowtest(out, n):
    """branches of leaves that together have rows of as many kinds as possible; for each of them: every row
    of lpmodel.build (with crossdiag) is the row of Lean with its name, and for every kind the number of names
    (a, b < 32) that are rows in Lean is the number of rows of this kind in lpmodel.build"""
    hashes = [l.split()[0] for l in open(os.path.join(LPDIR, 'data', 'tame_hashes.txt')) if l.strip()]
    arch = dict(B.read_archive(ARCHIVE))
    idx = sorted(set(list(range(n)) + [hashes.index(h) for h in FLAGGED] + list(range(0, len(hashes), 400))))
    certs, flags = read_certs(0, 0, hashes, want=[hashes[i] for i in idx])
    cands = []
    for gi in idx:
        h = hashes[gi]
        root, end = build_tree(B.initial_branch(h, arch[h]), certs[h], 0, 'crossdiag' in flags[h])
        leaves = []
        def rec(nd):
            if nd.kind == 'L': leaves.append(nd)
            for c in nd.kids: rec(c)
        rec(root)
        for nd in leaves[::max(1, len(leaves) // 40)]:
            bounds, rows = M.build(nd.br, BODY, True)
            cx = Ctx(nd.br)
            ids = [cx.rowid(r[2]) for r in rows]
            assert len(set(ids)) == len(ids)
            cands.append((gi, nd.br, {k for k, a, b in ids}))
    allk = set().union(*[k for _, _, k in cands])
    chosen = []; covered = set()
    while covered != allk:
        gi, br, ks = max(cands, key=lambda c: len(c[2] - covered))
        chosen.append((gi, br)); covered |= ks
    names = [BODY[k][0] for k in sorted(set(range(NFAM)) - allk)] + [HEADS[k - HEAD0] for k in sorted(set(HEADNO.values()) - allk)]
    w = ['import Kepler.LP.Check\n\n/-!\n# (C3) Linear programs: a test of the rows of the Lean model against `lpmodel.py`\n\n'
         'Written by `certgen/lpgen.py rowtest`. For %d branches of leaves of certificates: every row of\n'
         '`lpmodel.build` (with the rows `crossdiag`) equals the row of `rowAt` with its name, and for every kind of\n'
         'rows the number of names with numbers below 32 that are rows of `rowAt` is the number of rows of this kind\n'
         'of `lpmodel.build`. The branches are chosen so that they have rows of all %d kinds that occur in the\n'
         'sample (%d graphs); kinds without a row in the sample: %s.\n\nThis is a test of the transcription, not a part of the proof.\n-/\n\n'
         'set_option maxRecDepth 100000\nset_option Elab.async false\n\nnamespace Kepler.LP.RowTest\n\n'
         % (len(chosen), len(allk), len(idx), ', '.join('`%s`' % x for x in names) if names else 'none')]
    w.append(ROWTEST_DEFS)
    tot = 0
    for n, (gi, br) in enumerate(chosen):
        bounds, rows = M.build(br, BODY, True)
        cx = Ctx(br)
        w.append('/-- A branch of the graph `%s` (number %d): %d rows. -/\ndef b%d : Branch :=\n  %s\n\n' % (hashes[gi], gi, len(rows), n, lean_branch(br)))
        items = []; cnt = {}
        for coef, rhs, name in rows:
            k, a, b = cx.rowid(name); assert a < 32 and b < 32
            cnt[k] = cnt.get(k, 0) + 1
            ep = []; en = []
            for v, c in coef.items():
                (ep if c > 0 else en).append('(%d, %d)' % (slot(cx.var(v)), abs(I(c))))
            rp, rn = pn(rhs)
            items.append('(%d, %d, %d, [%s], [%s], %d, %d)' % (k, a, b, ', '.join(ep), ', '.join(en), I(rp), I(rn)))
        for c0 in range(0, len(items), 100):
            w.append('theorem rows%d_%d : rowsMatch b%d [%s] = true := by decide +kernel\n' % (n, c0 // 100, n, ',\n  '.join(items[c0:c0 + 100])))
        K = HEAD0 + len(HEADS)
        for k0 in range(0, K, 4):
            w.append('theorem count%d_%d : countsMatch b%d [%s] %d = true := by decide +kernel\n' % (
                n, k0, n, ', '.join(str(cnt.get(k, 0)) for k in range(k0, min(K, k0 + 4))), k0))
        w.append('\n'); tot += len(rows)
    w.append('end Kepler.LP.RowTest\n')
    open(out, 'w').write(''.join(w))
    print('rowtest: %d graphs sampled, %d candidate branches, %d kinds of rows, %d branches chosen, %d rows; kinds without rows: %s' % (
        len(idx), len(cands), len(allk), len(chosen), tot, names))

if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'data': write_data(sys.argv[2])
    elif cmd == 'certs': write_certs(sys.argv[2], *[int(x) for x in sys.argv[3:5]], **({'tag': sys.argv[5]} if len(sys.argv) > 5 else {}))
    elif cmd == 'all': write_all(sys.argv[2])
    elif cmd == 'rowtest': write_rowtest(sys.argv[2], int(sys.argv[3]))
    else: raise SystemExit(__doc__)
