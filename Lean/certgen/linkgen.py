#!/usr/bin/env python3
"""linkgen.py -- (C1) the functions of the list of inequalities and the statements of its entries as Lean text.

The entries of the list (`prep_table.txt.xz`: identifier | cases | base box | body) are terms in the functions of
`ineqfront.py`.  `ineqgen.py` expands them into the programs of the Lean checker.  This script writes the same
terms without expansion:

  linkgen.py lib ROOT                the functions that the entries use and the statements, below ROOT/Kepler:
                                     Ineq/Functions.lean (real functions, namespace Kepler.Ineq), Ineq/Statements.lean
                                     (the entries as propositions `Entry<index>`), Ineq/INDEX.md, and
                                     Nonlinear/Lib.lean (the expressions `RExpr` of the functions and the proof that
                                     they compute the functions, `Kepler.Nonlinear.Lib.lib_ok`)
  linkgen.py entries OUTDIR INDEX[,INDEX..]|all
                                     I<index>.lean: the bodies and the box of the entry as expressions, the tests
                                     that the programs compute the bodies and that the box of the checker contains
                                     the box of the list (evaluation in the kernel), and the statement of the entry

The terms are obtained by running the parser and the function library of `ineqfront.py` on a class of syntax
trees without any simplification (`A`); a call of a named function stays a call.  The Lean test `validate`
re-derives the program from these trees, so a difference between the two readings makes a test fail.
"""
import sys, os, lzma, math
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import ineqgen as G
F = G.F

# ------------------------------------------------------------------------------------------------ syntax trees
class A:
    __slots__ = ('op', 'args', 'val')
    def __init__(s, op, args=(), val=None):
        s.op = op; s.args = tuple(args); s.val = val
    def __add__(s, o): return A('add', (s, lift(o)))
    def __radd__(s, o): return A('add', (lift(o), s))
    def __sub__(s, o): return A('sub', (s, lift(o)))
    def __rsub__(s, o): return A('sub', (lift(o), s))
    def __mul__(s, o): return A('mul', (s, lift(o)))
    def __rmul__(s, o): return A('mul', (lift(o), s))
    def __truediv__(s, o): return A('div', (s, lift(o)))
    def __rtruediv__(s, o): return A('div', (lift(o), s))
    def __neg__(s): return A('neg', (s,))
    def __pow__(s, k): return A('pow', (s,), int(k))

def lift(x): return x if isinstance(x, A) else A('rat', (), Fr(x))
def call(name, args=()): return A('call', [lift(a) for a in args], name)

# functions of ineqfront.py that stay calls (name: number of arguments), and their names in Lean
HELPERS = {'delta_x': 6, 'delta_x4': 6, 'delta_x6': 6, 'delta_x1': 6, 'ups_x': 3, 'rho_x': 6, 'lfun': 1, 'gchi': 1,
           'bump': 1, 'rad2_x': 6, 'dnum1': 6, 'num1': 6, 'mu_y': 3, 'eulerA_x': 6, 'vol_x': 6, 'eta_x': 3,
           'rho_fun': 1, 'flat_term': 1, 'dihatn_x': 6, 'dih_div_pos': 6, 'sol_euler_div': 6,
           'edge2_flatD_x1': 6, 'flat_term_x': 1, 'gamma3atn_x': 4, 'gamma2_x_div_azim_v2': 2, 'cayleyR6u': 6,
           'cayleytr6u': 6, 'acs': 1, 'asn': 1}
LEANNAME = {'dih_div_pos': 'dih_x_div_sqrtdelta_posbranch', 'sol_euler_div': 'sol_euler_x_div_sqrtdelta'}
def lname(h): return LEANNAME.get(h, h)

ORIG = {h: getattr(F, h) for h in HELPERS}
ORIGLIB = dict(F.LIB)
# the named numbers, in the terms of ineqfront.py (lines `SQRT2 = ...` to `CONST1 = ...`, and `CONSTS`)
NAMED = [
    ('sqrt2', lambda: F.sqrt(F.const(2))),
    ('sqrt8', lambda: F.sqrt(F.const(8))),
    ('sqrt3', lambda: F.sqrt(F.const(3))),
    ('sol0', lambda: 3 * F.atan(F.SQRT8) - F.PI),
    ('tau0', lambda: 4 * F.PI - 20 * F.SOL0),
    ('mm1', lambda: F.SOL0 * F.SQRT8 / F.TAU0),
    ('mm2', lambda: (6 * F.SOL0 - F.PI) * F.SQRT2 / (6 * F.TAU0)),
    ('const1', lambda: F.SOL0 / F.PI),
    ('h0', lambda: F.const(F.H0)),
    ('hplus', lambda: F.const(F.HPLUS)),
    ('arc_hhn', lambda: F.PI / 2 + F.atan((Fr(-5438, 625)) / F.sqrt(F.const(Fr(53504, 625))))),
]
NAMEDSET = {n for n, _ in NAMED}

_SAVE = {}
def trace_on():
    """the functions of ineqfront.py build syntax trees"""
    names = ['const', 'lift', 'sqrt', 'atan', 'matan', 'sin', 'cos', 'PI', 'HMINUS', 'SQRT2', 'SQRT8', 'SQRT3', 'SOL0',
             'TAU0', 'MM1', 'MM2', 'CONST1', 'CONSTS', 'VARS', 'LIB'] + list(HELPERS)
    for n in names: _SAVE[n] = getattr(F, n)
    F.const = lambda q: A('rat', (), Fr(q))
    F.lift = lift
    F.sqrt = lambda a: A('sqrt', (lift(a),)); F.atan = lambda a: A('atan', (lift(a),))
    F.matan = lambda a: A('matan', (lift(a),)); F.sin = lambda a: A('sin', (lift(a),)); F.cos = lambda a: A('cos', (lift(a),))
    F.PI = A('pi'); F.HMINUS = A('hminus')
    F.SQRT2 = call('sqrt2'); F.SQRT8 = call('sqrt8'); F.SQRT3 = call('sqrt3'); F.SOL0 = call('sol0')
    F.TAU0 = call('tau0'); F.MM1 = call('mm1'); F.MM2 = call('mm2'); F.CONST1 = call('const1')
    F.CONSTS = {'pi': A('pi'), 'hminus': A('hminus')}
    for n in ('sqrt8', 'sqrt2', 'sqrt3', 'sol0', 'tau0', 'mm1', 'mm2', 'const1', 'h0', 'hplus', 'arc_hhn'):
        F.CONSTS[n] = call(n)
    F.VARS = {'x%d' % (k + 1): A('var', (), k) for k in range(6)}
    for h in HELPERS: setattr(F, h, (lambda h: lambda *a: call(lname(h), a))(h))
    F.LIB = {}
    for name, (n, fn) in ORIGLIB.items():
        F.LIB[name] = (n, (lambda name: lambda *a: call(name, a))(name))
def trace_off():
    for n, v in _SAVE.items(): setattr(F, n, v)

class Lib:
    """the functions that are reachable from the terms given to `need`: name -> (number of arguments, tree)"""
    def __init__(self):
        self.fn = {}; self.order = []
        self.helper_of = {lname(h): h for h in HELPERS}
    def body(self, name):
        if name in NAMEDSET: return 0, dict(NAMED)[name]()
        if name in self.helper_of:
            h = self.helper_of[name]; n = HELPERS[h]
            return n, lift(ORIG[h](*[A('var', (), i) for i in range(n)]))
        n, fn = ORIGLIB[name]
        return n, lift(fn(*[A('var', (), i) for i in range(n)]))
    def need(self, a):
        """register the functions called in the tree a (callees first)"""
        if a.op == 'call' and a.val not in self.fn:
            name = a.val
            self.fn[name] = None
            n, b = self.body(name)
            self.need(b)
            self.fn[name] = (n, b); self.order.append(name)
        for x in a.args: self.need(x)
    def index(self, name): return self.order.index(name)

def calls(a, out):
    if a.op == 'call': out.add(a.val)
    for x in a.args: calls(x, out)
    return out

# ------------------------------------------------------------------------------------------------ Lean text
def lean_ident(name): return name            # the names of ineqfront.py are Lean identifiers (primes included)

def dec_string(q):
    """the decimal expansion of a rational number with a denominator 2^a 5^b, or None"""
    e = 0
    while (10 ** e) % q.denominator != 0:
        e += 1
        if e > 40: return None
    m = abs(q.numerator) * (10 ** e // q.denominator)
    s = str(m).rjust(e + 1, '0')
    return s[:-e] + '.' + s[-e:] if e else s

def sh_rat(q):
    if q.denominator == 1:
        return '(%d : ℝ)' % q.numerator if q >= 0 else '(-%d : ℝ)' % -q.numerator
    ds = dec_string(q)
    if ds is not None:
        return '(%s%s : ℝ)' % ('-' if q < 0 else '', ds)
    if q >= 0: return '((%d : ℝ) / %d)' % (q.numerator, q.denominator)
    return '(-((%d : ℝ) / %d))' % (-q.numerator, q.denominator)

BIN = {'add': '+', 'sub': '-', 'mul': '*', 'div': '/'}
UN = {'sqrt': 'Real.sqrt', 'atan': 'Real.arctan', 'matan': 'matan', 'sin': 'Real.sin', 'cos': 'Real.cos'}
def sh(a, vn):
    """a real term of Lean"""
    op = a.op
    if op == 'var': return vn[a.val]
    if op == 'rat': return sh_rat(a.val)
    if op == 'pi': return 'Real.pi'
    if op == 'hminus': return 'hminus'
    if op in BIN: return '(%s %s %s)' % (sh(a.args[0], vn), BIN[op], sh(a.args[1], vn))
    if op == 'neg': return '(-%s)' % sh(a.args[0], vn)
    if op == 'pow': return '(%s ^ %d)' % (sh(a.args[0], vn), a.val)
    if op in UN: return '(%s %s)' % (UN[op], sh(a.args[0], vn))
    if op == 'call':
        if not a.args: return lean_ident(a.val)
        return '(%s %s)' % (lean_ident(a.val), ' '.join(sh(x, vn) for x in a.args))
    raise ValueError(op)

def dp(a, lib):
    """an expression of `RExpr`"""
    op = a.op
    if op == 'var': return '(.var %d)' % a.val
    if op == 'rat':
        q = a.val
        return '(.rat %s %d %d)' % ('true' if q < 0 else 'false', abs(q.numerator), q.denominator)
    if op == 'pi': return '.pi'
    if op == 'hminus': return '.hminus'
    if op in BIN: return '(.%s %s %s)' % (op, dp(a.args[0], lib), dp(a.args[1], lib))
    if op == 'neg': return '(.neg %s)' % dp(a.args[0], lib)
    if op == 'pow': return '(.pow %s %d)' % (dp(a.args[0], lib), a.val)
    if op in UN: return '(.%s %s)' % (op, dp(a.args[0], lib))
    if op == 'call': return '(.call %d [%s])' % (lib.index(a.val), ', '.join(dp(x, lib) for x in a.args))
    raise ValueError(op)

def has_rat(a):
    return a.op == 'rat' or any(has_rat(x) for x in a.args)

EVAL_SIMP = 'RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ'
def eval_proof(defs, a, lib, prefix='Lib.'):
    """tactics for `E.eval L env = (the real term of a)`, after the definition of E is unfolded"""
    ls = sorted(calls(a, set()), key=lib.index)
    lem = ', '.join(['%sL_%d' % (prefix, lib.index(n)) for n in ls])
    t = '  simp only [%s, %s%s]\n' % (defs, EVAL_SIMP, ', ' + lem if lem else '')
    if has_rat(a): t += '  norm_num [CAP.TaylorModel.qval]\n'
    return t

# ------------------------------------------------------------------------------------------------ the entries
def parse_domain_ast(s):
    toks = F.tokenize(s); p = F.Parser(toks, {})
    def dom():
        t = p.peek()
        if t == ('op', '('):
            p.eat(); d = dom(); p.eat('op', ')'); return d
        if t == ('op', '['):
            p.eat(); out = []
            while True:
                lo = p.expr(); p.eat('op', ','); hi = p.expr()
                out.append((lift(lo), lift(hi)))
                if p.peek() == ('op', ';'): p.eat(); continue
                p.eat('op', ']'); break
            return out
        raise SyntaxError('bad domain at %s' % (t,))
    d = dom()
    assert p.i == len(p.t) and len(d) == 6
    return d

def parse_entry(base, body):
    """(domain, items) as syntax trees; an item is (strict, tree) with the statement tree < 0 (or <= 0)"""
    dom = parse_domain_ast(base)
    p = F.Parser(F.tokenize(body), F.VARS)
    items = F.flatten_disj(p.disj())
    assert p.i == len(p.t)
    return dom, [(kind == '<', lift(e)) for kind, e in items]

CORNERS = []        # the corner cases: (identifier, flags, domain trees, body tree), filled by load_all

def load_corners():
    rows = []
    path = os.path.join(HERE, 'corner_table.txt')
    if os.path.exists(path):
        for line in open(path):
            if line.strip():
                pid, flags, base, body = line.rstrip('\n').split(' | ', 3)
                rows.append((pid, flags, base, body))
    return rows

def load_all():
    """rows of the table, the syntax trees of all entries, and the library of the functions they use (the
    functions of the corner cases of `corner_table.txt` included; their trees go to CORNERS)"""
    rows = G.load_table()
    trace_on()
    try:
        lib = Lib(); ents = []
        for pid, n, base, body in rows:
            dom, items = parse_entry(base, body)
            for lo, hi in dom: lib.need(lo); lib.need(hi)
            for _, e in items: lib.need(e)
            ents.append((dom, items))
        del CORNERS[:]
        for pid, flags, base, body in load_corners():
            dom, items = parse_entry(base, body)
            assert len(items) == 1 and items[0][0] is False
            for lo, hi in dom: lib.need(lo); lib.need(hi)
            lib.need(items[0][1])
            CORNERS.append((pid, flags, dom, items[0][1]))
    finally:
        trace_off()
    return rows, ents, lib

VN6 = ['x1', 'x2', 'x3', 'x4', 'x5', 'x6']

def statement(dom, items):
    """the statement of an entry as a proposition of Lean, and the proof terms of its disjuncts"""
    props = [pretty(strict, e) for strict, e in items]
    t = '∀ x1 x2 x3 x4 x5 x6 : ℝ,\n'
    for i, (lo, hi) in enumerate(dom):
        t += '    (%s ≤ x%d ∧ x%d ≤ %s) →\n' % (sh(lo, VN6), i + 1, i + 1, sh(hi, VN6))
    t += '    %s' % ' ∨\n    '.join('(%s)' % p[0] for p in props)
    return t, props

def write_lib(lib, root, rows, ents):
    """Kepler/Ineq/Functions.lean (the real functions), Kepler/Ineq/Statements.lean (the entries as propositions),
    Kepler/Ineq/INDEX.md, and Kepler/Nonlinear/Lib.lean (the expressions of the functions and their proof)"""
    os.makedirs(os.path.join(root, 'Kepler', 'Ineq'), exist_ok=True)
    w = []
    w.append('import Kepler.Nonlinear.MatanReal\n\n')
    w.append('/-!\n# (C1) Nonlinear inequalities: the functions of the list\n\n'
             'Written by `certgen/linkgen.py` from the function library of\n'
             '`Certificates/NonlinearInequalities/src/ineqfront.py` (the definitions of Flyspeck), in the order of their\n'
             'dependencies. This file needs Mathlib only.\n\n'
             'The variables of the functions with six arguments are squares of edge lengths. `acs` and `asn` are the arc\n'
             'cosine and the arc sine in terms of the arc tangent; `matan` and `hminus` are defined in\n'
             '`Kepler/Nonlinear/MatanReal.lean`.\n-/\n\n')
    w.append('set_option linter.unusedVariables false\n\n')
    w.append('namespace Kepler.Ineq\n\nopen Kepler.Nonlinear (matan hminus)\n\n')
    for name in lib.order:
        n, b = lib.fn[name]
        vn = ['x%d' % (i + 1) for i in range(n)]
        args = (' (' + ' '.join(vn) + ' : ℝ)') if n else ''
        w.append('noncomputable def %s%s : ℝ :=\n  %s\n\n' % (lean_ident(name), args, sh(b, vn)))
    w.append('end Kepler.Ineq\n')
    G.write_if_changed(os.path.join(root, 'Kepler', 'Ineq', 'Functions.lean'), ''.join(w))

    w = []
    w.append('import Kepler.Ineq.Functions\n\n')
    w.append('/-!\n# (C1) Nonlinear inequalities: the statements\n\n'
             'Written by `certgen/linkgen.py`. `Entry<index>` is the statement of the entry number `index` of the table of\n'
             'the list of nonlinear inequalities (`Certificates/NonlinearInequalities/prep/prep_table.txt.xz`; the indices\n'
             'from 807 on are the further statements of `certgen/extra_table.txt`): on the box of the entry one of its\n'
             'inequalities holds. The variables are squares of edge lengths. `INDEX.md` lists the identifiers.\n\n'
             'These are propositions, not theorems. The theorem of the entry `index` is\n'
             '`Kepler.Nonlinear.Gen.P<index>.ineq : Kepler.Ineq.Entry<index>` (module `Kepler.Nonlinear.Gen.I<index>`),\n'
             'and that of the corner case `c` is `Kepler.Nonlinear.Gen.Corner<c>.ineq : Kepler.Ineq.Corner<c>` (module\n'
             '`Kepler.Nonlinear.Gen.CT<c>`).\n-/\n\n')
    w.append('set_option linter.unusedVariables false\n\n')
    w.append('namespace Kepler.Ineq\n\nopen Kepler.Nonlinear (matan hminus)\n\n')
    idx = ['# The entries of the list of nonlinear inequalities\n\n',
           '`Entry<index>` in `Statements.lean`; cases: the number of cases of the entry in the prepared list of Flyspeck.\n\n',
           '| index | identifier | cases |\n|---|---|---|\n']
    for index, (row, ent) in enumerate(zip(rows, ents)):
        pid, n, base, body = row
        dom, items = ent
        t, _ = statement(dom, items)
        w.append('/-- The entry `%s` (index %d). -/\ndef Entry%04d : Prop :=\n  %s\n\n' % (pid, index, index, t))
        idx.append('| %d | `%s` | %d |\n' % (index, pid, n))
    if CORNERS:
        w.append('/-! ## The corner cases of the sharp inequalities\n\n'
                 '`cornerFn<c>` is the left side minus the right side of the case `c` of `certgen/corner_table.txt`; it\n'
                 'vanishes at a corner of the box (`Kepler/Nonlinear/CornerValues.lean`). -/\n\n')
        idx.append('\n# The corner cases of the sharp inequalities\n\n`Corner<c>` in `Statements.lean`; flag 1: the '
                   'body decreases in the variable, flag 0: it increases.\n\n| c | identifier | flags |\n|---|---|---|\n')
        for c, (pid, flags, dom, f) in enumerate(CORNERS):
            t, _ = statement(dom, [(False, f)])
            w.append('/-- The body of the corner case `%s`. -/\nnoncomputable def cornerFn%d (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=\n  %s\n\n'
                     % (pid, c, sh(f, VN6)))
            w.append('/-- The corner case `%s`. -/\ndef Corner%d : Prop :=\n  %s\n\n' % (pid, c, t))
            idx.append('| %d | `%s` | %s |\n' % (c, pid, flags))
    w.append('end Kepler.Ineq\n')
    G.write_if_changed(os.path.join(root, 'Kepler', 'Ineq', 'Statements.lean'), ''.join(w))
    G.write_if_changed(os.path.join(root, 'Kepler', 'Ineq', 'INDEX.md'), ''.join(idx))

    w = []
    w.append('import Kepler.Nonlinear.Link\nimport Kepler.Ineq.Statements\n\n')
    w.append('/-!\n# (C1) Nonlinear inequalities: the expressions of the functions of the list\n\n'
             'Written by `certgen/linkgen.py`. For every function of `Kepler/Ineq/Functions.lean`: its expression (`lib`),\n'
             'the table of the real functions (`L`), and the proof that the expressions compute the functions\n'
             '(`lib_ok`).\n-/\n\n')
    w.append('set_option maxRecDepth 100000\nset_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\n\n')
    w.append('namespace Kepler.Nonlinear.Lib\n\nopen Kepler.Ineq Kepler.Nonlinear\n\n')
    for k, name in enumerate(lib.order):
        n, b = lib.fn[name]
        w.append('/-- The expression of `%s`. -/\ndef b%d : RExpr :=\n  %s\n\n' % (name, k, dp(b, lib)))
    w.append('/-- The expressions of the functions. -/\ndef lib : List RExpr := [%s]\n\n' % ', '.join(
        'b%d' % k for k in range(len(lib.order))))
    fns = []
    for name in lib.order:
        n, b = lib.fn[name]
        if n == 0: fns.append('fun _ => %s' % lean_ident(name))
        else: fns.append('fun a => %s %s' % (lean_ident(name), ' '.join('(a.getD %d 0)' % i for i in range(n))))
    w.append('/-- The real functions, on the list of their arguments. -/\nnoncomputable def fns : List (List ℝ → ℝ) := [\n  %s]\n\n'
             % ',\n  '.join(fns))
    w.append('/-- The table of the real functions. -/\nnoncomputable def L (f : ℕ) (args : List ℝ) : ℝ := (fns.getD f (fun _ => 0)) args\n\n')
    for k, name in enumerate(lib.order):
        n, b = lib.fn[name]
        vn = ['x%d' % (i + 1) for i in range(n)]
        if n == 0:
            w.append('theorem L_%d : L %d [] = %s := rfl\n' % (k, k, lean_ident(name)))
        else:
            w.append('theorem L_%d (%s : ℝ) : L %d [%s] = %s %s := rfl\n' % (
                k, ' '.join(vn), k, ', '.join(vn), lean_ident(name), ' '.join(vn)))
    w.append('\n')
    for k, name in enumerate(lib.order):
        n, b = lib.fn[name]
        rhs = lean_ident(name) + ''.join(' (a.getD %d 0)' % i for i in range(n))
        w.append('theorem ok_%d (a : List ℝ) : b%d.eval L a = %s := by\n  unfold %s\n' % (k, k, rhs, lean_ident(name)))
        w.append(eval_proof('b%d' % k, b, lib, prefix=''))
        w.append('\n')
    term = 'List.Forall₂.nil'
    for k in reversed(range(len(lib.order))): term = '(List.Forall₂.cons ok_%d %s)' % (k, term)
    w.append('/-- **The expressions compute the functions.** -/\ntheorem lib_ok : LibOK lib L :=\n'
             '  libOK_of_forall (fun _ _ => rfl) %s\n\n' % term)
    w.append('end Kepler.Nonlinear.Lib\n')
    G.write_if_changed(os.path.join(root, 'Kepler', 'Nonlinear', 'Lib.lean'), ''.join(w))

def pretty(strict, e):
    """the statement of a disjunct and the proof term from `h : tree < 0` (in real terms)"""
    if e.op == 'sub':
        a, b = e.args
        return '%s %s %s' % (sh(a, VN6), '<' if strict else '≤', sh(b, VN6)), ('sub_neg.mp h' if strict else 'sub_nonpos.mp h')
    if e.op == 'neg' and e.args[0].op == 'sub':          # the hypothesis of an implication
        a, b = e.args[0].args
        return ('%s %s %s' % (sh(b, VN6), '<' if strict else '≤', sh(a, VN6)),
                'sub_pos.mp (neg_neg_iff_pos.mp h)' if strict else 'sub_nonneg.mp (neg_nonpos.mp h)')
    return '%s %s 0' % (sh(e, VN6), '<' if strict else '≤'), 'h'

def write_entry(index, row, ent, lib, outdir, modprefix='Kepler.Nonlinear.Gen'):
    pid, n, base, body = row
    dom, items = ent
    try: pe = G.Entry(pid, base, body)
    except G.Unsupported: return False
    ext = pe.ext
    w = []
    w.append('import Kepler.Nonlinear.Lib\nimport %s.S%04d\n\n' % (modprefix, index))
    w.append('/-! The entry `%s` of the list of nonlinear inequalities, in the functions of the list (written by\n'
             '`certgen/linkgen.py`). -/\n\n' % pid)
    w.append('set_option maxRecDepth 100000\nset_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\n\n')
    w.append('namespace %s.P%04d\n\nopen Kepler.Nonlinear Kepler.Ineq\n\n' % (modprefix, index))
    for d, (strict, e) in enumerate(items):
        w.append('/-- The body %d of the entry. -/\ndef body%d : RExpr :=\n  %s\n\n' % (d, d, dp(e, lib)))
    w.append('def bodies : List (Bool × RExpr) := [%s]\n\n' % ', '.join(
        '(%s, body%d)' % ('true' if strict else 'false', d) for d, (strict, e) in enumerate(items)))
    for i, (lo, hi) in enumerate(dom):
        w.append('def lo%d : RExpr := %s\ndef hi%d : RExpr := %s\n' % (i, dp(lo, lib), i, dp(hi, lib)))
    w.append('\n/-- The programs compute the bodies. -/\n')
    if ext:
        w.append('theorem vals : xvalAll Lib.lib consts progs bodies = true := by decide +kernel\n\n')
    else:
        w.append('theorem vals : xvalAll Lib.lib consts (progs.map fun sp => (sp.1, sp.2.map XInstr.base)) bodies = true := by\n'
                 '  decide +kernel\n\n')
    w.append('theorem atoms : (consts.all fun c => c.1.atomsHm) = true := by decide +kernel\n\n')
    w.append('/-- The box of the checker contains the box of the entry. -/\n')
    w.append('theorem dom_ok : domOK Lib.lib box %s = true := by\n  decide +kernel\n\n' % ' '.join(
        '(lo%d, hi%d)' % (i, i) for i in range(6)))
    # the real terms
    for d, (strict, e) in enumerate(items):
        w.append('theorem body%d_eq (x1 x2 x3 x4 x5 x6 : ℝ) :\n    body%d.eval Lib.L [x1, x2, x3, x4, x5, x6] =\n      %s := by\n' % (
            d, d, sh(e, VN6)))
        w.append(eval_proof('body%d' % d, e, lib))
        w.append('\n')
    for i, (lo, hi) in enumerate(dom):
        for nm, e in (('lo', lo), ('hi', hi)):
            w.append('theorem %s%d_eq : %s%d.eval Lib.L [] = %s := by\n' % (nm, i, nm, i, sh(e, VN6)))
            w.append(eval_proof('%s%d' % (nm, i), e, lib))
    w.append('\n')
    props = [pretty(strict, e) for strict, e in items]
    w.append('/-- **The entry `%s`.** -/\ntheorem ineq : Kepler.Ineq.Entry%04d := by\n' % (pid, index))
    w.append('  unfold Kepler.Ineq.Entry%04d\n  intro x1 x2 x3 x4 x5 x6 h1 h2 h3 h4 h5 h6\n' % index)
    w.append('  have key := %sentry_statement Lib.lib_ok sound atoms vals dom_ok x1 x2 x3 x4 x5 x6\n' % ('x' if ext else ''))
    for i in range(6):
        w.append('    (by show lo%d.eval Lib.L [] ≤ x%d ∧ x%d ≤ hi%d.eval Lib.L []; rw [lo%d_eq, hi%d_eq]; exact h%d)\n' % (
            i, i + 1, i + 1, i, i, i, i + 1))
    m = len(items)
    w.append('  have key\' : %s := key\n' % ' ∨ '.join(
        '(body%d.eval Lib.L [x1, x2, x3, x4, x5, x6] %s 0)' % (d, '<' if strict else '≤') for d, (strict, e) in enumerate(items)))
    if m == 1:
        w.append('  have h := key\'\n  rw [body0_eq] at h\n  exact %s\n' % props[0][1])
    else:
        w.append('  rcases key\' with %s\n' % ' | '.join(['h'] * m))
        for d in range(m):
            inj = props[d][1]
            if d < m - 1: inj = 'Or.inl (%s)' % inj
            for _ in range(d): inj = 'Or.inr (%s)' % inj
            w.append('  · rw [body%d_eq] at h\n    exact %s\n' % (d, inj))
    w.append('\nend %s.P%04d\n' % (modprefix, index))
    w.append('\n#print axioms %s.P%04d.ineq\n' % (modprefix, index))
    G.write_if_changed(os.path.join(outdir, 'I%04d.lean' % index), ''.join(w))
    return True

def main():
    cmd = sys.argv[1]
    rows, ents, lib = load_all()
    if cmd == 'lib':
        root = sys.argv[2]
        if root.endswith('.lean'): root = '.'            # the earlier form of the command named the file
        write_lib(lib, root, rows, ents)
        print('%d functions, %d statements' % (len(lib.order), len(rows)))
    elif cmd == 'entries':
        outdir, which = sys.argv[2], sys.argv[3]
        todo = range(len(rows)) if which == 'all' else [int(x) for x in which.split(',')]
        n = 0
        for index in todo: n += write_entry(index, rows[index], ents[index], lib, outdir)
        print('%d entries' % n)
    else:
        raise SystemExit(__doc__)

if __name__ == '__main__':
    main()
