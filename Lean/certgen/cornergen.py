#!/usr/bin/env python3
"""cornergen.py -- (C1) the corner cases of the sharp inequalities.

A corner case is a body `f <= 0` on a small box with equality at a corner `c` of the box
(`certgen/corner_table.txt`: identifier | flags | box | body; flag 1: `f` decreases in the variable, the corner
has its lower end; flag 0: `f` increases, the corner has its upper end).  Lean proves it from

  * the sign of every partial derivative on the box,
  * the conditions under which the expression is differentiable (square roots of positive numbers, denominators
    that are not zero), and
  * the value `0` at the corner (an identity, proved by hand in `Kepler/Nonlinear/CornerValues.lean`).

The derivatives are formed by the rules of `Kepler/Nonlinear/Diff.lean` (`inline`, `matanFix`, `diff`, `obls`),
which this script repeats on its syntax trees; each derivative and each condition becomes a statement of the
ordinary kind (a program, a tree, the modules P, B, C, T, S of `ineqgen.py`, and a module K with the statement
for the expression).  Lean compares the expressions of this script with the ones it computes itself.
"""
import sys, os, math
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import ineqgen as G
import linkgen as LG
F = G.F
A = LG.A

ZERO = A('rat', (), Fr(0)); ONE = A('rat', (), Fr(1)); TWO = A('rat', (), Fr(2))

# ---- the functions of Diff.lean, on syntax trees
def subst(e, args):
    if e.op == 'var': return args[e.val] if e.val < len(args) else ZERO
    if not e.args: return e
    return A(e.op, [subst(x, args) for x in e.args], e.val)

def inline(e, lib):
    """all calls replaced by the expressions of the functions"""
    if e.op == 'call':
        n, b = lib.fn[e.val]
        return subst(inline(b, lib), [inline(x, lib) for x in e.args])
    if not e.args: return e
    return A(e.op, [inline(x, lib) for x in e.args], e.val)

def closed(e):
    if e.op in ('var', 'call'): return False
    return all(closed(x) for x in e.args)

def matanfix(e):
    if e.op == 'matan':
        a = e.args[0]
        if closed(a): return e
        m = matanfix(a)
        return A('div', (A('atan', (A('sqrt', (m,)),)), A('sqrt', (m,))))
    if not e.args: return e
    return A(e.op, [matanfix(x) for x in e.args], e.val)

def diff(e, i):
    op = e.op
    if op == 'var': return ONE if e.val == i else ZERO
    if op in ('rat', 'pi', 'hminus'): return ZERO
    if op in ('add', 'sub'): return A(op, (diff(e.args[0], i), diff(e.args[1], i)))
    if op == 'mul':
        a, b = e.args
        return A('add', (A('mul', (diff(a, i), b)), A('mul', (a, diff(b, i)))))
    if op == 'div':
        a, b = e.args
        return A('div', (A('sub', (A('mul', (diff(a, i), b)), A('mul', (a, diff(b, i))))), A('mul', (b, b))))
    if op == 'neg': return A('neg', (diff(e.args[0], i),))
    if op == 'pow':
        a = e.args[0]; k = e.val
        return A('mul', (A('mul', (A('rat', (), Fr(k)), A('pow', (a,), max(k - 1, 0)))), diff(a, i)))
    if op == 'sqrt':
        a = e.args[0]
        return A('div', (diff(a, i), A('mul', (TWO, A('sqrt', (a,))))))
    if op == 'atan':
        a = e.args[0]
        return A('div', (diff(a, i), A('add', (ONE, A('mul', (a, a))))))
    if op == 'sin':
        a = e.args[0]
        return A('mul', (A('cos', (a,)), diff(a, i)))
    if op == 'cos':
        a = e.args[0]
        return A('neg', (A('mul', (A('sin', (a,)), diff(a, i))),))
    return ZERO                                  # matan of a closed expression; calls do not occur

def obls(e, out):
    """the conditions: (True, a) for a square root of a, (False, b) for a denominator b, if not closed"""
    op = e.op
    for x in e.args: obls(x, out)
    if op == 'div' and not closed(e.args[1]): out.append((False, e.args[1]))
    if op == 'sqrt' and not closed(e.args[0]): out.append((True, e.args[0]))
    return out

def size(e): return 1 + sum(size(x) for x in e.args)

def key(e):
    return (e.op, e.val, tuple(key(x) for x in e.args))

# ---- numerical values (for the signs of the denominators and for tests)
def num(e, x):
    op = e.op
    if op == 'var': return x[e.val]
    if op == 'rat': return float(e.val)
    if op == 'pi': return math.pi
    if op == 'hminus': return 1.2317544220903043901
    a = [num(t, x) for t in e.args]
    if op == 'add': return a[0] + a[1]
    if op == 'sub': return a[0] - a[1]
    if op == 'mul': return a[0] * a[1]
    if op == 'div': return a[0] / a[1] if a[1] != 0 else 0.0
    if op == 'neg': return -a[0]
    if op == 'pow': return a[0] ** e.val
    if op == 'sqrt': return math.sqrt(a[0]) if a[0] >= 0 else float('nan')
    if op == 'atan': return math.atan(a[0])
    if op == 'sin': return math.sin(a[0])
    if op == 'cos': return math.cos(a[0])
    if op == 'matan':
        u = a[0]
        return 1.0 if u == 0 else (math.atan(math.sqrt(u)) / math.sqrt(u) if u > 0 else math.atanh(math.sqrt(-u)) / math.sqrt(-u))
    raise ValueError(op)

def corner_trees():
    """for every corner case: identifier, flags, domain trees, body tree f (with calls), F = matanfix(inline f),
    the box of the checker (units 2^-44), and the library"""
    allrows, ents, lib = LG.load_all()
    rows = LG.load_corners()
    res = []
    for (pid, flags, dom, f), (_, _, base, body) in zip(LG.CORNERS, rows):
        Fx = matanfix(inline(f, lib))
        d = F.parse_domain(base)
        box = [(math.floor(t[0] * G.ONE), math.ceil(t[1] * G.ONE)) for t in d]
        res.append((pid, flags, dom, f, Fx, box))
    return res, lib

def replay(a, memo):
    """the expression of ineqfront.py for a syntax tree (with the simplifications of ineqfront.py)"""
    k = id(a)
    if k in memo: return memo[k]
    op = a.op
    if op == 'var': r = F.var(a.val)
    elif op == 'rat': r = F.const(a.val)
    elif op == 'pi': r = F.PI
    elif op == 'hminus': r = F.HMINUS
    else:
        x = [replay(t, memo) for t in a.args]
        if op == 'add': r = x[0] + x[1]
        elif op == 'sub': r = x[0] - x[1]
        elif op == 'mul': r = x[0] * x[1]
        elif op == 'div': r = x[0] / x[1]
        elif op == 'neg': r = -x[0]
        elif op == 'pow': r = x[0] ** a.val
        elif op == 'sqrt': r = F.sqrt(x[0])
        elif op == 'atan': r = F.atan(x[0])
        elif op == 'matan': r = F.matan(x[0])
        elif op == 'sin': r = F.sin(x[0])
        elif op == 'cos': r = F.cos(x[0])
        else: raise ValueError(op)
    memo[k] = r
    return r

BASE = 1000          # the statements of the corner case c have the indices BASE + 200 c + j
def minis(c, flags, Fx, box):
    """the statements of a corner case: (index, kind, number, strict, tree, text of the Lean expression)
    kind 'd': the sign of the derivative in the variable `number`; kind 'o': the condition `number`"""
    out = []
    for k in range(6):
        if box[k][0] == box[k][1]: continue
        d = diff(Fx, k)
        if flags[k] == '1': out.append((BASE + 200 * c + k, 'd', k, False, d, 'Corner%d.F.diff %d' % (c, k)))
        else: out.append((BASE + 200 * c + k, 'd', k, False, A('neg', (d,)), '.neg (Corner%d.F.diff %d)' % (c, k)))
    centre = [(lo + hi) / 2 / G.ONE for lo, hi in box]
    for j, (kind, a) in enumerate(obls(Fx, [])):
        v = num(a, centre)
        if kind or v > 0:
            out.append((BASE + 200 * c + 10 + j, 'o', j, True, A('neg', (a,)), '.neg (Corner%d.ob %d).2' % (c, j)))
        else:
            out.append((BASE + 200 * c + 10 + j, 'on', j, True, a, '(Corner%d.ob %d).2' % (c, j)))
    return out

def mini_entry(pid, box, strict, tree):
    sys.setrecursionlimit(1000000)
    return G.Entry.build(pid, box, lambda: [(strict, replay(tree, {}))])

HYP6 = ''.join('    (h%d : Corner@C@.lo%d.eval Lib.L [] ≤ x%d ∧ x%d ≤ Corner@C@.hi%d.eval Lib.L [])\n' % (i + 1, i, i + 1, i + 1, i)
               for i in range(6))

def write_k(index, c, kind, number, strict, expr, ext, outdir, modprefix):
    ns = '%s.P%04d' % (modprefix, index)
    w = ['import %s.CD%d\nimport %s.S%04d\n\n' % (modprefix, c, modprefix, index)]
    w.append('/-! A statement of the corner case %d (written by `certgen/cornergen.py`): %s. -/\n\n' % (
        c, 'the sign of the derivative in the variable %d' % (number + 1) if kind == 'd' else 'the condition %d of the derivatives' % number))
    w.append('set_option maxRecDepth 100000\n\nnamespace %s\n\nopen Kepler.Nonlinear\n\n' % ns)
    w.append('def bodies : List (Bool × RExpr) := [(%s, %s)]\n\n' % ('true' if strict else 'false', expr))
    if ext: w.append('theorem vals : xvalAll Lib.lib consts progs bodies = true := by decide +kernel\n\n')
    else: w.append('theorem vals : xvalAll Lib.lib consts (progs.map fun sp => (sp.1, sp.2.map XInstr.base)) bodies = true := by\n  decide +kernel\n\n')
    w.append('theorem atoms : (consts.all fun c => c.1.atomsHm) = true := by decide +kernel\n\n')
    w.append('theorem dom_ok : domOK Lib.lib box %s = true := by\n  decide +kernel\n\n' % ' '.join(
        '(Corner%d.lo%d, Corner%d.hi%d)' % (c, i, c, i) for i in range(6)))
    key = '  have key := %sentry_statement Lib.lib_ok sound atoms vals dom_ok x1 x2 x3 x4 x5 x6 h1 h2 h3 h4 h5 h6\n' % ('x' if ext else '')
    hyp = HYP6.replace('@C@', str(c))
    X = '[x1, x2, x3, x4, x5, x6]'
    if kind == 'd':
        flag1 = not expr.startswith('.neg')
        if flag1:
            w.append('theorem sign (x1 x2 x3 x4 x5 x6 : ℝ)\n%s    :\n    (Corner%d.F.diff %d).eval Lib.L %s ≤ 0 := by\n%s  exact key\n\n' % (
                hyp, c, number, X, key))
        else:
            w.append('theorem sign (x1 x2 x3 x4 x5 x6 : ℝ)\n%s    :\n    0 ≤ (Corner%d.F.diff %d).eval Lib.L %s := by\n%s'
                     '  have key\' : -((Corner%d.F.diff %d).eval Lib.L %s) ≤ 0 := key\n  linarith\n\n' % (hyp, c, number, X, key, c, number, X))
    elif kind == 'o':
        w.append('theorem holds (x1 x2 x3 x4 x5 x6 : ℝ)\n%s    :\n    oblHolds Lib.L %s (Corner%d.ob %d) := by\n%s'
                 '  have key\' : (RExpr.neg (Corner%d.ob %d).2).eval Lib.L %s < 0 := key\n  exact oblHolds_of_pos key\'\n\n' % (
                     hyp, X, c, number, key, c, number, X))
    else:
        w.append('theorem holds (x1 x2 x3 x4 x5 x6 : ℝ)\n%s    :\n    oblHolds Lib.L %s (Corner%d.ob %d) := by\n%s'
                 '  have key\' : (Corner%d.ob %d).2.eval Lib.L %s < 0 := key\n'
                 '  exact oblHolds_of_neg (by decide +kernel) key\'\n\n' % (hyp, X, c, number, key, c, number, X))
    w.append('end %s\n' % ns)
    G.write_if_changed(os.path.join(outdir, 'K%04d.lean' % index), ''.join(w))

def write_cd(c, pid, flags, dom, f, nob, lib, outdir, modprefix):
    """CD<c>: the body, the body without calls, the ends of the box"""
    ns = '%s.Corner%d' % (modprefix, c)
    w = ['import Kepler.Nonlinear.Diff\nimport Kepler.Nonlinear.Lib\n\n']
    w.append('/-! The corner case `%s` (written by `certgen/cornergen.py`): its body `f` in the functions of the list,\n'
             'the body `F` without calls and with `matan` written by the arc tangent, and the ends of its box. -/\n\n' % pid)
    w.append('set_option maxRecDepth 100000\nset_option linter.unusedSimpArgs false\n\nnamespace %s\n\nopen Kepler.Nonlinear Kepler.Ineq\n\n' % ns)
    w.append('/-- The body of the case. -/\ndef f : RExpr :=\n  %s\n\n' % LG.dp(f, lib))
    w.append('/-- The body without calls. -/\ndef F : RExpr := (inlineF Lib.lib 8 f).matanFix\n\n')
    w.append('/-- The condition `j` of the derivatives of `F`. -/\ndef ob (j : Nat) : Bool × RExpr := F.obls.getD j (true, .pi)\n\n')
    for i, (lo, hi) in enumerate(dom):
        w.append('def lo%d : RExpr := %s\ndef hi%d : RExpr := %s\n' % (i, LG.dp(lo, lib), i, LG.dp(hi, lib)))
    w.append('\ntheorem F_diffable : F.diffable = true := by decide +kernel\n\n')
    w.append('theorem obls_len : F.obls.length = %d := by decide +kernel\n\n' % nob)
    w.append('theorem f_eq (x1 x2 x3 x4 x5 x6 : ℝ) :\n    f.eval Lib.L [x1, x2, x3, x4, x5, x6] = cornerFn%d x1 x2 x3 x4 x5 x6 := by\n  unfold cornerFn%d\n' % (c, c))
    w.append(LG.eval_proof('f', f, lib))
    w.append('\n')
    for i, (lo, hi) in enumerate(dom):
        for nm, e in (('lo', lo), ('hi', hi)):
            v = num(e, [])
            q = Fr(v).limit_denominator(10 ** 9)
            w.append('theorem %s%d_eq : %s%d.eval Lib.L [] = %s := by\n' % (nm, i, nm, i, LG.sh_rat(q)))
            w.append(LG.eval_proof('%s%d' % (nm, i), e, lib))
    w.append('\nend %s\n' % ns)
    G.write_if_changed(os.path.join(outdir, 'CD%d.lean' % c), ''.join(w))

def write_ct(c, pid, flags, dom, box, ms, nob, outdir, modprefix):
    """CT<c>: the statement of the corner case from the statements of its derivatives and conditions"""
    ns = '%s.Corner%d' % (modprefix, c)
    w = ['import %s.K%04d\n' % (modprefix, m[0]) for m in ms]
    w.append('import Kepler.Nonlinear.CornerValues\n\n')
    w.append('/-! The corner case `%s` (written by `certgen/cornergen.py`): the derivative in every variable has the\n'
             'sign of the flags `%s` on the box, the conditions of the derivatives hold, and the body vanishes at the\n'
             'corner (`CornerValues.lean`). -/\n\n' % (pid, flags))
    w.append('set_option maxRecDepth 100000\n\nnamespace %s\n\nopen Kepler.Nonlinear Kepler.Ineq\n\n' % ns)
    w.append('/-- The lower ends of the box. -/\nnoncomputable def lo : ℕ → ℝ := fun j => match j with\n%s\n\n' % '\n'.join(
        '  | %s => lo%d.eval Lib.L []' % (str(i) if i < 5 else '_', i) for i in range(6)))
    w.append('/-- The upper ends of the box. -/\nnoncomputable def hi : ℕ → ℝ := fun j => match j with\n%s\n\n' % '\n'.join(
        '  | %s => hi%d.eval Lib.L []' % (str(i) if i < 5 else '_', i) for i in range(6)))
    w.append('/-- The flags: the body decreases in the variable. -/\ndef flags : ℕ → Bool := fun j => match j with\n%s\n\n' % '\n'.join(
        '  | %s => %s' % (str(i) if i < 5 else '_', 'true' if flags[i] == '1' else 'false') for i in range(6)))
    P6 = ' '.join('(p %d)' % i for i in range(6))
    HP6 = ' '.join('(hp %d (by norm_num))' % i for i in range(6))
    # the conditions
    w.append('theorem obl_all (p : ℕ → ℝ) (hp : ∀ j < 6, lo j ≤ p j ∧ p j ≤ hi j) :\n    ∀ o ∈ F.obls, oblHolds Lib.L (envOf p) o := by\n')
    w.append('  have h : ∀ j, j < %d → oblHolds Lib.L (envOf p) (F.obls.getD j (true, .pi)) := by\n    intro j hj\n    match j, hj with\n' % nob)
    for m in ms:
        if m[1] != 'd':
            w.append('    | %d, _ => exact P%04d.holds %s %s\n' % (m[2], m[0], P6, HP6))
    w.append('    | n + %d, hn => exact absurd hn (by omega)\n' % nob)
    w.append('  exact forall_mem_of_getD (true, RExpr.pi) obls_len h\n\n')
    # the signs
    w.append('theorem signs : ∀ k < 6, lo k = hi k ∨ ∀ p : ℕ → ℝ, (∀ j < 6, lo j ≤ p j ∧ p j ≤ hi j) →\n'
             '    if flags k = true then (F.diff k).eval Lib.L (envOf p) ≤ 0 else 0 ≤ (F.diff k).eval Lib.L (envOf p) := by\n'
             '  intro k hk\n  match k, hk with\n')
    dmap = {m[2]: m[0] for m in ms if m[1] == 'd'}
    for k in range(6):
        if k in dmap:
            w.append('  | %d, _ => exact Or.inr (fun p hp => P%04d.sign %s %s)\n' % (k, dmap[k], P6, HP6))
        else:
            w.append('  | %d, _ => exact Or.inl rfl\n' % k)
    w.append('  | n + 6, hn => exact absurd hn (by omega)\n\n')
    # the box contains its corner
    w.append('theorem lo_le_hi : ∀ j < 6, lo j ≤ hi j := by\n  intro j hj\n  match j, hj with\n')
    for i in range(6):
        w.append('  | %d, _ =>\n    show lo%d.eval Lib.L [] ≤ hi%d.eval Lib.L []\n    linarith [lo%d_eq, hi%d_eq]\n' % (i, i, i, i, i))
    w.append('  | n + 6, hn => exact absurd hn (by omega)\n\n')
    w.append('theorem F_eval (p : ℕ → ℝ) (hp : ∀ j < 6, lo j ≤ p j ∧ p j ≤ hi j) :\n'
             '    F.eval Lib.L (envOf p) = f.eval Lib.L (envOf p) := by\n'
             '  show ((inlineF Lib.lib 8 f).matanFix).eval Lib.L (envOf p) = _\n'
             '  rw [RExpr.matanFix_eval Lib.L (envOf p) (inlineF Lib.lib 8 f) (obl_all p hp), inlineF_eval Lib.lib_ok]\n\n')
    cvals = []
    for i in range(6):
        e = dom[i][0] if flags[i] == '1' else dom[i][1]
        cvals.append(LG.sh_rat(Fr(num(e, [])).limit_denominator(10 ** 9)))
    w.append('/-- **The corner case `%s`.** -/\ntheorem ineq : Kepler.Ineq.Corner%d := by\n' % (pid, c))
    w.append('  unfold Kepler.Ineq.Corner%d\n  intro x1 x2 x3 x4 x5 x6 h1 h2 h3 h4 h5 h6\n' % c)
    w.append('  have hx : ∀ j < 6, lo j ≤ (fun j => match j with | 0 => x1 | 1 => x2 | 2 => x3 | 3 => x4 | 4 => x5 | _ => x6 : ℕ → ℝ) j ∧\n'
             '      (fun j => match j with | 0 => x1 | 1 => x2 | 2 => x3 | 3 => x4 | 4 => x5 | _ => x6 : ℕ → ℝ) j ≤ hi j := by\n'
             '    intro j hj\n    match j, hj with\n')
    for i in range(6):
        w.append('    | %d, _ =>\n      show lo%d.eval Lib.L [] ≤ x%d ∧ x%d ≤ hi%d.eval Lib.L []\n'
                 '      exact ⟨by linarith [h%d.1, lo%d_eq], by linarith [h%d.2, hi%d_eq]⟩\n' % (
                     i, i, i + 1, i + 1, i, i + 1, i, i + 1, i))
    w.append('    | n + 6, hn => exact absurd hn (by omega)\n')
    w.append('  have hc : ∀ j < 6, lo j ≤ (fun j => if flags j = true then lo j else hi j) j ∧\n'
             '      (fun j => if flags j = true then lo j else hi j) j ≤ hi j := by\n'
             '    intro j hj\n    show lo j ≤ (if flags j = true then lo j else hi j) ∧ (if flags j = true then lo j else hi j) ≤ hi j\n'
             '    split_ifs\n    · exact ⟨le_refl _, lo_le_hi j hj⟩\n    · exact ⟨lo_le_hi j hj, le_refl _⟩\n')
    w.append('  have h := corner_le Lib.L F F_diffable lo hi flags signs obl_all _ hx\n')
    w.append('  rw [F_eval _ hx, F_eval _ hc] at h\n')
    w.append('  have h0 : f.eval Lib.L (envOf fun j => if flags j = true then lo j else hi j) ≤ 0 := by\n')
    w.append('    show f.eval Lib.L [%s] ≤ 0\n' % ', '.join(
        '%s%d.eval Lib.L []' % ('lo' if flags[i] == '1' else 'hi', i) for i in range(6)))
    w.append('    rw [f_eq, %s]\n' % ', '.join('%s%d_eq' % ('lo' if flags[i] == '1' else 'hi', i) for i in sorted(set(range(6)), key=lambda i: i)))
    w.append('    exact Kepler.Nonlinear.corner%d_value\n' % c)
    w.append('  have h2 : f.eval Lib.L [x1, x2, x3, x4, x5, x6] ≤ 0 := le_trans h h0\n')
    w.append('  rw [f_eq] at h2\n  exact sub_nonpos.mp h2\n\n')
    w.append('end %s\n\n#print axioms %s.ineq\n' % (ns, ns))
    G.write_if_changed(os.path.join(outdir, 'CT%d.lean' % c), ''.join(w))
    return cvals

def main():
    cmd = sys.argv[1]
    res, lib = corner_trees()
    modprefix = os.environ.get('MODPREFIX', 'Kepler.Nonlinear.Gen')
    if cmd == 'probs':
        work = sys.argv[2]
        os.makedirs(os.path.join(work, 'probs'), exist_ok=True)
        n = 0
        for c, (pid, flags, dom, f, Fx, box) in enumerate(res):
            for index, kind, number, strict, tree, expr in minis(c, flags, Fx, box):
                ent = mini_entry('%s: %s %d' % (pid, kind, number), box, strict, tree)
                with open(os.path.join(work, 'probs', 'P%04d.prob' % index), 'w') as g: ent.write_prob(g, index)
                n += 1
        print('%d statements' % n)
    elif cmd == 'lean':
        work, outdir = sys.argv[2], sys.argv[3]
        which = [int(x) for x in sys.argv[4].split(',')] if len(sys.argv) > 4 else range(len(res))
        for c, (pid, flags, dom, f, Fx, box) in enumerate(res):
            if c not in which: continue
            ms = minis(c, flags, Fx, box)
            nob = len(obls(Fx, []))
            write_cd(c, pid, flags, dom, f, nob, lib, outdir, modprefix)
            for index, kind, number, strict, tree, expr in ms:
                ent = mini_entry('%s: %s %d' % (pid, kind, number), box, strict, tree)
                G.write_program_module(ent, index, outdir, modprefix)
                cert = os.path.join(work, 'certs', 'P%04d.cert' % index)
                toks = None
                if os.path.exists(cert):
                    for line in open(cert):
                        if line.startswith('T '): toks = line.split()[1:]
                if toks is None:
                    print('no tree for the statement %d' % index); continue
                tree_, pos = G.parse_tree(toks)
                G.write_cert_modules(ent, index, tree_, outdir, modprefix, 32, 4000.0)
                write_k(index, c, kind, number, strict, expr, ent.ext, outdir, modprefix)
            cv = write_ct(c, pid, flags, dom, box, ms, nob, outdir, modprefix)
            print('corner case %d: %d statements, corner %s' % (c, len(ms), ' '.join(cv)))
    elif cmd == 'test':
        import random
        random.seed(3)
        for c, (pid, flags, dom, f, Fx, box) in enumerate(res):
            ms = minis(c, flags, Fx, box)
            sizes = []
            for index, kind, number, strict, tree, expr in ms:
                ent = mini_entry(pid, box, strict, tree)
                sizes.append(len(ent.progs[0][1]))
            print('%s: %d statements, programs of %d to %d instructions (sum %d)' % (pid, len(ms), min(sizes), max(sizes), sum(sizes)))
    else:
        raise SystemExit(__doc__)

if __name__ == '__main__':
    main()
