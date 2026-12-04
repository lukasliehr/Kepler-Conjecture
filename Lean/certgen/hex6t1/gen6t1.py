#!/usr/bin/env python3
"""Generator for Lemma 6T1 (Section 7): the 35 entries `7550003505 a b c` (indices 146..180).

Reads `Kepler/Ineq/Statements.lean`, checks that each entry has exactly the expected form (the main inequality
tau(C) + beta_a + beta_b + beta_c > 0.712 for the outer simplices on the edges 234, 126, 135 of C, and the
alternatives `eulerA < 0`, the failing regime conditions, and the orderings of the diagonals when two regimes
coincide), and writes

  Kepler/Analytic/Local/Hex6T1EntA.lean   (a = 0)
  Kepler/Analytic/Local/Hex6T1EntB.lean   (a >= 1, and `h6_sorted`)

Usage (from `Lean/`): python3 certgen/hex6t1/gen6t1.py
"""
import re, sys, os

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
STMT = os.path.join(ROOT, 'Kepler', 'Ineq', 'Statements.lean')
OUTA = os.path.join(ROOT, 'Kepler', 'Analytic', 'Local', 'Hex6T1EntA.lean')
OUTB = os.path.join(ROOT, 'Kepler', 'Analytic', 'Local', 'Hex6T1EntB.lean')

X = 'x1 x2 x3 x4 x5 x6'
U = f'(unit6 {X})'
SLOTS = ['234', '126', '135']
# base norms^2 and base length^2 of the outer simplex on each edge of C
ARGS = {'234': ('x2', 'x3', 'x4'), '126': ('x1', 'x2', 'x6'), '135': ('x1', 'x3', 'x5')}
TWO2 = '((2 : ℝ) * (2 : ℝ))'


def beta_terms(s, r):
    A, B, _ = ARGS[s]
    sig = f'(({U} * Real.pi) * const1)'
    if r == 0:
        return [f'((flat_term2_{s}_x (0 : ℝ) (4 : ℝ) (4 : ℝ) {X}) * (-(1 : ℝ)))']
    if r == 1:
        return []
    if r == 2:
        return [f'(((mu6_x {TWO2} {A} {B} (0 : ℝ) (0 : ℝ) (0 : ℝ)) * (Real.sqrt (delta_{s}_x {TWO2} {TWO2} {TWO2} {X}))) * (-(1 : ℝ)))', sig]
    if r == 3:
        return [f'((mudLs_{s}_x (4 : ℝ) (10 : ℝ) (2 : ℝ) (2 : ℝ) (2 : ℝ) {X}) * (-(1 : ℝ)))', sig]
    if r == 4:
        return [sig]


def cond_alts(s, r):
    d4 = f'(delta_{s}_x (4 : ℝ) (4 : ℝ) (4 : ℝ) {X})'
    dh = f'(delta_{s}_x (6.3504 : ℝ) (4 : ℝ) (4 : ℝ) {X})'
    if r == 0:
        return [f'({d4} < (0 : ℝ))', f'(({dh} * (-(1 : ℝ))) < (0 : ℝ))']
    if r == 1:
        return []
    if r == 2:
        return [f'(({d4} + ({U} * (-(100 : ℝ)))) < (0 : ℝ))']
    if r == 3:
        return [f'(({d4} + ({U} * (-(16 : ℝ)))) < (0 : ℝ))', f'((({U} * (100 : ℝ)) + ({d4} * (-(1 : ℝ)))) < (0 : ℝ))']
    if r == 4:
        return [f'({d4} < (0 : ℝ))', f'((({U} * (16 : ℝ)) + ({d4} * (-(1 : ℝ)))) < (0 : ℝ))']


def expected(a, b, c):
    terms = [f'({U} * (0.712 : ℝ))', f'((rhazimatn_x {X}) * (-(1 : ℝ)))', f'((rhazim2atn_x {X}) * (-(1 : ℝ)))',
             f'((rhazim3atn_x {X}) * (-(1 : ℝ)))', f'({U} * Real.pi)', f'(({U} * const1) * Real.pi)']
    for s, r in zip(SLOTS, (a, b, c)):
        terms += beta_terms(s, r)
    acc = terms[0]
    for t in terms[1:]:
        acc = f'({acc} + {t})'
    alts = [f'({acc} < (0 : ℝ))', f'((eulerA_x {X}) < (0 : ℝ))']
    for s, r in zip(SLOTS, (a, b, c)):
        alts += cond_alts(s, r)
    if a == b:
        alts.append(f'(((sqrt_x6 {X}) + ((sqrt_x4 {X}) * (-(1 : ℝ)))) < (0 : ℝ))')
    if b == c:
        alts.append(f'(((sqrt_x5 {X}) + ((sqrt_x6 {X}) * (-(1 : ℝ)))) < (0 : ℝ))')
    return alts


BOX = ['((4 : ℝ) ≤ x1 ∧ x1 ≤ (6.3504 : ℝ)) →', '((4 : ℝ) ≤ x2 ∧ x2 ≤ (6.3504 : ℝ)) →',
       '((4 : ℝ) ≤ x3 ∧ x3 ≤ (6.3504 : ℝ)) →',
       '(((3.01 : ℝ) * (3.01 : ℝ)) ≤ x4 ∧ x4 ≤ ((3.915 : ℝ) * (3.915 : ℝ))) →',
       '(((3.01 : ℝ) * (3.01 : ℝ)) ≤ x5 ∧ x5 ≤ ((3.915 : ℝ) * (3.915 : ℝ))) →',
       '(((3.01 : ℝ) * (3.01 : ℝ)) ≤ x6 ∧ x6 ≤ ((3.915 : ℝ) * (3.915 : ℝ))) →']


def parse():
    src = open(STMT).read()
    res = {}
    for m in re.finditer(r"/-- The entry `7550003505 (\d) (\d) (\d)` \(index (\d+)\)\. -/\ndef Entry(\d+) : Prop :=\n((?:.+\n)+?)\n", src):
        a, b, c, idx, idx2, body = int(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5)), m.group(6)
        assert idx == idx2
        lines = [l.strip() for l in body.strip('\n').split('\n')]
        assert lines[0] == '∀ x1 x2 x3 x4 x5 x6 : ℝ,', lines[0]
        assert lines[1:7] == BOX, (a, b, c)
        alts = [l[:-2] if l.endswith(' ∨') else l for l in lines[7:]]
        assert all(l.endswith(' ∨') for l in lines[7:-1]) and not lines[-1].endswith(' ∨')
        exp = expected(a, b, c)
        if alts != exp:
            print('MISMATCH', a, b, c)
            for i, (u, v) in enumerate(zip(alts, exp)):
                if u != v:
                    print(' got ', u)
                    print(' want', v)
            print(len(alts), len(exp))
            sys.exit(1)
        res[(a, b, c)] = (idx, len(alts))
    return res


def regB(s, r):
    A, B, T = ARGS[s]
    if r == 0:
        return f'Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 {A} {B} {T} 4 4)'
    if r == 1:
        return '0'
    if r == 2:
        return f'(h6mu {A} {B} * √(h6D0 {A} {B} {T}) - Ineq.sol0)'
    if r == 3:
        return f'(h6mu {A} {B} * ((h6D0 {A} {B} {T} - 16) / 14 + 4) - Ineq.sol0)'
    return '(-Ineq.sol0)'


def regC(s, r):
    A, B, T = ARGS[s]
    if r == 0:
        return f'0 ≤ h6D0 {A} {B} {T} ∧ h6DH {A} {B} {T} ≤ 0'
    if r == 1:
        return 'True'
    if r == 2:
        return f'100 ≤ h6D0 {A} {B} {T}'
    if r == 3:
        return f'16 ≤ h6D0 {A} {B} {T} ∧ h6D0 {A} {B} {T} ≤ 100'
    return f'0 ≤ h6D0 {A} {B} {T} ∧ h6D0 {A} {B} {T} ≤ 16'




def wrap(first, items, sep, ind, width=118):
    """Join `items` with `sep` + space, starting with `first`, breaking lines at `width` (continuation `ind`)."""
    out, cur = [], first
    for i, it in enumerate(items):
        piece = it + (sep if i + 1 < len(items) else '')
        cand = cur + piece if cur.endswith(('[', ' ')) else cur + ' ' + piece
        if len(cand) > width and cur.strip():
            out.append(cur.rstrip())
            cur = ind + piece
        else:
            cur = cand
    out.append(cur)
    return out


def needed_norm(a, b, c):
    """The rewriting lemmas used for the entry `a b c`."""
    out = ['Ineq.unit6', 'one_mul']
    if a == b:
        out += ['Ineq.sqrt_x4', 'Ineq.sqrt_x6']
    if b == c:
        out += ['Ineq.sqrt_x5'] + ([] if a == b else ['Ineq.sqrt_x6'])
    mu = False
    for s, r in zip(SLOTS, (a, b, c)):
        if r == 0:
            out += [f'h6n_f{s}', f'h6n_c{s}', f'h6n_h{s}']
        elif r == 2:
            out += [f'h6n_s{s}', f'h6n_c{s}']
            mu = True
        elif r == 3:
            out += [f'h6n_m{s}', f'h6n_c{s}']
        elif r == 4:
            out += [f'h6n_c{s}']
    if mu:
        out.append('h6n_mu')
    return out


def lemma(a, b, c, idx, nalt):
    name = f'h6_e{a}{b}{c}'
    L = []
    L.append(f'theorem {name} (h : Ineq.Entry{idx:04d}) {{x1 x2 x3 x4 x5 x6 : ℝ}} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)')
    L.append('    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)')
    L.append('    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)')
    # hypotheses that the proof does not use (regime 1, orderings of distinct regimes) are named `_…`
    cn = [('c' if r != 1 else '_c') + str(k) for k, r in enumerate((a, b, c), start=1)]
    o1 = 'o1' if a == b else '_o1'
    o2 = 'o2' if b == c else '_o2'
    L.append(f'    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) ({cn[0]} : h6RegC {a} x2 x3 x4) ({cn[1]} : h6RegC {b} x1 x2 x6)')
    L.append(f'    ({cn[2]} : h6RegC {c} x1 x3 x5) ({o1} : ({a} : ℕ) = {b} → x4 ≤ x6) ({o2} : ({b} : ℕ) = {c} → x6 ≤ x5) :')
    L.append(f'    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB {a} x2 x3 x4 + h6RegB {b} x1 x2 x6 + h6RegB {c} x1 x3 x5 := by')
    for k, (s, r) in enumerate(zip(SLOTS, (a, b, c)), start=1):
        if r in (0, 3, 4):
            L.append(f'  obtain ⟨c{k}a, c{k}b⟩ : {regC(s, r)} := c{k}')
        elif r == 2:
            L.append(f'  have c{k}a : {regC(s, r)} := c{k}')
    if a == b:
        L.append('  have q1 := Real.sqrt_le_sqrt (o1 rfl)')
    if b == c:
        L.append('  have q2 := Real.sqrt_le_sqrt (o2 rfl)')
    parts = [f'tauTri ⟨x1, x2, x3, x4, x5, x6⟩'] + [regB(s, r) for s, r in zip(SLOTS, (a, b, c))]
    L += wrap('  show 0.712 < ', parts, ' +', '      ')
    L.append('  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6')
    norm = needed_norm(a, b, c)
    L += wrap('  simp only [', norm[:-1] + [norm[-1] + '] at E'], ',', '    ')
    L.append('  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6')
    L.append('  have hc := const1_mul_pi')
    pats = ' | '.join(['E'] * nalt)
    L.append(f'  rcases E with {pats} <;> linarith')
    return '\n'.join(L)


HEADER = '''import Kepler.Analytic.Local.{imp}

/-!
# Lemma `6T1` (Section 7): the entries `7550003505 a b c`{part}

Written by `certgen/hex6t1/gen6t1.py` (which also checks the form of the entries). For `0 ≤ a ≤ b ≤ c ≤ 4`, the
entry `7550003505 a b c` in the form `τ(C) + β_a + β_b + β_c > 0.712` (`h6_e…`): `C` has the squared edge lengths
`(x₁, …, x₆)` in the box `[4, 6.3504]³ × [3.01², 3.915²]³` and `𝒜(C) ≥ 0`, the outer simplices on the edges `234`,
`126`, `135` of `C` (base norms² `x₂, x₃`, `x₁, x₂`, `x₁, x₃` and base lengths² `x₄`, `x₆`, `x₅`) are in the
regimes `a`, `b`, `c` (`h6RegC`, `h6RegB`), and the diagonals are ordered (`x₄ ≤ x₆` if `a = b`, `x₆ ≤ x₅` if
`b = c`).{extra}
-/

namespace Kepler

open Real
'''


def sorted_lemma(res):
    L = []
    L.append('/-- **The `35` entries**: `τ(C) + β_a + β_b + β_c > 0.712` for `a ≤ b ≤ c` (with the diagonals ordered when')
    L.append('two regimes coincide). -/')
    L.append('theorem h6_sorted (H : H6Ents) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)')
    L.append('    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)')
    L.append('    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)')
    L.append('    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc4 : c ≤ 4)')
    L.append('    (c1 : h6RegC a x2 x3 x4) (c2 : h6RegC b x1 x2 x6) (c3 : h6RegC c x1 x3 x5) (o1 : a = b → x4 ≤ x6)')
    L.append('    (o2 : b = c → x6 ≤ x5) :')
    L.append('    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB a x2 x3 x4 + h6RegB b x1 x2 x6 + h6RegB c x1 x3 x5 := by')

    def split(var, lo, ind):
        vals = list(range(lo, 5))
        pats = ' | '.join(['rfl'] * len(vals))
        disj = ' ∨ '.join([f'{var} = {v}' for v in vals])
        L.append(f'{ind}obtain {pats} : {disj} := by omega')
        return vals

    for a in split('a', 0, '  '):
        L.append(f'  · -- a = {a}')
        for b in split('b', a, '    '):
            L.append(f'    · -- b = {b}')
            for c in split('c', b, '      '):
                idx = res[(a, b, c)][0]
                L.append(f'      · exact h6_e{a}{b}{c} H.e{a}{b}{c} b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2')
    return '\n'.join(L)


def main():
    res = parse()
    assert len(res) == 35, len(res)
    keys = sorted(res)
    A = [k for k in keys if k[0] == 0]
    B = [k for k in keys if k[0] >= 1]
    outA = HEADER.format(imp='Hex6T1Norm', part=' (`a = 0`)', extra='') + '\n' + \
        '\n\n'.join(lemma(*k, *res[k]) for k in A) + '\n\nend Kepler\n'
    outB = HEADER.format(imp='Hex6T1EntA', part=' (`a ≥ 1`) and their assembly',
                         extra='\n\n**`h6_sorted`**: all `35` cases.') + '\n' + \
        '\n\n'.join(lemma(*k, *res[k]) for k in B) + '\n\n' + sorted_lemma(res) + \
        '\n\nend Kepler\n\n#print axioms Kepler.h6_sorted\n'
    open(OUTA, 'w').write(outA)
    open(OUTB, 'w').write(outB)
    print('ok', len(res), 'entries;', 'alternatives:', sorted(set(v[1] for v in res.values())))


if __name__ == '__main__':
    main()
