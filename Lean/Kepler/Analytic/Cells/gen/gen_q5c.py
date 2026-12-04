#!/usr/bin/env python3
"""Generates Cells/GenQ5c.lean: (Q5), a non-quarter with exactly one small leaf, from QITNPEA1 i j 9063653052 A
(indices 594..617)."""
import sys, re
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from entrygen import E

idxs = list(range(594, 618))
assert all(E[i]['name'].startswith('QITNPEA1 ') for i in idxs)

# classes: name -> (box tokens, box term, low?, cf fact, sqrt fact, crit term (for kcount) or None)
Y1 = {
    'L': (('hm2', 'h02'), '⟨bx_lohm c1, bx_hi252 n1 L1⟩', True, 'L1'),
    'H': (('h02', 'hp2'), '⟨bx_lo252 H1, bx_hihp n1 c2⟩', False, 'H1'),
}
Y3 = {
    'I0l': (('hm2', 'h02'), '⟨bx_lohm hy3, bx_hi252 n3 L3⟩', True, 'L3', 'if_pos ⟨hy3, N3⟩', 1),
    'I0h': (('h02', 'hp2'), '⟨bx_lo252 H3, bx_hihp n3 N3⟩', False, 'H3', 'if_pos ⟨hy3, N3⟩', 1),
    'Ip': (('hp2', '8'), '⟨bx_lohp P3.le, bx_hi8 n3 hc.hi3⟩', False, '(ge252_of_gthp P3.le)',
           'if_neg (not_critY_of_gt P3)', 0),
}
Y4 = {
    'Im': (('4', 'hm2'), '⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩', True, '(lt252_of_lthm S4)',
           'if_neg (not_critY_of_lt S4)', 0),
    'I0l': (('hm2', 'h02'), '⟨bx_lohm T4, bx_hi252 n4 L4⟩', True, 'L4', 'if_pos ⟨T4, N4⟩', 1),
    'I0h': (('h02', 'hp2'), '⟨bx_lo252 H4, bx_hihp n4 N4⟩', False, 'H4', 'if_pos ⟨T4, N4⟩', 1),
    'Ip': (('hp2', '8'), '⟨bx_lohp P4.le, bx_hi8 n4 hc.hi4⟩', False, '(ge252_of_gthp P4.le)',
           'if_neg (not_critY_of_gt P4)', 0),
}

def find(c1, c3, c4):
    res = [i for i in idxs if E[i]['boxes'][0] == Y1[c1][0] and E[i]['boxes'][2] == Y3[c3][0]
           and E[i]['boxes'][3] == Y4[c4][0]]
    assert len(res) == 1, (c1, c3, c4, res)
    i = res[0]
    assert E[i]['boxes'][1] == ('4', 'hm2') and E[i]['boxes'][4] == ('4', 'hm2') and E[i]['boxes'][5] == ('4', 'hm2')
    return i

out = []
w = out.append
w('import Kepler.Analytic.Cells.GenSupport')
w('')
w('/-!')
w('# (Q5), a non-quarter with exactly one small leaf, from `QITNPEA1 i j 9063653052 A`')
w('')
w('Written by a script: the case split of the entries 594 to 617 over `y₁` (below or above `2.52`), `y₃ ∈ I₀`')
w('(critical, below or above `2.52`) or `I₊`, and `y₄ ∈ I₋, I₀` (below or above `2.52`) or `I₊`. The entry states')
w('`γ₄/k > ε` or `R² > 2`, with `k = 1 + [y₃ ∈ I₀] + [y₄ ∈ I₀]` the number of critical edges.')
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
w('/-- The entries `QITNPEA1 i j 9063653052 A split(…)`. -/')
w('structure EntriesQITNPEA1 : Prop where')
for i in idxs:
    w(f'  e{i} : Entry0{i}')
w('')
w('set_option maxHeartbeats 4000000 in')
w('/-- A 4-cell with the small leaf `(y₁, y₂, y₆)`, `y₃ ≥ 2h₋` and `y₅ < 2h₋` has `g > ε`. -/')
w('theorem q5c_core (hE : EntriesQITNPEA1) {y1 y2 y3 y4 y5 y6 : ℝ} (hc : Cell4 y1 y2 y3 y4 y5 y6)')
w('    (q2 : y2 < 2 * hm) (q6 : y6 < 2 * hm) (hy3 : 2 * hm ≤ y3) (q5 : y5 < 2 * hm) :')
w('    eps < g4 y1 y2 y3 y4 y5 y6 := by')
w('  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := cell4_nonneg hc')
for i in range(1, 7):
    w(f'  have s{i} := Real.sqrt_sq n{i}')
w('  have hR := hc.rad_lt')
w('  have c1 := hc.crit.1')
w('  have c2 := hc.crit.2')
w('  have heps : eps = 0.0057 := rfl')
w('  have lw2 := lt252_of_lthm q2')
w('  have lw5 := lt252_of_lthm q5')
w('  have lw6 := lt252_of_lthm q6')

def leaf(c1, c3, c4, ind):
    sp = ' ' * ind
    idx = find(c1, c3, c4)
    body = E[idx]['body']
    e8 = 'sqrt8) * (-((1 : ℝ) /' in body
    e8p = 'sqrt8) * ((1 : ℝ) / (((4 : ℝ) * Real.pi) + (((20 : ℝ) * Real.pi) * (-const1))))) * (-((1 : ℝ) /' in body
    assert e8 != e8p, idx
    low = {1: Y1[c1][2], 2: True, 3: Y3[c3][2], 4: Y4[c4][2], 5: True, 6: True}
    cfl = {1: Y1[c1][3], 2: 'lw2', 3: Y3[c3][3], 4: Y4[c4][3], 5: 'lw5', 6: 'lw6'}
    boxes = [Y1[c1][1], '⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩', Y3[c3][1], Y4[c4][1], '⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩',
             '⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩']
    K = 1 + Y3[c3][5] + Y4[c4][5]
    w(f'{sp}have H := hE.e{idx} (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) {" ".join(boxes)}')
    w(f'{sp}rcases H with H | H')
    lows = [i for i in range(1, 7) if low[i]]
    highs = [i for i in range(1, 7) if not low[i]]
    w(f'{sp}· simp only [{", ".join(["unit6"] + [f"s{i}" for i in lows])}] at H')
    w(f'{sp}  rw [{", ".join(f"← cf_low {cfl[i]}" for i in lows)}] at H')
    simps = (['e4'] if highs else []) + (['e8'] if e8 else ['e8p'])
    w(f'{sp}  simp only [{", ".join(simps)}] at H')
    kproof = (f'by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), {Y3[c3][4]}, {Y4[c4][4]}, '
              f'if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num')
    w(f'{sp}  rw [g4_eq_div (K := {K}) ({kproof})')
    w(f'{sp}    (betaY_zero_of_y3 hy3), gamma4_eq]')
    if highs:
        w(f'{sp}  rw [{", ".join(f"cf_high {cfl[i]}" for i in highs)}]')
    w(f'{sp}  linarith')
    w(f'{sp}· exact absurd H (rad_contra hR)')

def y4tree(c1, c3, ind):
    sp = ' ' * ind
    w(f'{sp}rcases lt_or_ge y4 (2 * hm) with S4 | T4')
    w(f'{sp}· -- y₄ ∈ I₋')
    leaf(c1, c3, 'Im', ind + 2)
    w(f'{sp}· rcases lt_or_ge (2 * hp) y4 with P4 | N4')
    w(f'{sp}  · -- y₄ ∈ I₊')
    leaf(c1, c3, 'Ip', ind + 4)
    w(f'{sp}  · rcases le_total y4 (2 * 1.26) with L4 | H4')
    w(f'{sp}    · -- y₄ ∈ I₀, below 2.52')
    leaf(c1, c3, 'I0l', ind + 6)
    w(f'{sp}    · -- y₄ ∈ I₀, above 2.52')
    leaf(c1, c3, 'I0h', ind + 6)

def y3tree(c1, ind):
    sp = ' ' * ind
    w(f'{sp}rcases lt_or_ge (2 * hp) y3 with P3 | N3')
    w(f'{sp}· -- y₃ ∈ I₊')
    y4tree(c1, 'Ip', ind + 2)
    w(f'{sp}· rcases le_total y3 (2 * 1.26) with L3 | H3')
    w(f'{sp}  · -- y₃ ∈ I₀, below 2.52')
    y4tree(c1, 'I0l', ind + 4)
    w(f'{sp}  · -- y₃ ∈ I₀, above 2.52')
    y4tree(c1, 'I0h', ind + 4)

w('  rcases le_total y1 (2 * 1.26) with L1 | H1')
w('  · -- y₁ below 2.52')
y3tree('L', 4)
w('  · -- y₁ above 2.52')
y3tree('H', 4)
w('')
w('end Cells')
w('')
w('end Kepler')
open('/home/lukas_lean/Desktop/Hales/Lean/Kepler/Analytic/Cells/GenQ5c.lean', 'w').write('\n'.join(out) + '\n')
print('lines', len(out))
