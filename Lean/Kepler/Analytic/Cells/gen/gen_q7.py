#!/usr/bin/env python3
"""Generates Cells/GenQ7.lean: (Q7) for a 4-cell with y2 < 2h-, from ZTGIJCF4 i3 i4 i5 i6 1821661595 (645..806)."""
import sys, itertools
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from entrygen import E

idxs = sorted(i for i in E if E[i]['name'].startswith('ZTGIJCF4'))
assert len(idxs) == 162

Y1 = {'L': (('hm2', 'h02'), '⟨bx_lohm c1, bx_hi252 n1 L1⟩', True, 'L1'),
      'H': (('h02', 'hp2'), '⟨bx_lo252 H1, bx_hihp n1 c2⟩', False, 'H1')}

def ycls(j, c):
    if c == 'S':
        return (('4', 'hm2'), f'⟨bx_lo4 hc.lo{j}, bx_hihm n{j} S{j}⟩', True, f'(lt252_of_lthm S{j})', 'false', f'S{j}')
    if c == 'Ml':
        return (('hm2', 'h02'), f'⟨bx_lohm T{j}, bx_hi252 n{j} L{j}⟩', True, f'L{j}', 'true', f'T{j}')
    if c == 'Mh':
        return (('h02', '8'), f'⟨bx_lo252 H{j}, bx_hi8 n{j} hc.hi{j}⟩', False, f'H{j}', 'true', f'T{j}')

def find(c1, cs):
    res = [i for i in idxs if E[i]['boxes'][0] == Y1[c1][0] and E[i]['boxes'][1] == ('4', 'hm2')
           and all(E[i]['boxes'][j - 1] == ycls(j, cs[j - 3])[0] for j in range(3, 7))]
    assert len(res) == 1, (c1, cs, res)
    return res[0]

out = []
w = out.append
w('import Kepler.Analytic.Cells.ZTSupport')
w('')
w('/-!')
w('# (Q7) for a 4-cell with `y₂ < 2h₋`, from `ZTGIJCF4 i₃ i₄ i₅ i₆ 1821661595`')
w('')
w('Written by a script: the case split of the entries 645 to 806 over `y₁` (below or above `2.52`) and')
w('`y₃, …, y₆` (below `2h₋`, in `[2h₋, 2.52]`, above `2.52`). The entry states `γ₄/w - 0.005 m > a₅ + b₅ α` or')
w('`R² > 2`, and `g ≥ γ₄/w - 0.005 m` (`g4_ge_zt`).')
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
w('/-- The entries `ZTGIJCF4 i₃ i₄ i₅ i₆ 1821661595 split(…)`. -/')
w('structure EntriesZT : Prop where')
for i in idxs:
    w(f'  e{i} : Entry0{i}')
w('')
w('set_option maxHeartbeats 8000000 in')
w('/-- (Q7) for a 4-cell with `y₂ < 2h₋`. -/')
w('theorem q7_core (hZ : EntriesZT) (hG : EntriesGLF) {y1 y2 y3 y4 y5 y6 : ℝ} (hc : Cell4 y1 y2 y3 y4 y5 y6)')
w('    (q2 : y2 < 2 * hm) : a5 + b5 * dih1 y1 y2 y3 y4 y5 y6 < g4 y1 y2 y3 y4 y5 y6 := by')
w('  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := cell4_nonneg hc')
for i in range(1, 7):
    w(f'  have s{i} := Real.sqrt_sq n{i}')
w('  have hR := hc.rad_lt')
w('  have c1 := hc.crit.1')
w('  have c2 := hc.crit.2')
w('  have lw2 := lt252_of_lthm q2')
w('  rw [show a5 = 0.0560305 from rfl, show b5 = -0.0445813 from rfl]')
w('  unfold dih1')

def leaf(c1, cs, ind):
    sp = ' ' * ind
    idx = find(c1, cs)
    body = E[idx]['body']
    e8 = 'sqrt8) * (-((1 : ℝ) /' in body
    e8p = 'sqrt8) * ((1 : ℝ) / (((4 : ℝ) * Real.pi) + (((20 : ℝ) * Real.pi) * (-const1))))) * (-((1 : ℝ) /' in body
    assert e8 != e8p, idx
    cl = {j: ycls(j, cs[j - 3]) for j in range(3, 7)}
    low = {1: Y1[c1][2], 2: True}
    cfl = {1: Y1[c1][3], 2: 'lw2'}
    boxes = [Y1[c1][1], '⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩']
    for j in range(3, 7):
        low[j] = cl[j][2]
        cfl[j] = cl[j][3]
        boxes.append(cl[j][1])
    lows = [i for i in range(1, 7) if low[i]]
    highs = [i for i in range(1, 7) if not low[i]]
    w(f'{sp}have H := hZ.e{idx} (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) {" ".join(boxes)}')
    bools = ' '.join(cl[j][4] for j in range(3, 7))
    hs = ' '.join(cl[j][5] for j in range(3, 7))
    w(f'{sp}have hb := g4_ge_zt hG hc q2 {bools} {hs}')
    w(f'{sp}norm_num [bI, mI] at hb')
    w(f'{sp}rw [gamma4_eq] at hb')
    if highs:
        w(f'{sp}rw [{", ".join(f"cf_high {cfl[i]}" for i in highs)}] at hb')
    w(f'{sp}rcases H with H | H')
    w(f'{sp}· simp only [{", ".join(["unit6"] + [f"s{i}" for i in lows])}] at H')
    w(f'{sp}  rw [{", ".join(f"← cf_low {cfl[i]}" for i in lows)}] at H')
    simps = (['e4'] if highs else []) + (['e8'] if e8 else ['e8p'])
    w(f'{sp}  simp only [{", ".join(simps)}] at H')
    w(f'{sp}  linarith')
    w(f'{sp}· exact absurd H (rad_contra hR)')

def tree(c1, prefix, ind):
    sp = ' ' * ind
    k = len(prefix)
    if k == 4:
        leaf(c1, prefix, ind)
        return
    j = 3 + k
    w(f'{sp}rcases lt_or_ge y{j} (2 * hm) with S{j} | T{j}')
    w(f'{sp}· -- y{j} < 2h₋')
    tree(c1, prefix + ['S'], ind + 2)
    w(f'{sp}· rcases le_total y{j} (2 * 1.26) with L{j} | H{j}')
    w(f'{sp}  · -- y{j} ∈ [2h₋, 2.52]')
    tree(c1, prefix + ['Ml'], ind + 4)
    w(f'{sp}  · -- y{j} > 2.52')
    tree(c1, prefix + ['Mh'], ind + 4)

w('  rcases le_total y1 (2 * 1.26) with L1 | H1')
w('  · -- y₁ below 2.52')
tree('L', [], 4)
w('  · -- y₁ above 2.52')
tree('H', [], 4)
w('')
w('end Cells')
w('')
w('end Kepler')
open('/home/lukas_lean/Desktop/Hales/Lean/Kepler/Analytic/Cells/GenQ7.lean', 'w').write('\n'.join(out) + '\n')
print('lines', len(out))
