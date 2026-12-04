#!/usr/bin/env python3
"""Generates Cells/GenGLF.lean: `γ₄ > 0` for every non-quarter (equation `qxpos`) from GLFVCVK4 2477216213
split(0/64)..split(63/64) (indices 248..311)."""
import sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from entrygen import E, pattern, box_args

idxs = [i for i in range(248, 312)]
assert all(E[i]['name'].startswith('GLFVCVK4 2477216213 split(') for i in idxs), [E[i]['name'] for i in idxs]
split = [1, 2, 3, 4, 5, 6]
pat = {pattern(i, split): i for i in idxs}
assert len(pat) == 64

hyp = dict(
    n={i: f'n{i}' for i in range(1, 7)},
    lo2={i: f'a{i}' for i in range(2, 7)},
    lohm={1: 'c1'},
    H={i: f'H{i}' for i in range(1, 7)},
    L={i: f'L{i}' for i in range(1, 7)},
    hi8fn={i: 'bx_hi8' for i in range(1, 7)},
    hi8={i: f'u{i}' for i in range(2, 7)},
    hihp={1: 'c2'},
)

out = []
w = out.append
w('import Kepler.Analytic.Cells.GenSupport')
w('')
w('/-!')
w('# `γ₄ > 0` for the non-quarters (equation `qxpos` of Section 5.7), from `GLFVCVK4 2477216213`')
w('')
w('Written by a script (the case split over the 64 cutoff patterns of the entries 248 to 311: each `yᵢ` below or')
w('above `2 h₀ = 2.52`, where `L(yᵢ/2)` becomes `0`).')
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
w('/-- The entries `GLFVCVK4 2477216213 split(i/64)`. -/')
w('structure EntriesGLF : Prop where')
for i in idxs:
    w(f'  e{i} : Entry0{i}')
w('')
w('set_option maxHeartbeats 4000000 in')
w('/-- **`γ₄ > 0` for every non-quarter** (from `GLFVCVK4 2477216213`: `γ₄ > 0`, or `R² > 2`, or all edges other')
w('than the spine are `< 2 + (h₊ - h₋)`, which makes the cell a quarter). -/')
w('theorem gamma4_pos_of_nonquarter (hG : EntriesGLF) {y1 y2 y3 y4 y5 y6 : ℝ} (hc : Cell4 y1 y2 y3 y4 y5 y6)')
w('    (hq : ¬ Quarter y2 y3 y4 y5 y6) : 0 < gamma4 y1 y2 y3 y4 y5 y6 := by')
w('  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := cell4_nonneg hc')
w('  obtain ⟨⟨c1, c2⟩, a2, u2, a3, u3, a4, u4, a5, u5, a6, u6, -, hR, -, -⟩ := hc')
w('  have s1 := Real.sqrt_sq n1')
w('  have s2 := Real.sqrt_sq n2')
w('  have s3 := Real.sqrt_sq n3')
w('  have s4 := Real.sqrt_sq n4')
w('  have s5 := Real.sqrt_sq n5')
w('  have s6 := Real.sqrt_sq n6')
w('  rw [gamma4_eq]')

def leaf(p, ind):
    idx = pat[p]
    low = [split[k] for k in range(len(split)) if p[k] == 'L']
    high = [split[k] for k in range(len(split)) if p[k] == 'H']
    sp = ' ' * ind
    w(f'{sp}have H := hG.e{idx} (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) {box_args(idx, hyp)}')
    w(f'{sp}rcases H with H | H | H')
    w(f'{sp}· simp only [{", ".join(["unit6"] + [f"s{i}" for i in low])}] at H')
    if low:
        w(f'{sp}  rw [{", ".join(f"← cf_low L{i}" for i in low)}] at H')
    w(f'{sp}  simp only [{"e4, e8" if high else "e8"}] at H')
    if high:
        w(f'{sp}  rw [{", ".join(f"cf_high H{i}" for i in high)}]')
    w(f'{sp}  linarith')
    w(f'{sp}· exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq')
    w(f'{sp}· exact absurd H (rad_contra hR)')

def tree(prefix, ind):
    k = len(prefix)
    if k == len(split):
        leaf(prefix, ind)
        return
    v = split[k]
    sp = ' ' * ind
    w(f'{sp}rcases le_total y{v} (2 * 1.26) with L{v} | H{v}')
    w(f'{sp}· ')
    # place the subtree with the bullet
    out[-1] = out[-1].rstrip()
    sub_start = len(out)
    tree(prefix + 'L', ind + 2)
    # merge bullet with first line of subtree
    first = out[sub_start].lstrip()
    out[sub_start - 1] = f'{sp}· {first}'
    del out[sub_start]
    w(f'{sp}· ')
    out[-1] = out[-1].rstrip()
    sub_start = len(out)
    tree(prefix + 'H', ind + 2)
    first = out[sub_start].lstrip()
    out[sub_start - 1] = f'{sp}· {first}'
    del out[sub_start]

tree('', 2)
w('')
w('end Cells')
w('')
w('end Kepler')
open('/home/lukas_lean/Desktop/Hales/Lean/Kepler/Analytic/Cells/GenGLF.lean', 'w').write('\n'.join(out) + '\n')
print('lines', len(out))
