import Kepler.Analytic.Local.P5NE
import Kepler.Analytic.Local.P5G01

/-!
# `P5TwoR2` (Section 7, two non-adjacent straight vertices)

Let `v` be a minimizer in the normal form `P5TN` (`v 0 = α v 4 + β v 1`, `v 2 = γ v 1 + δ v 3`) with all diagonals
`> 3.01`. By the edge lemmas of `Local/P5NE.lean` the four standard edges have length `2`. By the position of the
distinguished edge (the edge `n` with `(n + m) % 5 = 0`):

* `v 3 v 4` (`p5n_case2`): `P5NGeoD02` gives `|v 0 - v 2| ≤ |v 3 - v 4| ≤ 3.01`, a contradiction;
* `v 0 v 1` (`p5n_case0`) and `v 2 v 3` (`p5n_case3`): `P5NGeo01'` (`Local/P5G01.lean`, with `|v 0| = 2` or `|v 0 - v 1| = 2` from
  `p5n_Sbig0`), `P5NGeo23`;
* `v 1 v 2`, `v 4 v 0`: the reflection about `v 1` (`p5nRf`) reduces them to `v 0 v 1`, `v 2 v 3`.

So such a minimizer does not exist: **`p5n_R2`**: `P5TwoR2` from entry `4828966562` and the three geometric facts
`P5NGeoD02`, `P5NGeo01'`, `P5NGeo23` (`Local/P5NGeo.lean`, `Local/P5G01.lean`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

theorem p5n_std (m n : ℕ) (h : (n + m) % 5 ≠ 0) : hiS m n ≤ 2 * h0 := by
  unfold hiS hiP5; rw [if_neg h]

section
variable {m : ℕ} {v : ℕ → R3}

/-- **The distinguished edge `v 3 v 4`.** -/
theorem p5n_case2 (h087 : Ineq.Entry0087) (GD : P5NGeoD02) {α β γ δ : ℝ} (h : P5TN m v α β γ δ)
    (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5)
    (g02 : 3.01 < dist (v 0) (v 2)) (g03 : 3.01 < dist (v 0) (v 3)) (g24 : 3.01 < dist (v 2) (v 4))
    (hm : m % 5 = 2) : False := by
  have s0 := p5n_std m 0 (by omega)
  have s1 := p5n_std m 1 (by omega)
  have e01 := p5n_E01 h087 h hmin g02 g03 g24 s0
  have e12 := p5n_E12 h087 h hmin g02 g03 g24 s1
  have e40 := p5n_E40s h087 h hmin g02 g03 g24 s0
  have e23 := p5n_E23s h087 h hmin g02 g03 g24 s1
  have hd := GD m v α β γ δ h e01 e40 e12 e23
  have := (h.edge 3).2
  linarith

/-- **The distinguished edge `v 0 v 1`.** -/
theorem p5n_case0 (h087 : Ineq.Entry0087) (G01 : P5NGeo01') {α β γ δ : ℝ} (h : P5TN m v α β γ δ)
    (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5)
    (g02 : 3.01 < dist (v 0) (v 2)) (g03 : 3.01 < dist (v 0) (v 3)) (g24 : 3.01 < dist (v 2) (v 4))
    (hm : m % 5 = 0) : False := by
  have s1 := p5n_std m 1 (by omega)
  have s3 := p5n_std m 3 (by omega)
  have s4 := p5n_std m 4 (by omega)
  have e12 := p5n_E12 h087 h hmin g02 g03 g24 s1
  have e34 := p5n_E34 h087 h hmin g03 s3
  have e23 := p5n_E23s h087 h hmin g02 g03 g24 s1
  have e40 := p5n_E40l h087 h hmin g02 g03 g24 s4 e34
  -- `|v 0| = 2`, or `|v 0| > 2` and then both edges at `v 0` are `2` (`p5n_Sbig0`)
  have hd : ‖v 0‖ = 2 ∨ dist (v 0) (v 1) = 2 := by
    rcases (h.mem.2.1 0).1.lt_or_eq with hN | hN
    · exact Or.inr (p5n_Sbig0 h hmin g02 g03 hN).2
    · exact Or.inl hN.symm
  exact G01 m v α β γ δ h hd e12 e23 e34 e40 g02 g03 g24

/-- **The distinguished edge `v 2 v 3`.** -/
theorem p5n_case3 (h087 : Ineq.Entry0087) (G23 : P5NGeo23) {α β γ δ : ℝ} (h : P5TN m v α β γ δ)
    (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5)
    (g02 : 3.01 < dist (v 0) (v 2)) (g03 : 3.01 < dist (v 0) (v 3)) (g24 : 3.01 < dist (v 2) (v 4))
    (hm : m % 5 = 3) : False := by
  have s0 := p5n_std m 0 (by omega)
  have s1 := p5n_std m 1 (by omega)
  have s3 := p5n_std m 3 (by omega)
  have e01 := p5n_E01 h087 h hmin g02 g03 g24 s0
  have e12 := p5n_E12 h087 h hmin g02 g03 g24 s1
  have e34 := p5n_E34 h087 h hmin g03 s3
  have e40 := p5n_E40s h087 h hmin g02 g03 g24 s0
  exact G23 m v α β γ δ h e01 e12 e34 e40 g02 g03 g24

end

/-- **`P5TwoR2`**: a minimizer in the non-adjacent normal form with all diagonals `> 3.01` does not exist. -/
theorem p5n_R2 (h087 : Ineq.Entry0087) (GD : P5NGeoD02) (G01 : P5NGeo01') (G23 : P5NGeo23) : P5TwoR2 := by
  intro m v α β γ δ h hmin g02 g03 g24
  exfalso
  have hT := p5n_refl_TN h
  have hm' := p5n_refl_min h.mem hmin
  have r02 : 3.01 < dist (p5nRf v 0) (p5nRf v 2) := by rw [p5nRf_0, p5nRf_2, pr5_dist, dist_comm]; exact g02
  have r03 : 3.01 < dist (p5nRf v 0) (p5nRf v 3) := by rw [p5nRf_0, p5nRf_3, pr5_dist]; exact g24
  have r24 : 3.01 < dist (p5nRf v 2) (p5nRf v 4) := by rw [p5nRf_2, p5nRf_4, pr5_dist]; exact g03
  rcases (show m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 by omega) with hm | hm | hm | hm | hm
  · exact p5n_case0 h087 G01 h hmin g02 g03 g24 hm
  · exact p5n_case3 h087 G23 hT hm' r02 r03 r24 (by omega)
  · exact p5n_case2 h087 GD h hmin g02 g03 g24 hm
  · exact p5n_case3 h087 G23 h hmin g02 g03 g24 hm
  · exact p5n_case0 h087 G01 hT hm' r02 r03 r24 (by omega)

end Kepler

#print axioms Kepler.p5n_R2
