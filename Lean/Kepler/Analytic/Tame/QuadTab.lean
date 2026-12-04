import Kepler.Analytic.Tame.Arctan
import Kepler.Analytic.Tame.Nodes
import Kepler.Analytic.Local.TriTau
import Kepler.Analytic.Geom.Slice

/-!
# Lemma `quadtab` (Section 8)

The two inequalities `τ(F) + 0.7573 ∠ > 1.433` and `τ(F) - 0.453 ∠ > -0.777` at a corner of a quadrilateral `F`
with standard edges and diagonals `≥ 2h0` (`Kepler.QuadTab`), as in the text.

* `quad_first_core`, `quad_second_core`: the inequalities for the two simplices into which a diagonal cuts `F`,
  in terms of their squared edge lengths (the proof of the text, case by case, with the entries of (C1) and the
  arc tangent criterion of `Tame/Arctan.lean`).
* `quadTab`: the inequalities for the quadrilateral: cut along the diagonal opposite to the corner (first
  inequality) or through it (second inequality), `τ` is additive (`tauP_split`), the angle at the corner is the
  dihedral angle of the simplex, resp. the sum of two (`ConvPoly.phi_diff`).
-/

namespace Kepler

open Real

/-! ## Symmetries of the list functions -/

theorem delta4_swap (a1 a2 a3 a4 a5 a6 : ℝ) :
    Ineq.delta_x4 a1 a3 a2 a4 a6 a5 = Ineq.delta_x4 a1 a2 a3 a4 a5 a6 := by unfold Ineq.delta_x4; ring

theorem delta_swap (a1 a2 a3 a4 a5 a6 : ℝ) :
    Ineq.delta_x a1 a3 a2 a4 a6 a5 = Ineq.delta_x a1 a2 a3 a4 a5 a6 := by unfold Ineq.delta_x; ring

theorem dihatn_swap (a1 a2 a3 a4 a5 a6 : ℝ) :
    Ineq.dihatn_x a1 a3 a2 a4 a6 a5 = Ineq.dihatn_x a1 a2 a3 a4 a5 a6 := by
  unfold Ineq.dihatn_x; rw [delta4_swap, delta_swap]

theorem tauTri_swapT (y : SX) : tauTri ⟨y.x1, y.x3, y.x2, y.x4, y.x6, y.x5⟩ = tauTri y := by
  unfold tauTri Ineq.rhazimatn_x Ineq.rhazim2atn_x Ineq.rhazim3atn_x
  simp only
  rw [dihatn_swap y.x1 y.x2 y.x3, dihatn_swap y.x3 y.x1 y.x2, dihatn_swap y.x2 y.x3 y.x1]
  ring

theorem dihSX_swapT (y : SX) : dihSX ⟨y.x1, y.x3, y.x2, y.x4, y.x6, y.x5⟩ = dihSX y := by
  unfold dihSX; exact dihatn_swap _ _ _ _ _ _

theorem sx_swap (a b c : R3) : sx a c b =
    ⟨(sx a b c).x1, (sx a b c).x3, (sx a b c).x2, (sx a b c).x4, (sx a b c).x6, (sx a b c).x5⟩ := by
  simp only [sx, norm_sub_rev b c]

theorem tauTri_swap (a b c : R3) : tauTri (sx a c b) = tauTri (sx a b c) := by
  rw [sx_swap]; exact tauTri_swapT _

theorem dihSX_swap (a b c : R3) : dihSX (sx a c b) = dihSX (sx a b c) := by
  rw [sx_swap]; exact dihSX_swapT _

/-! ## The first inequality -/

/-- A box `[lo, hi]` stated with `lo ≤ t ∧ t ≤ hi`. -/
local macro "bx" : tactic => `(tactic| (constructor <;> norm_num <;> linarith))

set_option maxHeartbeats 1000000 in
/-- The first inequality for the simplices `S = (a1, a2, a4; d, e14, e12)` and `S' = (a3, a2, a4; d, e34, e23)`
(the vertices `w1, w2, w4` and `w3, w2, w4`; `d = |w2 - w4|²`). -/
theorem quad_first_core (h120 : Ineq.Entry0120) (h116 : Ineq.Entry0116) (h011 : Ineq.Entry0011)
    (h042 : Ineq.Entry0042) (h199 : Ineq.Entry0199) (h226 : Ineq.Entry0226) (h096 : Ineq.Entry0096)
    (h054 : Ineq.Entry0054) {a1 a2 a3 a4 d e12 e14 e23 e34 : ℝ}
    (b1 : 4 ≤ a1 ∧ a1 ≤ 6.3504) (b2 : 4 ≤ a2 ∧ a2 ≤ 6.3504) (b3 : 4 ≤ a3 ∧ a3 ≤ 6.3504) (b4 : 4 ≤ a4 ∧ a4 ≤ 6.3504)
    (c12 : 4 ≤ e12 ∧ e12 ≤ 6.3504) (c14 : 4 ≤ e14 ∧ e14 ≤ 6.3504) (c23 : 4 ≤ e23 ∧ e23 ≤ 6.3504)
    (c34 : 4 ≤ e34 ∧ e34 ≤ 6.3504) (hd : 6.3504 ≤ d ∧ d ≤ 25.4016)
    (hΔ : 0 < Ineq.delta_x a1 a2 a4 d e14 e12)
    (hτ : 0.206 ≤ tauTri ⟨a1, a2, a4, d, e14, e12⟩ + tauTri ⟨a3, a2, a4, d, e34, e23⟩) :
    1.433 < tauTri ⟨a1, a2, a4, d, e14, e12⟩ + tauTri ⟨a3, a2, a4, d, e34, e23⟩ +
      0.7573 * dihSX ⟨a1, a2, a4, d, e14, e12⟩ := by
  have hT : ∀ {y1 y2 y3 y4 y5 y6 : ℝ}, tauTri ⟨y1, y2, y3, y4, y5, y6⟩ = Ineq.rhazimatn_x y1 y2 y3 y4 y5 y6 +
      Ineq.rhazim2atn_x y1 y2 y3 y4 y5 y6 + Ineq.rhazim3atn_x y1 y2 y3 y4 y5 y6 - (π + Ineq.const1 * π) :=
    fun {_ _ _ _ _ _} => rfl
  rw [show dihSX ⟨a1, a2, a4, d, e14, e12⟩ = Ineq.dihatn_x a1 a2 a4 d e14 e12 from rfl, hT, hT]
  rw [hT, hT] at hτ
  by_cases hα1 : 1.621 ≤ Ineq.dihatn_x a1 a2 a4 d e14 e12
  · linarith
  push Not at hα1
  have hπ := Real.pi_gt_d20
  have hc := arctan_sqrt_396
  -- if `Δ₄(S) < 0` then `4 x₁ Δ ≥ 396.09 Δ₄²`
  have hP : Ineq.delta_x4 a1 a2 a4 d e14 e12 < 0 →
      ¬ (4 * Ineq.x1_delta_x a1 a2 a4 d e14 e12 < 396.09 * Ineq.delta4_squared_x a1 a2 a4 d e14 e12) := by
    intro h4 hb
    have := pi_sub_dihatn_lt_arctan_sqrt (by linarith) hΔ h4 hb
    linarith
  rcases le_or_gt (3.36 ^ 2) d with hd1 | hd1
  · -- `d ≥ 3.36`
    have e1 := h120 a1 a2 a4 d e14 e12 (by bx) (by bx) (by bx) (by bx) (by bx) (by bx)
    have e2 := h116 a1 a2 a4 d e14 e12 (by bx) (by bx) (by bx) (by bx) (by bx) (by bx)
    rcases e2 with e2 | e2
    · exact absurd (by linarith) (hP e1)
    · linarith
  rcases le_or_gt d (3.01 ^ 2) with hd2 | hd2
  · -- `d ≤ 3.01`: the entries `1611600345x`, `2608321088x`, in the order `|w2| ≥ |w4|` or exchanged
    rcases le_total a4 a2 with h24 | h24
    · have s24 : √a4 ≤ √a2 := Real.sqrt_le_sqrt h24
      have e1 := h011 a3 a2 a4 d e34 e23 (by bx) (by bx) (by bx) (by bx) (by bx) (by bx)
      have e2 := h042 a1 a2 a4 d e14 e12 (by bx) (by bx) (by bx) (by bx) (by bx) (by bx)
      simp only [Ineq.unit6, Ineq.sqrt_x2, Ineq.sqrt_x3] at e1 e2
      rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 | e2 <;> linarith
    · have s24 : √a2 ≤ √a4 := Real.sqrt_le_sqrt h24
      have e1 := h011 a3 a4 a2 d e23 e34 (by bx) (by bx) (by bx) (by bx) (by bx) (by bx)
      have e2 := h042 a1 a4 a2 d e12 e14 (by bx) (by bx) (by bx) (by bx) (by bx) (by bx)
      simp only [Ineq.unit6, Ineq.sqrt_x2, Ineq.sqrt_x3] at e1 e2
      have q1 := tauTri_swapT ⟨a3, a2, a4, d, e34, e23⟩
      have q2 := tauTri_swapT ⟨a1, a2, a4, d, e14, e12⟩
      simp only at q1 q2
      rw [hT, hT] at q1 q2
      have q3 := dihatn_swap a1 a2 a4 d e14 e12
      rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 | e2 <;> linarith
  · -- `3.01 ≤ d ≤ 3.36`
    rcases le_or_gt (Ineq.delta_234_x 6.3504 4 4 a1 a2 a4 d e14 e12) 98 with hD | hD
    · have e1 := h199 a1 a2 a4 d e14 e12 (by bx) (by bx) (by bx) (by bx) (by bx) (by bx)
      have e2 := h226 a1 a2 a4 d e14 e12 (by bx) (by bx) (by bx) (by bx) (by bx) (by bx)
      simp only [Ineq.unit6] at e1 e2
      have hD' : Ineq.delta_234_x (2 * 1.26 * 2 * 1.26) 4 4 a1 a2 a4 d e14 e12 ≤ 98 := by
        rw [show (2 * 1.26 * 2 * 1.26 : ℝ) = 6.3504 by norm_num]; exact hD
      rcases e1 with e1 | e1
      · linarith
      rcases e2 with e2 | e2
      · exact absurd (by linarith) (hP e1)
      · linarith
    · have hD' : 98 < Ineq.delta_234_x (2 * 1.26 * 2 * 1.26) 4 4 a1 a2 a4 d e14 e12 := by
        rw [show (2 * 1.26 * 2 * 1.26 : ℝ) = 6.3504 by norm_num]; exact hD
      have hD'' : 98 < Ineq.delta_234_x (2 * 1.26 * 2 * 1.26) 4 4 a3 a2 a4 d e34 e23 := by
        unfold Ineq.delta_234_x at hD' ⊢; exact hD'
      have e1 := h096 a3 a2 a4 d e34 e23 (by bx) (by bx) (by bx) (by bx) (by bx) (by bx)
      have e2 := h054 a1 a2 a4 d e14 e12 (by bx) (by bx) (by bx) (by bx) (by bx) (by bx)
      simp only [Ineq.unit6] at e1 e2
      rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> linarith


/-! ## The second inequality -/

/-- The facts about one of the two simplices (angle `α` at the corner, weight `τ`) in the case `e ≥ 3.01`. -/
def SFacts (α τ : ℝ) : Prop :=
  α < 1.41 ∧ (1.11 < α → 0.2505 < τ) ∧ (1.04 < α → 0.21 < τ) ∧ (0.945 < α → 0.155 < τ) ∧
    (1.205 < α → 0.316 < τ) ∧ (0.74 < α → -0.026 < τ)

theorem quad_arith_le {αa αb τa τb : ℝ} (fa : SFacts αa τa) (fb : SFacts αb τb) (hab : αa ≤ αb)
    (h : 2.15 < αa + αb) : -0.777 < τa + τb - 0.453 * (αa + αb) := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := fa
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := fb
  by_cases c1 : 1.11 < αa
  · linarith [a1 c1, b1 (by linarith)]
  push Not at c1
  have tb := b2 (by linarith)
  by_cases c2 : 0.945 < αa
  · linarith [a3 c2]
  push Not at c2
  have tb' := b4 (by linarith)
  by_cases c3 : 0.74 < αa
  · linarith [a5 c3]
  push Not at c3
  linarith

theorem quad_arith {αa αb τa τb : ℝ} (fa : SFacts αa τa) (fb : SFacts αb τb) (h : 2.15 < αa + αb) :
    -0.777 < τa + τb - 0.453 * (αa + αb) := by
  rcases le_total αa αb with hab | hab
  · exact quad_arith_le fa fb hab h
  · have := quad_arith_le fb fa hab (by linarith)
    linarith

set_option maxHeartbeats 1000000 in
/-- The facts `SFacts` for a simplex `(a1, a2, a3; x4, e, x6)` with the diagonal `e = |w1 - w3|²` in `[3.01, 3.9]`
(entries `3253650737`, `6723997360`, `1968758929`, `6404645741`, `2513405547`, `8293089898`). -/
theorem quad_sfacts (h049 : Ineq.Entry0049) (h128 : Ineq.Entry0128) (h025 : Ineq.Entry0025)
    (h123 : Ineq.Entry0123) (h038 : Ineq.Entry0038) (h197 : Ineq.Entry0197) {a1 a2 a3 x4 e x6 : ℝ}
    (b1 : 4 ≤ a1 ∧ a1 ≤ 6.3504) (b2 : 4 ≤ a2 ∧ a2 ≤ 6.3504) (b3 : 4 ≤ a3 ∧ a3 ≤ 6.3504)
    (b4 : 4 ≤ x4 ∧ x4 ≤ 6.3504) (b6 : 4 ≤ x6 ∧ x6 ≤ 6.3504) (he : 3.01 ^ 2 ≤ e ∧ e ≤ 3.9 ^ 2)
    (hΔ : 0 < Ineq.delta_x a1 a2 a3 x4 e x6) (hD4 : 0 < Ineq.delta_x4 a1 a2 a3 x4 e x6) :
    SFacts (Ineq.dihatn_x a1 a2 a3 x4 e x6) (tauTri ⟨a1, a2, a3, x4, e, x6⟩) := by
  have hx1 : 0 < a1 := by linarith
  have crit : ∀ {b c : ℝ}, arctan √b < c →
      (4 * Ineq.x1_delta_x a1 a2 a3 x4 e x6 < b * Ineq.delta4_squared_x a1 a2 a3 x4 e x6) →
      Ineq.dihatn_x a1 a2 a3 x4 e x6 < c := fun hc hb => (dihatn_lt_arctan_sqrt hx1 hΔ hD4 hb).trans hc
  have hT : tauTri ⟨a1, a2, a3, x4, e, x6⟩ = Ineq.rhazimatn_x a1 a2 a3 x4 e x6 +
      Ineq.rhazim2atn_x a1 a2 a3 x4 e x6 + Ineq.rhazim3atn_x a1 a2 a3 x4 e x6 - (π + Ineq.const1 * π) := rfl
  rw [hT]
  have e49 := h049 a1 a2 a3 x4 e x6 (by bx) (by bx) (by bx) (by bx) (by bx) (by bx)
  have e128 := h128 a1 a2 a3 x4 e x6 (by bx) (by bx) (by bx) (by bx) (by bx) (by bx)
  have e025 := h025 a1 a2 a3 x4 e x6 (by bx) (by bx) (by bx) (by bx) (by bx) (by bx)
  have e123 := h123 a1 a2 a3 x4 e x6 (by bx) (by bx) (by bx) (by bx) (by bx) (by bx)
  have e038 := h038 a1 a2 a3 x4 e x6 (by bx) (by bx) (by bx) (by bx) (by bx) (by bx)
  have e197 := h197 a1 a2 a3 x4 e x6 (by bx) (by bx) (by bx) (by bx) (by bx) (by bx)
  simp only [Ineq.unit6] at e49 e128 e025 e123 e038 e197
  refine ⟨crit arctan_sqrt_38 (by linarith), fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases e128 with e | e
    · exact absurd (crit arctan_sqrt_405 (by linarith)) (by linarith)
    · linarith
  · rcases e025 with e | e
    · exact absurd (crit arctan_sqrt_29 (by linarith)) (by linarith)
    · linarith
  · rcases e123 with e | e
    · exact absurd (crit arctan_sqrt_1914 (by linarith)) (by linarith)
    · linarith
  · rcases e038 with e | e
    · exact absurd (crit arctan_sqrt_68158 (by linarith)) (by linarith)
    · linarith
  · rcases e197 with e | e
    · exact absurd (crit arctan_sqrt_0833 (by linarith)) (by linarith)
    · linarith

set_option maxHeartbeats 1000000 in
/-- The second inequality for the simplices `S_a = (a1, a2, a3; e23, e, e12)` and `S_b = (a1, a4, a3; e34, e, e14)`
(the vertices `w1, w2, w3` and `w1, w4, w3`; `e = |w1 - w3|²`). -/
theorem quad_second_core (h062 : Ineq.Entry0062) (h334 : Ineq.Entry0334) (h202 : Ineq.Entry0202)
    (h049 : Ineq.Entry0049) (h128 : Ineq.Entry0128) (h025 : Ineq.Entry0025) (h123 : Ineq.Entry0123)
    (h038 : Ineq.Entry0038) (h197 : Ineq.Entry0197) {a1 a2 a3 a4 e e12 e14 e23 e34 : ℝ}
    (b1 : 4 ≤ a1 ∧ a1 ≤ 6.3504) (b2 : 4 ≤ a2 ∧ a2 ≤ 6.3504) (b3 : 4 ≤ a3 ∧ a3 ≤ 6.3504) (b4 : 4 ≤ a4 ∧ a4 ≤ 6.3504)
    (c12 : 4 ≤ e12 ∧ e12 ≤ 6.3504) (c14 : 4 ≤ e14 ∧ e14 ≤ 6.3504) (c23 : 4 ≤ e23 ∧ e23 ≤ 6.3504)
    (c34 : 4 ≤ e34 ∧ e34 ≤ 6.3504) (he : 6.3504 ≤ e ∧ e ≤ 25.4016)
    (hΔa : 0 < Ineq.delta_x a1 a2 a3 e23 e e12) (hΔb : 0 < Ineq.delta_x a1 a4 a3 e34 e e14)
    (hτ : 0.206 ≤ tauTri ⟨a1, a2, a3, e23, e, e12⟩ + tauTri ⟨a1, a4, a3, e34, e, e14⟩) :
    -0.777 < tauTri ⟨a1, a2, a3, e23, e, e12⟩ + tauTri ⟨a1, a4, a3, e34, e, e14⟩ -
      0.453 * (dihSX ⟨a1, a2, a3, e23, e, e12⟩ + dihSX ⟨a1, a4, a3, e34, e, e14⟩) := by
  have hTa : tauTri ⟨a1, a2, a3, e23, e, e12⟩ = Ineq.rhazimatn_x a1 a2 a3 e23 e e12 +
      Ineq.rhazim2atn_x a1 a2 a3 e23 e e12 + Ineq.rhazim3atn_x a1 a2 a3 e23 e e12 - (π + Ineq.const1 * π) := rfl
  have hTb : tauTri ⟨a1, a4, a3, e34, e, e14⟩ = Ineq.rhazimatn_x a1 a4 a3 e34 e e14 +
      Ineq.rhazim2atn_x a1 a4 a3 e34 e e14 + Ineq.rhazim3atn_x a1 a4 a3 e34 e e14 - (π + Ineq.const1 * π) := rfl
  have hda : dihSX ⟨a1, a2, a3, e23, e, e12⟩ = Ineq.dihatn_x a1 a2 a3 e23 e e12 := rfl
  have hdb : dihSX ⟨a1, a4, a3, e34, e, e14⟩ = Ineq.dihatn_x a1 a4 a3 e34 e e14 := rfl
  rcases le_or_gt e (3.01 ^ 2) with he1 | he1
  · -- `e ≤ 3.01`: the entry `3862621143 side` for both simplices
    have ea := h062 a1 a2 a3 e23 e e12 (by bx) (by bx) (by bx) (by bx) (by bx) (by bx)
    have eb := h062 a1 a4 a3 e34 e e14 (by bx) (by bx) (by bx) (by bx) (by bx) (by bx)
    simp only [Ineq.unit6] at ea eb
    rw [hTa, hTb, hda, hdb]
    linarith
  rw [hda, hdb]
  by_cases hsmall : Ineq.dihatn_x a1 a2 a3 e23 e e12 + Ineq.dihatn_x a1 a4 a3 e34 e e14 ≤ 2.15
  · linarith
  push Not at hsmall
  -- `Δ₄ > 0` for both simplices (`JNTEFVP 1`, with the diagonal in the position `x₆`)
  have pa := h334 a1 a3 a2 e23 e12 e (by bx) (by bx) (by bx) (by bx) (by bx) (by bx)
  have pb := h334 a1 a3 a4 e34 e14 e (by bx) (by bx) (by bx) (by bx) (by bx) (by bx)
  rw [delta4_swap] at pa pb
  have hDa : 0 < Ineq.delta_x4 a1 a2 a3 e23 e e12 := by linarith
  have hDb : 0 < Ineq.delta_x4 a1 a4 a3 e34 e e14 := by linarith
  rcases le_or_gt e (3.9 ^ 2) with he2 | he2
  · have fa := quad_sfacts h049 h128 h025 h123 h038 h197 b1 b2 b3 c23 c12 ⟨he1.le, he2⟩ hΔa hDa
    have fb := quad_sfacts h049 h128 h025 h123 h038 h197 b1 b4 b3 c34 c14 ⟨he1.le, he2⟩ hΔb hDb
    exact quad_arith fa fb hsmall
  · -- `e > 3.9`: both angles are `< 1.075` (`8425800388`)
    have ea := h202 a1 a2 a3 e23 e e12 (by bx) (by bx) (by bx) (by bx) (by bx) (by bx)
    have eb := h202 a1 a4 a3 e34 e e14 (by bx) (by bx) (by bx) (by bx) (by bx) (by bx)
    have hx1 : 0 < a1 := by linarith
    rcases ea with ea | ea
    · rcases eb with eb | eb
      · have := (dihatn_lt_arctan_sqrt hx1 hΔa hDa (by linarith)).trans arctan_sqrt_3418
        have := (dihatn_lt_arctan_sqrt hx1 hΔb hDb (by linarith)).trans arctan_sqrt_3418
        linarith
      · linarith
    · linarith


/-! ## The quadrilateral -/

theorem sum_range_shift_periodic {k : ℕ} (f : ℕ → ℝ) (hf : ∀ i, f (i + k) = f i) (m : ℕ) :
    ∑ i ∈ Finset.range k, f (i + m) = ∑ i ∈ Finset.range k, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := Finset.sum_range_succ (fun i => f (i + m)) k
    have h2 := Finset.sum_range_succ' (fun i => f (i + m)) k
    have h3 : f (k + m) = f (0 + m) := by rw [add_comm k m, hf, zero_add]
    rw [← ih]
    have e : ∀ i, f (i + (m + 1)) = f (i + 1 + m) := fun i => by rw [show i + (m + 1) = i + 1 + m by ring]
    simp only [e]
    linarith

/-- `τ` does not depend on the vertex at which the polygon starts. -/
theorem tauP_shift {x : ℕ → R3} {k : ℕ} (hw : ConvPoly x k) (m : ℕ) :
    tauP (fun n => x (n + m)) k = tauP x k := by
  rw [tauP_eq, tauP_eq]
  congr 1
  have e : ∀ i, tauT (fun n => x (n + m)) i = tauT x (i + m) := fun i => by
    unfold tauT
    show rho ‖x (i + 1 + m)‖ * azim (x (i + 1 + m)) (x (i + 2 + m)) (x (i + m)) = _
    rw [show i + 1 + m = i + m + 1 by ring, show i + 2 + m = i + m + 2 by ring]
  simp only [e]
  apply sum_range_shift_periodic
  intro i
  unfold tauT
  rw [show i + k + 1 = (i + 1) + k by ring, show i + k + 2 = (i + 2) + k by ring, hw.per, hw.per, hw.per]

theorem lfan_sep_mod {x : ℕ → R3} {k : ℕ} (hL : LFan x k) {m n : ℕ} (h : m % k ≠ n % k) :
    2 ≤ dist (x m) (x n) := by
  have hk : 0 < k := by have := hL.conv.three; omega
  rw [hL.conv.mod m, hL.conv.mod n]
  exact hL.sep _ _ (Nat.mod_lt _ hk) (Nat.mod_lt _ hk) h

theorem lfan_diag2 {x : ℕ → R3} (hL : LFan x 4) {c : ℝ} (hD : DiagGe x 4 c) (n : ℕ) :
    c ≤ dist (x n) (x (n + 2)) := by
  rw [hL.conv.mod n, hL.conv.mod (n + 2)]
  have : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases h : n % 4
  · rw [show (n + 2) % 4 = 2 by omega]; exact hD 0 2 le_rfl (by norm_num) (by omega)
  · rw [show (n + 2) % 4 = 3 by omega]; exact hD 1 3 le_rfl (by norm_num) (by omega)
  · rw [show (n + 2) % 4 = 0 by omega, dist_comm]; exact hD 0 2 le_rfl (by norm_num) (by omega)
  · rw [show (n + 2) % 4 = 1 by omega, dist_comm]; exact hD 1 3 le_rfl (by norm_num) (by omega)

theorem diag_sq_box {a b : R3} (ha : ‖a‖ ≤ 2 * h0) (hb : ‖b‖ ≤ 2 * h0) (h : 2 * h0 ≤ dist a b) :
    6.3504 ≤ ‖b - a‖ ^ 2 ∧ ‖b - a‖ ^ 2 ≤ 25.4016 := by
  have e : ‖b - a‖ = dist a b := by rw [dist_comm, dist_eq_norm]
  have hle : dist a b ≤ ‖a‖ + ‖b‖ := by
    rw [dist_eq_norm]; exact norm_sub_le a b
  have hh0 : h0 = 1.26 := rfl
  rw [e]
  constructor <;> nlinarith [dist_nonneg (x := a) (y := b)]

theorem delta_sx_pos {a b c : R3} (h : det3 a b c ≠ 0) : 0 < (sx a b c).delta := by
  rw [delta_eq]; positivity

set_option maxHeartbeats 1000000 in
/-- **Lemma `quadtab`.** -/
theorem quadTab (hML : MainLocal) (h120 : Ineq.Entry0120) (h116 : Ineq.Entry0116) (h011 : Ineq.Entry0011)
    (h042 : Ineq.Entry0042) (h199 : Ineq.Entry0199) (h226 : Ineq.Entry0226) (h096 : Ineq.Entry0096)
    (h054 : Ineq.Entry0054) (h062 : Ineq.Entry0062) (h334 : Ineq.Entry0334) (h202 : Ineq.Entry0202)
    (h049 : Ineq.Entry0049) (h128 : Ineq.Entry0128) (h025 : Ineq.Entry0025) (h123 : Ineq.Entry0123)
    (h038 : Ineq.Entry0038) (h197 : Ineq.Entry0197) : QuadTab := by
  intro x hL hS hD j
  have hτ0 : 0.206 ≤ tauP x 4 := by
    have := hML.1 x 4 hL (by norm_num) hS hD
    simpa [dLoc] using this
  -- start the polygon at the corner
  set y : ℕ → R3 := fun n => x (n + (j + 1)) with hy
  have hwy : ConvPoly y 4 := hL.conv.shift (j + 1)
  have hτy : tauP y 4 = tauP x 4 := tauP_shift hL.conv (j + 1)
  have hcorner : azim (x (j + 1)) (x (j + 2)) (x j) = azim (y 0) (y 1) (y 3) := by
    simp only [hy]
    rw [show 0 + (j + 1) = j + 1 by ring, show 1 + (j + 1) = j + 2 by ring, show 3 + (j + 1) = j + 4 by ring,
      hL.conv.per j]
  rw [hcorner, ← hτy]
  rw [← hτy] at hτ0
  -- the facts about `y`
  have nrm : ∀ n, 2 ≤ ‖y n‖ ∧ ‖y n‖ ≤ 2 * h0 := fun n => ⟨hL.norm_ge _, hL.norm_le _⟩
  have edg : ∀ n, 2 ≤ dist (y n) (y (n + 1)) ∧ dist (y n) (y (n + 1)) ≤ 2 * h0 := by
    intro n
    refine ⟨lfan_sep_mod hL (by omega), ?_⟩
    have := hS (n + (j + 1))
    simp only [hy]
    rwa [show n + 1 + (j + 1) = n + (j + 1) + 1 by ring]
  have dia : ∀ n, 2 * h0 ≤ dist (y n) (y (n + 2)) := by
    intro n
    have := lfan_diag2 hL hD (n + (j + 1))
    simp only [hy]
    rwa [show n + 2 + (j + 1) = n + (j + 1) + 2 by ring]
  have y4 : y 4 = y 0 := hwy.x_k
  have y5 : y 5 = y 1 := by have := hwy.per 1; rwa [show 1 + 4 = 5 by ring] at this
  have ns : ∀ n, 4 ≤ ‖y n‖ ^ 2 ∧ ‖y n‖ ^ 2 ≤ 6.3504 := fun n => norm_sq_box (nrm n).1 (nrm n).2
  -- the edges as squared lengths
  have e01 := sq_box (edg 0).1 (edg 0).2
  have e12 := sq_box (edg 1).1 (edg 1).2
  have e23 := sq_box (edg 2).1 (edg 2).2
  have e30 := edg 3
  rw [show 3 + 1 = 4 by ring, y4] at e30
  have e30' := sq_box e30.1 e30.2
  have rev : ∀ a b : R3, ‖a - b‖ = ‖b - a‖ := fun a b => norm_sub_rev a b
  have r30 : 4 ≤ ‖y 3 - y 0‖ ^ 2 ∧ ‖y 3 - y 0‖ ^ 2 ≤ 6.3504 := by rw [rev]; exact e30'
  have r21 : 4 ≤ ‖y 1 - y 2‖ ^ 2 ∧ ‖y 1 - y 2‖ ^ 2 ≤ 6.3504 := by rw [rev]; exact e12
  have r32 : 4 ≤ ‖y 3 - y 2‖ ^ 2 ∧ ‖y 3 - y 2‖ ^ 2 ≤ 6.3504 := e23
  have r23 : 4 ≤ ‖y 2 - y 3‖ ^ 2 ∧ ‖y 2 - y 3‖ ^ 2 ≤ 6.3504 := by rw [rev]; exact e23
  constructor
  · -- the first inequality: cut along `y 1 y 3`
    set z : ℕ → R3 := fun n => y (n + 1) with hz
    have hwz : ConvPoly z 4 := hwy.shift 1
    have hτz : tauP z 4 = tauP y 4 := tauP_shift hwy 1
    have hsplit := tauP_split hwz (m := 2) le_rfl le_rfl
    norm_num at hsplit
    have hP := hwz.sub (a := 0) (b := 2) (by norm_num) (by norm_num)
    have hQ := hwz.sub (a := 2) (b := 4) (by norm_num) (by norm_num)
    have tP := ConvPoly.tri_tau_eq hP 0
    have tQ := ConvPoly.tri_tau_eq hQ 0
    have p0 : subP z 0 2 0 = y 1 := by rw [subP_of_le (by norm_num)]
    have p1 : subP z 0 2 (0 + 1) = y 2 := by rw [subP_of_le (by norm_num)]
    have p2 : subP z 0 2 (0 + 2) = y 3 := by rw [subP_of_le (by norm_num)]
    have q0 : subP z 2 4 0 = y 3 := by rw [subP_of_le (by norm_num)]
    have q1 : subP z 2 4 (0 + 1) = y 0 := by rw [subP_of_le (by norm_num)]; simp only [hz]; exact y4
    have q2 : subP z 2 4 (0 + 2) = y 1 := by rw [subP_of_le (by norm_num)]; simp only [hz]; exact y5
    rw [p0, p1, p2, tauTri_swap] at tP
    rw [q0, q1, q2] at tQ
    have key : tauP y 4 = tauTri (sx (y 2) (y 1) (y 3)) + tauTri (sx (y 0) (y 1) (y 3)) := by
      rw [← hτz, hsplit, tP, tQ]
    have hα := hwy.corner_eq_dihatn 3
    rw [show 3 + 1 = 4 by ring, show 3 + 2 = 5 by ring, y4, y5] at hα
    have hdet := hwy.corner_det 3
    rw [show 3 + 1 = 4 by ring, show 3 + 2 = 5 by ring, y4, y5] at hdet
    have hd : 6.3504 ≤ ‖y 3 - y 1‖ ^ 2 ∧ ‖y 3 - y 1‖ ^ 2 ≤ 25.4016 := diag_sq_box (nrm 1).2 (nrm 3).2 (dia 1)
    have core := quad_first_core h120 h116 h011 h042 h199 h226 h096 h054
      (a1 := ‖y 0‖ ^ 2) (a2 := ‖y 1‖ ^ 2) (a3 := ‖y 2‖ ^ 2) (a4 := ‖y 3‖ ^ 2) (d := ‖y 3 - y 1‖ ^ 2)
      (e12 := ‖y 1 - y 0‖ ^ 2) (e14 := ‖y 3 - y 0‖ ^ 2) (e23 := ‖y 1 - y 2‖ ^ 2) (e34 := ‖y 3 - y 2‖ ^ 2)
      (ns 0) (ns 1) (ns 2) (ns 3) e01 r30 r21 r32 hd (delta_sx_pos hdet.ne')
      (by have := key; simp only [sx] at this; linarith)
    simp only [sx] at key hα ⊢
    linarith
  · -- the second inequality: cut along `y 0 y 2`
    have hsplit := tauP_split hwy (m := 2) le_rfl le_rfl
    norm_num at hsplit
    have hA := hwy.sub (a := 0) (b := 2) (by norm_num) (by norm_num)
    have hB := hwy.sub (a := 2) (b := 4) (by norm_num) (by norm_num)
    have tA := ConvPoly.tri_tau_eq hA 2
    have tB := ConvPoly.tri_tau_eq hB 1
    have dA := ConvPoly.corner_eq_dihatn hA 2
    have dB := ConvPoly.corner_eq_dihatn hB 1
    have a2 : subP y 0 2 2 = y 2 := by rw [subP_of_le (by norm_num)]
    have a3 : subP y 0 2 (2 + 1) = y 0 := by unfold subP; norm_num
    have a4 : subP y 0 2 (2 + 2) = y 1 := by unfold subP; norm_num
    have b1 : subP y 2 4 1 = y 3 := by rw [subP_of_le (by norm_num)]
    have b2 : subP y 2 4 (1 + 1) = y 0 := by unfold subP; norm_num; exact y4
    have b3 : subP y 2 4 (1 + 2) = y 2 := by unfold subP; norm_num
    rw [a2, a3, a4] at tA dA
    rw [b1, b2, b3, tauTri_swap] at tB
    rw [b1, b2, b3, dihSX_swap] at dB
    have key : tauP y 4 = tauTri (sx (y 0) (y 1) (y 2)) + tauTri (sx (y 0) (y 3) (y 2)) := by
      rw [hsplit, tA, tB]
    -- the angle at `y 0` is the sum
    have hsum := hwy.phi_diff (i := 2) (l := 3) (by norm_num) (by norm_num) (by norm_num)
    have hdetb : 0 < det3 (y 0) (y 2) (y 3) :=
      hwy.chord_pos (a := 0) (i := 2) (b := 3) (by norm_num) (by norm_num) (by norm_num)
    have hdetb' : det3 (y 0) (y 3) (y 2) ≠ 0 := by rw [det3_swap23]; linarith
    have he : 6.3504 ≤ ‖y 2 - y 0‖ ^ 2 ∧ ‖y 2 - y 0‖ ^ 2 ≤ 25.4016 := diag_sq_box (nrm 0).2 (nrm 2).2 (dia 0)
    have core := quad_second_core h062 h334 h202 h049 h128 h025 h123 h038 h197
      (a1 := ‖y 0‖ ^ 2) (a2 := ‖y 1‖ ^ 2) (a3 := ‖y 2‖ ^ 2) (a4 := ‖y 3‖ ^ 2) (e := ‖y 2 - y 0‖ ^ 2)
      (e12 := ‖y 1 - y 0‖ ^ 2) (e14 := ‖y 3 - y 0‖ ^ 2) (e23 := ‖y 2 - y 1‖ ^ 2) (e34 := ‖y 2 - y 3‖ ^ 2)
      (ns 0) (ns 1) (ns 2) (ns 3) e01 r30 e12 r23 he
      (delta_sx_pos (hwy.convex 0 2 le_rfl (by norm_num)).ne') (delta_sx_pos hdetb')
      (by have := key; simp only [sx] at this; linarith)
    simp only [sx] at key dA dB core ⊢
    linarith

end Kepler

#print axioms Kepler.quadTab
#print axioms Kepler.quad_first_core
#print axioms Kepler.quad_second_core
