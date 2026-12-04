import Kepler.Analytic.Local.QuadM6b
import Kepler.Analytic.Local.PentBasic
import Kepler.Analytic.Local.CoreProps
import Kepler.Analytic.Local.Quad

/-!
# The intermediate quadrilateral systems `4M2`–`4M5` (Section 7)

Terminal triangles (Computation `term3`, all on the full boxes):
* `tri_3T4` (entry `6833979866`): two edges at the apex in `[2h₀, 3.01]`, the third standard: `τ > 0.2759`;
* `tri_3T3` (entry `4010906068`): three edges in `[2h₀, 3.01]`: `τ > 0.476`;
* `tri_3T6` (entry `5026777310a`): two edges in `[√8, 3.01]`, the third standard: `τ > 0.4348`;
* `3M1` is `q4_tri_cut` and the ear `3T1` is `q4_tri_ear`.

Quadrilaterals (the distinguished edge `y 0 y 1`): slicing along a diagonal `≤ 3.01`, otherwise the systems with
diagonals `≥ 3.01` (`4M6` with `0.513`: `Q4M6b`; `4M7`, `4M8`: `Q4M7`, `Q4M8`):
* `q4M2` (`4M2`): the edge `y 0 y 1 ∈ [2h₀, 3.01]`, diagonals `≥ 2h₀`: `τ ≥ 0.3789` (`3M1 + 3T4`, or `4M6`);
* `q4M3` (`4M3`): the edge `y 0 y 1 ∈ [√8, 3.01]`, diagonals `≥ √8`: `τ ≥ 0.513` (`3T6 + 3T1`, or `4M6`);
* `q4M4` (`4M4`): two adjacent edges `y 3 y 0`, `y 0 y 1 ∈ [2h₀, 3.01]`: `τ ≥ 0.513` (`3M1 + 3T3`, `3T4 + 3T4`, or
  `4M7`);
* `q4M5` (`4M5`): two opposite edges `y 0 y 1`, `y 2 y 3 ∈ [2h₀, 3.01]`: `τ ≥ 0.513` (`3T4 + 3T4`, or `4M8`).
-/

namespace Kepler

open Set Filter Topology
open scoped Real RealInnerProductSpace

theorem sq_pro {a b : R3} (h1 : 2 * h0 ≤ dist a b) (h2 : dist a b ≤ 3.01) :
    6.3504 ≤ ‖b - a‖ ^ 2 ∧ ‖b - a‖ ^ 2 ≤ 3.01 * 3.01 := by
  have hh0 : h0 = 1.26 := rfl
  have e : ‖b - a‖ = dist a b := by rw [dist_comm, dist_eq_norm]
  rw [e]
  rw [hh0] at h1
  constructor <;> nlinarith [dist_nonneg (x := a) (y := b)]

theorem sq_pro8 {a b : R3} (h1 : √8 ≤ dist a b) (h2 : dist a b ≤ 3.01) :
    8 ≤ ‖b - a‖ ^ 2 ∧ ‖b - a‖ ^ 2 ≤ 3.01 * 3.01 := by
  have s8 := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
  have s8n := Real.sqrt_nonneg 8
  have e : ‖b - a‖ = dist a b := by rw [dist_comm, dist_eq_norm]
  rw [e]
  constructor <;> nlinarith [dist_nonneg (x := a) (y := b)]

theorem two_h0_le_sqrt8 : 2 * h0 ≤ √8 := by
  have hh0 : h0 = 1.26 := rfl
  apply Real.le_sqrt_of_sq_le
  rw [hh0]
  norm_num

theorem sqrt8_le : √8 ≤ 3.01 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

/-! ## Terminal triangles -/

/-- **`3T4`** (entry `6833979866`): the edges `pa`, `pc ∈ [2h₀, 3.01]`, `ac` standard. -/
theorem tri_3T4 (h132 : Ineq.Entry0132) {p a c : R3} (np : 2 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * h0)
    (na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 2 * h0) (nc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 2 * h0) (hac : 2 ≤ dist a c ∧ dist a c ≤ 2 * h0)
    (hpa : 2 * h0 ≤ dist p a ∧ dist p a ≤ 3.01) (hpc : 2 * h0 ≤ dist p c ∧ dist p c ≤ 3.01) :
    0.2759 < tauTri (sx p a c) := by
  have e := h132 (‖p‖ ^ 2) (‖a‖ ^ 2) (‖c‖ ^ 2) (‖c - a‖ ^ 2) (‖c - p‖ ^ 2) (‖a - p‖ ^ 2)
    (norm_sq_box np.1 np.2) (norm_sq_box na.1 na.2) (norm_sq_box nc.1 nc.2) (sq_box hac.1 hac.2)
    (sq_pro hpc.1 hpc.2) (sq_pro hpa.1 hpa.2)
  simp only [Ineq.unit6] at e
  simp only [tauTri, sx]
  linarith

/-- **`3T3`** (entry `4010906068`): three edges in `[2h₀, 3.01]`. -/
theorem tri_3T3 (h065 : Ineq.Entry0065) {p a c : R3} (np : 2 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * h0)
    (na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 2 * h0) (nc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 2 * h0) (hac : 2 * h0 ≤ dist a c ∧ dist a c ≤ 3.01)
    (hpa : 2 * h0 ≤ dist p a ∧ dist p a ≤ 3.01) (hpc : 2 * h0 ≤ dist p c ∧ dist p c ≤ 3.01) :
    0.476 < tauTri (sx p a c) := by
  have e := h065 (‖p‖ ^ 2) (‖a‖ ^ 2) (‖c‖ ^ 2) (‖c - a‖ ^ 2) (‖c - p‖ ^ 2) (‖a - p‖ ^ 2)
    (norm_sq_box np.1 np.2) (norm_sq_box na.1 na.2) (norm_sq_box nc.1 nc.2) (sq_pro hac.1 hac.2)
    (sq_pro hpc.1 hpc.2) (sq_pro hpa.1 hpa.2)
  simp only [Ineq.unit6] at e
  simp only [tauTri, sx]
  linarith

/-- **`3T6`** (entry `5026777310a`): the edges `ac`, `pc ∈ [√8, 3.01]`, `pa` standard. -/
theorem tri_3T6 (h092 : Ineq.Entry0092) {p a c : R3} (np : 2 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * h0)
    (na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 2 * h0) (nc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 2 * h0) (hpa : 2 ≤ dist p a ∧ dist p a ≤ 2 * h0)
    (hac : √8 ≤ dist a c ∧ dist a c ≤ 3.01) (hpc : √8 ≤ dist p c ∧ dist p c ≤ 3.01) :
    0.4348 < tauTri (sx p a c) := by
  have e := h092 (‖p‖ ^ 2) (‖a‖ ^ 2) (‖c‖ ^ 2) (‖c - a‖ ^ 2) (‖c - p‖ ^ 2) (‖a - p‖ ^ 2)
    (norm_sq_box np.1 np.2) (norm_sq_box na.1 na.2) (norm_sq_box nc.1 nc.2) (sq_pro8 hac.1 hac.2)
    (sq_pro8 hpc.1 hpc.2) (sq_box hpa.1 hpa.2)
  have hΔ := delta_nonneg p a c
  simp only [SX.delta, sx] at hΔ
  rcases e with e | e
  · simp only [Ineq.unit6] at e
    simp only [tauTri, sx]
    linarith
  · linarith

/-! ## Quadrilaterals -/

/-- The data of a quadrilateral local fan: norms and the lower bounds `2` of the edges. -/
theorem q4_lfan_data {y : ℕ → R3} (hL : LFan y 4) :
    (∀ n, 2 ≤ ‖y n‖ ∧ ‖y n‖ ≤ 2 * h0) ∧ 2 ≤ dist (y 0) (y 1) ∧ 2 ≤ dist (y 1) (y 2) ∧ 2 ≤ dist (y 2) (y 3) ∧
      2 ≤ dist (y 3) (y 0) := by
  have y4 : y 4 = y 0 := hL.conv.x_k
  refine ⟨fun n => ⟨hL.norm_ge n, hL.norm_le n⟩, lfan_edge hL (by norm_num) 0, lfan_edge hL (by norm_num) 1,
    lfan_edge hL (by norm_num) 2, ?_⟩
  have h := lfan_edge hL (by norm_num) 3
  rwa [show 3 + 1 = 4 from rfl, y4] at h

theorem q4_diag_of {y : ℕ → R3} {c : ℝ} (h02 : c ≤ dist (y 0) (y 2)) (h13 : c ≤ dist (y 1) (y 3)) :
    DiagGe y 4 c := by
  intro i j hij hj hn0
  rcases (by omega : (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h02
  · exact h13

/-- **`4M2`**: the edge `y 0 y 1 ∈ [2h₀, 3.01]`, the others standard, diagonals `≥ 2h₀`: `τ ≥ 0.3789`. -/
theorem q4M2 (h057 : Ineq.Entry0057) (h100 : Ineq.Entry0100) (h132 : Ineq.Entry0132) (hM6 : Q4M6b) :
    ∀ y : ℕ → R3, LFan y 4 → (2 * h0 ≤ dist (y 0) (y 1) ∧ dist (y 0) (y 1) ≤ 3.01) →
      (∀ i, 1 ≤ i → i < 4 → dist (y i) (y (i + 1)) ≤ 2 * h0) → DiagGe y 4 (2 * h0) → 0.3789 ≤ tauP y 4 := by
  intro y hL e01 hE hD
  obtain ⟨hn, -, l12, l23, l30⟩ := q4_lfan_data hL
  have y4 : y 4 = y 0 := hL.conv.x_k
  have e12 : 2 ≤ dist (y 1) (y 2) ∧ dist (y 1) (y 2) ≤ 2 * h0 := ⟨l12, hE 1 le_rfl (by norm_num)⟩
  have e23 : 2 ≤ dist (y 2) (y 3) ∧ dist (y 2) (y 3) ≤ 2 * h0 := ⟨l23, hE 2 (by norm_num) (by norm_num)⟩
  have e30 : 2 ≤ dist (y 3) (y 0) ∧ dist (y 3) (y 0) ≤ 2 * h0 := by
    have h := hE 3 (by norm_num) (by norm_num)
    rw [show 3 + 1 = 4 from rfl, y4] at h
    exact ⟨l30, h⟩
  have d02 : 2 * h0 ≤ dist (y 0) (y 2) := lfan_diag2 hL hD 0
  have d13 : 2 * h0 ≤ dist (y 1) (y 3) := lfan_diag2 hL hD 1
  by_cases h02 : dist (y 0) (y 2) ≤ 3.01
  · rw [q4_split hL.conv]
    have t1 : 0.2759 < tauTri (sx (y 1) (y 0) (y 2)) := by
      rw [q4_tauTri_cyc]
      exact tri_3T4 h132 (hn 0) (hn 2) (hn 1) (qs_swap e12) ⟨d02, h02⟩ e01
    have t2 := q4_tri_cut h057 h100 (hn 3) (hn 0) (hn 2) e30 (qs_swap e23) d02 h02
    linarith
  by_cases h13 : dist (y 1) (y 3) ≤ 3.01
  · rw [q4_split13 hL.conv]
    have t1 := q4_tri_cut h057 h100 (hn 2) (hn 1) (hn 3) (qs_swap e12) e23 d13 h13
    have t2 : 0.2759 < tauTri (sx (y 0) (y 1) (y 3)) := by
      rw [q4_tauTri_cyc]
      exact tri_3T4 h132 (hn 1) (hn 3) (hn 0) e30 ⟨d13, h13⟩ (qs_swap e01)
    linarith
  push Not at h02 h13
  have := hM6 y hL e01 hE (q4_diag_of h02.le h13.le)
  linarith

/-- **`4M3`**: the edge `y 0 y 1 ∈ [√8, 3.01]`, the others standard, diagonals `≥ √8`: `τ ≥ 0.513`. -/
theorem q4M3 (h057 : Ineq.Entry0057) (h092 : Ineq.Entry0092) (hM6 : Q4M6b) :
    ∀ y : ℕ → R3, LFan y 4 → (√8 ≤ dist (y 0) (y 1) ∧ dist (y 0) (y 1) ≤ 3.01) →
      (∀ i, 1 ≤ i → i < 4 → dist (y i) (y (i + 1)) ≤ 2 * h0) → DiagGe y 4 √8 → 0.513 ≤ tauP y 4 := by
  intro y hL e01 hE hD
  obtain ⟨hn, -, l12, l23, l30⟩ := q4_lfan_data hL
  have y4 : y 4 = y 0 := hL.conv.x_k
  have e12 : 2 ≤ dist (y 1) (y 2) ∧ dist (y 1) (y 2) ≤ 2 * h0 := ⟨l12, hE 1 le_rfl (by norm_num)⟩
  have e23 : 2 ≤ dist (y 2) (y 3) ∧ dist (y 2) (y 3) ≤ 2 * h0 := ⟨l23, hE 2 (by norm_num) (by norm_num)⟩
  have e30 : 2 ≤ dist (y 3) (y 0) ∧ dist (y 3) (y 0) ≤ 2 * h0 := by
    have h := hE 3 (by norm_num) (by norm_num)
    rw [show 3 + 1 = 4 from rfl, y4] at h
    exact ⟨l30, h⟩
  have d02 : √8 ≤ dist (y 0) (y 2) := lfan_diag2 hL hD 0
  have d13 : √8 ≤ dist (y 1) (y 3) := lfan_diag2 hL hD 1
  by_cases h02 : dist (y 0) (y 2) ≤ 3.01
  · rw [q4_split hL.conv, tauTri_swap (y 1) (y 2) (y 0)]
    have t1 := tri_3T6 h092 (hn 1) (hn 2) (hn 0) e12 (qs_swap ⟨d02, h02⟩) (qs_swap e01)
    have t2 := q4_tri_ear h057 (hn 3) (hn 0) (hn 2) e30 (qs_swap e23) d02 h02
    linarith
  by_cases h13 : dist (y 1) (y 3) ≤ 3.01
  · rw [q4_split13 hL.conv, tauTri_swap (y 0) (y 3) (y 1)]
    have t1 := q4_tri_ear h057 (hn 2) (hn 1) (hn 3) (qs_swap e12) e23 d13 h13
    have t2 := tri_3T6 h092 (hn 0) (hn 3) (hn 1) (qs_swap e30) (qs_swap ⟨d13, h13⟩) e01
    linarith
  push Not at h02 h13
  exact hM6 y hL ⟨le_trans two_h0_le_sqrt8 e01.1, e01.2⟩ hE (q4_diag_of h02.le h13.le)

/-- **`4M4`**: two adjacent edges `y 3 y 0`, `y 0 y 1 ∈ [2h₀, 3.01]`, the others standard, diagonals `≥ 2h₀`:
`τ ≥ 0.513`. -/
theorem q4M4 (h057 : Ineq.Entry0057) (h100 : Ineq.Entry0100) (h132 : Ineq.Entry0132) (h065 : Ineq.Entry0065)
    (hM7 : Q4M7) :
    ∀ y : ℕ → R3, LFan y 4 → (2 * h0 ≤ dist (y 0) (y 1) ∧ dist (y 0) (y 1) ≤ 3.01) →
      (2 * h0 ≤ dist (y 3) (y 0) ∧ dist (y 3) (y 0) ≤ 3.01) → dist (y 1) (y 2) ≤ 2 * h0 →
      dist (y 2) (y 3) ≤ 2 * h0 → DiagGe y 4 (2 * h0) → 0.513 ≤ tauP y 4 := by
  intro y hL e01 e30 h12 h23 hD
  obtain ⟨hn, -, l12, l23, -⟩ := q4_lfan_data hL
  have e12 : 2 ≤ dist (y 1) (y 2) ∧ dist (y 1) (y 2) ≤ 2 * h0 := ⟨l12, h12⟩
  have e23 : 2 ≤ dist (y 2) (y 3) ∧ dist (y 2) (y 3) ≤ 2 * h0 := ⟨l23, h23⟩
  have d02 : 2 * h0 ≤ dist (y 0) (y 2) := lfan_diag2 hL hD 0
  have d13 : 2 * h0 ≤ dist (y 1) (y 3) := lfan_diag2 hL hD 1
  by_cases h13 : dist (y 1) (y 3) ≤ 3.01
  · rw [q4_split13 hL.conv]
    have t1 := q4_tri_cut h057 h100 (hn 2) (hn 1) (hn 3) (qs_swap e12) e23 d13 h13
    have t2 := tri_3T3 h065 (hn 0) (hn 1) (hn 3) ⟨d13, h13⟩ e01 (qs_swap e30)
    linarith
  by_cases h02 : dist (y 0) (y 2) ≤ 3.01
  · rw [q4_split hL.conv]
    have t1 : 0.2759 < tauTri (sx (y 1) (y 0) (y 2)) := by
      rw [q4_tauTri_cyc]
      exact tri_3T4 h132 (hn 0) (hn 2) (hn 1) (qs_swap e12) ⟨d02, h02⟩ e01
    have t2 : 0.2759 < tauTri (sx (y 3) (y 0) (y 2)) := by
      rw [q4_tauTri_cyc]
      exact tri_3T4 h132 (hn 0) (hn 2) (hn 3) e23 ⟨d02, h02⟩ (qs_swap e30)
    linarith
  push Not at h02 h13
  exact hM7 y hL e01 e30 h12 h23 (q4_diag_of h02.le h13.le)

/-- **`4M5`**: two opposite edges `y 0 y 1`, `y 2 y 3 ∈ [2h₀, 3.01]`, the others standard, diagonals `≥ 2h₀`:
`τ ≥ 0.513`. -/
theorem q4M5 (h132 : Ineq.Entry0132) (hM8 : Q4M8) :
    ∀ y : ℕ → R3, LFan y 4 → (2 * h0 ≤ dist (y 0) (y 1) ∧ dist (y 0) (y 1) ≤ 3.01) →
      (2 * h0 ≤ dist (y 2) (y 3) ∧ dist (y 2) (y 3) ≤ 3.01) → dist (y 1) (y 2) ≤ 2 * h0 →
      dist (y 3) (y 0) ≤ 2 * h0 → DiagGe y 4 (2 * h0) → 0.513 ≤ tauP y 4 := by
  intro y hL e01 e23 h12 h30 hD
  obtain ⟨hn, -, l12, -, l30⟩ := q4_lfan_data hL
  have e12 : 2 ≤ dist (y 1) (y 2) ∧ dist (y 1) (y 2) ≤ 2 * h0 := ⟨l12, h12⟩
  have e30 : 2 ≤ dist (y 3) (y 0) ∧ dist (y 3) (y 0) ≤ 2 * h0 := ⟨l30, h30⟩
  have d02 : 2 * h0 ≤ dist (y 0) (y 2) := lfan_diag2 hL hD 0
  have d13 : 2 * h0 ≤ dist (y 1) (y 3) := lfan_diag2 hL hD 1
  by_cases h02 : dist (y 0) (y 2) ≤ 3.01
  · rw [q4_split hL.conv]
    have t1 : 0.2759 < tauTri (sx (y 1) (y 0) (y 2)) := by
      rw [q4_tauTri_cyc]
      exact tri_3T4 h132 (hn 0) (hn 2) (hn 1) (qs_swap e12) ⟨d02, h02⟩ e01
    have t2 : 0.2759 < tauTri (sx (y 3) (y 0) (y 2)) := by
      rw [q4_tauTri_cyc, q4_tauTri_cyc]
      exact tri_3T4 h132 (hn 2) (hn 3) (hn 0) e30 e23 (qs_swap ⟨d02, h02⟩)
    linarith
  by_cases h13 : dist (y 1) (y 3) ≤ 3.01
  · rw [q4_split13 hL.conv]
    have t1 : 0.2759 < tauTri (sx (y 2) (y 1) (y 3)) := by
      rw [q4_tauTri_cyc, q4_tauTri_cyc]
      exact tri_3T4 h132 (hn 3) (hn 2) (hn 1) (qs_swap e12) (qs_swap e23) (qs_swap ⟨d13, h13⟩)
    have t2 : 0.2759 < tauTri (sx (y 0) (y 1) (y 3)) := by
      rw [q4_tauTri_cyc]
      exact tri_3T4 h132 (hn 1) (hn 3) (hn 0) e30 ⟨d13, h13⟩ (qs_swap e01)
    linarith
  push Not at h02 h13
  exact hM8 y hL e01 e23 h12 h30 (q4_diag_of h02.le h13.le)

end Kepler

#print axioms Kepler.q4M2
#print axioms Kepler.q4M3
#print axioms Kepler.q4M4
#print axioms Kepler.q4M5
