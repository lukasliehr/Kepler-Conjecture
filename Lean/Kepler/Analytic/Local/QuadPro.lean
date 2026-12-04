import Kepler.Analytic.Local.QuadBasic

/-!
# Quadrilaterals with a protracted edge (Section 7, Theorem `main-local` (4): `4I3 ⇒ {4T4, 4M6}`)

Theorem `main-local` (4): a strictly convex local fan with four vertices, the edge `x 0 x 1` protracted
(`[2h₀, √8]`), the other edges standard and both diagonals `≥ √8` has `τ ≥ 0.477`. In Proposition `completeness`:
if a diagonal is `≤ 3.01` the system is `4T4`; otherwise it transfers to `4M6` (the distinguished edge in
`[2h₀, 3.01]`, both diagonals `≥ 3.01`).

* **`4T4`** (`q4_T4a`, `q4_T4b`): slicing along a diagonal in `[√8, 3.01]`, the entry `5405130650` for the triangle
  with the protracted edge and the ear `3603097872` for the other give `τ > 0.477`.
* **`main_local_quad4_of_4M6`**: Theorem `main-local` (4) follows from the claim `Q4M6` for the system `4M6`
  (stated with the constant `0.477` of (4); the text proves it with `0.513`).
* Two of the terminal cases of the analysis of `4M6`: **`4T5`** (`q4_T5`, `q4_T5'`: a diagonal equal to `3.01`;
  entries `9096461391`, `2445657182`, `τ > 0.513`) and **the edge `2h₀`** (`q4_T2h0`: edges `2h₀, 2, 2, 2` and both
  diagonals `≥ 3.01` are impossible, entry `8495326405`).
-/

namespace Kepler

open Set
open scoped Real RealInnerProductSpace

/-! ## Triangle bounds -/

/-- The ear (entry `3603097872`): two standard edges `pa`, `pc` and the cut `ac ∈ [√8, 3.01]`. -/
theorem q4_tri_ear (h057 : Ineq.Entry0057) {p a c : R3}
    (np : 2 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * h0) (na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 2 * h0) (nc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 2 * h0)
    (epa : 2 ≤ dist p a ∧ dist p a ≤ 2 * h0) (epc : 2 ≤ dist p c ∧ dist p c ≤ 2 * h0)
    (hac1 : √8 ≤ dist a c) (hac2 : dist a c ≤ 3.01) :
    0.11 + 0.1 * (3.01 - dist a c) < tauTri (sx p a c) := by
  have n4 : ‖c - a‖ = dist a c := by rw [dist_comm, dist_eq_norm]
  have h8 : (8 : ℝ) ≤ ‖c - a‖ ^ 2 := by
    rw [n4]
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
    nlinarith [Real.sqrt_nonneg 8]
  have e := h057 (‖p‖ ^ 2) (‖a‖ ^ 2) (‖c‖ ^ 2) (‖c - a‖ ^ 2) (‖c - p‖ ^ 2) (‖a - p‖ ^ 2)
    (norm_sq_box np.1 np.2) (norm_sq_box na.1 na.2) (norm_sq_box nc.1 nc.2)
    ⟨h8, by rw [n4]; nlinarith [dist_nonneg (x := a) (y := c)]⟩ (sq_box epc.1 epc.2) (sq_box epa.1 epa.2)
  have hΔ := delta_nonneg p a c
  simp only [SX.delta, sx] at hΔ
  rcases e with e | e
  · simp only [Ineq.unit6, Ineq.sqrt_x4, sqrt_norm_sq] at e
    simp only [tauTri, sx]
    linarith
  · linarith

/-- Entry `5405130650`: the standard edge `pa`, the protracted edge `pc ∈ [2h₀, √8]` and the cut `ac ∈ [√8, 3.01]`. -/
theorem q4_tri_pro (h095 : Ineq.Entry0095) {p a c : R3}
    (np : 2 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * h0) (na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 2 * h0) (nc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 2 * h0)
    (epa : 2 ≤ dist p a ∧ dist p a ≤ 2 * h0) (epc : 2 * h0 ≤ dist p c ∧ dist p c ≤ √8)
    (hac1 : √8 ≤ dist a c) (hac2 : dist a c ≤ 3.01) :
    0.367 - 0.1 * (3.01 - dist a c) < tauTri (sx p a c) := by
  have hh0 : h0 = 1.26 := rfl
  have s8 := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
  have s8n := Real.sqrt_nonneg 8
  have n4 : ‖c - a‖ = dist a c := by rw [dist_comm, dist_eq_norm]
  have n5 : ‖c - p‖ = dist p c := by rw [dist_comm, dist_eq_norm]
  have b4 : 8 ≤ ‖c - a‖ ^ 2 ∧ ‖c - a‖ ^ 2 ≤ 3.01 * 3.01 := by
    rw [n4]
    constructor <;> nlinarith [dist_nonneg (x := a) (y := c)]
  have b5 : 6.3504 ≤ ‖c - p‖ ^ 2 ∧ ‖c - p‖ ^ 2 ≤ 8 := by
    rw [n5]
    constructor <;> nlinarith [dist_nonneg (x := p) (y := c)]
  have e := h095 (‖p‖ ^ 2) (‖a‖ ^ 2) (‖c‖ ^ 2) (‖c - a‖ ^ 2) (‖c - p‖ ^ 2) (‖a - p‖ ^ 2)
    (norm_sq_box np.1 np.2) (norm_sq_box na.1 na.2) (norm_sq_box nc.1 nc.2) b4 b5 (sq_box epa.1 epa.2)
  have hΔ := delta_nonneg p a c
  simp only [SX.delta, sx] at hΔ
  rcases e with e | e
  · simp only [Ineq.unit6, Ineq.sqrt_x4, sqrt_norm_sq] at e
    simp only [tauTri, sx]
    linarith
  · linarith

/-! ## `4T4` -/

/-- **`4T4`**, the protracted edge `v 0 v 1` and the diagonal `v 0 v 2 ∈ [√8, 3.01]`: `τ > 0.477`. -/
theorem q4_T4a (h057 : Ineq.Entry0057) (h095 : Ineq.Entry0095) {v : ℕ → R3} (hc : ConvPoly v 4)
    (hn : ∀ n, 2 ≤ ‖v n‖ ∧ ‖v n‖ ≤ 2 * h0) (e01 : 2 * h0 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ √8)
    (e12 : 2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 2 * h0) (e23 : 2 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤ 2 * h0)
    (e30 : 2 ≤ dist (v 3) (v 0) ∧ dist (v 3) (v 0) ≤ 2 * h0)
    (hd1 : √8 ≤ dist (v 0) (v 2)) (hd2 : dist (v 0) (v 2) ≤ 3.01) : 0.477 < tauP v 4 := by
  rw [q4_split hc, tauTri_swap (v 1) (v 2) (v 0)]
  have t1 := q4_tri_pro h095 (hn 1) (hn 2) (hn 0) e12 ⟨by rw [dist_comm]; exact e01.1, by rw [dist_comm]; exact e01.2⟩
    (by rw [dist_comm]; exact hd1) (by rw [dist_comm]; exact hd2)
  have t2 := q4_tri_ear h057 (hn 3) (hn 0) (hn 2) e30
    ⟨by rw [dist_comm]; exact e23.1, by rw [dist_comm]; exact e23.2⟩ hd1 hd2
  rw [dist_comm] at t1
  linarith

/-- **`4T4`**, the protracted edge `v 3 v 0` and the diagonal `v 0 v 2 ∈ [√8, 3.01]`: `τ > 0.477`. -/
theorem q4_T4b (h057 : Ineq.Entry0057) (h095 : Ineq.Entry0095) {v : ℕ → R3} (hc : ConvPoly v 4)
    (hn : ∀ n, 2 ≤ ‖v n‖ ∧ ‖v n‖ ≤ 2 * h0) (e01 : 2 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 2 * h0)
    (e12 : 2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 2 * h0) (e23 : 2 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤ 2 * h0)
    (e30 : 2 * h0 ≤ dist (v 3) (v 0) ∧ dist (v 3) (v 0) ≤ √8)
    (hd1 : √8 ≤ dist (v 0) (v 2)) (hd2 : dist (v 0) (v 2) ≤ 3.01) : 0.477 < tauP v 4 := by
  rw [q4_split hc, tauTri_swap (v 3) (v 2) (v 0)]
  have t1 := q4_tri_ear h057 (hn 1) (hn 0) (hn 2)
    ⟨by rw [dist_comm]; exact e01.1, by rw [dist_comm]; exact e01.2⟩ e12 hd1 hd2
  have t2 := q4_tri_pro h095 (hn 3) (hn 2) (hn 0) ⟨by rw [dist_comm]; exact e23.1, by rw [dist_comm]; exact e23.2⟩
    e30 (by rw [dist_comm]; exact hd1) (by rw [dist_comm]; exact hd2)
  rw [dist_comm] at t2
  linarith

/-! ## Theorem `main-local` (4) from `4M6` -/

/-- **The claim for the system `4M6`** (the distinguished edge `x 0 x 1 ∈ [2h₀, 3.01]`, the other edges standard,
both diagonals `≥ 3.01`), with the constant `0.477` of Theorem `main-local` (4) (the text proves `0.513`). -/
def Q4M6 : Prop :=
  ∀ x : ℕ → R3, LFan x 4 → (2 * h0 ≤ dist (x 0) (x 1) ∧ dist (x 0) (x 1) ≤ 3.01) →
    (∀ i, 1 ≤ i → i < 4 → dist (x i) (x (i + 1)) ≤ 2 * h0) → DiagGe x 4 3.01 → 0.477 ≤ tauP x 4

/-- **Theorem `main-local` (4) from `4M6`** (`4I3 ⇒ {4T4, 4M6}`): if a diagonal is `≤ 3.01`, `4T4` applies;
otherwise `4M6`. -/
theorem main_local_quad4_of_4M6 (h057 : Ineq.Entry0057) (h095 : Ineq.Entry0095) (hM6 : Q4M6) :
    ∀ x : ℕ → R3, LFan x 4 → EdgesPro x 4 → DiagGe x 4 √8 → 0.477 ≤ tauP x 4 := by
  intro x hL hP hD
  have s8 : √8 ≤ 3.01 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hn : ∀ n, 2 ≤ ‖x n‖ ∧ ‖x n‖ ≤ 2 * h0 := fun n => ⟨hL.norm_ge n, hL.norm_le n⟩
  have x4 : x 4 = x 0 := hL.conv.x_k
  have x5 : x 5 = x 1 := by have := hL.conv.per 1; rwa [show 1 + 4 = 5 from rfl] at this
  have e12 : 2 ≤ dist (x 1) (x 2) ∧ dist (x 1) (x 2) ≤ 2 * h0 :=
    ⟨lfan_sep_mod hL (by norm_num), hP.2.2 1 le_rfl (by norm_num)⟩
  have e23 : 2 ≤ dist (x 2) (x 3) ∧ dist (x 2) (x 3) ≤ 2 * h0 :=
    ⟨lfan_sep_mod hL (by norm_num), hP.2.2 2 (by norm_num) (by norm_num)⟩
  have e30 : 2 ≤ dist (x 3) (x 0) ∧ dist (x 3) (x 0) ≤ 2 * h0 := by
    have h := hP.2.2 3 (by norm_num) (by norm_num)
    rw [show 3 + 1 = 4 from rfl, x4] at h
    exact ⟨lfan_sep_mod hL (by norm_num), h⟩
  have d02 : √8 ≤ dist (x 0) (x 2) := lfan_diag2 hL hD 0
  have d13 : √8 ≤ dist (x 1) (x 3) := lfan_diag2 hL hD 1
  by_cases h02 : dist (x 0) (x 2) ≤ 3.01
  · exact (q4_T4a h057 h095 hL.conv hn ⟨hP.1, hP.2.1⟩ e12 e23 e30 d02 h02).le
  by_cases h13 : dist (x 1) (x 3) ≤ 3.01
  · -- the polygon started at `x 1`: the protracted edge is `y 3 y 0`
    rw [← tauP_shift hL.conv 1]
    have e30' : 2 * h0 ≤ dist (x (3 + 1)) (x (0 + 1)) ∧ dist (x (3 + 1)) (x (0 + 1)) ≤ √8 := by
      show 2 * h0 ≤ dist (x 4) (x 1) ∧ dist (x 4) (x 1) ≤ √8
      rw [x4]
      exact ⟨hP.1, hP.2.1⟩
    have e01' : 2 ≤ dist (x (0 + 1)) (x (1 + 1)) ∧ dist (x (0 + 1)) (x (1 + 1)) ≤ 2 * h0 := e12
    have e12' : 2 ≤ dist (x (1 + 1)) (x (2 + 1)) ∧ dist (x (1 + 1)) (x (2 + 1)) ≤ 2 * h0 := e23
    have e23' : 2 ≤ dist (x (2 + 1)) (x (3 + 1)) ∧ dist (x (2 + 1)) (x (3 + 1)) ≤ 2 * h0 := by
      show 2 ≤ dist (x 3) (x 4) ∧ dist (x 3) (x 4) ≤ 2 * h0
      rw [x4]
      exact e30
    exact (q4_T4b h057 h095 (hL.conv.shift 1) (fun n => hn _) e01' e12' e23' e30' d13 h13).le
  push Not at h02 h13
  refine hM6 x hL ⟨hP.1, le_trans hP.2.1 s8⟩ (fun i h1 h2 => hP.2.2 i h1 h2) ?_
  intro i j hij hj hn0
  rcases (by omega : (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h02.le
  · exact h13.le

/-! ## Terminal cases of `4M6` -/

/-- **`4T5`**: a diagonal `v 1 v 3` of length `3.01` with the edge `v 0 v 1 ∈ [2h₀, 3.01]` and the other edges
standard gives `τ > 0.513` (entries `9096461391`, `2445657182`). -/
theorem q4_T5 (h212 : Ineq.Entry0212) (h034 : Ineq.Entry0034) {v : ℕ → R3} (hc : ConvPoly v 4)
    (hn : ∀ n, 2 ≤ ‖v n‖ ∧ ‖v n‖ ≤ 2 * h0) (e01 : 2 * h0 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 3.01)
    (e12 : 2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 2 * h0) (e23 : 2 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤ 2 * h0)
    (e30 : 2 ≤ dist (v 3) (v 0) ∧ dist (v 3) (v 0) ≤ 2 * h0) (hd : dist (v 1) (v 3) = 3.01) : 0.513 < tauP v 4 := by
  have hh0 : h0 = 1.26 := rfl
  -- slice along `v 1 v 3`: the polygon started at `v 1`
  have hs := q4_split (hc.shift 1)
  rw [tauP_shift hc 1] at hs
  have y0 : v (0 + 1) = v 1 := rfl
  have y1 : v (1 + 1) = v 2 := rfl
  have y2 : v (2 + 1) = v 3 := rfl
  have y3 : v (3 + 1) = v 0 := hc.x_k
  simp only [y0, y1, y2, y3] at hs
  rw [hs, q4_tauTri_cyc (v 2), q4_tauTri_cyc (v 0)]
  have n1 := norm_sq_box (hn 1).1 (hn 1).2
  have n6 : ‖v 3 - v 1‖ ^ 2 = 3.01 * 3.01 := by rw [← dist_eq_norm, dist_comm, hd]; ring
  have b6 : 3.01 * 3.01 ≤ ‖v 3 - v 1‖ ^ 2 ∧ ‖v 3 - v 1‖ ^ 2 ≤ 3.01 * 3.01 := ⟨n6.ge, n6.le⟩
  -- the triangle `v 1, v 3, v 0` with the long edge (entry `9096461391`)
  have n05 : ‖v 0 - v 1‖ = dist (v 0) (v 1) := by rw [dist_eq_norm]
  have b5 : 6.3504 ≤ ‖v 0 - v 1‖ ^ 2 ∧ ‖v 0 - v 1‖ ^ 2 ≤ 3.01 * 3.01 := by
    rw [n05]
    constructor <;> nlinarith [dist_nonneg (x := v 0) (y := v 1)]
  have t1 := h212 (‖v 1‖ ^ 2) (‖v 3‖ ^ 2) (‖v 0‖ ^ 2) (‖v 0 - v 3‖ ^ 2) (‖v 0 - v 1‖ ^ 2) (‖v 3 - v 1‖ ^ 2) n1
    (norm_sq_box (hn 3).1 (hn 3).2) (norm_sq_box (hn 0).1 (hn 0).2) (sq_box e30.1 e30.2) b5 b6
  -- the triangle `v 1, v 3, v 2` (entry `2445657182`)
  have t2 := h034 (‖v 1‖ ^ 2) (‖v 3‖ ^ 2) (‖v 2‖ ^ 2) (‖v 2 - v 3‖ ^ 2) (‖v 2 - v 1‖ ^ 2) (‖v 3 - v 1‖ ^ 2) n1
    (norm_sq_box (hn 3).1 (hn 3).2) (norm_sq_box (hn 2).1 (hn 2).2)
    (by rw [norm_sub_rev]; exact sq_box e23.1 e23.2) (sq_box e12.1 e12.2) b6
  simp only [Ineq.unit6, Ineq.sqrt_x1] at t1 t2
  simp only [tauTri, sx]
  linarith

/-- **`4T5`** with the diagonal `v 0 v 2 = 3.01` (the edge `v 0 v 1 ∈ [2h₀, 3.01]`, the other edges standard):
`τ > 0.513`. -/
theorem q4_T5' (h212 : Ineq.Entry0212) (h034 : Ineq.Entry0034) {v : ℕ → R3} (hc : ConvPoly v 4)
    (hn : ∀ n, 2 ≤ ‖v n‖ ∧ ‖v n‖ ≤ 2 * h0) (e01 : 2 * h0 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 3.01)
    (e12 : 2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 2 * h0) (e23 : 2 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤ 2 * h0)
    (e30 : 2 ≤ dist (v 3) (v 0) ∧ dist (v 3) (v 0) ≤ 2 * h0) (hd : dist (v 0) (v 2) = 3.01) : 0.513 < tauP v 4 := by
  have hh0 : h0 = 1.26 := rfl
  rw [q4_split hc, q4_tauTri_cyc (v 1) (v 0) (v 2), q4_tauTri_cyc (v 3) (v 0) (v 2)]
  have n1 := norm_sq_box (hn 0).1 (hn 0).2
  have n6 : ‖v 2 - v 0‖ ^ 2 = 3.01 * 3.01 := by rw [← dist_eq_norm, dist_comm, hd]; ring
  have b6 : 3.01 * 3.01 ≤ ‖v 2 - v 0‖ ^ 2 ∧ ‖v 2 - v 0‖ ^ 2 ≤ 3.01 * 3.01 := ⟨n6.ge, n6.le⟩
  have n15 : ‖v 1 - v 0‖ = dist (v 0) (v 1) := by rw [dist_comm, dist_eq_norm]
  have b5 : 6.3504 ≤ ‖v 1 - v 0‖ ^ 2 ∧ ‖v 1 - v 0‖ ^ 2 ≤ 3.01 * 3.01 := by
    rw [n15]
    constructor <;> nlinarith [dist_nonneg (x := v 0) (y := v 1)]
  -- the triangle `v 0, v 2, v 1` with the long edge (entry `9096461391`)
  have t1 := h212 (‖v 0‖ ^ 2) (‖v 2‖ ^ 2) (‖v 1‖ ^ 2) (‖v 1 - v 2‖ ^ 2) (‖v 1 - v 0‖ ^ 2) (‖v 2 - v 0‖ ^ 2) n1
    (norm_sq_box (hn 2).1 (hn 2).2) (norm_sq_box (hn 1).1 (hn 1).2)
    (by rw [norm_sub_rev]; exact sq_box e12.1 e12.2) b5 b6
  -- the triangle `v 0, v 2, v 3` (entry `2445657182`)
  have t2 := h034 (‖v 0‖ ^ 2) (‖v 2‖ ^ 2) (‖v 3‖ ^ 2) (‖v 3 - v 2‖ ^ 2) (‖v 3 - v 0‖ ^ 2) (‖v 2 - v 0‖ ^ 2) n1
    (norm_sq_box (hn 2).1 (hn 2).2) (norm_sq_box (hn 3).1 (hn 3).2) (sq_box e23.1 e23.2)
    (by rw [norm_sub_rev]; exact sq_box e30.1 e30.2) b6
  simp only [Ineq.unit6, Ineq.sqrt_x1] at t1 t2
  simp only [tauTri, sx]
  linarith

/-- **The edge `2h₀`** (entry `8495326405`): four points with the edges `|a - b| = 2h₀`, `|b - c| = |c - d| = |d - a| =
2` cannot have both diagonals `≥ 3.01`. -/
theorem q4_T2h0 (h203 : Ineq.Entry0203) {a b c d : R3} (hab : dist a b = 2 * h0) (hbc : dist b c = 2)
    (hcd : dist c d = 2) (hda : dist d a = 2) (hac : 3.01 ≤ dist a c) (hbd : 3.01 ≤ dist b d) : False := by
  have hh0 : h0 = 1.26 := rfl
  have hac' : dist a c ≤ 4 := by
    have := dist_triangle a d c
    rw [dist_comm a d, hda, dist_comm d c, hcd] at this
    linarith
  have hbd' : dist b d ≤ 4 := by
    have := dist_triangle b c d
    rw [hbc, hcd] at this
    linarith
  have n1 : ‖a - d‖ = 2 := by rw [← dist_eq_norm, dist_comm, hda]
  have n2 : ‖c - d‖ = 2 := by rw [← dist_eq_norm, hcd]
  have n3 : ‖b - d‖ = dist b d := by rw [dist_eq_norm]
  have n4 : ‖b - c‖ = 2 := by rw [← dist_eq_norm, hbc]
  have n5 : ‖b - a‖ = 2 * h0 := by rw [← dist_eq_norm, dist_comm, hab]
  have n6 : ‖c - a‖ = dist a c := by rw [dist_comm, dist_eq_norm]
  have h := h203 (‖a - d‖ ^ 2) (‖c - d‖ ^ 2) (‖b - d‖ ^ 2) (‖b - c‖ ^ 2) (‖b - a‖ ^ 2) (‖c - a‖ ^ 2)
    (by rw [n1]; norm_num) (by rw [n2]; norm_num)
    (by rw [n3]; constructor <;> nlinarith [dist_nonneg (x := b) (y := d)]) (by rw [n4]; norm_num)
    (by rw [n5, hh0]; norm_num)
    (by rw [n6]; constructor <;> nlinarith [dist_nonneg (x := a) (y := c)])
  have hΔ := delta_nonneg (a - d) (c - d) (b - d)
  simp only [SX.delta, sx, sub_sub_sub_cancel_right] at hΔ
  linarith

end Kepler

#print axioms Kepler.q4_T4a
#print axioms Kepler.q4_T4b
#print axioms Kepler.main_local_quad4_of_4M6
#print axioms Kepler.q4_T5
#print axioms Kepler.q4_T5'
#print axioms Kepler.q4_T2h0
