import Kepler.Analytic.Local.QuadMore

/-!
# The systems `4M7` and `4M8` (Section 7): bounds, symmetries, terminal triangles

`4M7` (two adjacent edges `v 3 v 0`, `v 0 v 1 ∈ [2h₀, 3.01]`) and `4M8` (two opposite edges `v 0 v 1`,
`v 2 v 3 ∈ [2h₀, 3.01]`), the other edges standard, both diagonals `≥ 3.01`, as the closed sets of configurations
`QG lo7 hi7 3.01` and `QG lo8 hi8 3.01` (`Local/QuadGen.lean`).

* `m78_tauD_shift`: `τ` (with dihedral angles) does not depend on the starting vertex.
* `m78_qr_mem`: the reflection `qr` (`Local/QuadRefl.lean`) for general edge bounds.
* `m78_lfan`: a strictly convex configuration of `QG` is a local fan.
* The terminal triangles `3T1` at `y₄ = 3.01` (`m78_3T1`) and `3T7` (`m78_3T7`), and `m78_short_diag`
  (entry `2171548893`): a quadrilateral with the edges `3.01, 2, 3.01, 2` has a diagonal `< 3.62`.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-! ## The edge bounds -/

/-- The lower bounds of the edges of `4M7`: `2h₀` for `v 0 v 1` and `v 3 v 0`, `2` for the others. -/
noncomputable def lo7 (n : ℕ) : ℝ := if n % 4 = 0 ∨ n % 4 = 3 then 2 * h0 else 2

/-- The upper bounds of the edges of `4M7`: `3.01` for `v 0 v 1` and `v 3 v 0`, `2h₀` for the others. -/
noncomputable def hi7 (n : ℕ) : ℝ := if n % 4 = 0 ∨ n % 4 = 3 then 3.01 else 2 * h0

/-- The lower bounds of the edges of `4M8`: `2h₀` for `v 0 v 1` and `v 2 v 3`, `2` for the others. -/
noncomputable def lo8 (n : ℕ) : ℝ := if n % 2 = 0 then 2 * h0 else 2

/-- The upper bounds of the edges of `4M8`: `3.01` for `v 0 v 1` and `v 2 v 3`, `2h₀` for the others. -/
noncomputable def hi8 (n : ℕ) : ℝ := if n % 2 = 0 then 3.01 else 2 * h0

theorem lo7_per (n : ℕ) : lo7 (n + 4) = lo7 n := by unfold lo7; rw [show (n + 4) % 4 = n % 4 by omega]
theorem hi7_per (n : ℕ) : hi7 (n + 4) = hi7 n := by unfold hi7; rw [show (n + 4) % 4 = n % 4 by omega]
theorem lo8_per2 (n : ℕ) : lo8 (n + 2) = lo8 n := by unfold lo8; rw [show (n + 2) % 2 = n % 2 by omega]
theorem hi8_per2 (n : ℕ) : hi8 (n + 2) = hi8 n := by unfold hi8; rw [show (n + 2) % 2 = n % 2 by omega]
theorem lo8_per (n : ℕ) : lo8 (n + 4) = lo8 n := by rw [show n + 4 = n + 2 + 2 by ring, lo8_per2, lo8_per2]
theorem hi8_per (n : ℕ) : hi8 (n + 4) = hi8 n := by rw [show n + 4 = n + 2 + 2 by ring, hi8_per2, hi8_per2]

theorem lo7_0 : lo7 0 = 2 * h0 := by norm_num [lo7]
theorem lo7_1 : lo7 1 = 2 := by norm_num [lo7]
theorem lo7_2 : lo7 2 = 2 := by norm_num [lo7]
theorem lo7_3 : lo7 3 = 2 * h0 := by norm_num [lo7]
theorem hi7_0 : hi7 0 = 3.01 := by norm_num [hi7]
theorem hi7_1 : hi7 1 = 2 * h0 := by norm_num [hi7]
theorem hi7_2 : hi7 2 = 2 * h0 := by norm_num [hi7]
theorem hi7_3 : hi7 3 = 3.01 := by norm_num [hi7]
theorem lo8_0 : lo8 0 = 2 * h0 := by norm_num [lo8]
theorem lo8_1 : lo8 1 = 2 := by norm_num [lo8]
theorem lo8_2 : lo8 2 = 2 * h0 := by norm_num [lo8]
theorem lo8_3 : lo8 3 = 2 := by norm_num [lo8]
theorem hi8_0 : hi8 0 = 3.01 := by norm_num [hi8]
theorem hi8_1 : hi8 1 = 2 * h0 := by norm_num [hi8]
theorem hi8_2 : hi8 2 = 3.01 := by norm_num [hi8]
theorem hi8_3 : hi8 3 = 2 * h0 := by norm_num [hi8]

theorem lo7_ge (n : ℕ) : 2 ≤ lo7 n := by
  have hh : h0 = 1.26 := rfl
  unfold lo7; split_ifs <;> norm_num [hh]

theorem hi7_lt (n : ℕ) : hi7 n < 4 := by
  have hh : h0 = 1.26 := rfl
  unfold hi7; split_ifs <;> norm_num [hh]

theorem lo8_ge (n : ℕ) : 2 ≤ lo8 n := by
  have hh : h0 = 1.26 := rfl
  unfold lo8; split_ifs <;> norm_num [hh]

theorem hi8_lt (n : ℕ) : hi8 n < 4 := by
  have hh : h0 = 1.26 := rfl
  unfold hi8; split_ifs <;> norm_num [hh]

/-! ## Symmetries -/

/-- `τ` (with dihedral angles) of a quadrilateral started at the next vertex. -/
theorem m78_tauD_shift1 {v : ℕ → R3} (hp : ∀ n, v (n + 4) = v n) :
    tauD (fun n => v (n + 1)) 4 = tauD v 4 := by
  have v4 : v 4 = v 0 := hp 0
  have v5 : v 5 = v 1 := hp 1
  have v6 : v 6 = v 2 := hp 2
  rw [qs_tauD4, qs_tauD4]
  simp only [Nat.reduceAdd, v4, v5, v6]
  ring

/-- **`τ` does not depend on the starting vertex.** -/
theorem m78_tauD_shift {v : ℕ → R3} (hp : ∀ n, v (n + 4) = v n) (m : ℕ) :
    tauD (fun n => v (n + m)) 4 = tauD v 4 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp' : ∀ n, (fun k => v (k + m)) (n + 4) = (fun k => v (k + m)) n := fun n => by
      show v (n + 4 + m) = v (n + m)
      rw [show n + 4 + m = n + m + 4 by ring, hp]
    have h1 := m78_tauD_shift1 (v := fun k => v (k + m)) hp'
    have e : (fun n => v (n + (m + 1))) = (fun n => (fun k => v (k + m)) (n + 1)) :=
      funext fun n => by show v (n + (m + 1)) = v (n + 1 + m); rw [show n + (m + 1) = n + 1 + m by ring]
    rw [e, h1, ih]

/-- **The reflection `qr`** maps `QG lo hi dl` to `QG lo' hi' dl` with the edge bounds permuted as the edges
(`v 0 v 1 ↦ v 0 v 1`, `v 1 v 2 ↦ v 3 v 0`, `v 2 v 3 ↦ v 2 v 3`, `v 3 v 0 ↦ v 1 v 2`). -/
theorem m78_qr_mem {lo hi lo' hi' : ℕ → ℝ} {dl : ℝ} (hlo' : ∀ n, lo' (n + 4) = lo' n)
    (hhi' : ∀ n, hi' (n + 4) = hi' n) (l0 : lo' 0 = lo 0) (l1 : lo' 1 = lo 3) (l2 : lo' 2 = lo 2)
    (l3 : lo' 3 = lo 1) (u0 : hi' 0 = hi 0) (u1 : hi' 1 = hi 3) (u2 : hi' 2 = hi 2) (u3 : hi' 3 = hi 1)
    {v : ℕ → R3} (hv : v ∈ QG lo hi dl) : qr v ∈ QG lo' hi' dl := by
  obtain ⟨hp, hn, he, hd, hdet⟩ := hv
  have v4 : v 4 = v 0 := hp 0
  have v5 : v 5 = v 1 := hp 1
  have q0 : qr v 0 = -v 1 := by rw [qr_0, v5]
  have q1 : qr v 1 = -v 0 := by rw [qr_1, v4]
  have q4 : qr v 4 = -v 1 := by rw [qr_4, v5]
  have q5 : qr v 5 = -v 0 := by rw [qr_5, v4]
  have e01 : lo 0 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ hi 0 := he 0
  have e12 : lo 1 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ hi 1 := he 1
  have e23 : lo 2 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤ hi 2 := he 2
  have e30 : lo 3 ≤ dist (v 3) (v 0) ∧ dist (v 3) (v 0) ≤ hi 3 := by
    have h : lo 3 ≤ dist (v 3) (v 4) ∧ dist (v 3) (v 4) ≤ hi 3 := he 3
    rwa [v4] at h
  have d02 : dl ≤ dist (v 0) (v 2) := hd 0
  have d13 : dl ≤ dist (v 1) (v 3) := hd 1
  have t0 : 0 ≤ det3 (v 0) (v 1) (v 2) := hdet 0
  have t1 : 0 ≤ det3 (v 1) (v 2) (v 3) := hdet 1
  have t2 : 0 ≤ det3 (v 2) (v 3) (v 0) := by
    have h : 0 ≤ det3 (v 2) (v 3) (v 4) := hdet 2
    rwa [v4] at h
  have t3 : 0 ≤ det3 (v 3) (v 0) (v 1) := by
    have h : 0 ≤ det3 (v 3) (v 4) (v 5) := hdet 3
    rwa [v4, v5] at h
  refine qg_mem_of hlo' hhi' (qr_per v) fun n hn4 => ?_
  interval_cases n
  · show (2 ≤ ‖qr v 0‖ ∧ ‖qr v 0‖ ≤ 2 * h0) ∧
      (lo' 0 ≤ dist (qr v 0) (qr v 1) ∧ dist (qr v 0) (qr v 1) ≤ hi' 0) ∧
      dl ≤ dist (qr v 0) (qr v 2) ∧ 0 ≤ det3 (qr v 0) (qr v 1) (qr v 2)
    rw [q0, q1, qr_2, norm_neg, dist_neg_neg, dist_neg_neg, qr_det, dist_comm (v 1) (v 0), l0, u0]
    exact ⟨hn 1, e01, d13, t3⟩
  · show (2 ≤ ‖qr v 1‖ ∧ ‖qr v 1‖ ≤ 2 * h0) ∧
      (lo' 1 ≤ dist (qr v 1) (qr v 2) ∧ dist (qr v 1) (qr v 2) ≤ hi' 1) ∧
      dl ≤ dist (qr v 1) (qr v 3) ∧ 0 ≤ det3 (qr v 1) (qr v 2) (qr v 3)
    rw [q1, qr_2, qr_3, norm_neg, dist_neg_neg, dist_neg_neg, qr_det, dist_comm (v 0) (v 3), l1, u1]
    exact ⟨hn 0, e30, d02, t2⟩
  · show (2 ≤ ‖qr v 2‖ ∧ ‖qr v 2‖ ≤ 2 * h0) ∧
      (lo' 2 ≤ dist (qr v 2) (qr v 3) ∧ dist (qr v 2) (qr v 3) ≤ hi' 2) ∧
      dl ≤ dist (qr v 2) (qr v 4) ∧ 0 ≤ det3 (qr v 2) (qr v 3) (qr v 4)
    rw [qr_2, qr_3, q4, norm_neg, dist_neg_neg, dist_neg_neg, qr_det, dist_comm (v 3) (v 2),
      dist_comm (v 3) (v 1), l2, u2]
    exact ⟨hn 3, e23, d13, t1⟩
  · show (2 ≤ ‖qr v 3‖ ∧ ‖qr v 3‖ ≤ 2 * h0) ∧
      (lo' 3 ≤ dist (qr v 3) (qr v 4) ∧ dist (qr v 3) (qr v 4) ≤ hi' 3) ∧
      dl ≤ dist (qr v 3) (qr v 5) ∧ 0 ≤ det3 (qr v 3) (qr v 4) (qr v 5)
    rw [qr_3, q4, q5, norm_neg, dist_neg_neg, dist_neg_neg, qr_det, dist_comm (v 2) (v 1),
      dist_comm (v 2) (v 0), l3, u3]
    exact ⟨hn 2, e12, d02, t0⟩

/-- A strictly convex configuration of `QG` (edges and diagonals `≥ 2`) is a local fan. -/
theorem m78_lfan {lo hi : ℕ → ℝ} {dl : ℝ} {v : ℕ → R3} (hv : v ∈ QG lo hi dl) (hc : ConvPoly v 4)
    (hlo : ∀ n, 2 ≤ lo n) (hdl : 2 ≤ dl) : LFan v 4 := by
  have v4 : v 4 = v 0 := hv.1 0
  have E : ∀ n, 2 ≤ dist (v n) (v (n + 1)) := fun n => le_trans (hlo n) (hv.2.2.1 n).1
  have D : ∀ n, 2 ≤ dist (v n) (v (n + 2)) := fun n => le_trans hdl (hv.2.2.2.1 n)
  have key : ∀ i j, i < j → j < 4 → 2 ≤ dist (v i) (v j) := by
    intro i j hij hj
    interval_cases j <;> interval_cases i
    · exact E 0
    · exact D 0
    · exact E 1
    · rw [dist_comm]
      have h : 2 ≤ dist (v 3) (v 4) := E 3
      rwa [v4] at h
    · exact D 1
    · exact E 2
  refine ⟨hc, fun i => (hv.2.1 i).1, fun i => (hv.2.1 i).2, fun i j hi hj hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h hj
  · rw [dist_comm]
    exact key j i h hi

/-! ## Terminal triangles -/

/-- **`3T1`** at `y₄ = 3.01` (entry `3603097872`): `|b - c| = 3.01`, the other edges standard: `τ_tri > 0.11`. -/
theorem m78_3T1 (h057 : Ineq.Entry0057) {a b c : R3} (na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 2 * h0)
    (nb : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 2 * h0) (nc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 2 * h0) (hab : 2 ≤ dist a b ∧ dist a b ≤ 2 * h0)
    (hac : 2 ≤ dist a c ∧ dist a c ≤ 2 * h0) (hbc : dist b c = 3.01) : 0.11 < tauTri (sx a b c) := by
  have n4 : ‖c - b‖ = 3.01 := by rw [← dist_eq_norm, dist_comm, hbc]
  have s4 : ‖c - b‖ ^ 2 = 3.01 * 3.01 := by rw [n4]; ring
  have e := h057 (‖a‖ ^ 2) (‖b‖ ^ 2) (‖c‖ ^ 2) (‖c - b‖ ^ 2) (‖c - a‖ ^ 2) (‖b - a‖ ^ 2)
    (norm_sq_box na.1 na.2) (norm_sq_box nb.1 nb.2) (norm_sq_box nc.1 nc.2) ⟨by rw [s4]; norm_num, s4.le⟩
    (sq_box hac.1 hac.2) (sq_box hab.1 hab.2)
  rcases e with e | e
  · have hs : √(‖c - b‖ ^ 2) = 3.01 := by rw [Real.sqrt_sq (norm_nonneg _), n4]
    simp only [Ineq.unit6, Ineq.sqrt_x4, hs] at e
    simp only [tauTri, sx]
    linarith
  · have hD : 0 ≤ (sx a b c).delta := by rw [delta_eq]; positivity
    simp only [SX.delta, sx] at hD
    linarith

/-- **`3T7`** (entry `2468307358`): `|a - b| = 2`, `|a - c| = 3.01`, `|b - c| ∈ [3.01, 3.62]`: `τ_tri > 0.2565`. -/
theorem m78_3T7 (h035 : Ineq.Entry0035) {a b c : R3} (na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 2 * h0)
    (nb : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 2 * h0) (nc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 2 * h0) (hab : dist a b = 2) (hac : dist a c = 3.01)
    (hbc : 3.01 ≤ dist b c ∧ dist b c ≤ 3.62) : 0.2565 < tauTri (sx a b c) := by
  have e4 : ‖c - b‖ = dist b c := by rw [dist_comm, dist_eq_norm]
  have e5 : ‖c - a‖ ^ 2 = 3.01 * 3.01 := by rw [← dist_eq_norm, dist_comm, hac]; ring
  have e6 : ‖b - a‖ ^ 2 = 4 := by rw [← dist_eq_norm, dist_comm, hab]; norm_num
  have b4 : 3.01 * 3.01 ≤ ‖c - b‖ ^ 2 ∧ ‖c - b‖ ^ 2 ≤ 3.62 * 3.62 := by
    rw [e4]
    constructor <;> nlinarith [hbc.1, hbc.2]
  have e := h035 (‖a‖ ^ 2) (‖b‖ ^ 2) (‖c‖ ^ 2) (‖c - b‖ ^ 2) (‖c - a‖ ^ 2) (‖b - a‖ ^ 2)
    (norm_sq_box na.1 na.2) (norm_sq_box nb.1 nb.2) (norm_sq_box nc.1 nc.2) b4 ⟨e5.ge, e5.le⟩ ⟨e6.ge, e6.le⟩
  simp only [Ineq.unit6] at e
  simp only [tauTri, sx]
  linarith

/-- **Entry `2171548893`**: four points with `|a - b| = 3.01`, `|b - c| = 2`, `|c - d| = 3.01`, `|d - a| = 2` (norms
`≤ 2h₀`) have a diagonal `< 3.62` (otherwise `Δ < 0`, while `Δ = 4 det² ≥ 0`). -/
theorem m78_short_diag (h029 : Ineq.Entry0029) {a b c d : R3} (na : ‖a‖ ≤ 2 * h0) (nb : ‖b‖ ≤ 2 * h0)
    (nc : ‖c‖ ≤ 2 * h0) (nd : ‖d‖ ≤ 2 * h0) (hab : dist a b = 3.01) (hbc : dist b c = 2) (hcd : dist c d = 3.01)
    (hda : dist d a = 2) : dist a c < 3.62 ∨ dist b d < 3.62 := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hh : h0 = 1.26 := rfl
  have hac6 : dist a c ≤ 6 := by
    have : dist a c ≤ ‖a‖ + ‖c‖ := by rw [dist_eq_norm]; exact norm_sub_le a c
    rw [hh] at na nc
    linarith
  have hbd6 : dist b d ≤ 6 := by
    have : dist b d ≤ ‖b‖ + ‖d‖ := by rw [dist_eq_norm]; exact norm_sub_le b d
    rw [hh] at nb nd
    linarith
  have hD : 0 ≤ (sx (d - a) (b - a) (c - a)).delta := by rw [delta_eq]; positivity
  simp only [SX.delta, sx, sub_sub_sub_cancel_right] at hD
  have e1 : ‖d - a‖ ^ 2 = 4 := by rw [← dist_eq_norm, hda]; norm_num
  have e2 : ‖b - a‖ ^ 2 = 3.01 * 3.01 := by rw [← dist_eq_norm, dist_comm, hab]; ring
  have e4 : ‖c - b‖ ^ 2 = 4 := by rw [← dist_eq_norm, dist_comm, hbc]; norm_num
  have e5 : ‖c - d‖ ^ 2 = 3.01 * 3.01 := by rw [← dist_eq_norm, hcd]; ring
  have b3 : 3.62 * 3.62 ≤ ‖c - a‖ ^ 2 ∧ ‖c - a‖ ^ 2 ≤ 6 * 6 := by
    rw [← dist_eq_norm, dist_comm]
    constructor <;> nlinarith
  have b6 : 3.62 * 3.62 ≤ ‖b - d‖ ^ 2 ∧ ‖b - d‖ ^ 2 ≤ 6 * 6 := by
    rw [← dist_eq_norm]
    constructor <;> nlinarith
  have := h029 _ _ _ _ _ _ ⟨e1.ge, e1.le⟩ ⟨e2.ge, e2.le⟩ b3 ⟨e4.ge, e4.le⟩ ⟨e5.ge, e5.le⟩ b6
  linarith

end Kepler

#print axioms Kepler.m78_tauD_shift
#print axioms Kepler.m78_qr_mem
#print axioms Kepler.m78_lfan
#print axioms Kepler.m78_3T1
#print axioms Kepler.m78_3T7
#print axioms Kepler.m78_short_diag
