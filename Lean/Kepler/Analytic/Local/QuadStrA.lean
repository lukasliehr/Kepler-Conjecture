import Kepler.Analytic.Local.QuadG

/-!
# Straight vertices (Section 7): tools

* `qs_tauD4`: `τ` (with dihedral angles) of a quadrilateral, written out.
* `perpTo p` is linear (`qs_perp_lin`), kills `p` (`qs_perp_self`), commutes with `-` (`qs_perp_neg`); hence the
  dihedral angles satisfy `dihV (-a) (-b) (-c) = dihV a b c` and, if `q = α p + β r`, the component of `q`
  orthogonal to `p` is `β` times that of `r` (`qs_perp_comb`).
* `qs_span`: a vector in the plane of `0, a, c` is a combination of `a`, `c` (Cramer's rule).
* `qs_tri`: `τ_tri` of a nondegenerate simplex in terms of its three dihedral angles.
* `qs_dihV_lt`: `Δ₄ > 0` makes the dihedral angle acute; `qs_acute37`: entry `2485876245b` (a corner with the
  distinguished edge), the analogue of `q4_acute` (entry `2485876245a`).
* `qs_sign`, `qs_sign_pos`: if `q = α p + β r` and the dihedral angle `dihV p q r` is `< π` (resp. `< π/2`), then
  `β ≥ 0` (resp. `β > 0`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- `τ` (with dihedral angles) of a quadrilateral, written out. -/
theorem qs_tauD4 (w : ℕ → R3) :
    tauD w 4 = rho ‖w 1‖ * dihV (w 1) (w 2) (w 0) + rho ‖w 2‖ * dihV (w 2) (w 3) (w 1) +
      rho ‖w 3‖ * dihV (w 3) (w 4) (w 2) + rho ‖w 4‖ * dihV (w 4) (w 5) (w 3) - 2 * (π + Ineq.sol0) := by
  simp only [tauD, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat]
  ring

/-! ## The components orthogonal to a vector -/

theorem qs_perp_lin (p q r : R3) (α β : ℝ) :
    perpTo p (α • q + β • r) = α • perpTo p q + β • perpTo p r := by
  simp only [perpTo, inner_add_right, real_inner_smul_right]
  module

theorem qs_perp_self {p : R3} (hp : p ≠ 0) : perpTo p p = 0 := by
  have h : ‖p‖ ^ 2 ≠ 0 := by positivity
  unfold perpTo
  rw [real_inner_self_eq_norm_sq, div_self h, one_smul, sub_self]

/-- If `q = α p + β r`, the component of `q` orthogonal to `p` is `β` times that of `r`. -/
theorem qs_perp_comb {p : R3} (r : R3) (α β : ℝ) (hp : p ≠ 0) :
    perpTo p (α • p + β • r) = β • perpTo p r := by
  rw [qs_perp_lin, qs_perp_self hp, smul_zero, zero_add]

theorem qs_perp_neg (a b : R3) : perpTo (-a) (-b) = -perpTo a b := by
  unfold perpTo
  rw [inner_neg_neg, norm_neg]
  module

/-- At a straight vertex `p = α q + β r` (`α ≠ 0`), the components of `q` and `r` orthogonal to `p` are
proportional. -/
theorem qs_perp_straight {p q r : R3} {α β : ℝ} (hα : α ≠ 0) (hp : p = α • q + β • r) (hp0 : p ≠ 0) :
    perpTo p q = (-β / α) • perpTo p r := by
  have h := qs_perp_lin p q r α β
  rw [← hp, qs_perp_self hp0] at h
  have h2 : α • perpTo p q = (-β) • perpTo p r := by
    rw [neg_smul, eq_neg_iff_add_eq_zero]
    exact h.symm
  calc perpTo p q = α⁻¹ • (α • perpTo p q) := by rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
    _ = (-β / α) • perpTo p r := by rw [h2, smul_smul, div_eq_inv_mul]

theorem qs_dihV_neg (a b c : R3) : dihV (-a) (-b) (-c) = dihV a b c := by
  unfold dihV
  rw [qs_perp_neg, qs_perp_neg, angle_neg_neg]

theorem qs_dihV_comm (a b c : R3) : dihV a b c = dihV a c b := by
  unfold dihV
  exact angle_comm _ _

/-- The dihedral angle at a straight vertex `p = α q + β r` (`α, β > 0`) is `π`. -/
theorem qs_dihV_pi {p q r : R3} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : p = α • q + β • r) (hp0 : p ≠ 0)
    (hr : perpTo p r ≠ 0) : dihV p q r = π := by
  have hneg : -β / α < 0 := by rw [neg_div]; exact neg_neg_of_pos (div_pos hβ hα)
  unfold dihV
  rw [qs_perp_straight hα.ne' hp hp0, angle_smul_left_of_neg _ _ hneg, angle_neg_self_of_nonzero hr]

/-! ## Planes and simplices -/

/-- A vector in the plane of `0, a, c` (with `a`, `c` independent) is a combination of `a` and `c`. -/
theorem qs_span {a b c : R3} (hd : det3 a b c = 0) (hi : Indep2 a c) : ∃ α β : ℝ, b = α • a + β • c := by
  have hG : det3 a c (cross a c) ≠ 0 := by
    rw [det3_eq_inner_cross, real_inner_self_eq_norm_sq, norm_cross_sq]
    exact hi
  have h0 : det3 a c b = 0 := by rw [det3_swap23, hd, neg_zero]
  have hc := cramer a c (cross a c) b
  rw [h0, zero_smul, add_zero] at hc
  refine ⟨det3 b c (cross a c) / det3 a c (cross a c), det3 a b (cross a c) / det3 a c (cross a c), ?_⟩
  rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← hc, smul_smul, inv_mul_cancel₀ hG,
    one_smul]

/-- **`τ_tri` of a nondegenerate simplex** in terms of its dihedral angles. -/
theorem qs_tri {a b c : R3} (hd : det3 a b c ≠ 0) :
    tauTri (sx a b c) =
      rho ‖a‖ * dihV a b c + rho ‖b‖ * dihV b c a + rho ‖c‖ * dihV c a b - (π + Ineq.sol0) := by
  have h1 : 0 < (sx a b c).delta := by rw [delta_eq]; positivity
  have h2 : 0 < (sx b c a).delta := by rw [delta_eq, det3_cyc]; positivity
  have h3 : 0 < (sx c a b).delta := by rw [delta_eq, det3_cyc, det3_cyc]; positivity
  rw [dihV_eq_dihatn a b c h1, dihV_eq_dihatn b c a h2, dihV_eq_dihatn c a b h3]
  simp only [tauTri, Ineq.rhazimatn_x, Ineq.rhazim2atn_x, Ineq.rhazim3atn_x, sx, sqrt_norm_sq, rho_fun_eq,
    const1_mul_pi, norm_sub_rev a b, norm_sub_rev a c, norm_sub_rev b c]

/-! ## Acute dihedral angles and signs -/

/-- `Δ₄ > 0`: the dihedral angle is acute. -/
theorem qs_dihV_lt {p q r : R3} (hp : p ≠ 0) (h : 0 < ‖p‖ ^ 2 * ⟪q, r⟫ - ⟪p, q⟫ * ⟪p, r⟫) :
    dihV p q r < π / 2 := by
  have hi : 0 < ⟪perpTo p q, perpTo p r⟫ := by
    rw [inner_perpTo p q r hp]
    have : 0 < ‖p‖ ^ 2 := by positivity
    exact div_pos h this
  have hx : perpTo p q ≠ 0 := fun h0 => by rw [h0, inner_zero_left] at hi; exact lt_irrefl 0 hi
  have hy : perpTo p r ≠ 0 := fun h0 => by rw [h0, inner_zero_right] at hi; exact lt_irrefl 0 hi
  unfold dihV InnerProductGeometry.angle
  rw [Real.arccos_lt_pi_div_two]
  exact div_pos hi (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))

/-- **Entry `2485876245b`**: at a vertex `p` of a quadrilateral with the edge `pq ∈ [2, 3.01]`, the standard edge
`qr` and the diagonal `pr ≥ 3.01` (norms in `[2, 2h₀]`), the dihedral angle of `{0, p, q, r}` along `0p` is acute. -/
theorem qs_acute37 (h037 : Ineq.Entry0037) {p q r : R3} (hp : 2 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * h0)
    (hq : 2 ≤ ‖q‖ ∧ ‖q‖ ≤ 2 * h0) (hr : 2 ≤ ‖r‖ ∧ ‖r‖ ≤ 2 * h0)
    (hpq : 2 ≤ dist p q ∧ dist p q ≤ 3.01) (hqr : 2 ≤ dist q r ∧ dist q r ≤ 2 * h0) (hpr : 3.01 ≤ dist p r) :
    0 < ‖p‖ ^ 2 * ⟪q, r⟫ - ⟪p, q⟫ * ⟪p, r⟫ := by
  have hh0 : h0 = 1.26 := rfl
  have e5 : ‖r - p‖ = dist p r := by rw [dist_comm, dist_eq_norm]
  have e6 : ‖q - p‖ = dist p q := by rw [dist_comm, dist_eq_norm]
  have hle : dist p r ≤ ‖p‖ + ‖r‖ := by rw [dist_eq_norm]; exact norm_sub_le p r
  have b5 : 3.01 * 3.01 ≤ ‖r - p‖ ^ 2 ∧ ‖r - p‖ ^ 2 ≤ 2 * 2.52 * 2 * 2.52 := by
    rw [e5]
    rw [hh0] at hp hr
    constructor <;> nlinarith [dist_nonneg (x := p) (y := r)]
  have b6 : 4 ≤ ‖q - p‖ ^ 2 ∧ ‖q - p‖ ^ 2 ≤ 3.01 * 3.01 := by
    rw [e6]
    constructor <;> nlinarith [dist_nonneg (x := p) (y := q)]
  have h := h037 (‖p‖ ^ 2) (‖q‖ ^ 2) (‖r‖ ^ 2) (‖r - q‖ ^ 2) (‖r - p‖ ^ 2) (‖q - p‖ ^ 2)
    (norm_sq_box hp.1 hp.2) (norm_sq_box hq.1 hq.2) (norm_sq_box hr.1 hr.2) (sq_box hqr.1 hqr.2) b5 b6
  have e4 := delta4_eq p q r
  have e := delta_eq p q r
  simp only [SX.delta4, SX.delta, sx] at e4 e
  rcases h with h | h
  · linarith
  · nlinarith [sq_nonneg (det3 p q r)]

/-- If `q = α p + β r` and `dihV p q r < π`, then `β ≥ 0`. -/
theorem qs_sign {p q r : R3} {α β : ℝ} (hq : q = α • p + β • r) (hp : p ≠ 0) (hr : perpTo p r ≠ 0)
    (h : dihV p q r < π) : 0 ≤ β := by
  by_contra hβ
  push Not at hβ
  have e : perpTo p q = β • perpTo p r := by rw [hq]; exact qs_perp_comb r α β hp
  unfold dihV at h
  rw [e, angle_smul_left_of_neg _ _ hβ, angle_neg_self_of_nonzero hr] at h
  exact lt_irrefl _ h

/-- If `q = α p + β r` and `dihV p q r < π / 2`, then `β > 0`. -/
theorem qs_sign_pos {p q r : R3} {α β : ℝ} (hq : q = α • p + β • r) (hp : p ≠ 0) (hr : perpTo p r ≠ 0)
    (h : dihV p q r < π / 2) : 0 < β := by
  have h0 := qs_sign hq hp hr (by linarith [Real.pi_pos])
  rcases h0.lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    have e : perpTo p q = β • perpTo p r := by rw [hq]; exact qs_perp_comb r α β hp
    unfold dihV at h
    rw [e, ← h1, zero_smul, angle_zero_left] at h
    exact lt_irrefl _ h

end Kepler

#print axioms Kepler.qs_tauD4
#print axioms Kepler.qs_span
#print axioms Kepler.qs_tri
#print axioms Kepler.qs_acute37
#print axioms Kepler.qs_sign_pos
#print axioms Kepler.qs_dihV_pi
