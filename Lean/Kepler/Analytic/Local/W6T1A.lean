import Kepler.Analytic.Local.Hex6T1
import Kepler.Analytic.Local.PStrBase
import Kepler.Analytic.Local.W6T1Stmt

/-!
# Lemma `6T1` for weakly convex hexagons (Section 7): the outer simplices

For a configuration `v` of the closed hexagon system `PG 6 loP hiP6 3.01` with all edges `2`, an outer simplex
(apex `v (n+1)`, base `v n v (n+2)`) may be flat (`v (n+1)` straight). Its `τ` is then not `tauTri` (the arc tangent
formula of the list returns `π/2` when `Δ = 0`) but the value `w6G` with the dihedral angles `π, 0, 0`:

* `w6G a b c`: `τ` of a triangle with the dihedral angles (`= tauTri (sx a b c)` if `det3 a b c ≠ 0`, `qs_tri`);
* `w6G_ge`: `τ ≥ -σ₀` for a nondegenerate triangle (Girard's formula: the angle sum is `≥ π`);
* `w6G_flat`: a flat triangle (`a = α b + β c`, `α, β > 0`) has `τ = (ρ(|a|) - 1)π - σ₀`;
* `w6_outer_flat`: a flat outer simplex is in the regime `0` (`Δ(2) > 0`, `td_root`) or `4` (`Δ(2) = 0`); `Δ(2) < 0`
  is impossible (`w6_D0_nonneg`, the identity of `h6_D0_pos`);
* `w6_outer`: every outer simplex is in a regime (`h6_outer` when it is not flat), and `τ ≥ -σ₀` (`w6_outer_ge`);
* `w6_short`: the short diagonals are `< 3.915` (entry `6459846571`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- `τ` of a triangle with the dihedral angles. -/
noncomputable def w6G (a b c : R3) : ℝ :=
  rho ‖a‖ * dihV a b c + rho ‖b‖ * dihV b c a + rho ‖c‖ * dihV c a b - (π + Ineq.sol0)

theorem w6G_eq {a b c : R3} (hd : det3 a b c ≠ 0) : tauTri (sx a b c) = w6G a b c := qs_tri hd

/-- **`τ ≥ -σ₀`** for a nondegenerate triangle with norms `≥ 2`. -/
theorem w6G_ge {a b c : R3} (hd : det3 a b c ≠ 0) (na : 2 ≤ ‖a‖) (nb : 2 ≤ ‖b‖) (nc : 2 ≤ ‖c‖) :
    -Ineq.sol0 ≤ w6G a b c := by
  have hs := solid_triCone a b c hd
  have h0 : 0 ≤ solid (triCone a b c) := by unfold solid; exact mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  have q1 := mul_nonneg (sub_nonneg.2 (h6_rho_ge na)) (angle_nonneg (perpTo a b) (perpTo a c))
  have q2 := mul_nonneg (sub_nonneg.2 (h6_rho_ge nb)) (angle_nonneg (perpTo b c) (perpTo b a))
  have q3 := mul_nonneg (sub_nonneg.2 (h6_rho_ge nc)) (angle_nonneg (perpTo c a) (perpTo c b))
  unfold w6G
  unfold dihV at hs ⊢
  nlinarith

/-- **A flat triangle**: `a = α b + β c` with `α, β > 0` has `τ = (ρ(|a|) - 1)π - σ₀`. -/
theorem w6G_flat {a b c : R3} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : a = α • b + β • c) (hi : Indep2 b c)
    (hia : Indep2 a c) : w6G a b c = (rho ‖a‖ - 1) * π - Ineq.sol0 := by
  have hb0 : b ≠ 0 := hi.ne_zero
  have hc0 : c ≠ 0 := hi.symm.ne_zero
  have e1 : dihV a b c = π := qs_dihV_pi hα hβ ha hia.ne_zero (perpTo_ne_zero hia)
  have e2 : dihV b c a = 0 := by
    unfold dihV
    rw [ha, qs_perp_comb c α β hb0, angle_smul_right_of_pos _ _ hβ, angle_self (perpTo_ne_zero hi)]
  have e3 : dihV c a b = 0 := by
    unfold dihV
    rw [ha, add_comm, qs_perp_comb b β α hc0, angle_smul_left_of_pos _ _ hα, angle_self (perpTo_ne_zero hi.symm)]
  unfold w6G
  rw [e1, e2, e3]
  ring

/-- `Δ(2) ≥ 0` for an outer simplex with `Δ ≥ 0` at some apex norm `z ≥ 2` (the identity of `h6_D0_pos`). -/
theorem w6_D0_nonneg {a b t z : ℝ} (ha : 4 ≤ a ∧ a ≤ 6.3504) (hb : 4 ≤ b ∧ b ≤ 6.3504)
    (ht : 3.01 * 3.01 ≤ t ∧ t ≤ 3.915 * 3.915) (hz : 2 ≤ z) (hD : 0 ≤ tdD a b t z) : 0 ≤ tdD a b t 2 := by
  by_contra hc
  push Not at hc
  have e0 := h6_D0_id a b t
  have e1 := h6_Dz_id a b t z
  have p1 : 0 ≤ (a - 4) * (b - 4) * (16 - t) :=
    mul_nonneg (mul_nonneg (by linarith [ha.1]) (by linarith [hb.1])) (by linarith [ht.2])
  have p2 : 0 < 4 * (t - 4) * (16 - t) :=
    mul_pos (mul_pos (by norm_num) (by linarith [ht.1])) (by linarith [ht.2])
  have hst : a + b - t < 0 := by
    by_contra h
    push Not at h
    have : 0 ≤ 4 * (a + b - t) * (16 - a - b) :=
      mul_nonneg (mul_nonneg (by norm_num) h) (by linarith [ha.2, hb.2])
    linarith
  have hz2 : 4 ≤ z ^ 2 := by nlinarith
  have p3 : (z ^ 2 - 4) * t * (a + b + 4 - t - z ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith [ht.1])) (by linarith)
  linarith

/-- `(ρ(z) - 1)π - σ₀ = σ₀ (z - 2h₀)/(2h₀ - 2)`. -/
theorem w6_phi (z : ℝ) : (rho z - 1) * π - Ineq.sol0 = Ineq.sol0 * (z - 2.52) / 0.52 := by
  have hh : h0 = 1.26 := rfl
  have hπ : π ≠ 0 := Real.pi_ne_zero
  unfold rho
  rw [hh]
  field_simp
  ring

/-- **A flat outer simplex is in a regime** (`0` if `Δ(2) > 0`, `4` if `Δ(2) = 0`). -/
theorem w6_outer_flat {a b t z : ℝ} (ha : 4 ≤ a ∧ a ≤ 6.3504) (hb : 4 ≤ b ∧ b ≤ 6.3504)
    (ht : 3.01 * 3.01 ≤ t ∧ t ≤ 3.915 * 3.915) (hz : 2 ≤ z ∧ z ≤ 2.52) (hΔ : tdD a b t z = 0) :
    ∃ r, r ≤ 4 ∧ h6RegC r a b t ∧ h6RegB r a b t ≤ (rho z - 1) * π - Ineq.sol0 := by
  have hD0 := w6_D0_nonneg ha hb ht hz.1 hΔ.ge
  have ht0 : 0 < t := by linarith [ht.1]
  rcases eq_or_lt_of_le hD0 with h | h
  · refine ⟨4, le_rfl, ⟨by rw [h6D0_eq]; exact hD0, by rw [h6D0_eq, ← h]; norm_num⟩, ?_⟩
    show -Ineq.sol0 ≤ _
    have r := h6_rho_ge hz.1
    have := mul_nonneg (sub_nonneg.2 r) Real.pi_pos.le
    linarith
  · obtain ⟨hr, hr2⟩ := td_root ht0 h hz.1 hΔ
    refine ⟨0, by norm_num, ⟨by rw [h6D0_eq]; exact hD0, ?_⟩, ?_⟩
    · rw [h6DH_eq]
      rcases lt_or_eq_of_le hz.2 with h' | h'
      · exact (hr2 h').le
      · rw [← h']
        exact hΔ.le
    · show Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 a b t 4 4) ≤ _
      rw [← hr, q4_flat, Real.sqrt_sq (by linarith [hz.1]), w6_phi]

/-- The data of a configuration of the closed hexagon system. -/
theorem w6_data {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) (n : ℕ) :
    (2 ≤ ‖v n‖ ∧ ‖v n‖ ≤ 2 * h0) ∧ 3.01 ≤ dist (v n) (v (n + 2)) ∧ 0 ≤ det3 (v n) (v (n + 1)) (v (n + 2)) :=
  ⟨hv.2.1 n, hv.2.2.2.1 n 2 le_rfl (by norm_num), hv.2.2.2.2 n 2 le_rfl (by norm_num)⟩

/-- **The short diagonals are `< 3.915`** (entry `6459846571`). -/
theorem w6_short (h125 : Ineq.Entry0125) {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (he : ∀ i, dist (v i) (v (i + 1)) = 2) (n : ℕ) : dist (v n) (v (n + 2)) < 3.915 := by
  obtain ⟨q1, q2⟩ := h6_e2 he n
  have b1 := norm_sq_box (hv.2.1 (n + 1)).1 (hv.2.1 (n + 1)).2
  have b0 := norm_sq_box (hv.2.1 n).1 (hv.2.1 n).2
  have b2 := norm_sq_box (hv.2.1 (n + 2)).1 (hv.2.1 (n + 2)).2
  have et : ‖v (n + 2) - v n‖ = dist (v n) (v (n + 2)) := by rw [dist_comm, dist_eq_norm]
  have hd1 : 3.01 ≤ dist (v n) (v (n + 2)) := (w6_data hv n).2.1
  have hd2 : dist (v n) (v (n + 2)) ≤ 4 := by
    have h := dist_triangle (v n) (v (n + 1)) (v (n + 2))
    have e2 := he (n + 1)
    rw [show n + 1 + 1 = n + 2 by ring] at e2
    rw [he n, e2] at h
    linarith
  have E := h125 (‖v (n + 1)‖ ^ 2) (‖v n‖ ^ 2) (‖v (n + 2)‖ ^ 2) (‖v (n + 2) - v n‖ ^ 2) 4 4 b1 b0 b2
    ⟨by rw [et]; nlinarith, by rw [et]; nlinarith⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have hΔ := delta_nonneg (v (n + 1)) (v n) (v (n + 2))
  have hs : sx (v (n + 1)) (v n) (v (n + 2)) =
      ⟨‖v (n + 1)‖ ^ 2, ‖v n‖ ^ 2, ‖v (n + 2)‖ ^ 2, ‖v (n + 2) - v n‖ ^ 2, 4, 4⟩ := by
    simp only [sx, q1, q2]
  rw [hs] at hΔ
  simp only [SX.delta] at hΔ
  simp only [Ineq.sqrt_x4, Ineq.unit6] at E
  rcases E with E | E
  · rw [sqrt_norm_sq, et] at E
    linarith
  · linarith

/-- **Every outer simplex is in a regime**, flat or not. -/
theorem w6_outer (h030 : Ineq.Entry0030) (h185 : Ineq.Entry0185) (h820 : Ineq.Entry0820)
    (h821 : Ineq.Entry0821) (h822 : Ineq.Entry0822) (h224 : Ineq.Entry0224) (h135 : Ineq.Entry0135)
    (h125 : Ineq.Entry0125) {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) (he : ∀ i, dist (v i) (v (i + 1)) = 2)
    (n : ℕ) :
    (∃ r, r ≤ 4 ∧ h6RegC r (‖v n‖ ^ 2) (‖v (n + 2)‖ ^ 2) (‖v (n + 2) - v n‖ ^ 2) ∧
      h6RegB r (‖v n‖ ^ 2) (‖v (n + 2)‖ ^ 2) (‖v (n + 2) - v n‖ ^ 2) ≤ w6G (v (n + 1)) (v n) (v (n + 2))) ∧
      -Ineq.sol0 ≤ w6G (v (n + 1)) (v n) (v (n + 2)) := by
  obtain ⟨q1, q2⟩ := h6_e2 he n
  have hs : sx (v (n + 1)) (v n) (v (n + 2)) =
      ⟨‖v (n + 1)‖ ^ 2, ‖v n‖ ^ 2, ‖v (n + 2)‖ ^ 2, ‖v (n + 2) - v n‖ ^ 2, 4, 4⟩ := by
    simp only [sx, q1, q2]
  have hn0 := hv.2.1 n
  have hn1 := hv.2.1 (n + 1)
  have hn2 := hv.2.1 (n + 2)
  have ha := norm_sq_box hn0.1 hn0.2
  have hb := norm_sq_box hn2.1 hn2.2
  have hh : h0 = 1.26 := rfl
  have hz : 2 ≤ ‖v (n + 1)‖ ∧ ‖v (n + 1)‖ ≤ 2.52 := by
    have := hn1.2
    rw [hh] at this
    exact ⟨hn1.1, by linarith⟩
  have et : ‖v (n + 2) - v n‖ = dist (v n) (v (n + 2)) := by rw [dist_comm, dist_eq_norm]
  have hd1 : 3.01 ≤ dist (v n) (v (n + 2)) := (w6_data hv n).2.1
  have hd2 := w6_short h125 hv he n
  have ht : 3.01 * 3.01 ≤ ‖v (n + 2) - v n‖ ^ 2 ∧ ‖v (n + 2) - v n‖ ^ 2 ≤ 3.915 * 3.915 := by
    rw [et]
    constructor <;> nlinarith
  have hdet := (w6_data hv n).2.2
  have hΔe : Ineq.delta_x (‖v (n + 1)‖ ^ 2) (‖v n‖ ^ 2) (‖v (n + 2)‖ ^ 2) (‖v (n + 2) - v n‖ ^ 2) 4 4 =
      4 * det3 (v n) (v (n + 1)) (v (n + 2)) ^ 2 := by
    have h1 := delta_eq (v (n + 1)) (v n) (v (n + 2))
    rw [hs] at h1
    simp only [SX.delta] at h1
    rw [h1, det3_swap23 (v (n + 1)) (v (n + 2)) (v n), neg_sq, det3_cyc (v n) (v (n + 1)) (v (n + 2))]
  rcases eq_or_lt_of_le hdet with h0' | hpos
  · -- flat: `v (n+1)` straight
    obtain ⟨α, β, hα, hβ, hab⟩ := ps_cone (k := 6) (lo := loP) (hi := hiP6) (dl := 3.01) (by norm_num)
      (fun _ => le_refl _) (fun _ => by show 2 * h0 ≤ 3.01; norm_num [hh]) (fun _ => Or.inl le_rfl)
      le_rfl hv h0'.symm
    have hi : Indep2 (v n) (v (n + 2)) :=
      ps_indep hn0 hn1 hn2 (by rw [he n]; norm_num)
        (by rw [show n + 2 = n + 1 + 1 by ring, he]; norm_num [hh]) hd1
    have hia : Indep2 (v (n + 1)) (v (n + 2)) :=
      SCS.indep_of_dist hn1.1 hn1.2 hn2.1 hn2.2 (by rw [show n + 2 = n + 1 + 1 by ring, he]) (by
        rw [show n + 2 = n + 1 + 1 by ring, he]; norm_num)
    have hG := w6G_flat hα hβ hab hi hia
    have hΔ0 : tdD (‖v n‖ ^ 2) (‖v (n + 2)‖ ^ 2) (‖v (n + 2) - v n‖ ^ 2) ‖v (n + 1)‖ = 0 := by
      unfold tdD
      rw [hΔe, ← h0']
      ring
    obtain ⟨r, hr, hc, hb'⟩ := w6_outer_flat ha hb ht hz hΔ0
    refine ⟨⟨r, hr, hc, by rw [hG]; exact hb'⟩, ?_⟩
    rw [hG]
    have := mul_nonneg (sub_nonneg.2 (h6_rho_ge hz.1)) Real.pi_pos.le
    linarith
  · -- not flat: `τ = tauTri` and `h6_outer`
    have hd' : det3 (v (n + 1)) (v n) (v (n + 2)) ≠ 0 := by
      rw [det3_swap12]
      exact neg_ne_zero.mpr hpos.ne'
    have hΔ : 0 < Ineq.delta_x (‖v (n + 1)‖ ^ 2) (‖v n‖ ^ 2) (‖v (n + 2)‖ ^ 2) (‖v (n + 2) - v n‖ ^ 2) 4 4 := by
      rw [hΔe]
      exact mul_pos (by norm_num) (pow_pos hpos 2)
    have h := h6_outer h030 h185 h820 h821 h822 h224 h135 ha hb ht hz hΔ
    rw [← hs, w6G_eq hd'] at h
    exact ⟨h, w6G_ge hd' hn1.1 hn0.1 hn2.1⟩

end Kepler

#print axioms Kepler.w6G_ge
#print axioms Kepler.w6G_flat
#print axioms Kepler.w6_outer_flat
#print axioms Kepler.w6_outer
