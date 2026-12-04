import Kepler.Analytic.Geom.Cyl

/-!
# Solid angles and Girard's formula (Lemma `CM` (5), Lemma `girard`)

* `solid K = 3 vol(K ∩ B(0, 1))`, the solid angle of a cone `K` at the origin (the area of `K ∩ S²`).
* `planar_cone_iff`: in the plane, the points of the cone spanned by `(1, 0)` and `(cos α, sin α)` are those with
  polar angle in `[0, α]`.
* `solid_wedge`: the wedge `{x : x ⊥-component lies in the cone of b⊥, c⊥}` along the edge `a` of a simplex
  `{0, a, b, c}` has solid angle `2 dihV a b c`.
-/

namespace Kepler

open MeasureTheory Set
open scoped Real RealInnerProductSpace ENNReal

/-- The solid angle at the origin of a set `K` (for a cone, the area of `K ∩ S²`): three times the volume of its
part in the unit ball. -/
noncomputable def solid (K : Set R3) : ℝ := 3 * (volume (K ∩ Metric.ball (0 : R3) 1)).toReal

/-! ## The planar cone -/

theorem parg_zero : parg (0, 0) = 0 := by simp [parg]

theorem polar_form (w : ℝ × ℝ) : w.1 = pr w * Real.cos (parg w) ∧ w.2 = pr w * Real.sin (parg w) := by
  set z := Complex.equivRealProd.symm w with hz
  have hre : z.re = w.1 := by simp [hz]
  have him : z.im = w.2 := by simp [hz]
  have hn : ‖z‖ = pr w := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him]
    rfl
  have h := Complex.norm_mul_cos_arg z
  have h' := Complex.norm_mul_sin_arg z
  rw [hn, hre] at h
  rw [hn, him] at h'
  exact ⟨h.symm, h'.symm⟩

theorem pr_pos {w : ℝ × ℝ} (hw : w ≠ 0) : 0 < pr w := by
  unfold pr
  apply Real.sqrt_pos.mpr
  rcases w with ⟨s, t⟩
  by_contra h
  push Not at h
  have hs : s = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
  have ht : t = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
  exact hw (by simp [hs, ht])

theorem parg_mem (w : ℝ × ℝ) : parg w ∈ Ioc (-π) π := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

/-- **The planar cone.** For `0 < α < π`, a point `w` of the plane satisfies `w₂ ≥ 0` and
`w₁ sin α - w₂ cos α ≥ 0` (it lies in the cone spanned by `(1, 0)` and `(cos α, sin α)`) iff its polar angle lies in
`[0, α]` (for `w = 0` both hold). -/
theorem planar_cone_iff {α : ℝ} (hα0 : 0 < α) (hαπ : α < π) (w : ℝ × ℝ) :
    (0 ≤ w.2 ∧ 0 ≤ w.1 * Real.sin α - w.2 * Real.cos α) ↔ parg w ∈ Icc 0 α := by
  by_cases hw : w = 0
  · subst hw
    simp only [Prod.fst_zero, Prod.snd_zero, le_refl, zero_mul, sub_self, and_self, true_iff]
    rw [show (0 : ℝ × ℝ) = (0, 0) from rfl, parg_zero]
    exact ⟨le_refl 0, hα0.le⟩
  obtain ⟨h1, h2⟩ := polar_form w
  have hρ := pr_pos hw
  set θ := parg w with hθ
  obtain ⟨hθ1, hθ2⟩ := parg_mem w
  rw [← hθ] at hθ1 hθ2
  have key : w.1 * Real.sin α - w.2 * Real.cos α = pr w * Real.sin (α - θ) := by
    rw [h1, h2, Real.sin_sub]
    ring
  rw [key, h2]
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨?_, ?_⟩
    · by_contra hneg
      push Not at hneg
      have h3 : Real.sin θ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hneg hθ1
      have : pr w * Real.sin θ < 0 := mul_neg_of_pos_of_neg hρ h3
      linarith
    · by_contra hneg
      push Not at hneg
      have h3 : Real.sin (α - θ) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
      have : pr w * Real.sin (α - θ) < 0 := mul_neg_of_pos_of_neg hρ h3
      linarith
  · rintro ⟨ha, hb⟩
    constructor
    · exact mul_nonneg hρ.le (Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith))
    · exact mul_nonneg hρ.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

/-! ## Determinants -/

theorem det3_add_smul_left2 (a b c : R3) (k : ℝ) : det3 a (b + k • a) c = det3 a b c := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem det3_add_smul_left3 (a b c : R3) (k : ℝ) : det3 a b (c + k • a) = det3 a b c := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem det3_smul3 (a b c : R3) (k : ℝ) : det3 a b (k • c) = k * det3 a b c := by
  simp only [det3, PiLp.smul_apply, smul_eq_mul]
  ring

theorem det3_self23 (a b : R3) : det3 a b b = 0 := by
  simp only [det3]
  ring

theorem det3_zero2 (a c : R3) : det3 a 0 c = 0 := by simp [det3]

/-- **Cramer's rule.** -/
theorem cramer (a b c x : R3) : det3 a b c • x = det3 x b c • a + det3 a x c • b + det3 a b x • c := by
  ext i
  fin_cases i <;> simp [det3] <;> ring

theorem inner_cramer (a b c x u : R3) :
    det3 a b c * ⟪u, x⟫ = det3 x b c * ⟪u, a⟫ + det3 a x c * ⟪u, b⟫ + det3 a b x * ⟪u, c⟫ := by
  have h := congrArg (fun y => ⟪u, y⟫) (cramer a b c x)
  simp only [inner_add_right, inner_smul_right] at h
  exact h

/-! ## The dihedral wedge -/

theorem inner_perpTo_self (a b : R3) (ha : a ≠ 0) : ⟪a, perpTo a b⟫ = 0 := by
  have h : ‖a‖ ^ 2 ≠ 0 := by positivity
  simp only [perpTo, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

theorem perpTo_eq (a b : R3) : perpTo a b = b + (-(⟪a, b⟫ / ‖a‖ ^ 2)) • a := by
  simp [perpTo, sub_eq_add_neg, neg_smul]

theorem pyth_unit (v p : R3) (hp : ‖p‖ = 1) : ‖v‖ ^ 2 = ⟪v, p⟫ ^ 2 + ‖v - ⟪v, p⟫ • p‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, hp, Real.norm_eq_abs, mul_one, sq_abs]
  ring

theorem inner_gs_self (v p : R3) (hp : ‖p‖ = 1) : ⟪v - ⟪v, p⟫ • p, v⟫ = ‖v - ⟪v, p⟫ • p‖ ^ 2 := by
  have h := pyth_unit v p hp
  have hc : ⟪p, v⟫ = ⟪v, p⟫ := real_inner_comm v p
  rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hc]
  simp only [conj_trivial]
  nlinarith [h]

/-- The wedge along the edge `a` of the simplex `{0, a, b, c}`: the points whose coordinates in the basis
`a, b, c` at `b` and at `c` are nonnegative (with the sign of `det(a, b, c)`). -/
def wedgeA (a b c : R3) : Set R3 := {x | 0 ≤ det3 a b c * det3 a x c ∧ 0 ≤ det3 a b c * det3 a b x}

/-- **The solid angle of a dihedral wedge**: `2 dihV a b c` (if `a, b, c` are linearly independent). -/
theorem solid_wedgeA (a b c : R3) (hD : det3 a b c ≠ 0) : solid (wedgeA a b c) = 2 * dihV a b c := by
  set D := det3 a b c with hDdef
  have ha : a ≠ 0 := by
    rintro rfl
    exact hD (by simp [hDdef, det3])
  set bp := perpTo a b with hbp
  set cp := perpTo a c with hcp
  have hDb : det3 a bp c = D := by rw [hbp, perpTo_eq, det3_add_smul_left2]
  have hDbc : det3 a bp cp = D := by rw [hcp, perpTo_eq, det3_add_smul_left3, hDb]
  have hbp0 : bp ≠ 0 := by
    intro h
    rw [h, det3_zero2] at hDb
    exact hD hDb.symm
  have hnbp : 0 < ‖bp‖ := norm_pos_iff.mpr hbp0
  set p := ‖bp‖⁻¹ • bp with hp
  set c' := cp - ⟪cp, p⟫ • p with hc'
  have hc'0 : c' ≠ 0 := by
    intro h
    have : cp = (⟪cp, p⟫ * ‖bp‖⁻¹) • bp := by
      rw [hc', sub_eq_zero] at h
      calc cp = ⟪cp, p⟫ • p := h
        _ = (⟪cp, p⟫ * ‖bp‖⁻¹) • bp := by rw [mul_smul]
    rw [this, det3_smul3, det3_self23, mul_zero] at hDbc
    exact hD hDbc.symm
  have hnc' : 0 < ‖c'‖ := norm_pos_iff.mpr hc'0
  set q := ‖c'‖⁻¹ • c' with hq
  set e := ‖a‖⁻¹ • a with he
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  -- orthonormality
  have hab : ⟪a, bp⟫ = 0 := inner_perpTo_self a b ha
  have hac : ⟪a, cp⟫ = 0 := inner_perpTo_self a c ha
  have hpn : ‖p‖ = 1 := by rw [hp, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnbp.ne']
  have hqn : ‖q‖ = 1 := by rw [hq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnc'.ne']
  have hen : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hna.ne']
  have hpe : ⟪p, e⟫ = 0 := by
    rw [hp, he, inner_smul_left, inner_smul_right, real_inner_comm, hab]
    simp
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hpn]; norm_num
  have hpc' : ⟪p, c'⟫ = 0 := by
    rw [hc', inner_sub_right, inner_smul_right, hpp, real_inner_comm]
    ring
  have hpq : ⟪p, q⟫ = 0 := by rw [hq, inner_smul_right, hpc', mul_zero]
  have hce : ⟪cp, e⟫ = 0 := by rw [he, inner_smul_right, real_inner_comm, hac, mul_zero]
  have hc'e : ⟪c', e⟫ = 0 := by
    rw [hc', inner_sub_left, inner_smul_left, hce, hpe]
    simp
  have hqe : ⟪q, e⟫ = 0 := by rw [hq, inner_smul_left, hc'e, mul_zero]
  have hqp : ⟪q, p⟫ = 0 := by rw [real_inner_comm]; exact hpq
  have hep : ⟪e, p⟫ = 0 := by rw [real_inner_comm]; exact hpe
  have heq : ⟪e, q⟫ = 0 := by rw [real_inner_comm]; exact hqe
  have hon : Orthonormal ℝ ![p, q, e] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hpn, hqn, hen, hpq, hpe, hqe, hqp, hep, heq]
  let F : Frame := ⟨p, q, e, hon⟩
  -- the angle
  set α := dihV a b c with hα
  have hcos : Real.cos α = ⟪cp, p⟫ / ‖cp‖ := by
    rw [hα, dihV, InnerProductGeometry.cos_angle, ← hbp, ← hcp, hp, inner_smul_right, real_inner_comm]
    field_simp
  have hcp0 : cp ≠ 0 := by
    intro h
    apply hc'0
    rw [hc', h]
    simp
  have hncp : 0 < ‖cp‖ := norm_pos_iff.mpr hcp0
  have hpyth : ‖cp‖ ^ 2 = ⟪cp, p⟫ ^ 2 + ‖c'‖ ^ 2 := pyth_unit cp p hpn
  have hsin : Real.sin α = ‖c'‖ / ‖cp‖ := by
    have hs0 : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi
      (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)
    have hs2 : Real.sin α ^ 2 = (‖c'‖ / ‖cp‖) ^ 2 := by
      rw [Real.sin_sq, hcos, div_pow, div_pow]
      field_simp
      linarith [hpyth]
    have hr0 : 0 ≤ ‖c'‖ / ‖cp‖ := by positivity
    nlinarith [sq_nonneg (Real.sin α - ‖c'‖ / ‖cp‖), sq_nonneg (Real.sin α + ‖c'‖ / ‖cp‖)]
  have hsinpos : 0 < Real.sin α := by rw [hsin]; positivity
  have hα0 : 0 < α := by
    rcases (InnerProductGeometry.angle_nonneg (perpTo a b) (perpTo a c)).lt_or_eq with h | h
    · exact h
    · rw [hα, dihV, ← h, Real.sin_zero] at hsinpos
      exact absurd hsinpos (lt_irrefl 0)
  have hαπ : α < π := by
    rcases (InnerProductGeometry.angle_le_pi (perpTo a b) (perpTo a c)).lt_or_eq with h | h
    · exact h
    · rw [hα, dihV, h, Real.sin_pi] at hsinpos
      exact absurd hsinpos (lt_irrefl 0)
  -- inner products with `a`, `b`, `c`
  have hpa : ⟪p, a⟫ = 0 := by rw [real_inner_comm] at hpe ⊢; rw [hp, inner_smul_right, hab, mul_zero]
  have hqa : ⟪q, a⟫ = 0 := by
    have hca : ⟪cp, a⟫ = 0 := by rw [real_inner_comm]; exact hac
    have : ⟪c', a⟫ = 0 := by
      rw [hc', inner_sub_left, inner_smul_left, hca, hpa]
      simp
    rw [hq, inner_smul_left, this, mul_zero]
  have hpb : ⟪p, b⟫ = ‖bp‖ := by
    have hb : b = bp + (⟪a, b⟫ / ‖a‖ ^ 2) • a := by rw [hbp, perpTo]; abel
    rw [hb, inner_add_right, inner_smul_right, hpa, mul_zero, add_zero, hp, inner_smul_left,
      real_inner_self_eq_norm_sq]
    simp
    field_simp
  have hqb : ⟪q, b⟫ = 0 := by
    have hb : b = bp + (⟪a, b⟫ / ‖a‖ ^ 2) • a := by rw [hbp, perpTo]; abel
    have hqbp : ⟪q, bp⟫ = 0 := by
      have : bp = ‖bp‖ • p := by rw [hp, smul_smul, mul_inv_cancel₀ hnbp.ne', one_smul]
      rw [this, inner_smul_right, hqp, mul_zero]
    rw [hb, inner_add_right, inner_smul_right, hqa, mul_zero, add_zero, hqbp]
  have hpc : ⟪p, c⟫ = ⟪cp, p⟫ := by
    have hc : c = cp + (⟪a, c⟫ / ‖a‖ ^ 2) • a := by rw [hcp, perpTo]; abel
    rw [hc, inner_add_right, inner_smul_right, hpa, mul_zero, add_zero, real_inner_comm]
  have hqc : ⟪q, c⟫ = ‖c'‖ := by
    have hc : c = cp + (⟪a, c⟫ / ‖a‖ ^ 2) • a := by rw [hcp, perpTo]; abel
    have hqcp : ⟪q, cp⟫ = ‖c'‖ := by
      have h1 : ⟪c', cp⟫ = ‖c'‖ ^ 2 := inner_gs_self cp p hpn
      rw [hq, inner_smul_left, h1]
      simp
      field_simp
    rw [hc, inner_add_right, inner_smul_right, hqa, mul_zero, add_zero, hqcp]
  -- membership in the wedge in the coordinates of the frame
  have hmem : ∀ x : R3, x ∈ wedgeA a b c ↔ F.θ x ∈ Icc 0 α := by
    intro x
    have hθx : F.θ x = parg (⟪p, x⟫, ⟪q, x⟫) := rfl
    rw [hθx, ← planar_cone_iff hα0 hαπ]
    have e1 := inner_cramer a b c x p
    have e2 := inner_cramer a b c x q
    rw [hpa, hpb, hpc, ← hDdef] at e1
    rw [hqa, hqb, hqc, ← hDdef] at e2
    simp only at e1 e2 ⊢
    have hD2 : 0 < D ^ 2 := by positivity
    rw [hsin, hcos]
    unfold wedgeA
    simp only [mem_setOf_eq, ← hDdef]
    have kq : D ^ 2 * ⟪q, x⟫ = D * det3 a b x * ‖c'‖ := by
      rw [sq, mul_assoc, e2]
      ring
    have kp : D ^ 2 * (⟪p, x⟫ * (‖c'‖ / ‖cp‖) - ⟪q, x⟫ * (⟪cp, p⟫ / ‖cp‖)) =
        D * det3 a x c * (‖bp‖ * ‖c'‖ / ‖cp‖) := by
      have h0 : D ^ 2 * (⟪p, x⟫ * (‖c'‖ / ‖cp‖) - ⟪q, x⟫ * (⟪cp, p⟫ / ‖cp‖)) =
          (D * (D * ⟪p, x⟫) * ‖c'‖ - D * (D * ⟪q, x⟫) * ⟪cp, p⟫) / ‖cp‖ := by ring
      rw [h0, e1, e2]
      ring
    have hK : 0 < ‖bp‖ * ‖c'‖ / ‖cp‖ := by positivity
    constructor
    · rintro ⟨hb, hc⟩
      constructor
      · have h3 : 0 ≤ D ^ 2 * ⟪q, x⟫ := by rw [kq]; positivity
        exact (mul_nonneg_iff_of_pos_left hD2).mp h3
      · have h3 : 0 ≤ D ^ 2 * (⟪p, x⟫ * (‖c'‖ / ‖cp‖) - ⟪q, x⟫ * (⟪cp, p⟫ / ‖cp‖)) := by
          rw [kp]; positivity
        exact (mul_nonneg_iff_of_pos_left hD2).mp h3
    · rintro ⟨ht, hs⟩
      constructor
      · have h3 : 0 ≤ D * det3 a x c * (‖bp‖ * ‖c'‖ / ‖cp‖) := by rw [← kp]; positivity
        exact (mul_nonneg_iff_of_pos_right hK).mp h3
      · have h3 : 0 ≤ D * det3 a b x * ‖c'‖ := by rw [← kq]; positivity
        exact (mul_nonneg_iff_of_pos_right hnc').mp h3
  -- the volume
  have hset : wedgeA a b c ∩ Metric.ball (0 : R3) 1 = {x | x ∈ Metric.ball (0 : R3) 1 ∧ F.θ x ∈ Icc 0 α} := by
    ext x
    simp only [mem_inter_iff, mem_setOf_eq, hmem]
    tauto
  unfold solid
  rw [hset, F.volume_ball_angle _ measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Ioo (by linarith [Real.pi_pos]) hαπ), Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by linarith)]
  ring

/-! ## Girard's formula for a trihedral cone -/

/-- `x ↦ det(x, b, c)` as a linear map. -/
noncomputable def detL (b c : R3) : R3 →ₗ[ℝ] ℝ where
  toFun x := det3 x b c
  map_add' x y := by
    simp only [det3, PiLp.add_apply]
    ring
  map_smul' k x := by
    simp only [det3, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem det3_cyc (a b c : R3) : det3 b c a = det3 a b c := by
  simp only [det3]
  ring

theorem det3_neg1 (a b c : R3) : det3 (-a) b c = -det3 a b c := by
  simp only [det3, PiLp.neg_apply]
  ring

/-- A plane through the origin `{x : det(x, b, c) = 0}` (with `b, c` independent) is a null set. -/
theorem volume_det_zero (a b c : R3) (hD : det3 a b c ≠ 0) : volume {x : R3 | det3 x b c = 0} = 0 := by
  have hk : {x : R3 | det3 x b c = 0} = (LinearMap.ker (detL b c) : Set R3) := by
    ext x
    simp [detL]
  rw [hk]
  apply Measure.addHaar_submodule
  intro htop
  have : a ∈ LinearMap.ker (detL b c) := by rw [htop]; trivial
  exact hD (by simpa [detL] using this)

theorem continuous_det3_1 (b c : R3) : Continuous fun x : R3 => det3 x b c := by
  unfold det3
  fun_prop

theorem continuous_det3_2 (a c : R3) : Continuous fun x : R3 => det3 a x c := by
  unfold det3
  fun_prop

theorem continuous_det3_3 (a b : R3) : Continuous fun x : R3 => det3 a b x := by
  unfold det3
  fun_prop

/-- The trihedral cone spanned by `a, b, c` (with the sign of `det(a, b, c)`): the points with nonnegative
coordinates in the basis `a, b, c`. -/
def triCone (a b c : R3) : Set R3 :=
  {x | 0 ≤ det3 a b c * det3 x b c ∧ 0 ≤ det3 a b c * det3 a x c ∧ 0 ≤ det3 a b c * det3 a b x}

theorem vol_union_of_null {s t : Set R3} (ht : MeasurableSet t) (hst : volume (s ∩ t) = 0) :
    volume (s ∪ t) = volume s + volume t := measure_union₀ ht.nullMeasurableSet hst

/-- **Girard's formula for a trihedral cone** (Lemma `CM` (5)): the solid angle of the cone spanned by three
independent vectors is the sum of its three dihedral angles minus `π`. -/
theorem solid_triCone (a b c : R3) (hD : det3 a b c ≠ 0) :
    solid (triCone a b c) = dihV a b c + dihV b c a + dihV c a b - π := by
  set D := det3 a b c with hDdef
  set B := Metric.ball (0 : R3) 1 with hB
  -- the three coordinates (times `D`)
  set fA : R3 → ℝ := fun x => D * det3 x b c with hfA
  set fB : R3 → ℝ := fun x => D * det3 a x c with hfB
  set fC : R3 → ℝ := fun x => D * det3 a b x with hfC
  have cA : Continuous fA := continuous_const.mul (continuous_det3_1 b c)
  have cB : Continuous fB := continuous_const.mul (continuous_det3_2 a c)
  have cC : Continuous fC := continuous_const.mul (continuous_det3_3 a b)
  have mle : ∀ f : R3 → ℝ, Continuous f → MeasurableSet {x | 0 ≤ f x} := fun f hf =>
    measurableSet_le continuous_const.measurable hf.measurable
  have mge : ∀ f : R3 → ℝ, Continuous f → MeasurableSet {x | f x ≤ 0} := fun f hf =>
    measurableSet_le hf.measurable continuous_const.measurable
  -- the null planes
  have nA : volume {x : R3 | fA x = 0} = 0 := by
    have : {x : R3 | fA x = 0} = {x | det3 x b c = 0} := by
      ext x
      simp [hfA, hD]
    rw [this]
    exact volume_det_zero a b c hD
  have nB : volume {x : R3 | fB x = 0} = 0 := by
    have : {x : R3 | fB x = 0} = {x | det3 x c a = 0} := by
      ext x
      simp only [hfB, mem_setOf_eq, mul_eq_zero, hD, false_or]
      rw [det3_cyc a x c]
    rw [this]
    exact volume_det_zero b c a (by rw [det3_cyc]; exact hD)
  have nC : volume {x : R3 | fC x = 0} = 0 := by
    have : {x : R3 | fC x = 0} = {x | det3 x a b = 0} := by
      ext x
      simp only [hfC, mem_setOf_eq, mul_eq_zero, hD, false_or]
      rw [det3_cyc]
    rw [this]
    exact volume_det_zero c a b (by rw [det3_cyc, det3_cyc]; exact hD)
  set Z := {x : R3 | fA x = 0} ∪ {x | fB x = 0} ∪ {x | fC x = 0} with hZ
  have nZ : volume Z = 0 := measure_union_null (measure_union_null nA nB) nC
  -- the pieces, inside the unit ball
  set C0 := {x : R3 | 0 ≤ fA x ∧ 0 ≤ fB x ∧ 0 ≤ fC x} ∩ B with hC0
  set Ca := {x : R3 | fA x ≤ 0 ∧ 0 ≤ fB x ∧ 0 ≤ fC x} ∩ B with hCa
  set Cb := {x : R3 | 0 ≤ fA x ∧ fB x ≤ 0 ∧ 0 ≤ fC x} ∩ B with hCb
  set Cc := {x : R3 | 0 ≤ fA x ∧ 0 ≤ fB x ∧ fC x ≤ 0} ∩ B with hCc
  have mB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have m3 : ∀ f g h : R3 → ℝ, Continuous f → Continuous g → Continuous h →
      MeasurableSet ({x | 0 ≤ f x ∧ 0 ≤ g x ∧ 0 ≤ h x} ∩ B) := by
    intro f g h hf hg hh
    exact ((mle f hf).inter ((mle g hg).inter (mle h hh))).inter mB
  have mCa : MeasurableSet Ca := ((mge fA cA).inter ((mle fB cB).inter (mle fC cC))).inter mB
  have mCb : MeasurableSet Cb := ((mle fA cA).inter ((mge fB cB).inter (mle fC cC))).inter mB
  have mCc : MeasurableSet Cc := ((mle fA cA).inter ((mle fB cB).inter (mge fC cC))).inter mB
  have sub : ∀ s t : Set R3, s ∩ t ⊆ Z → volume (s ∩ t) = 0 := fun s t h => measure_mono_null h nZ
  have zA : ∀ x, fA x ≤ 0 → 0 ≤ fA x → x ∈ Z := fun x h1 h2 => Or.inl (Or.inl (le_antisymm h1 h2))
  have zB : ∀ x, fB x ≤ 0 → 0 ≤ fB x → x ∈ Z := fun x h1 h2 => Or.inl (Or.inr (le_antisymm h1 h2))
  have zC : ∀ x, fC x ≤ 0 → 0 ≤ fC x → x ∈ Z := fun x h1 h2 => Or.inr (le_antisymm h1 h2)
  -- the three wedges
  have eWa : wedgeA a b c ∩ B = C0 ∪ Ca := by
    ext x
    simp only [wedgeA, hC0, hCa, mem_inter_iff, mem_union, mem_setOf_eq, hfA, hfB, hfC, ← hDdef]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases le_total 0 (D * det3 x b c) with h | h
      · exact Or.inl ⟨⟨h, h1, h2⟩, h3⟩
      · exact Or.inr ⟨⟨h, h1, h2⟩, h3⟩
    · rintro (⟨⟨_, h1, h2⟩, h3⟩ | ⟨⟨_, h1, h2⟩, h3⟩) <;> exact ⟨⟨h1, h2⟩, h3⟩
  have eWb : wedgeA b c a ∩ B = C0 ∪ Cb := by
    ext x
    simp only [wedgeA, hC0, hCb, mem_inter_iff, mem_union, mem_setOf_eq, hfA, hfB, hfC]
    rw [det3_cyc a b c, det3_cyc a b x, det3_cyc x b c, ← hDdef]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases le_total 0 (D * det3 a x c) with h | h
      · exact Or.inl ⟨⟨h2, h, h1⟩, h3⟩
      · exact Or.inr ⟨⟨h2, h, h1⟩, h3⟩
    · rintro (⟨⟨h1, _, h2⟩, h3⟩ | ⟨⟨h1, _, h2⟩, h3⟩) <;> exact ⟨⟨h2, h1⟩, h3⟩
  have eWc : wedgeA c a b ∩ B = C0 ∪ Cc := by
    ext x
    simp only [wedgeA, hC0, hCc, mem_inter_iff, mem_union, mem_setOf_eq, hfA, hfB, hfC]
    rw [det3_cyc b c a, det3_cyc a b c, det3_cyc b c x, det3_cyc x b c, det3_cyc x c a,
      det3_cyc a x c, ← hDdef]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases le_total 0 (D * det3 a b x) with h | h
      · exact Or.inl ⟨⟨h1, h2, h⟩, h3⟩
      · exact Or.inr ⟨⟨h1, h2, h⟩, h3⟩
    · rintro (⟨⟨h1, h2, _⟩, h3⟩ | ⟨⟨h1, h2, _⟩, h3⟩) <;> exact ⟨⟨h1, h2⟩, h3⟩
  have vWa : volume (wedgeA a b c ∩ B) = volume C0 + volume Ca := by
    rw [eWa]
    exact vol_union_of_null mCa (sub _ _ fun x hx => zA x hx.2.1.1 hx.1.1.1)
  have vWb : volume (wedgeA b c a ∩ B) = volume C0 + volume Cb := by
    rw [eWb]
    exact vol_union_of_null mCb (sub _ _ fun x hx => zB x hx.2.1.2.1 hx.1.1.2.1)
  have vWc : volume (wedgeA c a b ∩ B) = volume C0 + volume Cc := by
    rw [eWc]
    exact vol_union_of_null mCc (sub _ _ fun x hx => zC x hx.2.1.2.2 hx.1.1.2.2)
  -- the half space `H` of the points with at least two nonnegative coordinates, and its antipode
  set P : R3 → Prop := fun x => (0 ≤ fB x ∧ 0 ≤ fC x) ∨ (0 ≤ fA x ∧ 0 ≤ fC x) ∨ (0 ≤ fA x ∧ 0 ≤ fB x) with hP
  set H := {x | P x} ∩ B with hH
  have mH : MeasurableSet H := by
    refine MeasurableSet.inter ?_ mB
    exact ((mle fB cB).inter (mle fC cC)).union (((mle fA cA).inter (mle fC cC)).union
      ((mle fA cA).inter (mle fB cB)))
  have eH : H = C0 ∪ Ca ∪ Cb ∪ Cc := by
    ext x
    simp only [hH, hP, hC0, hCa, hCb, hCc, mem_inter_iff, mem_union, mem_setOf_eq]
    constructor
    · rintro ⟨h | h | h, hB'⟩
      · rcases le_total 0 (fA x) with h1 | h1
        · exact Or.inl (Or.inl (Or.inl ⟨⟨h1, h.1, h.2⟩, hB'⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨⟨h1, h.1, h.2⟩, hB'⟩))
      · rcases le_total 0 (fB x) with h1 | h1
        · exact Or.inl (Or.inl (Or.inl ⟨⟨h.1, h1, h.2⟩, hB'⟩))
        · exact Or.inl (Or.inr ⟨⟨h.1, h1, h.2⟩, hB'⟩)
      · rcases le_total 0 (fC x) with h1 | h1
        · exact Or.inl (Or.inl (Or.inl ⟨⟨h.1, h.2, h1⟩, hB'⟩))
        · exact Or.inr ⟨⟨h.1, h.2, h1⟩, hB'⟩
    · rintro (((⟨⟨h1, h2, h3⟩, hB'⟩ | ⟨⟨h1, h2, h3⟩, hB'⟩) | ⟨⟨h1, h2, h3⟩, hB'⟩) | ⟨⟨h1, h2, h3⟩, hB'⟩)
      · exact ⟨Or.inl ⟨h2, h3⟩, hB'⟩
      · exact ⟨Or.inl ⟨h2, h3⟩, hB'⟩
      · exact ⟨Or.inr (Or.inl ⟨h1, h3⟩), hB'⟩
      · exact ⟨Or.inr (Or.inr ⟨h1, h2⟩), hB'⟩
  have vH : volume H = volume C0 + volume Ca + volume Cb + volume Cc := by
    rw [eH, vol_union_of_null mCc, vol_union_of_null mCb, vol_union_of_null mCa]
    · exact sub _ _ fun x hx => zA x hx.2.1.1 hx.1.1.1
    · refine measure_mono_null ?_ nZ
      rintro x ⟨hx | hx, hy⟩
      · exact zB x hy.1.2.1 hx.1.2.1
      · exact zA x hx.1.1 hy.1.1
    · refine measure_mono_null ?_ nZ
      rintro x ⟨(hx | hx) | hx, hy⟩
      · exact zC x hy.1.2.2 hx.1.2.2
      · exact zA x hx.1.1 hy.1.1
      · exact zB x hx.1.2.1 hy.1.2.1
  -- the antipodal set
  have hneg : ∀ x : R3, fA (-x) = -fA x ∧ fB (-x) = -fB x ∧ fC (-x) = -fC x := by
    intro x
    simp only [hfA, hfB, hfC]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [det3, PiLp.neg_apply] <;> ring
  set H' := (fun x : R3 => -x) ⁻¹' H with hH'
  have vH' : volume H' = volume H :=
    (LinearIsometryEquiv.neg ℝ (E := R3)).measurePreserving.measure_preimage mH.nullMeasurableSet
  have hnegB : ∀ x : R3, -x ∈ B ↔ x ∈ B := by
    intro x
    simp [hB]
  have hcover : B = H ∪ H' := by
    ext x
    have hx' : x ∈ H' ↔ P (-x) ∧ -x ∈ B := Iff.rfl
    have hxH : x ∈ H ↔ P x ∧ x ∈ B := Iff.rfl
    obtain ⟨n1, n2, n3⟩ := hneg x
    rw [mem_union, hx', hxH, hnegB]
    simp only [hP, n1, n2, n3, neg_nonneg]
    constructor
    · intro hx
      rcases le_total 0 (fA x) with h1 | h1 <;> rcases le_total 0 (fB x) with h2 | h2 <;>
        rcases le_total 0 (fC x) with h3 | h3
      · exact Or.inl ⟨Or.inl ⟨h2, h3⟩, hx⟩
      · exact Or.inl ⟨Or.inr (Or.inr ⟨h1, h2⟩), hx⟩
      · exact Or.inl ⟨Or.inr (Or.inl ⟨h1, h3⟩), hx⟩
      · exact Or.inr ⟨Or.inl ⟨h2, h3⟩, hx⟩
      · exact Or.inl ⟨Or.inl ⟨h2, h3⟩, hx⟩
      · exact Or.inr ⟨Or.inr (Or.inl ⟨h1, h3⟩), hx⟩
      · exact Or.inr ⟨Or.inr (Or.inr ⟨h1, h2⟩), hx⟩
      · exact Or.inr ⟨Or.inl ⟨h2, h3⟩, hx⟩
    · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
  have hcap : volume (H ∩ H') = 0 := by
    refine measure_mono_null ?_ nZ
    intro x hx
    have hx1 : P x := hx.1.1
    have hx2 : P (-x) := hx.2.1
    obtain ⟨n1, n2, n3⟩ := hneg x
    simp only [hP, n1, n2, n3, neg_nonneg] at hx1 hx2
    rcases hx1 with ⟨a2, a3⟩ | ⟨a1, a3⟩ | ⟨a1, a2⟩ <;>
    rcases hx2 with ⟨b2, b3⟩ | ⟨b1, b3⟩ | ⟨b1, b2⟩
    · exact zB x b2 a2
    · exact zC x b3 a3
    · exact zB x b2 a2
    · exact zC x b3 a3
    · exact zA x b1 a1
    · exact zA x b1 a1
    · exact zB x b2 a2
    · exact zA x b1 a1
    · exact zA x b1 a1
  have hmH' : MeasurableSet H' := mH.preimage measurable_neg
  have vB : volume B = 2 * volume H := by
    rw [hcover, vol_union_of_null hmH' hcap, vH', two_mul]
  -- the arithmetic
  have hBv : volume B = ENNReal.ofReal (π * 4 / 3) := by
    rw [hB, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul]
  have fin : ∀ s : Set R3, s ⊆ B → volume s ≠ ⊤ := fun s hs =>
    ne_top_of_le_ne_top (by rw [hBv]; exact ENNReal.ofReal_ne_top) (measure_mono hs)
  have fC0 := fin C0 inter_subset_right
  have fCa := fin Ca inter_subset_right
  have fCb := fin Cb inter_subset_right
  have fCc := fin Cc inter_subset_right
  have sWa := solid_wedgeA a b c hD
  have sWb := solid_wedgeA b c a (by rw [det3_cyc]; exact hD)
  have sWc := solid_wedgeA c a b (by rw [det3_cyc, det3_cyc]; exact hD)
  unfold solid at sWa sWb sWc
  rw [← hB, vWa, ENNReal.toReal_add fC0 fCa] at sWa
  rw [← hB, vWb, ENNReal.toReal_add fC0 fCb] at sWb
  rw [← hB, vWc, ENNReal.toReal_add fC0 fCc] at sWc
  have hHr : (volume H).toReal = (volume C0).toReal + (volume Ca).toReal + (volume Cb).toReal + (volume Cc).toReal := by
    rw [vH, ENNReal.toReal_add (by simp [ENNReal.add_eq_top, fC0, fCa, fCb]) fCc,
      ENNReal.toReal_add (by simp [ENNReal.add_eq_top, fC0, fCa]) fCb, ENNReal.toReal_add fC0 fCa]
  have hBr : π * 4 / 3 = 2 * (volume H).toReal := by
    have := congrArg ENNReal.toReal vB
    rw [hBv, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul] at this
    simpa using this
  have hC0e : triCone a b c ∩ B = C0 := by
    ext x
    simp [triCone, hC0, hfA, hfB, hfC, hDdef]
  unfold solid
  rw [← hB, hC0e]
  linarith

end Kepler
