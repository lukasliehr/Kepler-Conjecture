import Kepler.Analytic.Marchal.ClCells

/-!
# The leaves of an edge: finitely many, with distinct angles about the edge

A *leaf* of the edge `u₀ u₁` is a point `v ∈ V` off the line `u₀ u₁` whose triangle with the edge has circumradius
`< √2` (`IsLeafPt`). There are finitely many (`finite_leaves`), and in a frame along the edge two different leaves
have different angles about the edge (`leaf_angle_ne`): if `v ≠ v'` had the same angle, the circumcentres `c, c'` of
their triangles would differ by a multiple of the common radial direction `ν`, and by Lemma `sqrt2` (`sqrt2_tri`) the
power of `v` with respect to the circumsphere of `v'` and that of `v'` with respect to the circumsphere of `v` would
both be positive, which gives `⟨v - u₀, c - c'⟩ > 0 > ⟨v' - u₀, c - c'⟩`, impossible as both radial coordinates are
positive.
-/

namespace Kepler.Marchal

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

variable {V : Set R3}

/-- `v` is a leaf of the edge `u₀ u₁`. -/
def IsLeafPt (V : Set R3) (u0 u1 v : R3) : Prop :=
  v ∈ V ∧ cross (u1 - u0) (v - u0) ≠ 0 ∧ r3 u0 u1 v < Real.sqrt 2

theorem finite_leaves (hV : IsPacking V) (u0 u1 : R3) : {v | IsLeafPt V u0 u1 v}.Finite := by
  refine (finite_inter_closedBall hV u0 3).subset fun v hv => ⟨hv.1, ?_⟩
  have hG : gram (u1 - u0) (v - u0) ≠ 0 := (gram_ne_zero_iff _ _).mpr hv.2.1
  have h1 := dist_le_two_r (q := cc3 u0 u1 v) (x := v) (y := u0) (dist_cc3_w hG) rfl
  have h2 := hv.2.2
  have h3 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [mem_closedBall]
  linarith

theorem gram_parallel {e : R3} (he : ‖e‖ = 1) (a b : ℝ) : gram (a • e) (b • e) = 0 := by
  have h1 : ‖a • e‖ ^ 2 = a ^ 2 := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  have h2 : ‖b • e‖ ^ 2 = b ^ 2 := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  have h3 : ⟪a • e, b • e⟫ = a * b := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    ring
  unfold gram
  rw [h1, h2, h3]
  ring

theorem frame_e_norm (F : Frame) : ‖F.e‖ = 1 := by
  have h : ‖F.e‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact F.on.2.2.1
  rw [← Real.sqrt_sq (norm_nonneg F.e), h, Real.sqrt_one]

theorem frame_nu_inner (F : Frame) (t : ℝ) :
    ⟪Real.cos t • F.p + Real.sin t • F.q, Real.cos t • F.p + Real.sin t • F.q⟫ = 1 ∧
      ⟪Real.cos t • F.p + Real.sin t • F.q, F.e⟫ = 0 := by
  obtain ⟨hpp, hqq, -, hpq, hpe, hqe⟩ := F.on
  constructor
  · simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hpp, hqq, hpq,
      real_inner_comm F.p F.q]
    have := Real.sin_sq_add_cos_sq t
    nlinarith
  · simp only [inner_add_left, real_inner_smul_left, hpe, hqe]
    ring

/-- The difference of the powers of `x` and of `u` with respect to two spheres. -/
theorem pow_diff (x u c c' : R3) :
    ‖x - c‖ ^ 2 - ‖x - c'‖ ^ 2 - (‖u - c‖ ^ 2 - ‖u - c'‖ ^ 2) = -2 * ⟪x - u, c - c'⟫ := by
  have e1 : x - c = (x - u) + (u - c) := by abel
  have e2 : x - c' = (x - u) + (u - c') := by abel
  have e3 : ⟪x - u, c - c'⟫ = ⟪x - u, u - c'⟫ - ⟪x - u, u - c⟫ := by
    rw [← inner_sub_right]
    congr 1
    abel
  rw [e1, e2, norm_add_sq_real, norm_add_sq_real, e3]
  ring

/-- **Two different leaves have different angles about the edge.** -/
theorem leaf_angle_ne (hV : IsPacking V) {u0 u1 v v' : R3} (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (h01 : u0 ≠ u1)
    (F : Frame) {L : ℝ} (hL : 0 < L) (hwu : u1 - u0 = L • F.e)
    (hv : IsLeafPt V u0 u1 v) (hv' : IsLeafPt V u0 u1 v') (hne : v ≠ v') :
    F.θ (v - u0) ≠ F.θ (v' - u0) := by
  intro hθ
  have hee := F.on.2.2.1
  have he1 := frame_e_norm F
  set ν := Real.cos (F.θ (v - u0)) • F.p + Real.sin (F.θ (v - u0)) • F.q with hν
  obtain ⟨hνν, hνe⟩ := frame_nu_inner F (F.θ (v - u0))
  rw [← hν] at hνν hνe
  have hνe' : ⟪F.e, ν⟫ = 0 := by rw [real_inner_comm]; exact hνe
  have dv := frame_decomp F (v - u0)
  have dv' := frame_decomp F (v' - u0)
  rw [← hθ] at dv'
  rw [← hν] at dv dv'
  -- the radial coordinates are positive
  have hRpos : ∀ w : R3, IsLeafPt V u0 u1 w → 0 < F.r (w - u0) := by
    intro w hw
    rcases (frame_r_nonneg F (w - u0)).lt_or_eq with h | h
    · exact h
    · exfalso
      have hG : gram (u1 - u0) (w - u0) ≠ 0 := (gram_ne_zero_iff _ _).mpr hw.2.1
      apply hG
      have dw := frame_decomp F (w - u0)
      rw [← h, zero_smul, zero_add] at dw
      rw [dw, hwu]
      exact gram_parallel he1 _ _
  -- the circumcentres lie on the bisector plane, in the half-plane of the leaf
  have hcc : ∀ w : R3, IsLeafPt V u0 u1 w → w - u0 = F.r (w - u0) • ν + F.z (w - u0) • F.e →
      ∃ k : ℝ, cc3 u0 u1 w - u0 = (L / 2) • F.e + k • ν := by
    intro w hw dw
    have hG : gram (u1 - u0) (w - u0) ≠ 0 := (gram_ne_zero_iff _ _).mpr hw.2.1
    have hin := inner_cc3_a hG
    obtain ⟨A, B, hAB⟩ : ∃ A B : ℝ, cc3 u0 u1 w - u0 = A • (u1 - u0) + B • (w - u0) :=
      ⟨_, _, cc3_sub u0 u1 w⟩
    have hLe : ‖L • F.e‖ ^ 2 = L ^ 2 := by rw [norm_smul, he1, mul_one, Real.norm_eq_abs, sq_abs]
    rw [hAB, hwu, dw, hLe] at hin
    rw [hAB, hwu, dw]
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, hee, hνe,
      mul_one, mul_zero, add_zero, zero_add] at hin
    have key : A * L + B * F.z (w - u0) = L / 2 := by
      have h2 : L * (A * L + B * F.z (w - u0)) = L * (L / 2) := by linear_combination hin
      exact mul_left_cancel₀ hL.ne' h2
    refine ⟨B * F.r (w - u0), ?_⟩
    rw [← key]
    module
  obtain ⟨k, hk⟩ := hcc v hv dv
  obtain ⟨k', hk'⟩ := hcc v' hv' dv'
  set c := cc3 u0 u1 v with hc
  set c' := cc3 u0 u1 v' with hc'
  have hdiff : c - c' = (k - k') • ν := by
    have e : c - c' = (c - u0) - (c' - u0) := by abel
    rw [e, hk, hk']
    module
  -- Lemma `sqrt2` for the two triangles
  have hG : gram (u1 - u0) (v - u0) ≠ 0 := (gram_ne_zero_iff _ _).mpr hv.2.1
  have hG' : gram (u1 - u0) (v' - u0) ≠ 0 := (gram_ne_zero_iff _ _).mpr hv'.2.1
  have hv0 : v ≠ u0 := by rintro rfl; apply hG; simp [gram]
  have hv1 : v ≠ u1 := by rintro rfl; apply hG; simp only [gram, real_inner_self_eq_norm_sq]; ring
  have hv0' : v' ≠ u0 := by rintro rfl; apply hG'; simp [gram]
  have hv1' : v' ≠ u1 := by rintro rfl; apply hG'; simp only [gram, real_inner_self_eq_norm_sq]; ring
  have d := fun {x y : R3} (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y) => two_le_dist hV hx hy hxy
  have p1 := sqrt2_tri hG hv.2.2 (d hu0 hu1 h01) (d hu0 hv.1 hv0.symm) (d hu1 hv.1 hv1.symm)
    (d hv'.1 hu0 hv0') (d hv'.1 hu1 hv1') (d hv'.1 hv.1 (Ne.symm hne))
  have p2 := sqrt2_tri hG' hv'.2.2 (d hu0 hu1 h01) (d hu0 hv'.1 hv0'.symm) (d hu1 hv'.1 hv1'.symm)
    (d hv.1 hu0 hv0) (d hv.1 hu1 hv1) (d hv.1 hv'.1 hne)
  rw [← hc] at p1
  rw [← hc'] at p2
  have hcv : dist c v = r3 u0 u1 v := dist_cc3_w hG
  have hcv' : dist c' v' = r3 u0 u1 v' := dist_cc3_w hG'
  have hcu : dist c u0 = r3 u0 u1 v := rfl
  have hcu' : dist c' u0 = r3 u0 u1 v' := rfl
  have q1 := pow_diff v u0 c c'
  have q2 := pow_diff v' u0 c c'
  rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_comm v c, dist_comm u0 c,
    dist_comm u0 c', hcv, hcu, hcu'] at q1
  rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_comm v' c', dist_comm u0 c,
    dist_comm u0 c', hcv', hcu, hcu'] at q2
  have i1 : ⟪v - u0, c - c'⟫ = F.r (v - u0) * (k - k') := by
    rw [hdiff]
    conv_lhs => rw [dv]
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, hνν, hνe']
    ring
  have i2 : ⟪v' - u0, c - c'⟫ = F.r (v' - u0) * (k - k') := by
    rw [hdiff]
    conv_lhs => rw [dv']
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, hνν, hνe']
    ring
  rw [i1] at q1
  rw [i2] at q2
  have hR := hRpos v hv
  have hR' := hRpos v' hv'
  have r0 : 0 ≤ r3 u0 u1 v := dist_nonneg
  have r0' : 0 ≤ r3 u0 u1 v' := dist_nonneg
  have s1 : r3 u0 u1 v' ^ 2 < dist v c' ^ 2 := pow_lt_pow_left₀ p2 r0' (by norm_num)
  have s2 : r3 u0 u1 v ^ 2 < dist v' c ^ 2 := pow_lt_pow_left₀ p1 r0 (by norm_num)
  have k1 : 0 < F.r (v - u0) * (k - k') := by nlinarith
  have k2 : F.r (v' - u0) * (k - k') < 0 := by nlinarith
  have := (pos_iff_pos_of_mul_pos k1).mp hR
  nlinarith

end Kepler.Marchal
