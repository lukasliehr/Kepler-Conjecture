import Kepler.Analytic.Marchal.ClLeaf

/-!
# A frame along an edge: angles, determinants and dihedral angles

For a frame `F` (axis `e`) a vector `r ν(t) + z e` (`ν(t) = cos t p + sin t q`, `r > 0`) has the angle `t` about the
axis, determined modulo `2π` (`nu_unique`). Determinants and dihedral angles along the axis are functions of the
angle differences: `det3 (L e) (r ν(b) + z e) (r' ν(c) + z' e) = L r r' sin (c - b) σ` with the orientation
`σ = det3 e p q = ±1` (`det3_nu`), and `dihV = arccos (cos (c - b))` (`dihV_nu`). The strict interior `wedgeI` of a
wedge along the axis with sides at the angles `b` and `b + d` (`0 < d < π`) contains `ν(t)` for `b < t < b + d`
(`nu_mem_wedgeI`); conversely `ν(t)` in the closed wedge has `t ∈ [b, b + d]` modulo `2π` (`arc_of_mem_wedgeA`).
-/

namespace Kepler

open scoped Real RealInnerProductSpace

/-- The unit vector at the angle `t` about the axis of a frame. -/
noncomputable def Frame.nu (F : Frame) (t : ℝ) : R3 := Real.cos t • F.p + Real.sin t • F.q

/-- The orientation of a frame. -/
noncomputable def Frame.sg (F : Frame) : ℝ := det3 F.e F.p F.q

theorem Frame.nu_add_int (F : Frame) (s : ℝ) (k : ℤ) : F.nu (s + 2 * π * k) = F.nu s := by
  unfold Frame.nu
  rw [show s + 2 * π * k = s + k * (2 * π) by ring, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

end Kepler

namespace Kepler.Marchal

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

theorem Frame.sg_sq (F : Frame) : F.sg ^ 2 = 1 := by
  obtain ⟨hpp, hqq, hee, hpq, hpe, hqe⟩ := F.on
  have h := det3_sq_of_perp (x1 := F.p) (x2 := F.q) (n := F.e) hpe hqe
  rw [det3_cyc F.e F.p F.q] at h
  unfold Frame.sg
  rw [h, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hpp, hqq,
    hee, hpq]
  norm_num

theorem frame_inner_p (F : Frame) (r z s : ℝ) : ⟪F.p, r • F.nu s + z • F.e⟫ = r * Real.cos s := by
  obtain ⟨hpp, hqq, hee, hpq, hpe, hqe⟩ := F.on
  simp only [Frame.nu, inner_add_right, real_inner_smul_right, hpp, hpq, hpe]
  ring

theorem frame_inner_q (F : Frame) (r z s : ℝ) : ⟪F.q, r • F.nu s + z • F.e⟫ = r * Real.sin s := by
  obtain ⟨hpp, hqq, hee, hpq, hpe, hqe⟩ := F.on
  simp only [Frame.nu, inner_add_right, real_inner_smul_right, hqq, hqe, real_inner_comm F.p F.q, hpq]
  ring

theorem frame_inner_e (F : Frame) (r z s : ℝ) : ⟪F.e, r • F.nu s + z • F.e⟫ = z := by
  obtain ⟨hpp, hqq, hee, hpq, hpe, hqe⟩ := F.on
  simp only [Frame.nu, inner_add_right, real_inner_smul_right, hee, real_inner_comm F.p F.e,
    real_inner_comm F.q F.e, hpe, hqe]
  ring

theorem frame_nu_norm (F : Frame) (t : ℝ) : ‖F.nu t‖ = 1 := by
  have h : ‖F.nu t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (frame_nu_inner F t).1
  rw [← Real.sqrt_sq (norm_nonneg _), h, Real.sqrt_one]

theorem frame_nu_inner_nu (F : Frame) (b c : ℝ) : ⟪F.nu b, F.nu c⟫ = Real.cos (c - b) := by
  obtain ⟨hpp, hqq, hee, hpq, hpe, hqe⟩ := F.on
  simp only [Frame.nu, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hpp, hqq,
    hpq, real_inner_comm F.p F.q, Real.cos_sub]
  ring

/-- **The angle of a vector about the axis is determined modulo `2π`.** -/
theorem nu_unique (F : Frame) {r r' z z' s s' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : r • F.nu s + z • F.e = r' • F.nu s' + z' • F.e) : r = r' ∧ z = z' ∧ ∃ k : ℤ, s' = s + 2 * π * k := by
  have hp := frame_inner_p F r z s
  have hq := frame_inner_q F r z s
  have he := frame_inner_e F r z s
  rw [h, frame_inner_p] at hp
  rw [h, frame_inner_q] at hq
  rw [h, frame_inner_e] at he
  have hrr : r = r' := by
    have h1 : r ^ 2 = r' ^ 2 := by
      have e1 := Real.sin_sq_add_cos_sq s
      have e2 := Real.sin_sq_add_cos_sq s'
      have e3 : r ^ 2 = (r * Real.cos s) ^ 2 + (r * Real.sin s) ^ 2 := by
        rw [mul_pow, mul_pow, ← mul_add, add_comm (Real.cos s ^ 2), e1, mul_one]
      have e4 : r' ^ 2 = (r' * Real.cos s') ^ 2 + (r' * Real.sin s') ^ 2 := by
        rw [mul_pow, mul_pow, ← mul_add, add_comm (Real.cos s' ^ 2), e2, mul_one]
      rw [e3, e4, hp, hq]
    nlinarith [add_pos hr hr']
  subst hrr
  have hc : Real.cos s = Real.cos s' := (mul_left_cancel₀ hr.ne' hp).symm
  have hs : Real.sin s = Real.sin s' := (mul_left_cancel₀ hr.ne' hq).symm
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hc hs)
  exact ⟨rfl, he.symm, -k, by push_cast; linarith⟩

/-- `σ det3`: the determinant of two vectors with the axis, in angles. -/
theorem det3_nu (F : Frame) (L r r' z z' b c : ℝ) :
    det3 (L • F.e) (r • F.nu b + z • F.e) (r' • F.nu c + z' • F.e) = L * r * r' * Real.sin (c - b) * F.sg := by
  simp only [Frame.nu, Frame.sg, det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.sin_sub]
  ring

theorem det3_nu_l (F : Frame) (L r z b t : ℝ) :
    det3 (L • F.e) (r • F.nu b + z • F.e) (F.nu t) = L * r * Real.sin (t - b) * F.sg := by
  simp only [Frame.nu, Frame.sg, det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.sin_sub]
  ring

theorem det3_nu_r (F : Frame) (L r z c t : ℝ) :
    det3 (L • F.e) (F.nu t) (r • F.nu c + z • F.e) = L * r * Real.sin (c - t) * F.sg := by
  simp only [Frame.nu, Frame.sg, det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.sin_sub]
  ring

theorem perpTo_nu (F : Frame) {L : ℝ} (hL : 0 < L) (s y t : ℝ) :
    perpTo (L • F.e) (s • F.nu t + y • F.e) = s • F.nu t := by
  have h1 : ⟪L • F.e, s • F.nu t + y • F.e⟫ = L * y := by
    rw [real_inner_smul_left, frame_inner_e]
  have h2 : ‖L • F.e‖ ^ 2 = L ^ 2 := by
    rw [norm_smul, frame_e_norm F, mul_one, Real.norm_eq_abs, sq_abs]
  have hL0 : L ≠ 0 := hL.ne'
  unfold perpTo
  rw [h1, h2, smul_smul, show L * y / L ^ 2 * L = y by field_simp]
  abel

/-- **The dihedral angle along the axis, in angles.** -/
theorem dihV_nu (F : Frame) {L r r' : ℝ} (hL : 0 < L) (hr : 0 < r) (hr' : 0 < r') (z z' b c : ℝ) :
    dihV (L • F.e) (r • F.nu b + z • F.e) (r' • F.nu c + z' • F.e) = Real.arccos (Real.cos (c - b)) := by
  unfold dihV
  rw [perpTo_nu F hL, perpTo_nu F hL, InnerProductGeometry.angle_smul_left_of_pos _ _ hr,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hr']
  unfold InnerProductGeometry.angle
  rw [frame_nu_norm, frame_nu_norm, frame_nu_inner_nu, mul_one, div_one]

/-- A vector with `cross a y ≠ 0` for `a` on the axis is off the axis. -/
theorem frame_r_pos (F : Frame) {L : ℝ} {y : R3} (hc : cross (L • F.e) y ≠ 0) : 0 < F.r y := by
  rcases (frame_r_nonneg F y).lt_or_eq with h | h
  · exact h
  · exfalso
    have dy := frame_decomp F y
    rw [← h, zero_smul, zero_add] at dy
    have hG : gram (L • F.e) y ≠ 0 := (gram_ne_zero_iff _ _).mpr hc
    apply hG
    rw [dy]
    exact gram_parallel (frame_e_norm F) _ _

/-- The representation of a vector in the frame. -/
theorem frame_rep (F : Frame) (y : R3) : y = F.r y • F.nu (F.θ y) + F.z y • F.e := frame_decomp F y

/-! ## Angles modulo `2π` -/

theorem arccos_cos_pos {x : ℝ} (h : Real.sin x ≠ 0) :
    0 < Real.arccos (Real.cos x) ∧ Real.arccos (Real.cos x) < π := by
  have hs : Real.sin (Real.arccos (Real.cos x)) = |Real.sin x| := by
    rw [Real.sin_arccos, ← Real.sin_sq, Real.sqrt_sq_eq_abs]
  have hpos : 0 < |Real.sin x| := abs_pos.mpr h
  refine ⟨lt_of_le_of_ne (Real.arccos_nonneg _) fun h0 => ?_,
    lt_of_le_of_ne (Real.arccos_le_pi _) fun h0 => ?_⟩
  · rw [← h0, Real.sin_zero] at hs
    linarith
  · rw [h0, Real.sin_pi] at hs
    linarith

theorem arccos_cos_rep {x : ℝ} (h : 0 < Real.sin x) : ∃ k : ℤ, x = Real.arccos (Real.cos x) + 2 * π * k := by
  have hc : Real.cos (Real.arccos (Real.cos x)) = Real.cos x :=
    Real.cos_arccos (Real.neg_one_le_cos x) (Real.cos_le_one x)
  have hs : Real.sin (Real.arccos (Real.cos x)) = Real.sin x := by
    rw [Real.sin_arccos, ← Real.sin_sq, Real.sqrt_sq h.le]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hc hs)
  exact ⟨-k, by push_cast; linarith⟩

theorem arccos_cos_rep_neg {x : ℝ} (h : Real.sin x < 0) :
    ∃ k : ℤ, x = -Real.arccos (Real.cos x) + 2 * π * k := by
  have hc : Real.cos (-Real.arccos (Real.cos x)) = Real.cos x := by
    rw [Real.cos_neg, Real.cos_arccos (Real.neg_one_le_cos x) (Real.cos_le_one x)]
  have hs : Real.sin (-Real.arccos (Real.cos x)) = Real.sin x := by
    rw [Real.sin_neg, Real.sin_arccos, ← Real.sin_sq, ← sq_abs, Real.sqrt_sq (abs_nonneg _),
      abs_of_neg h, neg_neg]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hc hs)
  exact ⟨-k, by push_cast; linarith⟩

/-- An angle with `sin ≥ 0` and `sin (d - ·) ≥ 0` lies in `[0, d]` modulo `2π`. -/
theorem arc_of_sin {x d : ℝ} (hd0 : 0 < d) (hd : d < π) (h1 : 0 ≤ Real.sin x) (h2 : 0 ≤ Real.sin (d - x)) :
    ∃ k : ℤ, 0 ≤ x + 2 * π * k ∧ x + 2 * π * k ≤ d := by
  set k : ℤ := ⌈-x / (2 * π)⌉ with hk
  have hpi := Real.pi_pos
  have k1 : -x / (2 * π) ≤ k := Int.le_ceil _
  have k2 : (k : ℝ) < -x / (2 * π) + 1 := Int.ceil_lt_add_one _
  rw [div_le_iff₀ (by positivity)] at k1
  have k2' : (k : ℝ) * (2 * π) < -x + 2 * π := by
    have h := mul_lt_mul_of_pos_right k2 (show (0 : ℝ) < 2 * π by positivity)
    rwa [add_mul, div_mul_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0), one_mul] at h
  set y := x + 2 * π * k with hy
  have hy0 : 0 ≤ y := by rw [hy]; nlinarith
  have hy2 : y < 2 * π := by rw [hy]; nlinarith
  have s1 : Real.sin y = Real.sin x := by
    rw [hy, show x + 2 * π * k = x + k * (2 * π) by ring, Real.sin_add_int_mul_two_pi]
  have s2 : Real.sin (d - y) = Real.sin (d - x) := by
    rw [hy, show d - (x + 2 * π * k) = (d - x) + (-k : ℤ) * (2 * π) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]
  refine ⟨k, hy0, ?_⟩
  have hyπ : y ≤ π := by
    by_contra hc
    push Not at hc
    have : Real.sin (y - 2 * π) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    rw [Real.sin_sub_two_pi] at this
    linarith
  by_contra hc
  push Not at hc
  have : Real.sin (d - y) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  linarith

/-! ## The strict interior of a wedge -/

/-- The strict interior of the wedge `wedgeA a b c`. -/
def wedgeI (a b c : R3) : Set R3 := {x | 0 < det3 a b c * det3 a x c ∧ 0 < det3 a b c * det3 a b x}

theorem wedgeI_sub (a b c : R3) : wedgeI a b c ⊆ wedgeA a b c := fun _ hx => ⟨hx.1.le, hx.2.le⟩

theorem isOpen_wedgeI (a b c : R3) : IsOpen (wedgeI a b c) :=
  (isOpen_lt continuous_const (continuous_const.mul (continuous_det3_2 a c))).inter
    (isOpen_lt continuous_const (continuous_const.mul (continuous_det3_3 a b)))

theorem wedgeI_smul {a b c x : R3} (hx : x ∈ wedgeI a b c) {t : ℝ} (ht : 0 < t) : t • x ∈ wedgeI a b c := by
  have e1 : det3 a (t • x) c = t * det3 a x c := by
    simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
  have e2 : det3 a b (t • x) = t * det3 a b x := by
    simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
  obtain ⟨h1, h2⟩ := hx
  refine ⟨?_, ?_⟩
  · rw [e1, show det3 a b c * (t * det3 a x c) = t * (det3 a b c * det3 a x c) by ring]
    positivity
  · rw [e2, show det3 a b c * (t * det3 a b x) = t * (det3 a b c * det3 a b x) by ring]
    positivity

/-- **`ν(t)` lies in the strict interior of the wedge with sides at `b` and `b + d` for `b < t < b + d`.** -/
theorem nu_mem_wedgeI (F : Frame) {L r r' z z' b d t : ℝ} (hL : 0 < L) (hr : 0 < r) (hr' : 0 < r')
    (hd : d < π) (h1 : b < t) (h2 : t < b + d) :
    F.nu t ∈ wedgeI (L • F.e) (r • F.nu b + z • F.e) (r' • F.nu (b + d) + z' • F.e) := by
  have hs := Frame.sg_sq F
  have s0 : 0 < Real.sin (b + d - b) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s1 : 0 < Real.sin (b + d - t) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s2 : 0 < Real.sin (t - b) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨?_, ?_⟩
  · rw [det3_nu, det3_nu_r]
    have e : L * r * r' * Real.sin (b + d - b) * F.sg * (L * r' * Real.sin (b + d - t) * F.sg) =
        L ^ 2 * r * r' ^ 2 * Real.sin (b + d - b) * Real.sin (b + d - t) * F.sg ^ 2 := by ring
    rw [e, hs, mul_one]
    exact mul_pos (mul_pos (mul_pos (mul_pos (pow_pos hL 2) hr) (pow_pos hr' 2)) s0) s1
  · rw [det3_nu, det3_nu_l]
    have e : L * r * r' * Real.sin (b + d - b) * F.sg * (L * r * Real.sin (t - b) * F.sg) =
        L ^ 2 * r ^ 2 * r' * Real.sin (b + d - b) * Real.sin (t - b) * F.sg ^ 2 := by ring
    rw [e, hs, mul_one]
    exact mul_pos (mul_pos (mul_pos (mul_pos (pow_pos hL 2) (pow_pos hr 2)) hr') s0) s2

/-- **`ν(t)` in the closed wedge with sides at `b` and `b + d` has `t ∈ [b, b + d]` modulo `2π`.** -/
theorem arc_of_mem_wedgeA (F : Frame) {L r r' z z' b d t : ℝ} (hL : 0 < L) (hr : 0 < r) (hr' : 0 < r')
    (hd0 : 0 < d) (hd : d < π)
    (h : F.nu t ∈ wedgeA (L • F.e) (r • F.nu b + z • F.e) (r' • F.nu (b + d) + z' • F.e)) :
    ∃ k : ℤ, b ≤ t + 2 * π * k ∧ t + 2 * π * k ≤ b + d := by
  have hs := Frame.sg_sq F
  have s0 : 0 < Real.sin (b + d - b) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨h1, h2⟩ := h
  rw [det3_nu, det3_nu_r] at h1
  rw [det3_nu, det3_nu_l] at h2
  have e1 : L * r * r' * Real.sin (b + d - b) * F.sg * (L * r' * Real.sin (b + d - t) * F.sg) =
      (L ^ 2 * r * r' ^ 2 * Real.sin (b + d - b)) * Real.sin (b + d - t) := by
    rw [show L * r * r' * Real.sin (b + d - b) * F.sg * (L * r' * Real.sin (b + d - t) * F.sg) =
      L ^ 2 * r * r' ^ 2 * Real.sin (b + d - b) * Real.sin (b + d - t) * F.sg ^ 2 by ring, hs, mul_one]
  have e2 : L * r * r' * Real.sin (b + d - b) * F.sg * (L * r * Real.sin (t - b) * F.sg) =
      (L ^ 2 * r ^ 2 * r' * Real.sin (b + d - b)) * Real.sin (t - b) := by
    rw [show L * r * r' * Real.sin (b + d - b) * F.sg * (L * r * Real.sin (t - b) * F.sg) =
      L ^ 2 * r ^ 2 * r' * Real.sin (b + d - b) * Real.sin (t - b) * F.sg ^ 2 by ring, hs, mul_one]
  rw [e1] at h1
  rw [e2] at h2
  have q1 : 0 ≤ Real.sin (b + d - t) :=
    nonneg_of_mul_nonneg_right h1 (mul_pos (mul_pos (mul_pos (pow_pos hL 2) hr) (pow_pos hr' 2)) s0)
  have q2 : 0 ≤ Real.sin (t - b) :=
    nonneg_of_mul_nonneg_right h2 (mul_pos (mul_pos (mul_pos (pow_pos hL 2) (pow_pos hr 2)) hr') s0)
  obtain ⟨k, hk1, hk2⟩ := arc_of_sin hd0 hd q2 (by rw [show d - (t - b) = b + d - t by ring]; exact q1)
  exact ⟨k, by linarith, by linarith⟩

end Kepler.Marchal
