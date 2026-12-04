import Kepler.Analytic.Geom.Girard

/-!
# Azimuth angles (Section 2 of the text)

* `cross a b`, the cross product, with `det3 a b c = ⟨c, a × b⟩` and Lagrange's identity.
* `azimFrame v u`: the right-handed orthonormal frame with axis `v / |v|` and first vector the direction of the
  component of `u` orthogonal to `v`.
* `azim v u w ∈ [0, 2π)`: the angle by which the half-plane bounded by `ℝv` containing `u` has to be turned
  counterclockwise about `v` (seen from the tip of `v`) to reach the half-plane containing `w`.
* `azim_lt_pi_iff`: `azim v u w ∈ (0, π)` iff `det(v, u, w) > 0`; `azim_eq_dihV`: then it is the dihedral angle.
-/

namespace Kepler

open MeasureTheory Set
open scoped Real RealInnerProductSpace

/-! ## The cross product -/

/-- The cross product in `ℝ³`. -/
noncomputable def cross (a b : R3) : R3 :=
  WithLp.toLp 2 ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

@[simp] theorem cross_apply0 (a b : R3) : cross a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
@[simp] theorem cross_apply1 (a b : R3) : cross a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
@[simp] theorem cross_apply2 (a b : R3) : cross a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

theorem det3_eq_inner_cross (a b c : R3) : det3 a b c = ⟪c, cross a b⟫ := by
  rw [inner_eq]
  simp only [det3, cross_apply0, cross_apply1, cross_apply2]
  ring

theorem inner_cross_left (a b : R3) : ⟪a, cross a b⟫ = 0 := by
  rw [inner_eq]
  simp only [cross_apply0, cross_apply1, cross_apply2]
  ring

theorem inner_cross_right (a b : R3) : ⟪b, cross a b⟫ = 0 := by
  rw [inner_eq]
  simp only [cross_apply0, cross_apply1, cross_apply2]
  ring

/-- **Lagrange's identity.** -/
theorem norm_cross_sq (a b : R3) : ‖cross a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
  rw [norm_sq_eq, norm_sq_eq, norm_sq_eq, inner_eq]
  simp only [cross_apply0, cross_apply1, cross_apply2]
  ring

/-! ## The frame of an azimuth -/

/-- The unit vector in the direction of the component of `u` orthogonal to `v`. -/
noncomputable def perpUnit (v u : R3) : R3 := ‖perpTo v u‖⁻¹ • perpTo v u

/-- The vectors `v` and `u` are independent (`u` is not on the line `ℝv`). -/
def Indep2 (v u : R3) : Prop := ‖v‖ ^ 2 * ‖u‖ ^ 2 - ⟪v, u⟫ ^ 2 ≠ 0

theorem Indep2.ne_zero {v u : R3} (h : Indep2 v u) : v ≠ 0 := by
  rintro rfl
  apply h
  simp

theorem perpTo_ne_zero {v u : R3} (h : Indep2 v u) : perpTo v u ≠ 0 := by
  intro h0
  have hv := h.ne_zero
  have := norm_perpTo_sq v u hv
  rw [h0, norm_zero] at this
  have hv2 : ‖v‖ ^ 2 ≠ 0 := by positivity
  apply h
  field_simp at this
  linarith

/-- The right-handed frame of `v` and `u`: `p` the direction of `u ⊥ v`, `e = v / |v|`, `q = e × p`. -/
noncomputable def azimFrame (v u : R3) (h : Indep2 v u) : Frame := by
  refine ⟨perpUnit v u, cross (‖v‖⁻¹ • v) (perpUnit v u), ‖v‖⁻¹ • v, ?_⟩
  have hv := h.ne_zero
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hp0 := perpTo_ne_zero h
  have hnp : 0 < ‖perpTo v u‖ := norm_pos_iff.mpr hp0
  set e := ‖v‖⁻¹ • v with he
  set p := perpUnit v u with hp
  have hen : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
  have hpn : ‖p‖ = 1 := by
    rw [hp, perpUnit, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnp.ne']
  have hep : ⟪e, p⟫ = 0 := by
    rw [he, hp, perpUnit, inner_smul_left, inner_smul_right, inner_perpTo_self v u hv]
    simp
  have hqn : ‖cross e p‖ = 1 := by
    have h2 := norm_cross_sq e p
    rw [hen, hpn, hep] at h2
    have : ‖cross e p‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg (cross e p), sq_nonneg (‖cross e p‖ - 1)]
  have hpq : ⟪p, cross e p⟫ = 0 := inner_cross_right e p
  have heq : ⟪e, cross e p⟫ = 0 := inner_cross_left e p
  have hpe : ⟪p, e⟫ = 0 := by rw [real_inner_comm]; exact hep
  have hqp : ⟪cross e p, p⟫ = 0 := by rw [real_inner_comm]; exact hpq
  have hqe : ⟪cross e p, e⟫ = 0 := by rw [real_inner_comm]; exact heq
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hen, hpn, hqn, hep, hpq, heq, hpe, hqp, hqe]

theorem azimFrame_p (v u : R3) (h : Indep2 v u) : (azimFrame v u h).p = perpUnit v u := rfl
theorem azimFrame_e (v u : R3) (h : Indep2 v u) : (azimFrame v u h).e = ‖v‖⁻¹ • v := rfl
theorem azimFrame_q (v u : R3) (h : Indep2 v u) :
    (azimFrame v u h).q = cross (‖v‖⁻¹ • v) (perpUnit v u) := rfl

/-! ## The azimuth -/

/-- An angle of `(-π, π]` moved to `[0, 2π)`. -/
noncomputable def to2pi (θ : ℝ) : ℝ := if 0 ≤ θ then θ else θ + 2 * π

theorem to2pi_mem {θ : ℝ} (h : θ ∈ Ioc (-π) π) : to2pi θ ∈ Ico 0 (2 * π) := by
  unfold to2pi
  split_ifs with h0
  · exact ⟨h0, by linarith [h.2, Real.pi_pos]⟩
  · push Not at h0
    exact ⟨by linarith [h.1], by linarith⟩

/-- **The azimuth** `azim v u w ∈ [0, 2π)` (for `u` not on `ℝv`; `0` otherwise). -/
noncomputable def azim (v u w : R3) : ℝ := by
  classical
  exact if h : Indep2 v u then to2pi ((azimFrame v u h).θ w) else 0

theorem azim_mem (v u w : R3) : azim v u w ∈ Ico 0 (2 * π) := by
  unfold azim
  split_ifs with h
  · exact to2pi_mem (parg_mem _)
  · exact ⟨le_refl 0, by positivity⟩

/-! ## The azimuth and the determinant -/

theorem det3_smul1 (a b c : R3) (k : ℝ) : det3 (k • a) b c = k * det3 a b c := by
  simp only [det3, PiLp.smul_apply, smul_eq_mul]
  ring

theorem det3_smul2 (a b c : R3) (k : ℝ) : det3 a (k • b) c = k * det3 a b c := by
  simp only [det3, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The coordinates of `w` in the frame of `v, u`. -/
theorem azimFrame_coords (v u : R3) (h : Indep2 v u) (w : R3) :
    (azimFrame v u h).θ w = parg (⟪perpUnit v u, w⟫, ⟪cross (‖v‖⁻¹ • v) (perpUnit v u), w⟫) := rfl

/-- `det(v, u, w) = |v| |u ⊥ v| ⟨q, w⟩` in the frame of `v, u`. -/
theorem det3_eq_frame (v u w : R3) (h : Indep2 v u) :
    det3 v u w = ‖v‖ * ‖perpTo v u‖ * ⟪cross (‖v‖⁻¹ • v) (perpUnit v u), w⟫ := by
  have hv := h.ne_zero
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnp : 0 < ‖perpTo v u‖ := norm_pos_iff.mpr (perpTo_ne_zero h)
  have e1 : det3 v u w = det3 v (perpTo v u) w := by
    rw [perpTo_eq, det3_add_smul_left2]
  have e2 : perpTo v u = ‖perpTo v u‖ • perpUnit v u := by
    rw [perpUnit, smul_smul, mul_inv_cancel₀ hnp.ne', one_smul]
  have e4 : det3 v (perpUnit v u) w = ‖v‖ * ⟪cross (‖v‖⁻¹ • v) (perpUnit v u), w⟫ := by
    have e3 : det3 v (perpUnit v u) w = det3 (‖v‖ • (‖v‖⁻¹ • v)) (perpUnit v u) w := by
      rw [smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
    rw [e3, det3_smul1, det3_eq_inner_cross, real_inner_comm]
  rw [e1]
  conv_lhs => rw [e2]
  rw [det3_smul2, e4]
  ring

theorem azim_of_indep {v u : R3} (h : Indep2 v u) (w : R3) : azim v u w = to2pi ((azimFrame v u h).θ w) := by
  unfold azim
  rw [dif_pos h]

/-- **The sign of the determinant**: `azim v u w ∈ (0, π)` iff `det(v, u, w) > 0`. -/
theorem azim_pos_lt_pi_iff {v u : R3} (h : Indep2 v u) (w : R3) :
    (0 < azim v u w ∧ azim v u w < π) ↔ 0 < det3 v u w := by
  have hv := h.ne_zero
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnp : 0 < ‖perpTo v u‖ := norm_pos_iff.mpr (perpTo_ne_zero h)
  rw [azim_of_indep h, det3_eq_frame v u w h, azimFrame_coords]
  set st : ℝ × ℝ := (⟪perpUnit v u, w⟫, ⟪cross (‖v‖⁻¹ • v) (perpUnit v u), w⟫) with hst
  have hpos : 0 < ‖v‖ * ‖perpTo v u‖ := mul_pos hnv hnp
  rw [show ⟪cross (‖v‖⁻¹ • v) (perpUnit v u), w⟫ = st.2 from rfl, mul_pos_iff_of_pos_left hpos]
  obtain ⟨h1, h2⟩ := polar_form st
  obtain ⟨hθ1, hθ2⟩ := parg_mem st
  unfold to2pi
  constructor
  · rintro ⟨ha, hb⟩
    split_ifs at ha hb with h0
    · have hst0 : st ≠ 0 := by
        intro hz
        rw [hz, show (0 : ℝ × ℝ) = (0, 0) from rfl, parg_zero] at ha
        exact lt_irrefl 0 ha
      rw [h2]
      exact mul_pos (pr_pos hst0) (Real.sin_pos_of_pos_of_lt_pi ha hb)
    · push Not at h0
      linarith
  · intro ht
    have hst0 : st ≠ 0 := by
      intro hz
      rw [hz] at ht
      exact lt_irrefl 0 ht
    have hpr := pr_pos hst0
    have hsin : 0 < Real.sin (parg st) := by
      rw [h2] at ht
      exact pos_of_mul_pos_right ht hpr.le
    have hθ0 : 0 < parg st := by
      by_contra hneg
      push Not at hneg
      rcases hneg.lt_or_eq with hlt | heq
      · have := Real.sin_neg_of_neg_of_neg_pi_lt hlt hθ1
        linarith
      · rw [heq, Real.sin_zero] at hsin
        exact lt_irrefl 0 hsin
    have hθπ : parg st < π := by
      rcases hθ2.lt_or_eq with hlt | heq
      · exact hlt
      · rw [heq, Real.sin_pi] at hsin
        exact absurd hsin (lt_irrefl 0)
    rw [if_pos hθ0.le]
    exact ⟨hθ0, hθπ⟩

/-! ## Frame identities -/

theorem Frame.expand (F : Frame) (x : R3) : x = ⟪F.p, x⟫ • F.p + ⟪F.q, x⟫ • F.q + ⟪F.e, x⟫ • F.e := by
  have h := F.basis.sum_repr x
  simp only [Fin.sum_univ_three, OrthonormalBasis.repr_apply_apply, Frame.basis_apply] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h
  exact h.symm

theorem cross_cross (a b c : R3) : cross a (cross b c) = ⟪a, c⟫ • b - ⟪a, b⟫ • c := by
  ext i
  fin_cases i <;> simp [inner_eq] <;> ring

theorem cross_add_smul (a b c : R3) (x y : ℝ) : cross a (x • b + y • c) = x • cross a b + y • cross a c := by
  ext i
  fin_cases i <;> simp <;> ring

theorem perpTo_eq_frame (v u x : R3) (h : Indep2 v u) :
    perpTo v x = ⟪perpUnit v u, x⟫ • perpUnit v u + ⟪cross (‖v‖⁻¹ • v) (perpUnit v u), x⟫ •
      cross (‖v‖⁻¹ • v) (perpUnit v u) := by
  have hv := h.ne_zero
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hx := (azimFrame v u h).expand x
  rw [azimFrame_p, azimFrame_q, azimFrame_e] at hx
  have he : perpTo v x = x - ⟪‖v‖⁻¹ • v, x⟫ • (‖v‖⁻¹ • v) := by
    rw [perpTo, inner_smul_left, smul_smul]
    congr 1
    congr 1
    simp only [conj_trivial]
    field_simp
  calc perpTo v x = x - ⟪‖v‖⁻¹ • v, x⟫ • (‖v‖⁻¹ • v) := he
    _ = (⟪perpUnit v u, x⟫ • perpUnit v u + ⟪cross (‖v‖⁻¹ • v) (perpUnit v u), x⟫ •
          cross (‖v‖⁻¹ • v) (perpUnit v u) + ⟪‖v‖⁻¹ • v, x⟫ • (‖v‖⁻¹ • v)) -
          ⟪‖v‖⁻¹ • v, x⟫ • (‖v‖⁻¹ • v) := by rw [← hx]
    _ = _ := by abel

/-- The norm of `x ⊥ v` is the distance of `x` from the axis in the frame of `v, u`. -/
theorem norm_perpTo_frame (v u x : R3) (h : Indep2 v u) :
    ‖perpTo v x‖ = pr (⟪perpUnit v u, x⟫, ⟪cross (‖v‖⁻¹ • v) (perpUnit v u), x⟫) := by
  have F := azimFrame v u h
  have hon := (azimFrame v u h).hon
  have hp : ‖perpUnit v u‖ = 1 := by
    have := hon.1 0
    simpa [azimFrame_p] using this
  have hq : ‖cross (‖v‖⁻¹ • v) (perpUnit v u)‖ = 1 := by
    have := hon.1 1
    simpa [azimFrame_q] using this
  have hpq : ⟪perpUnit v u, cross (‖v‖⁻¹ • v) (perpUnit v u)⟫ = 0 := by
    have := hon.2 (show (0 : Fin 3) ≠ 1 by decide)
    simpa [azimFrame_p, azimFrame_q] using this
  have hqp : ⟪cross (‖v‖⁻¹ • v) (perpUnit v u), perpUnit v u⟫ = 0 := by rw [real_inner_comm]; exact hpq
  rw [perpTo_eq_frame v u x h]
  unfold pr
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]
  congr 1
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
    hp, hq, hpq, hqp, conj_trivial]
  ring

/-- **The azimuth is the dihedral angle** when `det(v, u, w) > 0`. -/
theorem azim_eq_dihV {v u w : R3} (h : Indep2 v u) (hd : 0 < det3 v u w) : azim v u w = dihV v u w := by
  have hv := h.ne_zero
  have hpu := perpTo_ne_zero h
  obtain ⟨ha1, ha2⟩ := (azim_pos_lt_pi_iff h w).mpr hd
  set st : ℝ × ℝ := (⟪perpUnit v u, w⟫, ⟪cross (‖v‖⁻¹ • v) (perpUnit v u), w⟫) with hst
  have hθ : azim v u w = to2pi (parg st) := by rw [azim_of_indep h, azimFrame_coords]
  have hθ0 : 0 ≤ parg st := by
    by_contra hneg
    push Not at hneg
    rw [hθ, to2pi, if_neg (by linarith)] at ha2
    linarith [(parg_mem st).1]
  have hval : azim v u w = parg st := by rw [hθ, to2pi, if_pos hθ0]
  -- the cosines agree
  have ht : 0 < st.2 := by
    have := det3_eq_frame v u w h
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hnp : 0 < ‖perpTo v u‖ := norm_pos_iff.mpr hpu
    rw [this] at hd
    exact pos_of_mul_pos_right hd (by positivity)
  have hst0 : st ≠ 0 := by
    intro hz
    rw [hz] at ht
    exact lt_irrefl 0 ht
  have hpr := pr_pos hst0
  obtain ⟨h1, h2⟩ := polar_form st
  have hnw : ‖perpTo v w‖ = pr st := norm_perpTo_frame v u w h
  have hwp : perpTo v w ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnw
    linarith
  have hcos : Real.cos (dihV v u w) = Real.cos (parg st) := by
    rw [dihV, InnerProductGeometry.cos_angle, hnw]
    have hpv : ⟪perpTo v u, perpTo v w⟫ = ‖perpTo v u‖ * st.1 := by
      have e2 : perpTo v u = ‖perpTo v u‖ • perpUnit v u := by
        rw [perpUnit, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hpu).ne', one_smul]
      have hpv : ⟪perpUnit v u, v⟫ = 0 := by
        rw [perpUnit, inner_smul_left, real_inner_comm, inner_perpTo_self v u hv]
        simp
      have e3 : ⟪perpUnit v u, perpTo v w⟫ = ⟪perpUnit v u, w⟫ := by
        rw [perpTo, inner_sub_right, inner_smul_right, hpv, mul_zero, sub_zero]
      have hpn : ‖perpUnit v u‖ = 1 := by
        rw [perpUnit, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hpu).ne']
      rw [e2, inner_smul_left, e3, norm_smul, norm_norm, hpn]
      simp [hst]
    rw [hpv]
    have hnp : 0 < ‖perpTo v u‖ := norm_pos_iff.mpr hpu
    field_simp
    rw [h1]
  rw [hval]
  have hd0 : 0 ≤ dihV v u w := InnerProductGeometry.angle_nonneg _ _
  have hdπ : dihV v u w ≤ π := InnerProductGeometry.angle_le_pi _ _
  exact (Real.injOn_cos ⟨hθ0, (parg_mem st).2⟩ ⟨hd0, hdπ⟩ hcos.symm)

/-! ## Additivity -/

theorem to2pi_eq (θ : ℝ) : ∃ m : ℤ, to2pi θ = θ + 2 * π * m := by
  unfold to2pi
  split_ifs
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

/-- Two real numbers with the same cosine and sine differ by a multiple of `2π`. -/
theorem eq_add_int_of_cos_sin {x y : ℝ} (hc : Real.cos x = Real.cos y) (hs : Real.sin x = Real.sin y) :
    ∃ n : ℤ, x = y + 2 * π * n := by
  have he : Complex.exp (x * Complex.I) = Complex.exp (y * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linarith

/-- The angle about the axis in the frame of `v, u`, expressed in the frame of `v, r`. -/
theorem perpUnit_eq_frame {v r u : R3} (hr : Indep2 v r) (hu : Indep2 v u) :
    perpUnit v u = Real.cos ((azimFrame v r hr).θ u) • perpUnit v r +
      Real.sin ((azimFrame v r hr).θ u) • cross (‖v‖⁻¹ • v) (perpUnit v r) := by
  set st : ℝ × ℝ := (⟪perpUnit v r, u⟫, ⟪cross (‖v‖⁻¹ • v) (perpUnit v r), u⟫) with hst
  have hθ : (azimFrame v r hr).θ u = parg st := azimFrame_coords v r hr u
  have hn : ‖perpTo v u‖ = pr st := norm_perpTo_frame v r u hr
  have hpos : 0 < pr st := by rw [← hn]; exact norm_pos_iff.mpr (perpTo_ne_zero hu)
  obtain ⟨h1, h2⟩ := polar_form st
  rw [hθ, perpUnit, hn, perpTo_eq_frame v r u hr]
  have e1 : ⟪perpUnit v r, u⟫ = pr st * Real.cos (parg st) := h1
  have e2 : ⟪cross (‖v‖⁻¹ • v) (perpUnit v r), u⟫ = pr st * Real.sin (parg st) := h2
  rw [e1, e2, smul_add, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul,
    one_mul]

/-- **Additivity of azimuths** (mod `2π`): `azim v r u + azim v u w` is `azim v r w` or `azim v r w + 2π`. -/
theorem azim_add {v r u w : R3} (hr : Indep2 v r) (hu : Indep2 v u) (hw : Indep2 v w) :
    azim v r u + azim v u w = azim v r w ∨ azim v r u + azim v u w = azim v r w + 2 * π := by
  have hv := hr.ne_zero
  set e := ‖v‖⁻¹ • v with he
  set pR := perpUnit v r with hpR
  set qR := cross e pR with hqR
  set α := (azimFrame v r hr).θ u with hα
  -- the frame of `u` in the frame of `r`
  have hpU : perpUnit v u = Real.cos α • pR + Real.sin α • qR := perpUnit_eq_frame hr hu
  have hen : ⟪e, e⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, he, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_pos_iff.mpr hv).ne']
    norm_num
  have hep : ⟪e, pR⟫ = 0 := by
    rw [he, hpR, perpUnit, inner_smul_left, inner_smul_right, inner_perpTo_self v r hv]
    simp
  have hqU : cross e (perpUnit v u) = Real.cos α • qR - Real.sin α • pR := by
    rw [hpU, cross_add_smul, cross_cross, hen, hep]
    simp only [zero_smul, one_smul, zero_sub, smul_neg]
    abel
  -- the coordinates of `w` in the two frames
  have hsu : ⟪perpUnit v u, w⟫ = Real.cos α * ⟪pR, w⟫ + Real.sin α * ⟪qR, w⟫ := by
    rw [hpU, inner_add_left, inner_smul_left, inner_smul_left]
    simp
  have htu : ⟪cross e (perpUnit v u), w⟫ = Real.cos α * ⟪qR, w⟫ - Real.sin α * ⟪pR, w⟫ := by
    rw [hqU, inner_sub_left, inner_smul_left, inner_smul_left]
    simp
  set s := ⟪pR, w⟫ with hs
  set t := ⟪qR, w⟫ with ht
  set θr := parg (s, t) with hθr
  set θu := parg (Real.cos α * s + Real.sin α * t, Real.cos α * t - Real.sin α * s) with hθu
  have hwr : (azimFrame v r hr).θ w = θr := azimFrame_coords v r hr w
  have hwu : (azimFrame v u hu).θ w = θu := by rw [azimFrame_coords, hsu, ← he, htu]
  -- the polar forms
  have hρ0 : (s, t) ≠ 0 := by
    intro h0
    have hn := norm_perpTo_frame v r w hr
    rw [show (⟪perpUnit v r, w⟫, ⟪cross (‖v‖⁻¹ • v) (perpUnit v r), w⟫) = (s, t) from rfl, h0] at hn
    have : perpTo v w = 0 := by
      rw [← norm_eq_zero, hn]
      simp [pr]
    exact perpTo_ne_zero hw this
  have hρ := pr_pos hρ0
  obtain ⟨hs1, ht1⟩ := polar_form (s, t)
  set ρ := pr (s, t) with hρdef
  set st' : ℝ × ℝ := (Real.cos α * s + Real.sin α * t, Real.cos α * t - Real.sin α * s) with hst'
  have hpr' : pr st' = ρ := by
    unfold pr
    congr 1
    simp only [hst']
    nlinarith [Real.sin_sq_add_cos_sq α]
  obtain ⟨hs2, ht2⟩ := polar_form st'
  rw [hpr'] at hs2 ht2
  have hc : Real.cos θu = Real.cos (θr - α) := by
    have : ρ * Real.cos θu = ρ * Real.cos (θr - α) := by
      rw [← hs2, Real.cos_sub]
      simp only [hst']
      rw [show s = ρ * Real.cos θr from hs1, show t = ρ * Real.sin θr from ht1]
      ring
    exact mul_left_cancel₀ hρ.ne' this
  have hsn : Real.sin θu = Real.sin (θr - α) := by
    have : ρ * Real.sin θu = ρ * Real.sin (θr - α) := by
      rw [← ht2, Real.sin_sub]
      simp only [hst']
      rw [show s = ρ * Real.cos θr from hs1, show t = ρ * Real.sin θr from ht1]
      ring
    exact mul_left_cancel₀ hρ.ne' this
  obtain ⟨n, hn⟩ := eq_add_int_of_cos_sin hc hsn
  -- the real statement
  rw [azim_of_indep hr u, azim_of_indep hu w, azim_of_indep hr w, hwr, hwu, ← hα]
  obtain ⟨m1, hm1⟩ := to2pi_eq α
  obtain ⟨m2, hm2⟩ := to2pi_eq θu
  obtain ⟨m3, hm3⟩ := to2pi_eq θr
  have b1 : to2pi α ∈ Ico 0 (2 * π) := to2pi_mem (parg_mem _)
  have b2 : to2pi θu ∈ Ico 0 (2 * π) := to2pi_mem (parg_mem _)
  have b3 : to2pi θr ∈ Ico 0 (2 * π) := to2pi_mem (parg_mem _)
  set k : ℤ := n + m1 + m2 - m3 with hk
  have hX : to2pi α + to2pi θu - to2pi θr = 2 * π * k := by
    rw [hm1, hm2, hm3, hn, hk]
    push_cast
    ring
  have hpi := Real.pi_pos
  have hk0 : 0 ≤ k := by
    by_contra hneg
    push Not at hneg
    have hk' : k ≤ -1 := by omega
    have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast hk'
    have h2 : 2 * π * (k : ℝ) ≤ 2 * π * (-1) := mul_le_mul_of_nonneg_left hkr (by positivity)
    linarith only [hX, h2, b1.1, b2.1, b3.2]
  have hk1 : k ≤ 1 := by
    by_contra hneg
    push Not at hneg
    have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hneg
    have h2 : 2 * π * 2 ≤ 2 * π * (k : ℝ) := mul_le_mul_of_nonneg_left hkr (by positivity)
    linarith only [hX, h2, b1.2, b2.2, b3.1]
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with h0 | h1
  · left
    rw [h0] at hX
    simp only [Int.cast_zero, mul_zero] at hX
    linarith only [hX]
  · right
    rw [h1] at hX
    simp only [Int.cast_one, mul_one] at hX
    linarith only [hX]

end Kepler
