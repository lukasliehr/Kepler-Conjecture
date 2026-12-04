import Kepler.Analytic.Marchal.ClWedge

/-!
# Lemma `23cell`: the simplex of a gap `< π` without 4-cell

For two leaves `v, v'` at the angles `β` and `β + α` (`0 < α < π`) about a critical edge, with `tetra u₀ u₁ v v'` not a
small tetrahedron (`w23_big`): the simplex `(u₀, u₁, v, v')` is not flat, its dihedral angle along the edge is `α`, its
circumradius is `≥ √2`; and if `|v - v'| > √8`, turning `v'` about the edge towards `v` (`rot_tet`, by the
intermediate value theorem; at the angle of `v` the two leaves are at distance `< √8`, `leaf_pair_bound`) gives a point
`w` with `|v - w| = √8`, at the angle `β + φ` (`0 < φ < α`): the simplex `(u₀, u₁, v, w)` has the edge lengths
`(y₁, a, a', √8, b', b)`, is not flat, has circumradius `≥ √2` (an edge of length `√8` is a chord of its circumsphere)
and dihedral angle `φ < α` along the edge.
-/

namespace Kepler.Marchal

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

variable {V : Set R3}

theorem nu_inner_self (F : Frame) (t : ℝ) : ⟪F.nu t, F.nu t⟫ = 1 := (frame_nu_inner F t).1

theorem nu_inner_e (F : Frame) (t : ℝ) : ⟪F.nu t, F.e⟫ = 0 := (frame_nu_inner F t).2

theorem frame_norm_sq (F : Frame) (r z t : ℝ) : ‖r • F.nu t + z • F.e‖ ^ 2 = r ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have h1 := nu_inner_self F t
  have h2 := nu_inner_e F t
  have h3 : ⟪F.e, F.nu t⟫ = 0 := by rw [real_inner_comm]; exact h2
  have hee : ⟪F.e, F.e⟫ = 1 := F.on.2.2.1
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h1, h2, h3, hee]
  ring

theorem frame_dist_sq (F : Frame) (r z s r' z' s' : ℝ) :
    ‖(r • F.nu s + z • F.e) - (r' • F.nu s' + z' • F.e)‖ ^ 2 =
      r ^ 2 + r' ^ 2 - 2 * r * r' * Real.cos (s' - s) + (z - z') ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have h1 := nu_inner_self F s
  have h2 := nu_inner_self F s'
  have h3 := frame_nu_inner_nu F s s'
  have h3' : ⟪F.nu s', F.nu s⟫ = Real.cos (s' - s) := by rw [real_inner_comm]; exact h3
  have h4 := nu_inner_e F s
  have h5 := nu_inner_e F s'
  have h4' : ⟪F.e, F.nu s⟫ = 0 := by rw [real_inner_comm]; exact h4
  have h5' : ⟪F.e, F.nu s'⟫ = 0 := by rw [real_inner_comm]; exact h5
  have hee : ⟪F.e, F.e⟫ = 1 := F.on.2.2.1
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, h1, h2, h3, h3', h4, h5, h4', h5', hee]
  ring

theorem dist_eq_of_sq {a b c d : R3} (h : dist a b ^ 2 = dist c d ^ 2) : dist a b = dist c d := by
  rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist a b), h, Real.sqrt_sq dist_nonneg]

/-- The numerical conditions of a leaf at the cylindrical coordinates `(r, z)` about the edge. -/
theorem leaf_rz (hV : IsPacking V) {u0 u1 : R3} {F : Frame} {L : ℝ} (hL : 0 < L) (hwu : u1 - u0 = L • F.e)
    (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) {w : R3} (hw : IsLeafPt V u0 u1 w) {r z t : ℝ} (hr : 0 < r)
    (hwr : w - u0 = r • F.nu t + z • F.e) :
    4 ≤ r ^ 2 + z ^ 2 ∧ 4 ≤ r ^ 2 + (z - L) ^ 2 ∧ (r ^ 2 + z ^ 2) * (r ^ 2 + (z - L) ^ 2) < 8 * r ^ 2 := by
  obtain ⟨h01, h0w, h1w⟩ := leafPt_ne hw
  have ha : ‖w - u0‖ ^ 2 = r ^ 2 + z ^ 2 := by rw [hwr, frame_norm_sq]
  have hb : ‖w - u1‖ ^ 2 = r ^ 2 + (z - L) ^ 2 := by
    have e : w - u1 = (r • F.nu t + z • F.e) - ((0 : ℝ) • F.nu 0 + L • F.e) := by
      rw [← hwr, zero_smul, zero_add, ← hwu]
      abel
    rw [e, frame_dist_sq]
    ring
  have hL2 : ‖u1 - u0‖ ^ 2 = L ^ 2 := by
    rw [hwu, norm_smul, frame_e_norm, mul_one, Real.norm_eq_abs, sq_abs]
  have hin : ⟪u1 - u0, w - u0⟫ = L * z := by rw [hwu, hwr, real_inner_smul_left, frame_inner_e]
  have hG : gram (u1 - u0) (w - u0) = L ^ 2 * r ^ 2 := by
    unfold gram
    rw [hL2, ha, hin]
    ring
  have hGne : gram (u1 - u0) (w - u0) ≠ 0 := by rw [hG]; positivity
  have hR := r3_sq hGne
  have hR2 : r3 u0 u1 w ^ 2 < 2 := by
    have h0 : 0 ≤ r3 u0 u1 w := dist_nonneg
    calc r3 u0 u1 w ^ 2 < Real.sqrt 2 ^ 2 := pow_lt_pow_left₀ hw.2.2 h0 (by norm_num)
      _ = 2 := Real.sq_sqrt (by norm_num)
  rw [hR, hL2, ha, hG, hb] at hR2
  have hd0 := two_le_dist hV hw.1 hu0 h0w.symm
  have hd1 := two_le_dist hV hw.1 hu1 h1w.symm
  rw [dist_eq_norm] at hd0 hd1
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have hpos : 0 < 4 * (L ^ 2 * r ^ 2) := by positivity
  rw [div_lt_iff₀ hpos] at hR2
  have hL0 : 0 < L ^ 2 := by positivity
  nlinarith

/-- A leaf lies in the box `1.4 < r < 2.12`, `L - r < z < r`. -/
theorem leaf_box {L r z : ℝ} (hL1 : 2 * Cells.hm ≤ L) (hL2 : L ≤ 2 * Cells.hp) (hr : 0 < r)
    (h1 : 4 ≤ r ^ 2 + z ^ 2) (h2 : 4 ≤ r ^ 2 + (z - L) ^ 2)
    (h3 : (r ^ 2 + z ^ 2) * (r ^ 2 + (z - L) ^ 2) < 8 * r ^ 2) :
    1.4 < r ∧ r < 2.12 ∧ L - r < z ∧ z < r := by
  rw [Cells.hm_eq] at hL1
  rw [Cells.hp_eq] at hL2
  have k1 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ r ^ 2 + z ^ 2)
  have k2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ r ^ 2 + (z - L) ^ 2)
  have hz1 : z ^ 2 < r ^ 2 := by linarith
  have hz2 : (z - L) ^ 2 < r ^ 2 := by linarith
  have hr2 : 2 < r ^ 2 := by linarith
  have hzr := (abs_lt_of_sq_lt_sq' hz1 hr.le).2
  have hzl := (abs_lt_of_sq_lt_sq' hz2 hr.le).1
  have hr14 : (1.4 : ℝ) < r := lt_of_pow_lt_pow_left₀ 2 hr.le (by linarith)
  refine ⟨hr14, ?_, by linarith, hzr⟩
  have e : (r ^ 2 + z ^ 2) * (r ^ 2 + (z - L) ^ 2) - (L ^ 2 / 4 + r ^ 2) ^ 2 =
      (z - L / 2) ^ 2 * (2 * r ^ 2 - L ^ 2 / 2 + (z - L / 2) ^ 2) := by ring
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hL7 : L ^ 2 ≤ 7.03 := by
    have := pow_le_pow_left₀ hL0 hL2 2
    norm_num at this
    linarith
  have hnn : 0 ≤ (z - L / 2) ^ 2 * (2 * r ^ 2 - L ^ 2 / 2 + (z - L / 2) ^ 2) :=
    mul_nonneg (sq_nonneg _) (by have := sq_nonneg (z - L / 2); linarith)
  have hk : (L ^ 2 / 4 + r ^ 2) ^ 2 < 8 * r ^ 2 := by linarith
  have hc : 1.517 ≤ L ^ 2 / 4 := by
    have := pow_le_pow_left₀ (by norm_num) hL1 2
    norm_num at this
    linarith
  by_contra hcon
  push Not at hcon
  have hs : 4.4944 ≤ r ^ 2 := by
    calc (4.4944 : ℝ) = 2.12 * 2.12 := by norm_num
      _ ≤ r * r := mul_le_mul hcon hcon (by norm_num) (by linarith)
      _ = r ^ 2 := by ring
  have k3 : (1.517 + r ^ 2) ^ 2 ≤ (L ^ 2 / 4 + r ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have k4 := mul_nonneg (sub_nonneg.mpr hs) (show (0 : ℝ) ≤ r ^ 2 - 0.4716 by linarith)
  nlinarith

/-- **Two leaves turned into the same half-plane are at distance `< √8`.** -/
theorem leaf_pair_bound {L r z r' z' : ℝ} (hL1 : 2 * Cells.hm ≤ L) (hL2 : L ≤ 2 * Cells.hp) (hr : 0 < r)
    (hr' : 0 < r') (h1 : 4 ≤ r ^ 2 + z ^ 2) (h2 : 4 ≤ r ^ 2 + (z - L) ^ 2)
    (h3 : (r ^ 2 + z ^ 2) * (r ^ 2 + (z - L) ^ 2) < 8 * r ^ 2) (h1' : 4 ≤ r' ^ 2 + z' ^ 2)
    (h2' : 4 ≤ r' ^ 2 + (z' - L) ^ 2) (h3' : (r' ^ 2 + z' ^ 2) * (r' ^ 2 + (z' - L) ^ 2) < 8 * r' ^ 2) :
    (r - r') ^ 2 + (z - z') ^ 2 < 8 := by
  obtain ⟨a1, a2, a3, a4⟩ := leaf_box hL1 hL2 hr h1 h2 h3
  obtain ⟨b1, b2, b3, b4⟩ := leaf_box hL1 hL2 hr' h1' h2' h3'
  rw [Cells.hm_eq] at hL1
  have c1 : (r - r') ^ 2 < 0.72 ^ 2 := by
    have h := abs_sub_lt_iff.mpr ⟨(by linarith : r - r' < 0.72), (by linarith : r' - r < 0.72)⟩
    rw [← sq_abs]
    exact pow_lt_pow_left₀ h (abs_nonneg _) (by norm_num)
  have c2 : (z - z') ^ 2 < 1.78 ^ 2 := by
    have h := abs_sub_lt_iff.mpr ⟨(by linarith : z - z' < 1.78), (by linarith : z' - z < 1.78)⟩
    rw [← sq_abs]
    exact pow_lt_pow_left₀ h (abs_nonneg _) (by norm_num)
  norm_num at c1 c2
  linarith

/-- The determinant and the dihedral angle along the edge of the simplex of two points at the angles `β`, `β + d`. -/
theorem dih_tetra_frame {u0 u1 : R3} {F : Frame} {L : ℝ} (hL : 0 < L) (hwu : u1 - u0 = L • F.e) {v v' : R3}
    {r z r' z' β d : ℝ} (hr : 0 < r) (hr' : 0 < r') (hv : v - u0 = r • F.nu β + z • F.e)
    (hv' : v' - u0 = r' • F.nu (β + d) + z' • F.e) (hd0 : 0 < d) (hd : d < π) :
    det3 (u1 - u0) (v - u0) (v' - u0) ≠ 0 ∧ dih (tetra u0 u1 v v') u0 u1 = d := by
  have hD : det3 (u1 - u0) (v - u0) (v' - u0) ≠ 0 := by
    rw [hwu, hv, hv', det3_nu, show β + d - β = d by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hL.ne' hr.ne') hr'.ne')
      (Real.sin_pos_of_pos_of_lt_pi hd0 hd).ne') (Frame.sg_ne F)
  refine ⟨hD, ?_⟩
  unfold dih
  rw [tcone_tetra_mid hD, solid_wedgeA _ _ _ hD, hwu, hv, hv', dihV_nu F hL hr hr', show β + d - β = d by ring,
    Real.arccos_cos hd0.le hd.le]
  ring

theorem dih_tetra_spine {u0 u1 v v' : R3} (hD : det3 (u1 - u0) (v - u0) (v' - u0) ≠ 0) :
    dih (tetra u0 u1 v v') u0 u1 =
      Cells.dih1 (dist u0 u1) (dist v u0) (dist v' u0) (dist v' v) (dist v' u1) (dist v u1) := by
  rw [dih_tetra01 hD, dist_comm u1 u0]
  rfl

/-- **Turning the second leaf about the edge towards the first one until their distance is `√8`.** -/
theorem rot_tet {u0 : R3} {F : Frame} {v v' : R3} {r z r' z' β α : ℝ}
    (hv : v - u0 = r • F.nu β + z • F.e) (hv' : v' - u0 = r' • F.nu (β + α) + z' • F.e) (hα0 : 0 < α)
    (hc : Real.sqrt 8 < dist v' v) (h0 : (r - r') ^ 2 + (z - z') ^ 2 < 8) :
    ∃ φ, 0 < φ ∧ φ < α ∧ dist (u0 + (r' • F.nu (β + φ) + z' • F.e)) v = Real.sqrt 8 := by
  set g : ℝ → ℝ := fun s => r ^ 2 + r' ^ 2 - 2 * r * r' * Real.cos s + (z - z') ^ 2 with hg
  have hgc : Continuous g := by
    simp only [hg]
    fun_prop
  have hdist : ∀ s, dist (u0 + (r' • F.nu (β + s) + z' • F.e)) v ^ 2 = g s := by
    intro s
    rw [dist_eq_norm, show u0 + (r' • F.nu (β + s) + z' • F.e) - v =
      (r' • F.nu (β + s) + z' • F.e) - (r • F.nu β + z • F.e) by rw [← hv]; abel, frame_dist_sq]
    simp only [hg]
    rw [show β - (β + s) = -s by ring, Real.cos_neg]
    ring
  have hg0 : g 0 < 8 := by
    have : g 0 = (r - r') ^ 2 + (z - z') ^ 2 := by simp only [hg, Real.cos_zero]; ring
    linarith
  have hgα : 8 < g α := by
    have h1 := hdist α
    rw [show u0 + (r' • F.nu (β + α) + z' • F.e) = v' by rw [← hv']; abel] at h1
    have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    have h2 : Real.sqrt 8 ^ 2 < dist v' v ^ 2 := pow_lt_pow_left₀ hc (Real.sqrt_nonneg _) (by norm_num)
    linarith
  obtain ⟨φ, ⟨hφ0, hφα⟩, hφ⟩ := intermediate_value_Ioo hα0.le hgc.continuousOn ⟨hg0, hgα⟩
  refine ⟨φ, hφ0, hφα, ?_⟩
  have h1 := hdist φ
  rw [hφ] at h1
  rw [← Real.sqrt_sq dist_nonneg, h1]

/-- **Lemma `23cell`** (and Lemma `wedges` (2)) for a gap `< π` without 4-cell. -/
theorem w23_big (hV : IsPacking V) {u0 u1 : R3} {F : Frame} {L : ℝ} (hL : 0 < L) (hwu : u1 - u0 = L • F.e)
    (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hcr : Cells.Crit u0 u1) {v v' : R3} (hvl : IsLeafPt V u0 u1 v)
    (hvl' : IsLeafPt V u0 u1 v') {r z r' z' β α : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hv : v - u0 = r • F.nu β + z • F.e) (hv' : v' - u0 = r' • F.nu (β + α) + z' • F.e) (hα0 : 0 < α)
    (hαπ : α < π) (hns : ¬ IsSmall4 V u0 u1 v v') :
    2 ≤ dist v' v ∧ 0 < Cells.delta (dist u0 u1) (dist v u0) (dist v' u0) (dist v' v) (dist v' u1) (dist v u1) ∧
      Cells.dih1 (dist u0 u1) (dist v u0) (dist v' u0) (dist v' v) (dist v' u1) (dist v u1) = α ∧
      2 ≤ Cells.rad2 (dist u0 u1) (dist v u0) (dist v' u0) (dist v' v) (dist v' u1) (dist v u1) ∧
      (Ineq.sqrt8 < dist v' v →
        0 < Cells.delta (dist u0 u1) (dist v u0) (dist v' u0) Ineq.sqrt8 (dist v' u1) (dist v u1) ∧
        2 ≤ Cells.rad2 (dist u0 u1) (dist v u0) (dist v' u0) Ineq.sqrt8 (dist v' u1) (dist v u1) ∧
        Cells.dih1 (dist u0 u1) (dist v u0) (dist v' u0) Ineq.sqrt8 (dist v' u1) (dist v u1) < α) ∧
      dist v' v ≤ dist v u1 + dist v' u1 := by
  obtain ⟨hD, hdih⟩ := dih_tetra_frame hL hwu hr hr' hv hv' hα0 hαπ
  have hpi := Real.pi_pos
  have hvv : v ≠ v' := by
    rintro rfl
    rw [hv] at hv'
    obtain ⟨-, -, m, hm⟩ := nu_unique F hr hr' hv'
    have := int_eq_zero_of (m := m) (by linarith) (by linarith)
    subst this
    simp only [Int.cast_zero, mul_zero, add_zero] at hm
    linarith
  have hy1 : dist u1 u0 = dist u0 u1 := dist_comm _ _
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨two_le_dist hV hvl'.1 hvl.1 (Ne.symm hvv), ?_, ?_, ?_, ?_, ?_⟩
  · have := delta_pos_of hD
    unfold Cells.delta
    rw [← hy1]
    exact this
  · rw [← dih_tetra_spine hD, hdih]
  · have hr4 : Real.sqrt 2 ≤ r4 u0 u1 v v' := by
      by_contra h
      push Not at h
      exact hns ⟨hu0, hu1, hvl.1, hvl'.1, hD, h⟩
    have := r4_sq_eq hD
    unfold Cells.rad2
    rw [← hy1, ← this]
    nlinarith [Real.sqrt_nonneg 2]
  · intro hc
    have hc' : Real.sqrt 8 < dist v' v := hc
    have hLd : dist u0 u1 = L := by
      rw [dist_comm, dist_eq_norm, hwu, norm_smul, frame_e_norm, mul_one, Real.norm_eq_abs, abs_of_pos hL]
    have hL1 : 2 * Cells.hm ≤ L := by have := hcr.1; rw [hLd] at this; linarith
    have hL2 : L ≤ 2 * Cells.hp := by have := hcr.2; rw [hLd] at this; linarith
    obtain ⟨b1, b2, b3⟩ := leaf_rz hV hL hwu hu0 hu1 hvl hr hv
    obtain ⟨b1', b2', b3'⟩ := leaf_rz hV hL hwu hu0 hu1 hvl' hr' hv'
    have h0 := leaf_pair_bound hL1 hL2 hr hr' b1 b2 b3 b1' b2' b3'
    obtain ⟨φ, hφ0, hφα, hφd⟩ := rot_tet hv hv' hα0 hc' h0
    set w := u0 + (r' • F.nu (β + φ) + z' • F.e) with hw
    have hw' : w - u0 = r' • F.nu (β + φ) + z' • F.e := by rw [hw]; abel
    obtain ⟨hD', hdih'⟩ := dih_tetra_frame hL hwu hr hr' hv hw' hφ0 (by linarith)
    have hwu0 : dist w u0 = dist v' u0 := by
      apply dist_eq_of_sq
      rw [dist_eq_norm, dist_eq_norm, hw', hv', frame_norm_sq, frame_norm_sq]
    have hwu1 : dist w u1 = dist v' u1 := by
      apply dist_eq_of_sq
      have e1 : w - u1 = (r' • F.nu (β + φ) + z' • F.e) - ((0 : ℝ) • F.nu 0 + L • F.e) := by
        rw [← hw', zero_smul, zero_add, ← hwu]
        abel
      have e2 : v' - u1 = (r' • F.nu (β + α) + z' • F.e) - ((0 : ℝ) • F.nu 0 + L • F.e) := by
        rw [← hv', zero_smul, zero_add, ← hwu]
        abel
      rw [dist_eq_norm, dist_eq_norm, e1, e2, frame_dist_sq, frame_dist_sq]
      ring
    have h8 : Ineq.sqrt8 = dist w v := hφd.symm
    refine ⟨?_, ?_, ?_⟩
    · have := delta_pos_of hD'
      unfold Cells.delta
      rw [← hy1, h8, ← hwu0, ← hwu1]
      exact this
    · have hr4 : Real.sqrt 2 ≤ r4 u0 u1 v w := by
        have e1 := dist_cc4 hD' (x := v) (Or.inr (Or.inl rfl))
        have e2 := dist_cc4 hD' (x := w) (Or.inr (Or.inr rfl))
        have := dist_triangle v (cc4 u0 u1 v w) w
        rw [dist_comm v (cc4 u0 u1 v w), e1, e2, dist_comm v w, hφd, sqrt8_eq] at this
        linarith
      have := r4_sq_eq hD'
      unfold Cells.rad2
      rw [← hy1, h8, ← hwu0, ← hwu1, ← this]
      nlinarith [Real.sqrt_nonneg 2]
    · rw [h8, ← hwu0, ← hwu1, ← dih_tetra_spine hD', hdih']
      exact hφα
  · calc dist v' v ≤ dist v' u1 + dist u1 v := dist_triangle _ _ _
      _ = dist v u1 + dist v' u1 := by rw [dist_comm u1 v]; ring

end Kepler.Marchal
