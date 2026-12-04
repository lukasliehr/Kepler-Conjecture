import Kepler.Analytic.Marchal.ClFrame

/-!
# The 3- and 4-cells through an edge as arcs of angles

Fix a frame `F` along the edge `u₀ u₁` (`u₁ - u₀ = L e`, `L > 0`). `Arc V u₀ u₁ F p q β d` says that `tetra u₀ u₁ p q`
is a 3- or 4-cell with `p` at the angle `β` and `q` at the angle `β + d` about the edge (`0 < d < π`). Then its tangent
cone at the midpoint is the wedge of the arc `[β, β + d]` and its dihedral angle along the edge is `d` (`Arc.dih_eq`).

* `Arc.eq_of_meet`: two such cells whose open arcs meet (modulo `2π`) are equal (their tangent cones overlap in an open
  set, `tcone_aedisjoint`, `cells_aedisjoint`);
* `Arc.angle_mem`: two arcs of the same cell: the open first lies in the closed second (modulo `2π`);
* `Arc.mem_V`: the points of `V` in the cell are `u₀, u₁, p, q`;
* `arc_of_tet`: a cell `tetra u₀ u₁ w p` (`w` a leaf at the angle `t`) is the arc `[t, t + d]` or `[t - d, t]`,
  according to the sign of `σ det(u₁ - u₀, w - u₀, p - u₀)`.
-/

namespace Kepler.Marchal

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

variable {V : Set R3}

/-- `tetra u₀ u₁ p q` is a 3- or 4-cell with `p` at the angle `β` and `q` at the angle `β + d` about the edge. -/
structure Arc (V : Set R3) (u0 u1 : R3) (F : Frame) (p q : R3) (β d : ℝ) : Prop where
  cell : IsApex V u0 u1 p q ∨ IsApex V u0 u1 q p ∨ IsSmall4 V u0 u1 p q
  d_pos : 0 < d
  d_lt : d < π
  rp : ∃ r z : ℝ, 0 < r ∧ p - u0 = r • F.nu β + z • F.e
  rq : ∃ r z : ℝ, 0 < r ∧ q - u0 = r • F.nu (β + d) + z • F.e

theorem leafPt_of_apex {u0 u1 v ξ : R3} (h : IsApex V u0 u1 v ξ) : IsLeafPt V u0 u1 v :=
  ⟨h.2.2.1, h.cross_ne, h.r3_lt⟩

theorem leafPt_of_small4 {u0 u1 v z : R3} (h : IsSmall4 V u0 u1 v z) : IsLeafPt V u0 u1 v := by
  have hD := h.2.2.2.2.1
  have hc := cross_ne_of_det3_ne hD
  refine ⟨h.2.2.1, hc, ?_⟩
  have hP := r3_le_of_equidist hc (P := cc4 u0 u1 v z)
    (by rw [small4_dist h (Or.inr (Or.inl rfl)), small4_dist h (Or.inl rfl)])
    (by rw [small4_dist h (Or.inr (Or.inr (Or.inl rfl))), small4_dist h (Or.inl rfl)])
  rw [small4_dist h (Or.inl rfl)] at hP
  exact lt_of_le_of_lt hP h.2.2.2.2.2

section

variable {u0 u1 p q : R3} {F : Frame} {L β d : ℝ}

theorem Arc.mem_cells (h : Arc V u0 u1 F p q β d) : tetra u0 u1 p q ∈ cells V := by
  rcases h.cell with h' | h' | h'
  · exact Or.inr (Or.inr (Or.inl ⟨u0, u1, p, q, h', rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨u0, u1, q, p, h', tetra_swap34 _ _ _ _⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨u0, u1, p, q, h', rfl⟩))

theorem Arc.u0_mem (h : Arc V u0 u1 F p q β d) : u0 ∈ V := by
  rcases h.cell with h' | h' | h'
  · exact h'.1
  · exact h'.1
  · exact h'.1

theorem Arc.u1_mem (h : Arc V u0 u1 F p q β d) : u1 ∈ V := by
  rcases h.cell with h' | h' | h'
  · exact h'.2.1
  · exact h'.2.1
  · exact h'.2.1

theorem Arc.shift (h : Arc V u0 u1 F p q β d) (k : ℤ) : Arc V u0 u1 F p q (β + 2 * π * k) d := by
  obtain ⟨r, z, hr, hp⟩ := h.rp
  obtain ⟨r', z', hr', hq⟩ := h.rq
  refine ⟨h.cell, h.d_pos, h.d_lt, ⟨r, z, hr, by rw [hp, Frame.nu_add_int]⟩, ⟨r', z', hr', ?_⟩⟩
  rw [hq, show β + 2 * π * k + d = β + d + 2 * π * k by ring, Frame.nu_add_int]

theorem Frame.sg_ne (F : Frame) : F.sg ≠ 0 := fun h0 => by
  have := Frame.sg_sq F
  rw [h0] at this
  norm_num at this

theorem Arc.det_ne (hL : 0 < L) (hwu : u1 - u0 = L • F.e) (h : Arc V u0 u1 F p q β d) :
    det3 (u1 - u0) (p - u0) (q - u0) ≠ 0 := by
  obtain ⟨r, z, hr, hp⟩ := h.rp
  obtain ⟨r', z', hr', hq⟩ := h.rq
  rw [hwu, hp, hq, det3_nu, show β + d - β = d by ring]
  have := Real.sin_pos_of_pos_of_lt_pi h.d_pos h.d_lt
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hL.ne' hr.ne') hr'.ne') this.ne') (Frame.sg_ne F)

theorem Arc.tcone (hL : 0 < L) (hwu : u1 - u0 = L • F.e) (h : Arc V u0 u1 F p q β d) :
    tcone (tetra u0 u1 p q) ((1 / 2 : ℝ) • (u0 + u1)) = wedgeA (u1 - u0) (p - u0) (q - u0) :=
  tcone_tetra_mid (h.det_ne hL hwu)

/-- **The dihedral angle along the edge of the cell of an arc is the length of the arc.** -/
theorem Arc.dih_eq (hL : 0 < L) (hwu : u1 - u0 = L • F.e) (h : Arc V u0 u1 F p q β d) :
    dih (tetra u0 u1 p q) u0 u1 = d := by
  unfold dih
  rw [h.tcone hL hwu, solid_wedgeA _ _ _ (h.det_ne hL hwu)]
  obtain ⟨r, z, hr, hp⟩ := h.rp
  obtain ⟨r', z', hr', hq⟩ := h.rq
  rw [hwu, hp, hq, dihV_nu F hL hr hr', show β + d - β = d by ring, Real.arccos_cos h.d_pos.le h.d_lt.le]
  ring

theorem edge_ne (hL : 0 < L) (hwu : u1 - u0 = L • F.e) : u0 ≠ u1 := by
  intro h
  rw [h, sub_self] at hwu
  have := congrArg norm hwu
  rw [norm_zero, norm_smul, frame_e_norm F, mul_one, Real.norm_eq_abs, abs_of_pos hL] at this
  linarith

/-- **Two cells whose open arcs meet are equal.** -/
theorem Arc.eq_of_meet (hV : IsPacking V) (hL : 0 < L) (hwu : u1 - u0 = L • F.e) {p' q' : R3} {β' d' : ℝ}
    (hA : Arc V u0 u1 F p q β d) (hB : Arc V u0 u1 F p' q' β' d') {t : ℝ} {k : ℤ} (h1 : β < t)
    (h2 : t < β + d) (h3 : β' < t + 2 * π * k) (h4 : t + 2 * π * k < β' + d') :
    tetra u0 u1 p q = tetra u0 u1 p' q' := by
  by_contra hne
  have h01 := edge_ne hL hwu
  have hX := hA.mem_cells
  have hY := hB.mem_cells
  have hLX := locCone_mid hV hX ⟨hA.u0_mem, mem_tetra_a _ _ _ _⟩ ⟨hA.u1_mem, mem_tetra_b _ _ _ _⟩ h01
  have hLY := locCone_mid hV hY ⟨hB.u0_mem, mem_tetra_a _ _ _ _⟩ ⟨hB.u1_mem, mem_tetra_b _ _ _ _⟩ h01
  have h0 := tcone_aedisjoint hLX hLY (cells_aedisjoint hV hX hY hne)
  rw [hA.tcone hL hwu, hB.tcone hL hwu] at h0
  obtain ⟨r, z, hr, hp⟩ := hA.rp
  obtain ⟨r', z', hr', hq⟩ := hA.rq
  obtain ⟨s, w, hs, hp'⟩ := hB.rp
  obtain ⟨s', w', hs', hq'⟩ := hB.rq
  rw [hwu, hp, hq, hp', hq'] at h0
  have m1 := wedgeI_smul (nu_mem_wedgeI F hL hr hr' (z := z) (z' := z') hA.d_lt h1 h2)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have m2 := wedgeI_smul (nu_mem_wedgeI F hL hs hs' (z := w) (z' := w') hB.d_lt h3 h4)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [Frame.nu_add_int] at m2
  set O := wedgeI (L • F.e) (r • F.nu β + z • F.e) (r' • F.nu (β + d) + z' • F.e) ∩
    wedgeI (L • F.e) (s • F.nu β' + w • F.e) (s' • F.nu (β' + d') + w' • F.e) ∩ ball (0 : R3) 1 with hO
  have hOpen : IsOpen O := ((isOpen_wedgeI _ _ _).inter (isOpen_wedgeI _ _ _)).inter isOpen_ball
  have hmem : (1 / 2 : ℝ) • F.nu t ∈ O := by
    refine ⟨⟨m1, m2⟩, ?_⟩
    rw [mem_ball, dist_zero_right, norm_smul, frame_nu_norm]
    norm_num
  have hpos := hOpen.measure_pos volume ⟨_, hmem⟩
  have hsub : O ⊆ (wedgeA (L • F.e) (r • F.nu β + z • F.e) (r' • F.nu (β + d) + z' • F.e) ∩ ball (0 : R3) 1) ∩
      (wedgeA (L • F.e) (s • F.nu β' + w • F.e) (s' • F.nu (β' + d') + w' • F.e) ∩ ball (0 : R3) 1) := by
    rintro y ⟨⟨hy1, hy2⟩, hy3⟩
    exact ⟨⟨wedgeI_sub _ _ _ hy1, hy3⟩, ⟨wedgeI_sub _ _ _ hy2, hy3⟩⟩
  exact hpos.ne' (measure_mono_null hsub h0)

/-- **Two arcs of the same cell**: the open first arc lies in the closed second one (modulo `2π`). -/
theorem Arc.angle_mem (hL : 0 < L) (hwu : u1 - u0 = L • F.e) {p' q' : R3} {β' d' : ℝ}
    (hA : Arc V u0 u1 F p q β d) (hB : Arc V u0 u1 F p' q' β' d') (heq : tetra u0 u1 p q = tetra u0 u1 p' q')
    {t : ℝ} (h1 : β < t) (h2 : t < β + d) : ∃ k : ℤ, β' ≤ t + 2 * π * k ∧ t + 2 * π * k ≤ β' + d' := by
  have e := hA.tcone hL hwu
  rw [heq, hB.tcone hL hwu] at e
  obtain ⟨r, z, hr, hp⟩ := hA.rp
  obtain ⟨r', z', hr', hq⟩ := hA.rq
  obtain ⟨s, w, hs, hp'⟩ := hB.rp
  obtain ⟨s', w', hs', hq'⟩ := hB.rq
  have m := wedgeI_sub _ _ _ (nu_mem_wedgeI F hL hr hr' (z := z) (z' := z') hA.d_lt h1 h2)
  rw [← hp, ← hq, ← hwu, ← e, hwu, hp', hq'] at m
  exact arc_of_mem_wedgeA F hL hs hs' hB.d_pos hB.d_lt m

/-- The points of `V` in the cell of an arc. -/
theorem Arc.mem_V (hV : IsPacking V) (h : Arc V u0 u1 F p q β d) {w : R3} (hw : w ∈ V)
    (hwX : w ∈ tetra u0 u1 p q) : w = u0 ∨ w = u1 ∨ w = p ∨ w = q := by
  rcases h.cell with h' | h' | h'
  · have hm : w ∈ V ∩ tetra u0 u1 p q := ⟨hw, hwX⟩
    rw [verts_tetra3 hV h'] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    tauto
  · have hm : w ∈ V ∩ tetra u0 u1 q p := ⟨hw, by rw [← tetra_swap34]; exact hwX⟩
    rw [verts_tetra3 hV h'] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    tauto
  · have hm : w ∈ V ∩ tetra u0 u1 p q := ⟨hw, hwX⟩
    rw [verts_tetra4 hV h'] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    tauto

/-- **A cell with a leaf vertex `w` at the angle `t` is the arc `[t, t + d]` or `[t - d, t]`.** -/
theorem arc_of_tet (hL : 0 < L) (hwu : u1 - u0 = L • F.e) {w p : R3} {r z t : ℝ} (hr : 0 < r)
    (hw : w - u0 = r • F.nu t + z • F.e) (hc : IsApex V u0 u1 w p ∨ IsSmall4 V u0 u1 w p) :
    (0 < F.sg * det3 (u1 - u0) (w - u0) (p - u0) ∧ ∃ d, Arc V u0 u1 F w p t d) ∨
      (F.sg * det3 (u1 - u0) (w - u0) (p - u0) < 0 ∧ ∃ d, Arc V u0 u1 F p w (t - d) d) := by
  have hD : det3 (u1 - u0) (w - u0) (p - u0) ≠ 0 := by
    rcases hc with h | h
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.1
  have hc' : cross (u1 - u0) (p - u0) ≠ 0 := by
    have : det3 (u1 - u0) (p - u0) (w - u0) ≠ 0 := by
      intro h0
      apply hD
      have e : det3 (u1 - u0) (w - u0) (p - u0) = -det3 (u1 - u0) (p - u0) (w - u0) := by
        simp only [det3]; ring
      rw [e, h0, neg_zero]
    exact cross_ne_of_det3_ne this
  rw [hwu] at hc'
  have hrp := frame_r_pos F hc'
  have hp := frame_rep F (p - u0)
  generalize F.r (p - u0) = rp at hp hrp
  generalize F.θ (p - u0) = θp at hp
  generalize F.z (p - u0) = zp at hp
  have hdet : F.sg * det3 (u1 - u0) (w - u0) (p - u0) = L * r * rp * Real.sin (θp - t) := by
    rw [hwu, hw, hp, det3_nu]
    linear_combination (L * r * rp * Real.sin (θp - t)) * Frame.sg_sq F
  rcases lt_trichotomy (Real.sin (θp - t)) 0 with hs | hs | hs
  · right
    refine ⟨by rw [hdet]; exact mul_neg_of_pos_of_neg (by positivity) hs, ?_⟩
    obtain ⟨k, hk⟩ := arccos_cos_rep_neg hs
    obtain ⟨d0, dπ⟩ := arccos_cos_pos hs.ne
    generalize Real.arccos (Real.cos (θp - t)) = D at hk d0 dπ
    refine ⟨D, ?_, d0, dπ, ⟨rp, zp, hrp, ?_⟩, ⟨r, z, hr, ?_⟩⟩
    · rcases hc with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h.swap34)
    · rw [hp, show θp = t - D + 2 * π * k by linarith, Frame.nu_add_int]
    · rw [hw, show t - D + D = t by ring]
  · exfalso
    have h0 : F.sg * det3 (u1 - u0) (w - u0) (p - u0) = 0 := by rw [hdet, hs, mul_zero]
    rcases mul_eq_zero.mp h0 with h | h
    · exact Frame.sg_ne F h
    · exact hD h
  · left
    refine ⟨by rw [hdet]; exact mul_pos (by positivity) hs, ?_⟩
    obtain ⟨k, hk⟩ := arccos_cos_rep hs
    obtain ⟨d0, dπ⟩ := arccos_cos_pos hs.ne'
    generalize Real.arccos (Real.cos (θp - t)) = D at hk d0 dπ
    refine ⟨D, ?_, d0, dπ, ⟨r, z, hr, hw⟩, ⟨rp, zp, hrp, ?_⟩⟩
    · rcases hc with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rw [hp, show θp = t + D + 2 * π * k by linarith, Frame.nu_add_int]

end

end Kepler.Marchal
