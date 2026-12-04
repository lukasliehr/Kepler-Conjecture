import Kepler.Analytic.Marchal.Shapes
import Kepler.Analytic.Marchal.Cell2b

/-!
# Lemma `gamma-formulas` (3): the 2-cells, and `Shapes` for the Marchal cells

In a frame `F` with axis `e = (w - u)/|w - u|`, a point `u + y` off the axis lies in a wedge of `Forb V u w` iff
the direction `cos θ p + sin θ q` of its angle `θ` about the axis does (`Forb_iff_of`: the wedges are invariant under
translations along the axis and homotheties centred on it). So, up to the axis (a null set), the 2-cell, its
tangent cone at `u` (cut by the unit ball) and its tangent cone at the midpoint (cut by the unit ball) are the
sets `{(r, z) ∈ D, θ ∈ Θ}` for the double cone `D = dconeD a L`, the cone `D = sconeD a` and the unit disk, with the
same set of angles `Θ = angSet V u w F`. By `Frame.volume_cyl`, `int_dcone`, `int_scone` and
`Frame.volume_ball_angle`, with `α = |Θ ∩ (-π, π)|`: `dih = α`, `vol = α (8 - y²) y / 24`, `sol = α (1 - y/√8)`.

**`shapes`**: the Marchal cells of every packing satisfy `CellSystem.Shapes`; `marchalCells_of_clusters`: so
`MarchalCells` follows from `Clusters` for the Marchal cells.
-/

namespace Kepler.Marchal

open scoped Real RealInnerProductSpace
open MeasureTheory Metric

variable {V : Set R3}

theorem wedge_iff_of {u w p q x x' e : R3} {L s t : ℝ} (hwu : w - u = L • e) (ht : 0 < t)
    (hx : x - u = s • e + t • (x' - u)) : x ∈ wedge u w p q ↔ x' ∈ wedge u w p q := by
  have e2 : det3 (w - u) (x - u) (q - u) = t * det3 (w - u) (x' - u) (q - u) := by
    rw [hx, hwu]
    simp only [det3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have e3 : det3 (w - u) (p - u) (x - u) = t * det3 (w - u) (p - u) (x' - u) := by
    rw [hx, hwu]
    simp only [det3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have k : ∀ D X : ℝ, 0 ≤ D * (t * X) ↔ 0 ≤ D * X := fun D X => by
    rw [show D * (t * X) = t * (D * X) by ring]
    exact mul_nonneg_iff_of_pos_left ht
  simp only [wedge, Set.mem_setOf_eq, e2, e3, k]

theorem Forb_iff_of {u w x x' e : R3} {L s t : ℝ} (hwu : w - u = L • e) (ht : 0 < t)
    (hx : x - u = s • e + t • (x' - u)) : x ∈ Forb V u w ↔ x' ∈ Forb V u w := by
  constructor
  · rintro ⟨p, q, hpq, h⟩
    exact ⟨p, q, hpq, (wedge_iff_of hwu ht hx).mp h⟩
  · rintro ⟨p, q, hpq, h⟩
    exact ⟨p, q, hpq, (wedge_iff_of hwu ht hx).mpr h⟩

theorem frame_decomp (F : Frame) (y : R3) :
    y = F.r y • (Real.cos (F.θ y) • F.p + Real.sin (F.θ y) • F.q) + F.z y • F.e := by
  have h1 : ⟪F.p, y⟫ = F.r y * Real.cos (F.θ y) := (polar_form (⟪F.p, y⟫, ⟪F.q, y⟫)).1
  have h2 : ⟪F.q, y⟫ = F.r y * Real.sin (F.θ y) := (polar_form (⟪F.p, y⟫, ⟪F.q, y⟫)).2
  conv_lhs => rw [F.expand y, h1, h2]
  simp only [Frame.z, smul_add, smul_smul]

theorem frame_r_zero_of (F : Frame) {y : R3} (hp : ⟪F.p, y⟫ = 0) (hq : ⟪F.q, y⟫ = 0) : F.r y = 0 := by
  simp only [Frame.r, pr, hp, hq]
  norm_num

theorem frame_r_nonneg (F : Frame) (y : R3) : 0 ≤ F.r y := Real.sqrt_nonneg _

/-- The axis of a frame is a null set. -/
theorem axis_null (F : Frame) : volume {y : R3 | F.r y = 0} = 0 := by
  refine measure_mono_null (t := {y : R3 | ⟪y, F.p⟫ = 0}) (fun y hy => ?_) (volume_plane ?_ 0)
  · simp only [Set.mem_setOf_eq, Frame.r, pr] at hy ⊢
    rw [Real.sqrt_eq_zero (by positivity)] at hy
    rw [real_inner_comm]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (by nlinarith [sq_nonneg ⟪F.p, y⟫, sq_nonneg ⟪F.q, y⟫])
  · intro h
    have := F.on.1
    rw [h, inner_zero_left] at this
    norm_num at this

theorem mul_le_iff_sq {a t Z : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) : a * t ≤ Z ↔ 0 ≤ Z ∧ a ^ 2 * t ^ 2 ≤ Z ^ 2 := by
  constructor
  · intro h
    have h0 : 0 ≤ a * t := mul_nonneg ha ht
    refine ⟨h0.trans h, ?_⟩
    rw [← mul_pow]
    exact pow_le_pow_left₀ h0 h 2
  · rintro ⟨hZ, h⟩
    rw [← mul_pow] at h
    exact (pow_le_pow_iff_left₀ (mul_nonneg ha ht) hZ (by norm_num)).mp h

theorem vol_eq_of_ae {A B N : Set R3} (hN : volume N = 0) (h : ∀ y, y ∉ N → (y ∈ A ↔ y ∈ B)) :
    volume A = volume B := by
  have k : ∀ {A B : Set R3}, (∀ y, y ∉ N → y ∈ A → y ∈ B) → volume A ≤ volume B := by
    intro A B hAB
    calc volume A ≤ volume (B ∪ N) := measure_mono fun y hy => by
          by_cases hyN : y ∈ N
          · exact Or.inr hyN
          · exact Or.inl (hAB y hyN hy)
      _ ≤ volume B + volume N := measure_union_le _ _
      _ = volume B := by rw [hN, add_zero]
  exact le_antisymm (k fun y hy => (h y hy).mp) (k fun y hy => (h y hy).mpr)

/-- The angles about the axis `u w` (in the frame `F`) of the directions outside the wedges of `Forb V u w`. -/
def angSet (V : Set R3) (u w : R3) (F : Frame) : Set ℝ :=
  {t | u + (Real.cos t • F.p + Real.sin t • F.q) ∉ Forb V u w}

theorem measurableSet_angSet (hV : IsPacking V) (u w : R3) (F : Frame) : MeasurableSet (angSet V u w F) := by
  have hc : Continuous fun t : ℝ => u + (Real.cos t • F.p + Real.sin t • F.q) := by fun_prop
  exact (measurableSet_Forb hV u w).compl.preimage hc.measurable

/-- **Lemma `gamma-formulas` (3) for the 2-cells.** -/
theorem two_cell_formulas (hV : IsPacking V) : TwoCellFormulas V := by
  intro u w hu hw huw hd
  have hL : 0 < dist u w := dist_pos.mpr huw
  set L := dist u w with hLdef
  have hL0 : L ≠ 0 := hL.ne'
  obtain ⟨-, ha1⟩ := cos_bounds hd
  have ha0 : 0 < L / Real.sqrt 8 := div_pos hL (Real.sqrt_pos.mpr (by norm_num))
  set a := L / Real.sqrt 8 with ha
  have hn : ‖L⁻¹ • (w - u)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), ← dist_eq_norm, dist_comm, ← hLdef,
      inv_mul_cancel₀ hL0]
  obtain ⟨F, hFe⟩ := exists_frame hn
  have hwu : w - u = L • F.e := by rw [hFe, smul_smul, mul_inv_cancel₀ hL0, one_smul]
  have he1 : ‖F.e‖ = 1 := by rw [hFe]; exact hn
  have hon := F.on
  set Θ := angSet V u w F with hΘ
  have hΘm : MeasurableSet Θ := measurableSet_angSet hV u w F
  -- the wedges only see the angle about the axis
  have hrad : ∀ y : R3, 0 < F.r y → ∀ k : ℝ, (u + k • (w - u) + y ∈ Forb V u w ↔ F.θ y ∉ Θ) := by
    intro y hr k
    simp only [hΘ, angSet, Set.mem_setOf_eq, not_not]
    apply Forb_iff_of hwu hr (s := k * L + F.z y)
    conv_lhs => rw [frame_decomp F y]
    rw [hwu]
    module
  -- coordinates
  have hz : ∀ y : R3, ⟪y, w - u⟫ = L * F.z y := fun y => by
    rw [hwu, real_inner_smul_right, real_inner_comm F.e y, Frame.z]
  have hnorm : ∀ y : R3, ‖y‖ ^ 2 = F.r y ^ 2 + F.z y ^ 2 := F.norm_sq
  have hnorm2 : ∀ y : R3, ‖y - L • F.e‖ ^ 2 = F.r y ^ 2 + (L - F.z y) ^ 2 := fun y => by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hL.le, he1, hnorm,
      real_inner_comm F.e y]
    simp only [Frame.z]
    ring
  have hrc1 : ∀ y : R3, y ∈ rcone (w - u) a ↔ 0 ≤ F.z y ∧ a ^ 2 * (F.r y ^ 2 + F.z y ^ 2) ≤ F.z y ^ 2 := by
    intro y
    have hwn : ‖w - u‖ = L := by rw [← dist_eq_norm, dist_comm]
    simp only [rcone, Set.mem_setOf_eq]
    rw [hz, hwn, ← hnorm, ← mul_le_iff_sq ha0.le (norm_nonneg _)]
    constructor <;> intro h <;> nlinarith
  have hrc2 : ∀ y : R3, u + y - w ∈ rcone (u - w) a ↔
      0 ≤ L - F.z y ∧ a ^ 2 * (F.r y ^ 2 + (L - F.z y) ^ 2) ≤ (L - F.z y) ^ 2 := by
    intro y
    have e1 : u + y - w = y - L • F.e := by rw [← hwu]; abel
    have e2 : u - w = -(L • F.e) := by rw [← hwu]; abel
    have hwn : ‖u - w‖ = L := by rw [← dist_eq_norm]
    have hin : ⟪y - L • F.e, u - w⟫ = L * (L - F.z y) := by
      rw [e2, inner_neg_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, he1, real_inner_comm F.e y]
      simp only [Frame.z]
      ring
    simp only [rcone, Set.mem_setOf_eq]
    rw [e1, hin, hwn, ← hnorm2, ← mul_le_iff_sq ha0.le (norm_nonneg _)]
    constructor <;> intro h <;> nlinarith
  have hr0 : ∀ y : R3, 0 < F.r y → y ≠ 0 := by
    rintro y hr rfl
    have : F.r 0 = 0 := frame_r_zero_of F (inner_zero_right _) (inner_zero_right _)
    linarith
  have hrw : ∀ y : R3, 0 < F.r y → y ≠ w - u := by
    rintro y hr rfl
    have : F.r (w - u) = 0 := by
      rw [hwu]
      exact frame_r_zero_of F (by rw [real_inner_smul_right, hon.2.2.2.2.1, mul_zero])
        (by rw [real_inner_smul_right, hon.2.2.2.2.2, mul_zero])
    linarith
  -- the three sets, off the axis
  have M1 : ∀ y : R3, 0 < F.r y → (u + y ∈ C2 V u w ↔ (F.r y, F.z y) ∈ dconeD a L ∧ F.θ y ∈ Θ) := by
    intro y hr
    have hF := hrad y hr 0
    rw [zero_smul, add_zero] at hF
    have hne1 : u + y ≠ u := fun h => hr0 y hr (by simpa using h)
    have hne2 : u + y ≠ w := fun h => hrw y hr (by rw [← h]; abel)
    constructor
    · rintro (⟨⟨h1, h2⟩, h3⟩ | h)
      · rw [add_sub_cancel_left] at h1
        obtain ⟨c1, c2⟩ := (hrc1 y).mp h1
        obtain ⟨c3, c4⟩ := (hrc2 y).mp h2
        exact ⟨⟨c1, c2, c3, c4⟩, by_contra fun h => h3 (hF.mpr h)⟩
      · rcases h with h | h
        · exact absurd h hne1
        · exact absurd h hne2
    · rintro ⟨⟨c1, c2, c3, c4⟩, hθ⟩
      refine Or.inl ⟨⟨?_, (hrc2 y).mpr ⟨c3, c4⟩⟩, fun h => (hF.mp h) hθ⟩
      rw [add_sub_cancel_left]
      exact (hrc1 y).mpr ⟨c1, c2⟩
  have hb : ∀ y : R3, y ∈ ball (0 : R3) 1 ↔ F.r y ^ 2 + F.z y ^ 2 < 1 := by
    intro y
    rw [mem_ball, dist_zero_right, ← hnorm]
    constructor
    · intro h; nlinarith [norm_nonneg y]
    · intro h; nlinarith [norm_nonneg y]
  have M2 : ∀ y : R3, 0 < F.r y →
      (y ∈ K2 V u w ∩ ball (0 : R3) 1 ↔ (F.r y, F.z y) ∈ sconeD a ∧ F.θ y ∈ Θ) := by
    intro y hr
    have hF := hrad y hr 0
    rw [zero_smul, add_zero] at hF
    constructor
    · rintro ⟨⟨h1, h2⟩ | h0, hy⟩
      · obtain ⟨c1, c2⟩ := (hrc1 y).mp h1
        exact ⟨⟨c1, c2, (hb y).mp hy⟩, by_contra fun h => h2 (hF.mpr h)⟩
      · exact absurd h0 (hr0 y hr)
    · rintro ⟨⟨c1, c2, c3⟩, hθ⟩
      exact ⟨Or.inl ⟨(hrc1 y).mpr ⟨c1, c2⟩, fun h => (hF.mp h) hθ⟩, (hb y).mpr c3⟩
  have M3 : ∀ y : R3, 0 < F.r y →
      (y ∈ K2m V u w ∩ ball (0 : R3) 1 ↔ y ∈ ball (0 : R3) 1 ∧ F.θ y ∈ Θ) := by
    intro y hr
    have hF := hrad y hr (1 / 2)
    have e : u + (1 / 2 : ℝ) • (w - u) + y = (1 / 2 : ℝ) • (u + w) + y := by module
    rw [e] at hF
    constructor
    · rintro ⟨h1, hy⟩
      exact ⟨hy, by_contra fun h => h1 (hF.mpr h)⟩
    · rintro ⟨hy, hθ⟩
      exact ⟨fun h => (hF.mp h) hθ, hy⟩
  -- the volumes
  have hax := axis_null F
  have hpos : ∀ y : R3, y ∉ {y : R3 | F.r y = 0} → 0 < F.r y := fun y hy =>
    lt_of_le_of_ne (frame_r_nonneg F y) (Ne.symm hy)
  have V1 : volume (C2 V u w) = (∫⁻ z, ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal r * (dconeD a L).indicator 1 (r, z)) * volume (Θ ∩ Set.Ioo (-π) π) := by
    rw [← F.volume_cyl _ _ (measurableSet_dconeD a L) hΘm, ← measure_preimage_add volume u (C2 V u w)]
    exact vol_eq_of_ae hax fun y hy => M1 y (hpos y hy)
  have V2 : volume (K2 V u w ∩ ball (0 : R3) 1) = (∫⁻ z, ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal r * (sconeD a).indicator 1 (r, z)) * volume (Θ ∩ Set.Ioo (-π) π) := by
    rw [← F.volume_cyl _ _ (measurableSet_sconeD a) hΘm]
    exact vol_eq_of_ae hax fun y hy => M2 y (hpos y hy)
  have V3 : volume (K2m V u w ∩ ball (0 : R3) 1) = ENNReal.ofReal (2 / 3) * volume (Θ ∩ Set.Ioo (-π) π) := by
    rw [← F.volume_ball_angle Θ hΘm]
    exact vol_eq_of_ae hax fun y hy => M3 y (hpos y hy)
  have hdih : dih (C2 V u w) u w = (volume (Θ ∩ Set.Ioo (-π) π)).toReal := by
    unfold dih solid
    rw [tcone_C2_mid huw hd, V3, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
    ring
  have hk0 : 0 ≤ (1 - a ^ 2) / a ^ 2 * L ^ 3 / 24 :=
    div_nonneg (mul_nonneg (div_nonneg (by nlinarith) (by positivity)) (by positivity)) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [V1, int_dcone ha0 ha1 hL, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk0, hdih]
    have hs8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    rw [ha, div_pow, hs8]
    field_simp
  · unfold sol solid
    rw [tcone_C2 huw hd, V2, int_scone ha0 ha1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), hdih]
    show 3 * ((1 - a) / 3 * _) = _ * (1 - L / Real.sqrt 8)
    ring

/-- **Lemma `gamma-formulas` for the Marchal cells.** -/
theorem shapes (V : Set R3) (hV : IsPacking V) : (cellSystem V hV).Shapes :=
  shapes_of_two hV (two_cell_formulas hV)

/-- **`MarchalCells` from the cluster data of the Marchal cells** (Lemma `wedges`, Lemma `23cell`): the remaining
part of Section 4. -/
theorem marchalCells_of_clusters
    (h : ∀ V : Set R3, ∀ hV : IsPacking V, IsSaturated V → (cellSystem V hV).Clusters) : MarchalCells :=
  fun V hV hS => ⟨cellSystem V hV, shapes V hV, h V hV hS⟩

end Kepler.Marchal
