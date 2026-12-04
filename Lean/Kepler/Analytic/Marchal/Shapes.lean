import Kepler.Analytic.Marchal.Shape34
import Kepler.Analytic.Cells.Main

/-!
# Lemma `gamma-formulas` for the Marchal cells (`CellSystem.Shapes`), up to the formulas for 2-cells

* `shapes_one_C1`: a 1-cell is a cone truncated at radius `√2`: `vol = (2√2/3) sol`;
* `TwoCellFormulas V`: the volume and solid angle formulas of the 2-cells (Lemma `gamma-formulas` (3));
* **`shapes_of_two`**: `TwoCellFormulas V → (cellSystem V hV).Shapes` (with `gam_tetra3`, `gam_tetra4` for 3- and
  4-cells).
-/

namespace Kepler.Marchal

open scoped Real RealInnerProductSpace Pointwise
open MeasureTheory Metric

variable {V : Set R3}

/-! ## 1-cells -/

theorem cone_inter_closedBall {K : Set R3} (hK : IsCone K) {r : ℝ} (hr : 0 < r) :
    K ∩ closedBall (0 : R3) r = r • (K ∩ closedBall (0 : R3) 1) := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  simp only [Set.mem_inter_iff, mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  constructor
  · rintro ⟨hx, hxr⟩
    refine ⟨hK _ (inv_pos.mpr hr) x hx, ?_⟩
    rw [inv_mul_le_iff₀ hr]
    linarith
  · rintro ⟨hx, hxr⟩
    refine ⟨?_, ?_⟩
    · have := hK r hr _ hx
      rwa [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] at this
    · rw [inv_mul_le_iff₀ hr] at hxr
      linarith

/-- The part of a cone in the closed ball of radius `r` has volume `r³` times its part in the unit ball. -/
theorem volume_closedBall_cone {K : Set R3} (hK : IsCone K) {r : ℝ} (hr : 0 < r) :
    volume (K ∩ closedBall (0 : R3) r) = ENNReal.ofReal (r ^ 3) * volume (K ∩ ball (0 : R3) 1) := by
  rw [cone_inter_closedBall hK hr, Measure.addHaar_smul_of_nonneg _ hr.le, finrank_euclideanSpace_fin]
  congr 1
  apply le_antisymm
  · calc volume (K ∩ closedBall (0 : R3) 1) ≤ volume (K ∩ ball (0 : R3) 1 ∪ sphere (0 : R3) 1) := by
          apply measure_mono
          rintro x ⟨hx, hx1⟩
          rcases (mem_closedBall.mp hx1).lt_or_eq with h | h
          · exact Or.inl ⟨hx, mem_ball.mpr h⟩
          · exact Or.inr (mem_sphere.mpr h)
      _ ≤ volume (K ∩ ball (0 : R3) 1) + volume (sphere (0 : R3) 1) := measure_union_le _ _
      _ = volume (K ∩ ball (0 : R3) 1) := by rw [Measure.addHaar_sphere, add_zero]
  · exact measure_mono (Set.inter_subset_inter_right _ ball_subset_closedBall)

theorem volume_C1 (u : R3) : volume (C1 V u) = volume (K1 V u ∩ closedBall (0 : R3) (Real.sqrt 2)) := by
  have e : C1 V u = (fun x => x + -u) ⁻¹' (K1 V u ∩ closedBall 0 (Real.sqrt 2)) ∪ {u} := by
    ext x
    simp only [C1, Set.mem_union, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_inter_iff, mem_closedBall,
      dist_zero_right, ← sub_eq_add_neg, Set.mem_singleton_iff]
  rw [e]
  apply le_antisymm
  · calc _ ≤ volume ((fun x => x + -u) ⁻¹' (K1 V u ∩ closedBall 0 (Real.sqrt 2))) + volume ({u} : Set R3) :=
          measure_union_le _ _
      _ = _ := by rw [measure_singleton, add_zero, measure_preimage_add_right]
  · rw [← measure_preimage_add_right volume (-u)]
    exact measure_mono Set.subset_union_left

theorem sol_C1 (u : R3) : sol (C1 V u) u = 3 * (volume (K1 V u ∩ ball (0 : R3) 1)).toReal := by
  unfold sol solid
  rw [tcone_C1]
  congr 2
  apply le_antisymm
  · calc volume ((K1 V u ∪ {0}) ∩ ball (0 : R3) 1) ≤ volume (K1 V u ∩ ball (0 : R3) 1 ∪ {0}) := by
          apply measure_mono
          rintro x ⟨hx | hx, hb⟩
          · exact Or.inl ⟨hx, hb⟩
          · exact Or.inr hx
      _ ≤ _ := (measure_union_le _ _).trans (by rw [measure_singleton, add_zero])
  · exact measure_mono (Set.inter_subset_inter_left _ Set.subset_union_left)

/-- **Lemma `gamma-formulas` (2)**: a 1-cell has volume `(2√2/3) sol`. -/
theorem shapes_one_C1 (u : R3) : (volume (C1 V u)).toReal = 2 * Real.sqrt 2 / 3 * sol (C1 V u) u := by
  rw [volume_C1, volume_closedBall_cone (isCone_K1 V u) (Real.sqrt_pos.mpr two_pos), sol_C1,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have h : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, Real.sq_sqrt (by norm_num)]
  rw [h]
  ring

/-! ## Assembly -/

/-- **Lemma `gamma-formulas` (3) for the (merged) 2-cells**: the 2-cell of an edge `u w` with angle
`α = dih (C2 V u w) u w` has volume `α (8 - y²) y / 24` and solid angle `α (1 - y/√8)` at `u`. -/
def TwoCellFormulas (V : Set R3) : Prop :=
  ∀ u w : R3, u ∈ V → w ∈ V → u ≠ w → dist u w < Real.sqrt 8 →
    (volume (C2 V u w)).toReal = dih (C2 V u w) u w * ((8 - dist u w ^ 2) * dist u w / 24) ∧
      sol (C2 V u w) u = dih (C2 V u w) u w * (1 - dist u w / Ineq.sqrt8)

theorem card_three {u v w : R3} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : ({u, v, w} : Finset R3).card = 3 :=
  Finset.card_eq_three.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩

theorem card_four {a b c d : R3} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : ({a, b, c, d} : Finset R3).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]), card_three hbc hbd hcd]

theorem verts_card_le (hV : IsPacking V) {X : Set R3} (hX : X ∈ cells V) : (verts V X).card ≤ 4 := by
  rcases hX with ⟨u, hu, rfl⟩ | ⟨u, hu, w, hw, huw, hd, rfl⟩ | ⟨a, b, c, ξ, h, rfl⟩ | ⟨a, b, c, d, h, rfl⟩
  · rw [verts_C1_fs hV hu]; simp
  · rw [verts_C2_fs hV hu hw huw, Finset.card_pair huw]; norm_num
  · obtain ⟨hab, hac, -, hbc, -, -⟩ := ne_of_det3_ne h.2.2.2.2.2.2.1
    rw [verts_tetra3_fs hV h, card_three hab hac hbc]; norm_num
  · obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := ne_of_det3_ne h.2.2.2.2.1
    rw [verts_tetra4_fs hV h, card_four hab hac had hbc hbd hcd]

/-- **The Marchal cells satisfy Lemma `gamma-formulas`**, given the formulas for 2-cells. -/
theorem shapes_of_two (hV : IsPacking V) (h2 : TwoCellFormulas V) : (cellSystem V hV).Shapes := by
  refine ⟨fun X hX => verts_card_le hV hX, ?_, ?_, ?_, ?_⟩
  · -- 1-cells
    intro X hX v hv
    simp only [cellSystem_verts, cellSystem_sol] at hv ⊢
    rcases hX with ⟨u, hu, rfl⟩ | ⟨u, hu, w, hw, huw, hd, rfl⟩ | ⟨a, b, c, ξ, h, rfl⟩ | ⟨a, b, c, d, h, rfl⟩
    · rw [verts_C1_fs hV hu, Finset.singleton_inj] at hv
      subst hv
      exact shapes_one_C1 u
    · have := congrArg Finset.card hv
      rw [verts_C2_fs hV hu hw huw, Finset.card_pair huw] at this
      simp at this
    · obtain ⟨hab, hac, -, hbc, -, -⟩ := ne_of_det3_ne h.2.2.2.2.2.2.1
      have := congrArg Finset.card hv
      rw [verts_tetra3_fs hV h, card_three hab hac hbc] at this
      simp at this
    · obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := ne_of_det3_ne h.2.2.2.2.1
      have := congrArg Finset.card hv
      rw [verts_tetra4_fs hV h, card_four hab hac had hbc hbd hcd] at this
      simp at this
  · -- 2-cells
    intro X hX u v huv hv
    simp only [cellSystem_verts, cellSystem_sol, cellSystem_dih] at hv ⊢
    rcases hX with ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, hzw, hd, rfl⟩ | ⟨a, b, c, ξ, h, rfl⟩ | ⟨a, b, c, d, h, rfl⟩
    · have := congrArg Finset.card hv
      rw [verts_C1_fs hV hz, Finset.card_pair huv] at this
      simp at this
    · rw [verts_C2_fs hV hz hw hzw] at hv
      have hu' : u ∈ ({z, w} : Finset R3) := by rw [hv]; simp
      have hv' : v ∈ ({z, w} : Finset R3) := by rw [hv]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
      have key : ∀ x y : R3, x ∈ V → y ∈ V → x ≠ y → dist x y < Real.sqrt 8 → 2 ≤ dist x y ∧
          dist x y < Ineq.sqrt8 ∧
          (volume (C2 V x y)).toReal = dih (C2 V x y) x y * ((8 - dist x y ^ 2) * dist x y / 24) ∧
          sol (C2 V x y) x = dih (C2 V x y) x y * (1 - dist x y / Ineq.sqrt8) ∧
          sol (C2 V x y) y = dih (C2 V x y) x y * (1 - dist x y / Ineq.sqrt8) := by
        intro x y hx hy hxy hxyd
        obtain ⟨h1, h2'⟩ := h2 x y hx hy hxy hxyd
        obtain ⟨-, h3⟩ := h2 y x hy hx hxy.symm (by rwa [dist_comm])
        rw [C2_swap, dih_symm, dist_comm y x] at h3
        exact ⟨two_le_dist hV hx hy hxy, hxyd, h1, h2', h3⟩
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact absurd rfl huv
      · exact key u v hz hw hzw hd
      · rw [C2_swap]
        exact key u v hw hz hzw.symm (by rwa [dist_comm])
      · exact absurd rfl huv
    · obtain ⟨hab, hac, -, hbc, -, -⟩ := ne_of_det3_ne h.2.2.2.2.2.2.1
      have := congrArg Finset.card hv
      rw [verts_tetra3_fs hV h, card_three hab hac hbc, Finset.card_pair huv] at this
      simp at this
    · obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := ne_of_det3_ne h.2.2.2.2.1
      have := congrArg Finset.card hv
      rw [verts_tetra4_fs hV h, card_four hab hac had hbc hbd hcd, Finset.card_pair huv] at this
      simp at this
  · -- 3-cells
    intro X hX hc
    simp only [cellSystem_verts] at hc ⊢
    rcases hX with ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, hzw, hd, rfl⟩ | ⟨u, v, w, ξ, h, rfl⟩ | ⟨a, b, c, d, h, rfl⟩
    · rw [verts_C1_fs hV hz] at hc; simp at hc
    · rw [verts_C2_fs hV hz hw hzw, Finset.card_pair hzw] at hc; simp at hc
    · obtain ⟨huv, huw, -, hvw, -, -⟩ := ne_of_det3_ne h.2.2.2.2.2.2.1
      have mu : u = u ∨ u = v ∨ u = w := Or.inl rfl
      have mv : v = u ∨ v = v ∨ v = w := Or.inr (Or.inl rfl)
      have mw : w = u ∨ w = v ∨ w = w := Or.inr (Or.inr rfl)
      refine ⟨u, v, w, verts_tetra3_fs hV h, two_le_dist hV h.2.1 h.2.2.1 hvw, apex_edge_lt h mv mw,
        two_le_dist hV h.1 h.2.2.1 huw, apex_edge_lt h mu mw, two_le_dist hV h.1 h.2.1 huv,
        apex_edge_lt h mu mv, apex_eta_lt h, gam_tetra3 hV h⟩
    · obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := ne_of_det3_ne h.2.2.2.2.1
      rw [verts_tetra4_fs hV h, card_four hab hac had hbc hbd hcd] at hc; simp at hc
  · -- 4-cells
    intro X hX hc
    simp only [cellSystem_verts] at hc ⊢
    rcases hX with ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, hzw, hd, rfl⟩ | ⟨u, v, w, ξ, h, rfl⟩ | ⟨a, b, c, d, h, rfl⟩
    · rw [verts_C1_fs hV hz] at hc; simp at hc
    · rw [verts_C2_fs hV hz hw hzw, Finset.card_pair hzw] at hc; simp at hc
    · obtain ⟨huv, huw, -, hvw, -, -⟩ := ne_of_det3_ne h.2.2.2.2.2.2.1
      rw [verts_tetra3_fs hV h, card_three huv huw hvw] at hc; simp at hc
    · obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := ne_of_det3_ne h.2.2.2.2.1
      have ma : a = a ∨ a = b ∨ a = c ∨ a = d := Or.inl rfl
      have mb : b = a ∨ b = b ∨ b = c ∨ b = d := Or.inr (Or.inl rfl)
      have mc : c = a ∨ c = b ∨ c = c ∨ c = d := Or.inr (Or.inr (Or.inl rfl))
      have md : d = a ∨ d = b ∨ d = c ∨ d = d := Or.inr (Or.inr (Or.inr rfl))
      refine ⟨a, b, c, d, verts_tetra4_fs hV h,
        small4_edge_ge hV h mb ma hab.symm, small4_edge_lt hV h mb ma,
        small4_edge_ge hV h mc ma hac.symm, small4_edge_lt hV h mc ma,
        small4_edge_ge hV h md ma had.symm, small4_edge_lt hV h md ma,
        small4_edge_ge hV h md mc hcd.symm, small4_edge_lt hV h md mc,
        small4_edge_ge hV h md mb hbd.symm, small4_edge_lt hV h md mb,
        small4_edge_ge hV h mc mb hbc.symm, small4_edge_lt hV h mc mb,
        small4_delta_pos h, small4_rad2_lt h, gam_tetra4 hV h⟩

end Kepler.Marchal
