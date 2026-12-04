import Kepler.Analytic.Marchal.ClSum

/-!
# The cells around a critical edge: contributions, angles along the spine, leaves

For a critical edge `u₀ u₁` (`y₁ = |u₀u₁|`) and the cells containing it:

* `contrib_C2`: the 2-cell contributes `γ wt + β = dih · t(y₁)` (`wt = 1`, `β = 0`);
* `contrib_3`: a 3-cell `tetra u₀ u₁ v ξ` contributes `g₃(y₁, |v u₀|, |v u₁|)` (`wt = 1/k₃`, `β = 0`);
* `contrib_4`: a 4-cell `tetra u₀ u₁ v v'` contributes `g₄(y₁, |v u₀|, |v' u₀|, |v' v|, |v' u₁|, |v u₁|)`
  (`wt = 1/k`, `β = β(y)`);
* `dih_apex_spine`, `dih_small4_spine`: their dihedral angles along the spine are `d(ℓ)` and `dih₁(y)`;
* `leaf_of_apex`, `cell4_of_small4`: the numerical facts `Leaf` and `Cell4` of Section 5.7.
-/

namespace Kepler.Marchal

open MeasureTheory Metric
open scoped Real

variable {V : Set R3}

/-- `1` for a critical pair, `0` otherwise. -/
noncomputable def cr (x y : R3) : ℝ := if Cells.CritY (dist x y) then 1 else 0

theorem cr_comm (x y : R3) : cr x y = cr y x := by unfold cr; rw [dist_comm]

theorem ite_crit (x y : R3) : (if Cells.Crit x y then (1 : ℝ) else 0) = cr x y :=
  if_congr (CellSystem.crit_iff x y) rfl rfl

theorem card_ECo_eq (hV : IsPacking V) {X : Set R3} {s : Finset R3} (hs : verts V X = s) :
    (((cellSystem V hV).ECo X).card : ℝ) = ∑ q ∈ s.offDiag, (if Cells.Crit q.1 q.2 then (1 : ℝ) else 0) := by
  unfold CellSystem.ECo
  simp only [cellSystem_verts]
  rw [hs, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

/-! ## The 2-cell -/

theorem contrib_C2 (hV : IsPacking V) {u0 u1 : R3} (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (h01 : u0 ≠ u1)
    (hd : dist u0 u1 < Real.sqrt 8) (hc : Cells.Crit u0 u1) :
    (cellSystem V hV).gam (C2 V u0 u1) * (cellSystem V hV).wt (C2 V u0 u1) +
      (cellSystem V hV).beta (C2 V u0 u1) u0 u1 = dih (C2 V u0 u1) u0 u1 * Cells.tfun (dist u0 u1) := by
  have hX : C2 V u0 u1 ∈ (cellSystem V hV).cells := Or.inr (Or.inl ⟨u0, hu0, u1, hu1, h01, hd, rfl⟩)
  have hv := verts_C2_fs hV hu0 hu1 h01
  have hg := (cellSystem V hV).gam_two hX h01 hv (shapes V hV)
  have hb := (cellSystem V hV).beta_eq_zero_of_card (X := C2 V u0 u1)
    (by simp only [cellSystem_verts]; rw [hv, Finset.card_pair h01]; norm_num) u0 u1
  have hcard : (((cellSystem V hV).ECo (C2 V u0 u1)).card : ℝ) = 2 := by
    rw [card_ECo_eq hV hv]
    have hoff : ({u0, u1} : Finset R3).offDiag = {(u0, u1), (u1, u0)} := by
      ext q
      simp only [Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2, h3⟩
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) h3
        · left; exact Prod.ext h1 h2
        · right; exact Prod.ext h1 h2
        · exact absurd (h1.trans h2.symm) h3
      · rintro (h | h) <;> rw [h]
        · exact ⟨Or.inl rfl, Or.inr rfl, h01⟩
        · exact ⟨Or.inr rfl, Or.inl rfl, h01.symm⟩
    have hne : (u0, u1) ≠ (u1, u0) := fun h => h01 (congrArg Prod.fst h)
    rw [hoff, Finset.sum_pair hne]
    dsimp only
    rw [if_pos hc, if_pos (Cells.crit_comm.mp hc)]
    norm_num
  unfold CellSystem.wt
  rw [hg, hb, hcard]
  simp only [cellSystem_dih]
  ring

/-! ## 3-cells -/

theorem tetra_rot (u0 u1 v ξ : R3) : tetra u0 u1 v ξ = tetra v u1 u0 ξ := by
  rw [tetra_swap23 u0 u1 v ξ, tetra_swap12 u0 v u1 ξ, tetra_swap23 v u0 u1 ξ]

theorem dih_apex_spine {u0 u1 v ξ : R3} (h : IsApex V u0 u1 v ξ) :
    dih (tetra u0 u1 v ξ) u0 u1 = Cells.dl (dist u0 u1) (dist v u0) (dist v u1) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [dih_tetra01 h.2.2.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, hs, dist_comm u1 u0]
  rfl

theorem leaf_of_apex (hV : IsPacking V) {u0 u1 v ξ : R3} (h : IsApex V u0 u1 v ξ) (hc : Cells.Crit u0 u1) :
    Cells.Leaf (dist u0 u1) (dist v u0) (dist v u1) := by
  obtain ⟨h01, h0v, -, h1v, -, -⟩ := ne_of_det3_ne h.2.2.2.2.2.2.1
  have h' : IsApex V v u1 u0 ξ := h.swap23.swap12.swap23
  have m0 : u0 = u0 ∨ u0 = u1 ∨ u0 = v := Or.inl rfl
  have m1 : u1 = u0 ∨ u1 = u1 ∨ u1 = v := Or.inr (Or.inl rfl)
  have mv : v = u0 ∨ v = u1 ∨ v = v := Or.inr (Or.inr rfl)
  refine ⟨(CellSystem.crit_iff u0 u1).mp hc, two_le_dist hV h.2.2.1 h.1 h0v.symm, apex_edge_lt h mv m0,
    two_le_dist hV h.2.2.1 h.2.1 h1v.symm, apex_edge_lt h mv m1, ?_⟩
  have := apex_eta_lt h'
  rwa [dist_comm u1 u0] at this

theorem card_ECo_3 (hV : IsPacking V) {u0 u1 v ξ : R3} (h : IsApex V u0 u1 v ξ) :
    (((cellSystem V hV).ECo (tetra u0 u1 v ξ)).card : ℝ) =
      2 * Cells.k3 (dist u0 u1) (dist v u0) (dist v u1) := by
  obtain ⟨h01, h0v, -, h1v, -, -⟩ := ne_of_det3_ne h.2.2.2.2.2.2.1
  rw [card_ECo_eq hV (verts_tetra3_fs hV h), sum_offDiag3 h01 h0v h1v]
  dsimp only
  simp only [ite_crit]
  rw [cr_comm u1 u0, cr_comm u0 v, cr_comm u1 v]
  unfold Cells.k3
  simp only [cr]
  ring

/-- **The contribution of a 3-cell of a cluster is `g₃` of its leaf.** -/
theorem contrib_3 (hV : IsPacking V) {u0 u1 v ξ : R3} (h : IsApex V u0 u1 v ξ) (hc : Cells.Crit u0 u1) :
    (cellSystem V hV).gam (tetra u0 u1 v ξ) * (cellSystem V hV).wt (tetra u0 u1 v ξ) +
      (cellSystem V hV).beta (tetra u0 u1 v ξ) u0 u1 = Cells.g3 (dist u0 u1) (dist v u0) (dist v u1) := by
  obtain ⟨h01, h0v, -, h1v, -, -⟩ := ne_of_det3_ne h.2.2.2.2.2.2.1
  have hb := (cellSystem V hV).beta_eq_zero_of_card (X := tetra u0 u1 v ξ)
    (by simp only [cellSystem_verts]; rw [verts_tetra3_fs hV h, card_three h01 h0v h1v]; norm_num) u0 u1
  have hg : (cellSystem V hV).gam (tetra u0 u1 v ξ) = Cells.gamma3 (dist u0 u1) (dist v u0) (dist v u1) := by
    rw [tetra_rot, gam_tetra3 hV (h.swap23.swap12.swap23), dist_comm u1 u0]
  have hk : 0 < Cells.k3 (dist u0 u1) (dist v u0) (dist v u1) := by
    unfold Cells.k3
    rw [if_pos ((CellSystem.crit_iff u0 u1).mp hc)]
    have h1 : (0 : ℝ) ≤ if Cells.CritY (dist v u0) then 1 else 0 := by split_ifs <;> norm_num
    have h2 : (0 : ℝ) ≤ if Cells.CritY (dist v u1) then 1 else 0 := by split_ifs <;> norm_num
    linarith
  unfold CellSystem.wt Cells.g3
  rw [hb, hg, card_ECo_3 hV h]
  field_simp
  ring

/-! ## 4-cells -/

theorem dih_small4_spine {u0 u1 v v' : R3} (h : IsSmall4 V u0 u1 v v') :
    dih (tetra u0 u1 v v') u0 u1 =
      Cells.dih1 (dist u0 u1) (dist v u0) (dist v' u0) (dist v' v) (dist v' u1) (dist v u1) := by
  rw [dih_tetra01 h.2.2.2.2.1, dist_comm u1 u0]
  rfl

theorem eta_face_lt {u0 u1 v v' : R3} (h : IsSmall4 V u0 u1 v v') :
    Cells.eta (dist u0 u1) (dist v u0) (dist v u1) < Real.sqrt 2 := by
  have hD : det3 (u1 - v) (u0 - v) (v' - v) ≠ 0 :=
    det_ne_of h.2.2.2.2.1 (Or.inr (by simp only [det3, PiLp.sub_apply]; ring))
  have hc := cross_ne_of_det3_ne hD
  have hG : gram (u1 - v) (u0 - v) ≠ 0 := (gram_ne_zero_iff _ _).mpr hc
  have e := eta_eq_r3 hG
  rw [dist_comm u1 u0] at e
  rw [e]
  have hP := r3_le_of_equidist hc
    (by rw [small4_dist h (Or.inr (Or.inl rfl)), small4_dist h (Or.inr (Or.inr (Or.inl rfl)))])
    (by rw [small4_dist h (Or.inl rfl), small4_dist h (Or.inr (Or.inr (Or.inl rfl)))])
  rw [small4_dist h (Or.inr (Or.inr (Or.inl rfl)))] at hP
  exact lt_of_le_of_lt hP h.2.2.2.2.2

theorem cell4_of_small4 (hV : IsPacking V) {u0 u1 v v' : R3} (h : IsSmall4 V u0 u1 v v') (hc : Cells.Crit u0 u1) :
    Cells.Cell4 (dist u0 u1) (dist v u0) (dist v' u0) (dist v' v) (dist v' u1) (dist v u1) := by
  obtain ⟨h01, h0v, h0v', h1v, h1v', hvv'⟩ := ne_of_det3_ne h.2.2.2.2.1
  have m0 : u0 = u0 ∨ u0 = u1 ∨ u0 = v ∨ u0 = v' := Or.inl rfl
  have m1 : u1 = u0 ∨ u1 = u1 ∨ u1 = v ∨ u1 = v' := Or.inr (Or.inl rfl)
  have mv : v = u0 ∨ v = u1 ∨ v = v ∨ v = v' := Or.inr (Or.inr (Or.inl rfl))
  have mv' : v' = u0 ∨ v' = u1 ∨ v' = v ∨ v' = v' := Or.inr (Or.inr (Or.inr rfl))
  have hdel := small4_delta_pos h
  have hrad := small4_rad2_lt h
  rw [dist_comm u1 u0] at hdel hrad
  have hr : IsSmall4 V u0 u1 v' v := h.swap34
  exact ⟨(CellSystem.crit_iff u0 u1).mp hc,
    small4_edge_ge hV h mv m0 h0v.symm, small4_edge_lt hV h mv m0,
    small4_edge_ge hV h mv' m0 h0v'.symm, small4_edge_lt hV h mv' m0,
    small4_edge_ge hV h mv' mv hvv'.symm, small4_edge_lt hV h mv' mv,
    small4_edge_ge hV h mv' m1 h1v'.symm, small4_edge_lt hV h mv' m1,
    small4_edge_ge hV h mv m1 h1v.symm, small4_edge_lt hV h mv m1,
    hdel, hrad, eta_face_lt h, eta_face_lt hr⟩

theorem card_ECo_4 (hV : IsPacking V) {u0 u1 v v' : R3} (h : IsSmall4 V u0 u1 v v') :
    (((cellSystem V hV).ECo (tetra u0 u1 v v')).card : ℝ) =
      2 * Cells.kcount (dist u0 u1) (dist v u0) (dist v' u0) (dist v' v) (dist v' u1) (dist v u1) := by
  obtain ⟨h01, h0v, h0v', h1v, h1v', hvv'⟩ := ne_of_det3_ne h.2.2.2.2.1
  rw [card_ECo_eq hV (verts_tetra4_fs hV h), sum_offDiag4 h01 h0v h0v' h1v h1v' hvv']
  dsimp only
  simp only [ite_crit]
  rw [cr_comm u1 u0, cr_comm u0 v, cr_comm u0 v', cr_comm u1 v, cr_comm u1 v', cr_comm v v']
  unfold Cells.kcount
  simp only [cr]
  ring

theorem beta_4 (hV : IsPacking V) {u0 u1 v v' : R3} (h : IsSmall4 V u0 u1 v v') (hc : Cells.Crit u0 u1) :
    (cellSystem V hV).beta (tetra u0 u1 v v') u0 u1 =
      Cells.betaY (dist u0 u1) (dist v u0) (dist v' u0) (dist v' v) (dist v' u1) (dist v u1) := by
  obtain ⟨h01, h0v, h0v', h1v, h1v', hvv'⟩ := ne_of_det3_ne h.2.2.2.2.1
  have hv : (cellSystem V hV).verts (tetra u0 u1 v v') = {u0, u1, v, v'} := verts_tetra4_fs hV h
  have hv' : (cellSystem V hV).verts (tetra u0 u1 v v') = {u0, u1, v', v} := by
    rw [hv, Finset.pair_comm]
  have hne : (v, v') ≠ (v', v) := fun e => hvv' (congrArg Prod.fst e)
  have bp1 : (cellSystem V hV).BetaPair (tetra u0 u1 v v') u0 u1 v v' ↔
      (Cells.Crit v v' ∧ Cells.Sub u0 v ∧ Cells.Sub u0 v' ∧ Cells.Sub u1 v ∧ Cells.Sub u1 v') := by
    constructor
    · rintro ⟨-, -, -, -, -, -, -, -, b1, b2, b3, b4, b5⟩
      exact ⟨b1, b2, b3, b4, b5⟩
    · rintro ⟨b1, b2, b3, b4, b5⟩
      exact ⟨hv, h01, h0v, h0v', h1v, h1v', hvv', hc, b1, b2, b3, b4, b5⟩
  have bp2 : (cellSystem V hV).BetaPair (tetra u0 u1 v v') u0 u1 v' v ↔
      (Cells.Crit v v' ∧ Cells.Sub u0 v ∧ Cells.Sub u0 v' ∧ Cells.Sub u1 v ∧ Cells.Sub u1 v') := by
    constructor
    · rintro ⟨-, -, -, -, -, -, -, -, b1, b2, b3, b4, b5⟩
      exact ⟨Cells.crit_comm.mp b1, b3, b2, b5, b4⟩
    · rintro ⟨b1, b2, b3, b4, b5⟩
      exact ⟨hv', h01, h0v', h0v, h1v', h1v, hvv'.symm, hc, Cells.crit_comm.mp b1, b3, b2, b5, b4⟩
  unfold CellSystem.beta
  rw [Finset.sum_eq_add (v, v') (v', v) hne]
  · dsimp only
    simp only [bp1, bp2]
    unfold Cells.betaY
    have hS : ∀ x y : R3, Cells.Sub x y ↔ dist y x < 2 * Cells.hm := fun x y => by
      unfold Cells.Sub
      rw [dist_comm]
      constructor <;> intro h <;> linarith
    by_cases hP : Cells.Crit v v' ∧ Cells.Sub u0 v ∧ Cells.Sub u0 v' ∧ Cells.Sub u1 v ∧ Cells.Sub u1 v'
    · obtain ⟨b1, b2, b3, b4, b5⟩ := hP
      have hY : Cells.CritY (dist v' v) ∧ dist v u0 < 2 * Cells.hm ∧ dist v' u0 < 2 * Cells.hm ∧
          dist v' u1 < 2 * Cells.hm ∧ dist v u1 < 2 * Cells.hm :=
        ⟨(CellSystem.crit_iff v' v).mp (Cells.crit_comm.mp b1), (hS u0 v).mp b2, (hS u0 v').mp b3,
          (hS u1 v').mp b5, (hS u1 v).mp b4⟩
      rw [if_pos ⟨b1, b2, b3, b4, b5⟩, if_pos ⟨b1, b2, b3, b4, b5⟩, if_pos hY, dist_comm v v']
      ring
    · have hY : ¬ (Cells.CritY (dist v' v) ∧ dist v u0 < 2 * Cells.hm ∧ dist v' u0 < 2 * Cells.hm ∧
          dist v' u1 < 2 * Cells.hm ∧ dist v u1 < 2 * Cells.hm) := fun ⟨b1, b2, b3, b5, b4⟩ =>
        hP ⟨Cells.crit_comm.mp ((CellSystem.crit_iff v' v).mpr b1), (hS u0 v).mpr b2, (hS u0 v').mpr b3,
          (hS u1 v).mpr b4, (hS u1 v').mpr b5⟩
      rw [if_neg hP, if_neg hP, if_neg hY]
      ring
  · rintro ⟨x, y⟩ hq hq2
    rw [if_neg]
    rintro ⟨-, -, n1, n2, n3, n4, n5, -⟩
    rw [Finset.mem_offDiag, hv] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    obtain ⟨a1, a2, -⟩ := hq
    dsimp only at n1 n2 n3 n4 n5
    rcases a1 with rfl | rfl | rfl | rfl <;> rcases a2 with rfl | rfl | rfl | rfl <;>
      first | exact n1 rfl | exact n2 rfl | exact n3 rfl | exact n4 rfl | exact n5 rfl |
        exact hq2.1 rfl | exact hq2.2 rfl
  · intro hq
    exact absurd (by rw [Finset.mem_offDiag, hv]; simp [hvv']) hq
  · intro hq
    exact absurd (by rw [Finset.mem_offDiag, hv]; simp [hvv'.symm]) hq

/-- **The contribution of a 4-cell of a cluster is `g₄` of its edge lengths.** -/
theorem contrib_4 (hV : IsPacking V) {u0 u1 v v' : R3} (h : IsSmall4 V u0 u1 v v') (hc : Cells.Crit u0 u1) :
    (cellSystem V hV).gam (tetra u0 u1 v v') * (cellSystem V hV).wt (tetra u0 u1 v v') +
      (cellSystem V hV).beta (tetra u0 u1 v v') u0 u1 =
      Cells.g4 (dist u0 u1) (dist v u0) (dist v' u0) (dist v' v) (dist v' u1) (dist v u1) := by
  have hg := gam_tetra4 hV h
  rw [dist_comm u1 u0] at hg
  have hk : 0 < Cells.kcount (dist u0 u1) (dist v u0) (dist v' u0) (dist v' v) (dist v' u1) (dist v u1) := by
    unfold Cells.kcount
    rw [if_pos ((CellSystem.crit_iff u0 u1).mp hc)]
    have k : ∀ y : ℝ, (0 : ℝ) ≤ if Cells.CritY y then 1 else 0 := fun y => by split_ifs <;> norm_num
    linarith [k (dist v u0), k (dist v' u0), k (dist v' v), k (dist v' u1), k (dist v u1)]
  unfold CellSystem.wt Cells.g4
  rw [hg, card_ECo_4 hV h, beta_4 hV h hc]
  field_simp

end Kepler.Marchal
