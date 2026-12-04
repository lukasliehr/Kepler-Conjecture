import Kepler.Analytic.Marchal.ClData

/-!
# `Γ(e) = Σ g`: the cluster sum of a critical edge from its cluster data

The cells through the critical edge are its 2-cell and the 3- and 4-cells, each lying in exactly one gap `i ∈ [0, n)`
(`inW_index`, `inW_index_unique`); the gap `i` holds its 4-cell or its two 3-cells (`inW_eq4`, `inW_eq23`). So any sum
over the 3- and 4-cells is a sum over the gaps (`sum_wedges`). With the contributions of the cells (`contrib_C2`,
`contrib_3`, `contrib_4`), their angles along the edge, and `dih_sum_eq` (the angles add up to `2π = Σ α`), the
contribution of the 2-cell is `(Σ_{23-gaps} (α - d(ℓ) - d(ℓ'))) t(y₁)`, which gives **`gam_eq`**: `Γ(e) = Σ_i g i`.
-/

namespace Kepler.Marchal

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

variable {V : Set R3}

theorem tetra_ne_C2 (hV : IsPacking V) {u0 u1 w p q : R3} (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (h01 : u0 ≠ u1)
    (hw : IsLeafPt V u0 u1 w) (hmem : w ∈ tetra u0 u1 p q) : tetra u0 u1 p q ≠ C2 V u0 u1 := by
  intro heq
  have hm : w ∈ V ∩ C2 V u0 u1 := ⟨hw.1, heq ▸ hmem⟩
  rw [verts_C2 hV hu0 hu1 h01] at hm
  obtain ⟨-, h0w, h1w⟩ := leafPt_ne hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with h | h
  · exact h0w h.symm
  · exact h1w h.symm

open Classical in
theorem clData_g {u0 u1 : R3} {F : Frame} (Λ : LeafSeq V u0 u1 F) (i : ℤ) :
    (clData Λ).g i = if Is4 Λ i then Cells.g4 (dist u0 u1) (dist (Λ.v i) u0) (dist (Λ.v (i + 1)) u0)
      (dist (Λ.v (i + 1)) (Λ.v i)) (dist (Λ.v (i + 1)) u1) (dist (Λ.v i) u1)
    else Cells.g23 (dist u0 u1) (dist (Λ.v i) u0) (dist (Λ.v i) u1) (dist (Λ.v (i + 1)) u0)
      (dist (Λ.v (i + 1)) u1) (Λ.θ (i + 1) - Λ.θ i) := by
  by_cases h : Is4 Λ i
  · rw [if_pos h, (clData Λ).g_of4 ((clData_is4 Λ i).mpr h)]
    rfl
  · rw [if_neg h, (clData Λ).g_of23 ((clData_not_is4 Λ i).mpr h)]
    rfl

section

variable (hV : IsPacking V) {u0 u1 : R3} {F : Frame} {L : ℝ} (hL : 0 < L) (hwu : u1 - u0 = L • F.e)
  (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (Λ : LeafSeq V u0 u1 F)

include hV hL hwu hu0 hu1

/-- Every 3- or 4-cell through the edge lies in a gap with index in `[0, n)`. -/
theorem inW_index {X : Set R3} (hX : X ∈ cells V) (h0 : u0 ∈ X) (h1 : u1 ∈ X) (hne : X ≠ C2 V u0 u1) :
    ∃ i : ℕ, i < Λ.n ∧ InW Λ X i := by
  rcases cell_cases hV hu0 hu1 (edge_ne hL hwu) hX h0 h1 with h | ⟨w, p, rfl, hc⟩
  · exact absurd h hne
  obtain ⟨j, hj⟩ := inW_of_tet hV hL hwu hu0 hu1 Λ hc
  obtain ⟨i, hi, m, hm⟩ := Λ.reduce j
  refine ⟨i, hi, ?_⟩
  have := inW_shift Λ hj (-m)
  rwa [show j + Λ.n * (-m) = i by rw [hm]; ring] at this

omit hV hu0 hu1 in
theorem inW_index_unique {X : Set R3} {i i' : ℕ} (hi : i < Λ.n) (hi' : i' < Λ.n) (h : InW Λ X i)
    (h' : InW Λ X i') : i = i' := by
  obtain ⟨m, hm⟩ := inW_unique hL hwu Λ h h'
  have hn : (0 : ℤ) ≤ Λ.n := by positivity
  have hm0 : m = 0 := by
    rcases lt_trichotomy m 0 with h0 | h0 | h0
    · exfalso
      have hk : (Λ.n : ℤ) * m ≤ -Λ.n := by nlinarith
      have : (i' : ℤ) < 0 := by
        have hi2 : (i : ℤ) < Λ.n := by exact_mod_cast hi
        linarith
      have : (0 : ℤ) ≤ i' := by positivity
      linarith
    · exact h0
    · exfalso
      have hk : (Λ.n : ℤ) ≤ Λ.n * m := by nlinarith
      have hi2 : (i' : ℤ) < Λ.n := by exact_mod_cast hi'
      have : (0 : ℤ) ≤ i := by positivity
      linarith
  subst hm0
  simp only [mul_zero, add_zero] at hm
  exact_mod_cast hm.symm

open Classical in
/-- **Sums over the 3- and 4-cells through the edge are sums over the gaps.** -/
theorem sum_wedges (ξ ξ' : ℤ → R3) (d d' : ℤ → ℝ)
    (hξ : ∀ i, ¬ Is4 Λ i → (IsApex V u0 u1 (Λ.v i) (ξ i) ∧ Arc V u0 u1 F (Λ.v i) (ξ i) (Λ.θ i) (d i)) ∧
      (IsApex V u0 u1 (Λ.v (i + 1)) (ξ' i) ∧
        Arc V u0 u1 F (ξ' i) (Λ.v (i + 1)) (Λ.θ (i + 1) - d' i) (d' i)))
    (Fs : Finset (Set R3)) (hFs : ∀ X, X ∈ Fs ↔ X ∈ cells V ∧ u0 ∈ X ∧ u1 ∈ X ∧ X ≠ C2 V u0 u1)
    (h : Set R3 → ℝ) :
    ∑ X ∈ Fs, h X = ∑ i ∈ Finset.range Λ.n, (if Is4 Λ i then h (tetra u0 u1 (Λ.v i) (Λ.v (i + 1)))
      else h (tetra u0 u1 (Λ.v i) (ξ i)) + h (tetra u0 u1 (ξ' i) (Λ.v (i + 1)))) := by
  classical
  have h01 := edge_ne hL hwu
  have step1 : ∀ X ∈ Fs, ∑ i ∈ Finset.range Λ.n, (if InW Λ X i then h X else 0) = h X := by
    intro X hX
    obtain ⟨hXc, h0, h1, hne⟩ := (hFs X).mp hX
    obtain ⟨i₀, hi₀, hw₀⟩ := inW_index hV hL hwu hu0 hu1 Λ hXc h0 h1 hne
    rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_range.mpr hi₀), if_pos hw₀]
    intro i hi hne'
    rw [if_neg]
    intro hw
    exact hne' (inW_index_unique hL hwu Λ (Finset.mem_range.mp hi) hi₀ hw hw₀)
  rw [← Finset.sum_congr rfl step1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h4 : Is4 Λ (i : ℤ)
  · rw [if_pos h4]
    have hA := arc4 Λ h4
    have hmem : tetra u0 u1 (Λ.v i) (Λ.v (i + 1)) ∈ Fs := (hFs _).mpr ⟨hA.mem_cells, mem_tetra_a _ _ _ _,
      mem_tetra_b _ _ _ _, tetra_ne_C2 hV hu0 hu1 h01 (Λ.leaf i) (mem_tetra_c _ _ _ _)⟩
    have e : ∀ X ∈ Fs, (if InW Λ X i then h X else 0) =
        if X = tetra u0 u1 (Λ.v i) (Λ.v (i + 1)) then h X else 0 := by
      intro X _
      by_cases hw : InW Λ X i
      · rw [if_pos hw, if_pos (inW_eq4 hV hL hwu hu0 hu1 Λ h4 hw)]
      · rw [if_neg hw, if_neg]
        rintro rfl
        exact hw ⟨Λ.v i, Λ.v (i + 1), Λ.θ i, Λ.θ (i + 1) - Λ.θ i, rfl, hA, le_rfl, by linarith⟩
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq' Fs, if_pos hmem]
  · rw [if_neg h4]
    obtain ⟨⟨hξi, hP⟩, ⟨hξi', hM⟩⟩ := hξ i h4
    have hne := pm_ne hV hL hwu hu0 hu1 Λ hξi hP hM
    have hmP : tetra u0 u1 (Λ.v i) (ξ i) ∈ Fs := (hFs _).mpr ⟨hP.mem_cells, mem_tetra_a _ _ _ _,
      mem_tetra_b _ _ _ _, tetra_ne_C2 hV hu0 hu1 h01 (Λ.leaf i) (mem_tetra_c _ _ _ _)⟩
    have hmM : tetra u0 u1 (ξ' i) (Λ.v (i + 1)) ∈ Fs := (hFs _).mpr ⟨hM.mem_cells, mem_tetra_a _ _ _ _,
      mem_tetra_b _ _ _ _, tetra_ne_C2 hV hu0 hu1 h01 (Λ.leaf (i + 1)) (mem_tetra_d _ _ _ _)⟩
    have wP : InW Λ (tetra u0 u1 (Λ.v i) (ξ i)) i :=
      ⟨Λ.v i, ξ i, Λ.θ i, d i, rfl, hP, le_rfl, arc_le_next hV hL hwu hu0 hu1 Λ hP⟩
    have wM : InW Λ (tetra u0 u1 (ξ' i) (Λ.v (i + 1))) i := by
      refine ⟨ξ' i, Λ.v (i + 1), Λ.θ (i + 1) - d' i, d' i, rfl, hM, ?_, by simp only [sub_add_cancel, le_refl]⟩
      have := arc_ge_prev hV hL hwu hu0 hu1 Λ hM
      rwa [show (i : ℤ) + 1 - 1 = i by ring] at this
    have e : ∀ X ∈ Fs, (if InW Λ X i then h X else 0) =
        (if X = tetra u0 u1 (Λ.v i) (ξ i) then h X else 0) +
          (if X = tetra u0 u1 (ξ' i) (Λ.v (i + 1)) then h X else 0) := by
      intro X _
      by_cases hw : InW Λ X i
      · rw [if_pos hw]
        rcases inW_eq23 hV hL hwu hu0 hu1 Λ hP hM hw with rfl | rfl
        · rw [if_pos rfl, if_neg hne, add_zero]
        · rw [if_neg (Ne.symm hne), if_pos rfl, zero_add]
      · have n1 : X ≠ tetra u0 u1 (Λ.v i) (ξ i) := by rintro rfl; exact hw wP
        have n2 : X ≠ tetra u0 u1 (ξ' i) (Λ.v (i + 1)) := by rintro rfl; exact hw wM
        rw [if_neg hw, if_neg n1, if_neg n2, add_zero]
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq' Fs, Finset.sum_ite_eq' Fs, if_pos hmP,
      if_pos hmM]

/-- **The cluster sum of a critical edge is the sum of the contributions of its cluster data.** -/
theorem gam_eq (hc : Cells.Crit u0 u1) :
    (cellSystem V hV).Gam u0 u1 = ∑ i ∈ Finset.range (clData Λ).n, (clData Λ).g i := by
  classical
  have h01 := edge_ne hL hwu
  have hd : dist u0 u1 < Real.sqrt 8 := by
    have := hc.2
    rw [Cells.hp_eq] at this
    have h8 : (2.6508 : ℝ) < Real.sqrt 8 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hfin : {X ∈ cells V | u0 ∈ X ∧ u1 ∈ X}.Finite :=
    ((cellSystem V hV).finite_cells_mem hu0).subset fun X hX => ⟨hX.1, hX.2.1⟩
  set Fs := hfin.toFinset with hFsdef
  have hmem : ∀ X, X ∈ Fs ↔ X ∈ cells V ∧ u0 ∈ X ∧ u1 ∈ X := fun X => by
    rw [hFsdef, Set.Finite.mem_toFinset]
    rfl
  have hC2 : C2 V u0 u1 ∈ Fs := (hmem _).mpr ⟨Or.inr (Or.inl ⟨u0, hu0, u1, hu1, h01, hd, rfl⟩),
    Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
  have hmem' : ∀ X, X ∈ Fs.erase (C2 V u0 u1) ↔ X ∈ cells V ∧ u0 ∈ X ∧ u1 ∈ X ∧ X ≠ C2 V u0 u1 := fun X => by
    rw [Finset.mem_erase, hmem]
    tauto
  have hch : ∀ i : ℤ, ∃ ξ d ξ' d', ¬ Is4 Λ i →
      (IsApex V u0 u1 (Λ.v i) ξ ∧ Arc V u0 u1 F (Λ.v i) ξ (Λ.θ i) d) ∧
      (IsApex V u0 u1 (Λ.v (i + 1)) ξ' ∧ Arc V u0 u1 F ξ' (Λ.v (i + 1)) (Λ.θ (i + 1) - d') d') := by
    intro i
    by_cases h4 : Is4 Λ i
    · exact ⟨0, 0, 0, 0, fun h => absurd h4 h⟩
    · obtain ⟨ξ, d, hξ, hP⟩ := plus3 hV hL hwu hu0 hu1 Λ h4
      obtain ⟨ξ', d', hξ', hM⟩ := minus3 hV hL hwu hu0 hu1 Λ h4
      exact ⟨ξ, d, ξ', d', fun _ => ⟨⟨hξ, hP⟩, ⟨hξ', hM⟩⟩⟩
  choose ξ d ξ' d' hξ using hch
  set S := cellSystem V hV with hS
  have hs1 : ∑ X ∈ Fs.erase (C2 V u0 u1), dih X u0 u1 =
      ∑ i ∈ Finset.range Λ.n, (if Is4 Λ i then dih (tetra u0 u1 (Λ.v i) (Λ.v (i + 1))) u0 u1
        else dih (tetra u0 u1 (Λ.v i) (ξ i)) u0 u1 + dih (tetra u0 u1 (ξ' i) (Λ.v (i + 1))) u0 u1) :=
    sum_wedges hV hL hwu hu0 hu1 Λ ξ ξ' d d' hξ _ hmem' (fun X => dih X u0 u1)
  have hs2 : ∑ X ∈ Fs.erase (C2 V u0 u1), (S.gam X * S.wt X + S.beta X u0 u1) =
      ∑ i ∈ Finset.range Λ.n, (if Is4 Λ i then
          S.gam (tetra u0 u1 (Λ.v i) (Λ.v (i + 1))) * S.wt (tetra u0 u1 (Λ.v i) (Λ.v (i + 1))) +
            S.beta (tetra u0 u1 (Λ.v i) (Λ.v (i + 1))) u0 u1
        else (S.gam (tetra u0 u1 (Λ.v i) (ξ i)) * S.wt (tetra u0 u1 (Λ.v i) (ξ i)) +
            S.beta (tetra u0 u1 (Λ.v i) (ξ i)) u0 u1) +
          (S.gam (tetra u0 u1 (ξ' i) (Λ.v (i + 1))) * S.wt (tetra u0 u1 (ξ' i) (Λ.v (i + 1))) +
            S.beta (tetra u0 u1 (ξ' i) (Λ.v (i + 1))) u0 u1)) :=
    sum_wedges hV hL hwu hu0 hu1 Λ ξ ξ' d d' hξ _ hmem' (fun X => S.gam X * S.wt X + S.beta X u0 u1)
  have hG : S.Gam u0 u1 = ∑ X ∈ Fs, (S.gam X * S.wt X + S.beta X u0 u1) := by
    unfold CellSystem.Gam
    exact finsum_mem_eq_finite_toFinset_sum _ hfin
  have hdih := dih_sum_eq hV hu0 hu1 h01 hd Fs hfin.coe_toFinset
  rw [← Finset.add_sum_erase Fs _ hC2, hs1] at hdih
  rw [hG, ← Finset.add_sum_erase Fs _ hC2, hs2, contrib_C2 hV hu0 hu1 h01 hd hc]
  have hga := Λ.sum_gaps
  have hC2d : dih (C2 V u0 u1) u0 u1 = ∑ i ∈ Finset.range Λ.n, ((Λ.θ ((i : ℤ) + 1) - Λ.θ i) -
      (if Is4 Λ i then dih (tetra u0 u1 (Λ.v i) (Λ.v (i + 1))) u0 u1
        else dih (tetra u0 u1 (Λ.v i) (ξ i)) u0 u1 + dih (tetra u0 u1 (ξ' i) (Λ.v (i + 1))) u0 u1)) := by
    rw [Finset.sum_sub_distrib, hga]
    linarith
  show _ = ∑ i ∈ Finset.range Λ.n, (clData Λ).g i
  rw [hC2d, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [clData_g]
  by_cases h4 : Is4 Λ (i : ℤ)
  · simp only [if_pos h4]
    rw [(arc4 Λ h4).dih_eq hL hwu, contrib_4 hV h4.2 hc]
    ring
  · simp only [if_neg h4]
    obtain ⟨⟨hξi, hP⟩, ⟨hξi', hM⟩⟩ := hξ i h4
    rw [dih_apex_spine hξi, tetra_swap34 u0 u1 (ξ' i), dih_apex_spine hξi', contrib_3 hV hξi hc,
      contrib_3 hV hξi' hc]
    unfold Cells.g23
    ring

end

end Kepler.Marchal
