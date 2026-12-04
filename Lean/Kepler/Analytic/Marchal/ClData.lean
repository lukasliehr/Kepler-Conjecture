import Kepler.Analytic.Marchal.ClRot

/-!
# The data of the cluster of a critical edge, and its validity

From the sorted leaves `Λ` of a critical edge `u₀ u₁`: `clData u₀ u₁ Λ` with `n` the number of leaves, `y₁ = |u₀ u₁|`,
`a j = |v j - u₀|`, `b j = |v j - u₁|`, `c i = |v (i+1) - v i|`, `α i = θ (i+1) - θ i`, and `is4 i` iff the gap `i` is
`< π` and its leaves span a small tetrahedron with the edge (`Is4`). `clData_valid`: these data are valid
(`ClusterData.Valid`: Lemma `wedges`, Lemma `23cell`, "Cells of a cluster").
-/

namespace Kepler.Marchal

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

variable {V : Set R3}

/-- **The cluster data of the sorted leaves of an edge.** -/
noncomputable def clData {u0 u1 : R3} {F : Frame} (Λ : LeafSeq V u0 u1 F) : Cells.ClusterData := by
  classical
  exact ⟨Λ.n, dist u0 u1, fun j => dist (Λ.v j) u0, fun j => dist (Λ.v j) u1, fun i => dist (Λ.v (i + 1)) (Λ.v i),
    fun i => Λ.θ (i + 1) - Λ.θ i, fun i => decide (Is4 Λ i)⟩

section

variable {u0 u1 : R3} {F : Frame} (Λ : LeafSeq V u0 u1 F)

theorem clData_is4 (i : ℤ) : (clData Λ).is4 i = true ↔ Is4 Λ i := by
  classical
  unfold clData
  exact decide_eq_true_iff

theorem clData_not_is4 (i : ℤ) : (clData Λ).is4 i = false ↔ ¬ Is4 Λ i := by
  rw [← clData_is4 Λ i]
  simp

theorem is4_shift (i : ℤ) : Is4 Λ (i + Λ.n) ↔ Is4 Λ i := by
  unfold Is4
  rw [show i + Λ.n + 1 = (i + 1) + Λ.n by ring, Λ.per_θ, Λ.per_θ, Λ.per_v, Λ.per_v]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h2⟩

end

/-- A leaf satisfies the numerical conditions `Leaf` of Section 5.7. -/
theorem leaf_of_leafPt (hV : IsPacking V) {u0 u1 : R3} {F : Frame} {L : ℝ} (hL : 0 < L)
    (hwu : u1 - u0 = L • F.e) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hc : Cells.Crit u0 u1) {w : R3}
    (hw : IsLeafPt V u0 u1 w) : Cells.Leaf (dist u0 u1) (dist w u0) (dist w u1) := by
  have hc' := hw.2.1
  rw [hwu] at hc'
  obtain ⟨p, d, hcell, -⟩ := side_plus hV hL hwu hu0 hu1 hw (frame_r_pos F hc') (frame_rep F (w - u0))
  rcases hcell with h | h
  · exact leaf_of_apex hV h hc
  · have h4 := cell4_of_small4 hV h hc
    exact ⟨h4.crit, h4.lo2, h4.hi2, h4.lo6, h4.hi6, h4.eta_l⟩

/-- **The cluster data of the sorted leaves of a critical edge are valid.** -/
theorem clData_valid (hV : IsPacking V) {u0 u1 : R3} {F : Frame} {L : ℝ} (hL : 0 < L)
    (hwu : u1 - u0 = L • F.e) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hc : Cells.Crit u0 u1) (Λ : LeafSeq V u0 u1 F) :
    (clData Λ).Valid := by
  have hleaf : ∀ j : ℤ, Cells.Leaf (dist u0 u1) (dist (Λ.v j) u0) (dist (Λ.v j) u1) := fun j =>
    leaf_of_leafPt hV hL hwu hu0 hu1 hc (Λ.leaf j)
  refine ⟨Λ.n_pos, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, hleaf, ?_, fun i h4 => ?_,
    fun i h23 => ?_⟩
  · show dist (Λ.v (i + Λ.n)) u0 = dist (Λ.v i) u0
    rw [Λ.per_v]
  · show dist (Λ.v (i + Λ.n)) u1 = dist (Λ.v i) u1
    rw [Λ.per_v]
  · show dist (Λ.v (i + Λ.n + 1)) (Λ.v (i + Λ.n)) = dist (Λ.v (i + 1)) (Λ.v i)
    rw [show i + Λ.n + 1 = (i + 1) + Λ.n by ring, Λ.per_v, Λ.per_v]
  · show Λ.θ (i + Λ.n + 1) - Λ.θ (i + Λ.n) = Λ.θ (i + 1) - Λ.θ i
    rw [show i + Λ.n + 1 = (i + 1) + Λ.n by ring, Λ.per_θ, Λ.per_θ]
    ring
  · show (clData Λ).is4 (i + Λ.n) = (clData Λ).is4 i
    cases h : (clData Λ).is4 i with
    | false =>
      rw [clData_not_is4] at h ⊢
      rwa [is4_shift]
    | true =>
      rw [clData_is4] at h ⊢
      rwa [is4_shift]
  · show ∑ i ∈ Finset.range Λ.n, (Λ.θ ((i : ℤ) + 1) - Λ.θ i) = 2 * π
    exact Λ.sum_gaps
  · rw [clData_is4] at h4
    have hA := arc4 Λ h4
    refine ⟨cell4_of_small4 hV h4.2 hc, ?_⟩
    show Λ.θ (i + 1) - Λ.θ i = _
    rw [← hA.dih_eq hL hwu, dih_small4_spine h4.2]
    rfl
  · rw [clData_not_is4] at h23
    obtain ⟨ξ, d, hξ, hP⟩ := plus3 hV hL hwu hu0 hu1 Λ h23
    obtain ⟨ξ', d', hξ', hM⟩ := minus3 hV hL hwu hu0 hu1 Λ h23
    have hne := pm_ne hV hL hwu hu0 hu1 Λ hξ hP hM
    have hle := pm_le hV hL hwu hu0 hu1 Λ hP hM hne
    have hd : d = Cells.dl (dist u0 u1) (dist (Λ.v i) u0) (dist (Λ.v i) u1) := by
      rw [← hP.dih_eq hL hwu, dih_apex_spine hξ]
    have hd' : d' = Cells.dl (dist u0 u1) (dist (Λ.v (i + 1)) u0) (dist (Λ.v (i + 1)) u1) := by
      rw [← hM.dih_eq hL hwu, tetra_swap34, dih_apex_spine hξ']
    show Cells.Wedge23 (dist u0 u1) (dist (Λ.v i) u0) (dist (Λ.v i) u1) (dist (Λ.v (i + 1)) u0)
      (dist (Λ.v (i + 1)) u1) (dist (Λ.v (i + 1)) (Λ.v i)) (Λ.θ (i + 1) - Λ.θ i)
    refine ⟨hleaf i, hleaf (i + 1), by rw [← hd, ← hd']; exact hle, fun hα => ?_⟩
    obtain ⟨r, z, hr, hv⟩ := Λ.rep i
    obtain ⟨r', z', hr', hv'⟩ := Λ.rep (i + 1)
    rw [show Λ.θ (i + 1) = Λ.θ i + (Λ.θ (i + 1) - Λ.θ i) by ring] at hv'
    have hns : ¬ IsSmall4 V u0 u1 (Λ.v i) (Λ.v (i + 1)) := fun h => h23 ⟨hα, h⟩
    exact w23_big hV hL hwu hu0 hu1 hc (Λ.leaf i) (Λ.leaf (i + 1)) hr hr' hv hv'
      (by linarith [Λ.θ_lt_succ i]) hα hns

end Kepler.Marchal
