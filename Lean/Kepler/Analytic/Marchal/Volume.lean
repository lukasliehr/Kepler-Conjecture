import Kepler.Analytic.Marchal.Tetra
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The volume of a tetrahedron

`volume_tetra`: `vol(tetra a b c d) = |det(b - a, c - a, d - a)| / 6`.

Proof: in `E = Fin 3 → ℝ` the unit cube is the union of the six order simplices `{0 ≤ y_i ≤ y_j ≤ y_k ≤ 1}`,
which are preimages of each other under coordinate permutations and overlap in null sets; so the order simplex
has volume `1/6`, and so has the standard simplex `{y ≥ 0, Σ y ≤ 1}` (a unimodular preimage). A tetrahedron is
a translate of a linear image of the standard simplex.
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric Set

local notation "E3" => Fin 3 → ℝ

/-- The order simplex `0 ≤ y_i ≤ y_j ≤ y_k ≤ 1`. -/
def ordS (i j k : Fin 3) : Set E3 := {y | 0 ≤ y i ∧ y i ≤ y j ∧ y j ≤ y k ∧ y k ≤ 1}

/-- The standard simplex. -/
def stdS : Set E3 := {y | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 ∧ y 0 + y 1 + y 2 ≤ 1}

theorem volume_cube : volume (Icc (0 : E3) 1) = 1 := by
  rw [Real.volume_Icc_pi]
  simp

/-- The linear map `y ↦ (y i, y j, y k)`. -/
noncomputable def permL (i j k : Fin 3) : E3 →ₗ[ℝ] E3 :=
  Matrix.toLin' (Matrix.of ![Pi.single i 1, Pi.single j 1, Pi.single k 1])

theorem permL_apply (i j k : Fin 3) (y : E3) : permL i j k y = ![y i, y j, y k] := by
  ext l
  fin_cases l <;> simp [permL, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem det_permL {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    |LinearMap.det (permL i j k)| = 1 := by
  rw [permL, LinearMap.det_toLin', Matrix.det_fin_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Pi.single_apply]

theorem ordS_eq_preimage (i j k : Fin 3) : ordS i j k = permL i j k ⁻¹' ordS 0 1 2 := by
  ext y
  simp [ordS, permL_apply]

theorem volume_ordS {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    volume (ordS i j k) = volume (ordS 0 1 2) := by
  rw [ordS_eq_preimage, Measure.addHaar_preimage_linearMap]
  · rw [abs_inv, det_permL hij hik hjk]
    simp
  · intro h
    have := det_permL hij hik hjk
    rw [h, abs_zero] at this
    exact zero_ne_one this

theorem volume_diag {i j : Fin 3} (hij : i ≠ j) : volume {y : E3 | y i = y j} = 0 := by
  set s : Submodule ℝ E3 := LinearMap.ker ((LinearMap.proj i : E3 →ₗ[ℝ] ℝ) - LinearMap.proj j) with hs
  have e : {y : E3 | y i = y j} = (s : Set E3) := by
    ext y
    simp [hs, sub_eq_zero]
  rw [e]
  apply Measure.addHaar_submodule
  intro htop
  have h1 : (Pi.single i 1 : E3) ∈ s := by rw [htop]; exact Submodule.mem_top
  simp [hs, sub_eq_zero, Pi.single_apply, hij.symm] at h1

/-- The six order simplices. -/
def ord6 : Fin 6 → Set E3 := ![ordS 0 1 2, ordS 0 2 1, ordS 1 0 2, ordS 1 2 0, ordS 2 0 1, ordS 2 1 0]

theorem ord6_sub (k : Fin 6) : ord6 k ⊆ Icc (0 : E3) 1 := by
  intro y hy
  fin_cases k <;> simp [ord6, ordS] at hy <;>
    refine ⟨fun l => ?_, fun l => ?_⟩ <;> fin_cases l <;> simp <;> linarith

theorem iUnion_ord6 : (⋃ k, ord6 k) = Icc (0 : E3) 1 := by
  apply Set.Subset.antisymm (iUnion_subset ord6_sub)
  intro y hy
  simp only [mem_iUnion]
  rw [mem_Icc] at hy
  obtain ⟨h0, h1⟩ := hy
  have a0 := h0 0
  have a1 := h0 1
  have a2 := h0 2
  have b0 := h1 0
  have b1 := h1 1
  have b2 := h1 2
  simp only [Pi.zero_apply, Pi.one_apply] at a0 a1 a2 b0 b1 b2
  rcases le_total (y 0) (y 1) with c01 | c01 <;> rcases le_total (y 1) (y 2) with c12 | c12 <;>
    rcases le_total (y 0) (y 2) with c02 | c02
  · exact ⟨0, by simp [ord6, ordS]; exact ⟨a0, c01, c12, b2⟩⟩
  · exact ⟨0, by simp [ord6, ordS]; exact ⟨a0, c01, c12, b2⟩⟩
  · exact ⟨1, by simp [ord6, ordS]; exact ⟨a0, c02, c12, b1⟩⟩
  · exact ⟨4, by simp [ord6, ordS]; exact ⟨a2, c02, c01, b1⟩⟩
  · exact ⟨2, by simp [ord6, ordS]; exact ⟨a1, c01, c02, b2⟩⟩
  · exact ⟨3, by simp [ord6, ordS]; exact ⟨a1, c12, c02, b0⟩⟩
  · exact ⟨5, by simp [ord6, ordS]; exact ⟨a2, c12, c01, b0⟩⟩
  · exact ⟨5, by simp [ord6, ordS]; exact ⟨a2, c12, c01, b0⟩⟩

theorem ord6_aedisjoint : Pairwise (Function.onFun (AEDisjoint volume) ord6) := by
  have n01 := volume_diag (i := 0) (j := 1) (by decide)
  have n02 := volume_diag (i := 0) (j := 2) (by decide)
  have n12 := volume_diag (i := 1) (j := 2) (by decide)
  intro k l hkl
  show volume (ord6 k ∩ ord6 l) = 0
  fin_cases k <;> fin_cases l <;> simp at hkl <;>
    first
    | exact measure_mono_null (fun y hy => by
        simp [ord6, ordS] at hy
        show y 0 = y 1; linarith) n01
    | exact measure_mono_null (fun y hy => by
        simp [ord6, ordS] at hy
        show y 0 = y 2; linarith) n02
    | exact measure_mono_null (fun y hy => by
        simp [ord6, ordS] at hy
        show y 1 = y 2; linarith) n12

theorem measurableSet_ordS (i j k : Fin 3) : MeasurableSet (ordS i j k) := by
  unfold ordS
  apply MeasurableSet.inter (measurableSet_le measurable_const (measurable_pi_apply i))
  apply MeasurableSet.inter (measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))
  apply MeasurableSet.inter (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply k))
  exact measurableSet_le (measurable_pi_apply k) measurable_const

/-- The order simplex has volume `1/6`. -/
theorem volume_ordS012 : volume (ordS 0 1 2) = ENNReal.ofReal (1 / 6) := by
  have hU := measure_iUnion₀ ord6_aedisjoint (fun k => by
    fin_cases k <;> exact (measurableSet_ordS _ _ _).nullMeasurableSet)
  rw [iUnion_ord6, volume_cube, tsum_fintype, Fin.sum_univ_six] at hU
  simp only [ord6, Matrix.cons_val] at hU
  rw [volume_ordS (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide),
    volume_ordS (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide),
    volume_ordS (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide),
    volume_ordS (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide),
    volume_ordS (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide)] at hU
  have h6 : (6 : ENNReal) * volume (ordS 0 1 2) = 1 := by rw [hU]; ring
  have hfin : volume (ordS 0 1 2) ≠ ⊤ := by
    intro h
    rw [h] at h6
    simp at h6
  rw [← ENNReal.ofReal_toReal hfin]
  congr 1
  have := congrArg ENNReal.toReal h6
  rw [ENNReal.toReal_mul] at this
  simp at this
  linarith

/-- The map `y ↦ (y₂, y₁ + y₂, y₀ + y₁ + y₂)` (determinant `-1`). -/
noncomputable def cumL : E3 →ₗ[ℝ] E3 := Matrix.toLin' !![0, 0, 1; 0, 1, 1; 1, 1, 1]

theorem cumL_apply (y : E3) : cumL y = ![y 2, y 1 + y 2, y 0 + y 1 + y 2] := by
  ext l
  fin_cases l <;> simp [cumL, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem stdS_eq_preimage : stdS = cumL ⁻¹' ordS 0 1 2 := by
  ext y
  simp only [stdS, ordS, mem_preimage, cumL_apply, mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h2, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨by linarith, by linarith, h0, by linarith⟩

theorem volume_stdS : volume stdS = ENNReal.ofReal (1 / 6) := by
  have hd : LinearMap.det cumL = -1 := by
    rw [cumL, LinearMap.det_toLin', Matrix.det_fin_three]
    simp
  rw [stdS_eq_preimage, Measure.addHaar_preimage_linearMap _ (by rw [hd]; norm_num), hd, volume_ordS012]
  simp

/-- The linear map with columns `B, C, D`. -/
noncomputable def colL (B C D : E3) : E3 →ₗ[ℝ] E3 :=
  Matrix.toLin' !![B 0, C 0, D 0; B 1, C 1, D 1; B 2, C 2, D 2]

theorem colL_apply (B C D y : E3) : colL B C D y = y 0 • B + y 1 • C + y 2 • D := by
  ext l
  fin_cases l <;> simp [colL, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem det_colL (B C D : E3) : LinearMap.det (colL B C D) =
    B 0 * (C 1 * D 2 - C 2 * D 1) - B 1 * (C 0 * D 2 - C 2 * D 0) + B 2 * (C 0 * D 1 - C 1 * D 0) := by
  rw [colL, LinearMap.det_toLin', Matrix.det_fin_three]
  simp
  ring

/-- **The volume of a tetrahedron**: `|det(b - a, c - a, d - a)| / 6`. -/
theorem volume_tetra (a b c d : R3) :
    volume (tetra a b c d) = ENNReal.ofReal (|det3 (b - a) (c - a) (d - a)| / 6) := by
  set A := colL (WithLp.ofLp (b - a)) (WithLp.ofLp (c - a)) (WithLp.ofLp (d - a)) with hA
  set T : Set E3 := (fun z => WithLp.ofLp a + z) '' (A '' stdS) with hT
  have e : tetra a b c d = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' T := by
    ext x
    rw [mem_tetra_iff, mem_preimage, hT]
    simp only [mem_image]
    constructor
    · rintro ⟨s, t, r, hs, ht, hr, hsum, rfl⟩
      refine ⟨A ![s, t, r], ⟨![s, t, r], ⟨by simpa using hs, by simpa using ht, by simpa using hr,
        by simpa using hsum⟩, rfl⟩, ?_⟩
      rw [hA, colL_apply, MeasurableEquiv.toLp_symm_apply]
      ext l
      simp
      ring
    · rintro ⟨z, ⟨y, hy, rfl⟩, hz⟩
      obtain ⟨h0, h1, h2, h3⟩ := hy
      refine ⟨y 0, y 1, y 2, h0, h1, h2, h3, ?_⟩
      rw [hA, colL_apply, MeasurableEquiv.toLp_symm_apply] at hz
      ext l
      have := congrFun hz l
      simp at this ⊢
      linarith
  rw [e, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage_equiv, hT,
    image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, volume_stdS, hA, det_colL]
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  simp only [det3, WithLp.ofLp_sub, Pi.sub_apply]
  ring

theorem volume_tetra_zero {a b c d : R3} (h : det3 (b - a) (c - a) (d - a) = 0) : volume (tetra a b c d) = 0 := by
  rw [volume_tetra, h, abs_zero, zero_div, ENNReal.ofReal_zero]

theorem volume_tetra_toReal (a b c d : R3) :
    (volume (tetra a b c d)).toReal = |det3 (b - a) (c - a) (d - a)| / 6 := by
  rw [volume_tetra, ENNReal.toReal_ofReal (by positivity)]

end Kepler.Marchal
