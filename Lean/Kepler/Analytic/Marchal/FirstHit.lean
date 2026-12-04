import Kepler.Analytic.Marchal.Rogers4

/-!
# Tools: first hits of affine functions, wedges

* `first_hit`: finitely many affine functions `t ↦ A z + t B z`, positive at `0`, one of them negative at `1`:
  there is a first `t* ∈ (0, 1)` where one of them vanishes, and all are `≥ 0` at `t*`.
* `wedge` is convex, invariant under homotheties centred on the axis, and contains its spanning points.
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

/-- **First hit.** -/
theorem first_hit {S : Finset R3} (A B : R3 → ℝ) (hA : ∀ z ∈ S, 0 < A z) {z0 : R3} (hz0 : z0 ∈ S)
    (h1 : A z0 + B z0 < 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ z ∈ S, A z + t * B z = 0 ∧ ∀ z' ∈ S, 0 ≤ A z' + t * B z' := by
  classical
  set T := S.filter (fun z => A z + B z < 0)
  have hT : T.Nonempty := ⟨z0, Finset.mem_filter.mpr ⟨hz0, h1⟩⟩
  obtain ⟨z, hzT, hmin⟩ := T.exists_min_image (fun z => -A z / B z) hT
  have hzS := (Finset.mem_filter.mp hzT).1
  have hz1 := (Finset.mem_filter.mp hzT).2
  have hAz := hA z hzS
  have hBz : B z < 0 := by linarith
  set t := -A z / B z with ht
  have ht0 : 0 < t := div_pos_of_neg_of_neg (by linarith) hBz
  have ht1 : t < 1 := by rw [ht, div_lt_one_of_neg hBz]; linarith
  have hBne : B z ≠ 0 := hBz.ne
  have hroot : A z + t * B z = 0 := by rw [ht]; field_simp; ring
  refine ⟨t, ht0, ht1, z, hzS, hroot, fun z' hz' => ?_⟩
  by_cases hz'T : z' ∈ T
  · have := hmin z' hz'T
    have hB' : B z' < 0 := by
      have := (Finset.mem_filter.mp hz'T).2
      have := hA z' hz'
      linarith
    -- `t ≤ -A z' / B z'`
    have h2 : t * B z' ≥ -A z' := by
      have hBne' : B z' ≠ 0 := hB'.ne
      have e : -A z' / B z' * B z' = -A z' := by field_simp
      rw [← e]
      exact mul_le_mul_of_nonpos_right this hB'.le
    linarith
  · have hnot : 0 ≤ A z' + B z' := by
      by_contra hc
      exact hz'T (Finset.mem_filter.mpr ⟨hz', by linarith⟩)
    have := hA z' hz'
    nlinarith

/-! ## Wedges -/

theorem wedge_convex (u w p q : R3) : Convex ℝ (wedge u w p q) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  set D := det3 (w - u) (p - u) (q - u)
  have e : a • x + b • y - u = a • (x - u) + b • (y - u) := by
    have : u = (a + b) • u := by rw [hab, one_smul]
    conv_lhs => rw [this]
    simp only [add_smul, smul_sub]
    abel
  refine ⟨?_, ?_⟩
  · have : det3 (w - u) (a • x + b • y - u) (q - u) = a * det3 (w - u) (x - u) (q - u) +
        b * det3 (w - u) (y - u) (q - u) := by
      rw [e]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]
    nlinarith [mul_nonneg ha hx1, mul_nonneg hb hy1]
  · have : det3 (w - u) (p - u) (a • x + b • y - u) = a * det3 (w - u) (p - u) (x - u) +
        b * det3 (w - u) (p - u) (y - u) := by
      rw [e]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]
    nlinarith [mul_nonneg ha hx2, mul_nonneg hb hy2]

/-- A wedge is invariant under the homotheties `x ↦ c + s (x - c)`, `s > 0`, centred on its axis. -/
theorem wedge_homothety {u w p q x : R3} (k s : ℝ) (hs : 0 < s) (hx : x ∈ wedge u w p q) :
    u + k • (w - u) + s • (x - (u + k • (w - u))) ∈ wedge u w p q := by
  obtain ⟨h1, h2⟩ := hx
  have e : u + k • (w - u) + s • (x - (u + k • (w - u))) - u = (k - s * k) • (w - u) + s • (x - u) := by
    module
  refine ⟨?_, ?_⟩
  · have : det3 (w - u) (u + k • (w - u) + s • (x - (u + k • (w - u))) - u) (q - u) =
        s * det3 (w - u) (x - u) (q - u) := by
      rw [e]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [this]
    nlinarith
  · have : det3 (w - u) (p - u) (u + k • (w - u) + s • (x - (u + k • (w - u))) - u) =
        s * det3 (w - u) (p - u) (x - u) := by
      rw [e]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [this]
    nlinarith

theorem q_mem_wedge (u w p q : R3) : q ∈ wedge u w p q := by
  refine ⟨?_, ?_⟩
  · have : det3 (w - u) (q - u) (q - u) = 0 := by simp only [det3]; ring
    rw [this, mul_zero]
  · nlinarith [sq_nonneg (det3 (w - u) (p - u) (q - u))]

/-- A point of the plane of `u, w, p` on the side of `p` (with respect to the line `u w`) lies in the wedge. -/
theorem plane_mem_wedge {u w p q x : R3} {α β : ℝ} (hβ : 0 ≤ β) (hx : x = u + α • (w - u) + β • (p - u)) :
    x ∈ wedge u w p q := by
  subst hx
  have e : u + α • (w - u) + β • (p - u) - u = α • (w - u) + β • (p - u) + (0 : ℝ) • (q - u) := by
    simp only [zero_smul, add_zero]; abel
  refine ⟨?_, ?_⟩
  · rw [e, det3_lin2]
    nlinarith [sq_nonneg (det3 (w - u) (p - u) (q - u))]
  · rw [e, det3_lin3, zero_mul, mul_zero]

end Kepler.Marchal
