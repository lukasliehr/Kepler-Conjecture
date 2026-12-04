import Kepler.Analytic.Local.PStr5X
import Kepler.Analytic.Geom.Polar

/-!
# `P5str`: the ear rotations for the edges `v 3 v 4` and `v 2 v 3` (Section 7, "684")

* `ps5_earDA`: the reflection of `ps5_earBC`;
* `ps5_ev_conv`: a deformation that makes the straight vertex strictly convex gives strictly convex configurations;
* **`ps5_earCD`**: at a minimizer (all diagonals `> 3.01`, the edges at `v 0` and `v 1 v 2`, `v 3 v 4` standard),
  `|v 2 - v 3| = 2`: turn the ear `v 1, v 2` rigidly about the axis `ℝ v 0` in the sense that shortens
  `|v 2 - v 3|`; this makes `v 0` strictly convex (`det(v 4, v 0, R v 1) = (2s/(1+s²)) (αβ G/|v 0| - s K)`, with `G` the
  Gram determinant of `v 4, v 1`), and in the fan from `v 0` only `τ_tri(v 0, v 2, v 3)` changes ("684").
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- **The edge `v 3 v 4`**: the reflection of `ps5_earBC`. -/
theorem ps5_earDA (h134 : Ineq.Entry0134) {m : ℕ} {v : ℕ → R3} {α β : ℝ} (h : P5NF m v α β)
    (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5)
    (hsd : ∀ n l, 2 ≤ l → l + 2 ≤ 5 → 3.01 < dist (v n) (v (n + l)))
    (hS4 : dist (v 4) (v 0) ≤ 2 * h0) (hS0 : dist (v 0) (v 1) ≤ 2 * h0) (h12 : dist (v 1) (v 2) ≤ 2 * h0)
    (h23 : dist (v 2) (v 3) ≤ 2 * h0) : dist (v 3) (v 4) = 2 := by
  have e : ∀ a b : R3, dist (-a) (-b) = dist b a := fun a b => by rw [pr5_dist, dist_comm]
  have := ps5_earBC h134 h.refl (pr5_min h.mem hmin) (ps5_hsd_refl h.per hsd)
    (by rw [pr5_4, pr5_0, e]; exact hS0) (by rw [pr5_0, pr5_1, e]; exact hS4)
    (by rw [pr5_2, pr5_3, e]; exact h23) (by rw [pr5_3, pr5_4, e]; exact h12)
  rwa [pr5_1, pr5_2, e] at this

set_option maxHeartbeats 1000000 in
/-- **Strict convexity** of a deformation whose straight vertex becomes strictly convex. -/
theorem ps5_ev_conv {m : ℕ} {v : ℕ → R3} {α β : ℝ} (h : P5NF m v α β)
    {w : ℝ → ℕ → R3} (hw0 : ∀ n, w 0 n = v n) (hwc : ∀ n, Continuous fun s => w s n)
    (hwp : ∀ s n, w s (n + 5) = w s n) {F : Filter ℝ} (hF : F ≤ 𝓝 0)
    (hS : ∀ᶠ s in F, 0 < det3 (w s 4) (w s 0) (w s 1)) : ∀ᶠ s in F, ConvPoly (w s) 5 := by
  have hdc : Continuous (fun p : R3 × R3 × R3 => det3 p.1 p.2.1 p.2.2) := by unfold det3; fun_prop
  have ET : ∀ᶠ s in F, ∀ n ∈ Finset.range 5, ∀ l ∈ Finset.range 5, 2 ≤ l → ¬(n = 4 ∧ l = 2) →
      ¬(n = 0 ∧ l = 4) → 0 < det3 (w s n) (w s (n + 1)) (w s (n + l)) := by
    rw [Filter.eventually_all_finset]
    intro n hn
    rw [Filter.eventually_all_finset]
    intro l hl
    have hn' := Finset.mem_range.mp hn
    have hl' := Finset.mem_range.mp hl
    by_cases h2 : 2 ≤ l ∧ ¬(n = 4 ∧ l = 2) ∧ ¬(n = 0 ∧ l = 4)
    · have hf : Continuous fun s => det3 (w s n) (w s (n + 1)) (w s (n + l)) :=
        hdc.comp ((hwc n).prodMk ((hwc (n + 1)).prodMk (hwc (n + l))))
      have h0 : 0 < (fun s => det3 (w s n) (w s (n + 1)) (w s (n + l))) 0 := by
        simp only [hw0]; exact h.pos hn' h2.1 (by omega) h2.2.1 h2.2.2
      filter_upwards [q4_evF hF hf h0] with s hs _ _ _
      exact hs
    · exact Filter.Eventually.of_forall fun s a b c => absurd ⟨a, b, c⟩ h2
  filter_upwards [ET, hS] with s sT sS
  refine pg_conv_of_pos (by norm_num) (hwp s) fun n hn l h1 h2 => ?_
  by_cases e42 : n = 4 ∧ l = 2
  · obtain ⟨rfl, rfl⟩ := e42
    rw [show (4 : ℕ) + 1 = 5 from rfl, show (4 : ℕ) + 2 = 6 from rfl,
      show (5 : ℕ) = 0 + 5 from rfl, show (6 : ℕ) = 1 + 5 from rfl, hwp, hwp]
    exact sS
  by_cases e04 : n = 0 ∧ l = 4
  · obtain ⟨rfl, rfl⟩ := e04
    have e : det3 (w s 0) (w s 1) (w s 4) = det3 (w s 4) (w s 0) (w s 1) := by simp only [det3]; ring
    rw [show (0 : ℕ) + 1 = 1 from rfl, show (0 : ℕ) + 4 = 4 from rfl, e]
    exact sS
  exact sT n (Finset.mem_range.mpr hn) l (Finset.mem_range.mpr (by omega)) h1 e42 e04

end Kepler

#print axioms Kepler.ps5_earDA
#print axioms Kepler.ps5_ev_conv
