import Kepler.Analytic.Local.PStr5D

/-!
# `P5str`: deformations of a pentagon with one straight vertex (Section 7)

In the normal form `P5NF` with all diagonals `> 3.01`:

* `P5NF.pos`: all determinants of the system are positive except `det(v 4, v 0, v 1) = 0` (the straight vertex);
* **`ps5_ev_mem`**: a continuous deformation `w s` of `v` stays in the system for small `s` (in a filter `F ≤ 𝓝 0`)
  if the norms, the edges and the determinant at the straight vertex do (the diagonals and the other determinants
  are strict at `v`);
* **`ps5_radial`** (Lemma `radial contraction` at `v 0`): at a minimizer, `|v 0| = 2` or an edge at `v 0` is `2`
  (`v 0 ↦ (1 - s) v 0` keeps `v 0` straight, shortens both edges at `v 0` and decreases `τ`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

namespace P5NF

variable {m : ℕ} {v : ℕ → R3} {α β : ℝ}

set_option maxHeartbeats 1000000 in
/-- All determinants are positive except at the straight vertex. -/
theorem pos (h : P5NF m v α β) {n l : ℕ} (hn : n < 5) (h1 : 2 ≤ l) (h2 : l + 1 ≤ 5) (h42 : ¬(n = 4 ∧ l = 2))
    (h04 : ¬(n = 0 ∧ l = 4)) : 0 < det3 (v n) (v (n + 1)) (v (n + l)) := by
  have v8 : v 8 = v 3 := by simpa using h.per 3
  have e3 : ∀ a b c : R3, det3 a b c = det3 c a b := fun a b c => by simp only [det3]; ring
  have eS : ∀ x y : R3, det3 (v 0) x y = α * det3 (v 4) x y + β * det3 (v 1) x y := fun x y => by
    rw [h.str]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have eS2 : ∀ x y : R3, det3 x y (v 0) = α * det3 x y (v 4) + β * det3 x y (v 1) := fun x y => by
    rw [h.str]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have eS1 : ∀ x y : R3, det3 x (v 0) y = α * det3 x (v 4) y + β * det3 x (v 1) y := fun x y => by
    rw [h.str]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have z1 : det3 (v 1) (v 1) (v 3) = 0 := by simp only [det3]; ring
  have z2 : det3 (v 4) (v 4) (v 2) = 0 := by simp only [det3]; ring
  have z3 : det3 (v 4) (v 4) (v 3) = 0 := by simp only [det3]; ring
  have z4 : det3 (v 2) (v 3) (v 2) = 0 := by simp only [det3]; ring
  have hA := h.dABC
  have hD := h.dDAB
  have ha := h.ha
  have hb := h.hb
  have hl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
  interval_cases n <;> rcases hl with rfl | rfl | rfl
  · exact h.d0
  · rw [show (0 : ℕ) + 1 = 1 from rfl, show (0 : ℕ) + 3 = 3 from rfl, eS, z1, mul_zero, add_zero, e3]
    exact mul_pos ha h.dDAB
  · exact absurd ⟨rfl, rfl⟩ h04
  · exact h.d1
  · rw [show (1 : ℕ) + 1 = 2 from rfl, show (1 : ℕ) + 3 = 4 from rfl]
    have : det3 (v 1) (v 2) (v 4) = det3 (v 4) (v 1) (v 2) := by simp only [det3]; ring
    rw [this]; exact hA
  · rw [show (1 : ℕ) + 1 = 2 from rfl, show (1 : ℕ) + 4 = 5 from rfl, h.v5, e3]; exact h.d0
  · exact h.d2
  · rw [show (2 : ℕ) + 1 = 3 from rfl, show (2 : ℕ) + 3 = 5 from rfl, h.v5, eS2]
    have : det3 (v 2) (v 3) (v 1) = det3 (v 1) (v 2) (v 3) := by simp only [det3]; ring
    rw [this]
    nlinarith [mul_pos ha h.d2, mul_pos hb h.d1]
  · rw [show (2 : ℕ) + 1 = 3 from rfl, show (2 : ℕ) + 4 = 6 from rfl, h.v6, e3]; exact h.d1
  · rw [show (3 : ℕ) + 1 = 4 from rfl, show (3 : ℕ) + 2 = 5 from rfl, h.v5]; exact h.d3
  · rw [show (3 : ℕ) + 1 = 4 from rfl, show (3 : ℕ) + 3 = 6 from rfl, h.v6]; exact hD
  · rw [show (3 : ℕ) + 1 = 4 from rfl, show (3 : ℕ) + 4 = 7 from rfl, h.v7, e3]; exact h.d2
  · exact absurd ⟨rfl, rfl⟩ h42
  · rw [show (4 : ℕ) + 1 = 5 from rfl, show (4 : ℕ) + 3 = 7 from rfl, h.v5, h.v7, eS1, z2, mul_zero, zero_add]
    have : det3 (v 4) (v 1) (v 2) = det3 (v 4) (v 1) (v 2) := rfl
    exact mul_pos hb hA
  · rw [show (4 : ℕ) + 1 = 5 from rfl, show (4 : ℕ) + 4 = 8 from rfl, h.v5, v8, eS1, z3, mul_zero, zero_add]
    have : det3 (v 4) (v 1) (v 3) = det3 (v 3) (v 4) (v 1) := by simp only [det3]; ring
    rw [this]; exact mul_pos hb hD

end P5NF

set_option maxHeartbeats 1000000 in
/-- **A deformation stays in the system** if the norms, the edges and the determinant at the straight vertex do. -/
theorem ps5_ev_mem {m : ℕ} {v : ℕ → R3} {α β : ℝ} (h : P5NF m v α β)
    (hsd : ∀ n l, 2 ≤ l → l + 2 ≤ 5 → 3.01 < dist (v n) (v (n + l)))
    {w : ℝ → ℕ → R3} (hw0 : ∀ n, w 0 n = v n) (hwc : ∀ n, Continuous fun s => w s n)
    (hwp : ∀ s n, w s (n + 5) = w s n) {F : Filter ℝ} (hF : F ≤ 𝓝 0)
    (hN : ∀ n < 5, ∀ᶠ s in F, 2 ≤ ‖w s n‖ ∧ ‖w s n‖ ≤ 2 * h0)
    (hE : ∀ n < 5, ∀ᶠ s in F, 2 ≤ dist (w s n) (w s (n + 1)) ∧ dist (w s n) (w s (n + 1)) ≤ hiS m n)
    (hS : ∀ᶠ s in F, 0 ≤ det3 (w s 4) (w s 0) (w s 1)) :
    ∀ᶠ s in F, w s ∈ PG 5 loP (hiS m) 3.01 := by
  have hdc : Continuous (fun p : R3 × R3 × R3 => det3 p.1 p.2.1 p.2.2) := by
    unfold det3
    fun_prop
  have EN : ∀ᶠ s in F, ∀ n ∈ Finset.range 5, 2 ≤ ‖w s n‖ ∧ ‖w s n‖ ≤ 2 * h0 := by
    rw [Filter.eventually_all_finset]
    exact fun n hn => hN n (Finset.mem_range.mp hn)
  have EE : ∀ᶠ s in F, ∀ n ∈ Finset.range 5,
      2 ≤ dist (w s n) (w s (n + 1)) ∧ dist (w s n) (w s (n + 1)) ≤ hiS m n := by
    rw [Filter.eventually_all_finset]
    exact fun n hn => hE n (Finset.mem_range.mp hn)
  have ED : ∀ᶠ s in F, ∀ n ∈ Finset.range 5, ∀ l ∈ Finset.range 5, 2 ≤ l → l + 2 ≤ 5 →
      3.01 ≤ dist (w s n) (w s (n + l)) := by
    rw [Filter.eventually_all_finset]
    intro n _
    rw [Filter.eventually_all_finset]
    intro l _
    by_cases h2 : 2 ≤ l ∧ l + 2 ≤ 5
    · have hf : Continuous fun s => dist (w s n) (w s (n + l)) := (hwc n).dist (hwc (n + l))
      have h0 : 3.01 < (fun s => dist (w s n) (w s (n + l))) 0 := by
        simp only [hw0]; exact hsd n l h2.1 h2.2
      filter_upwards [q4_evF hF hf h0] with s hs _ _
      exact hs.le
    · exact Filter.Eventually.of_forall fun s h h' => absurd ⟨h, h'⟩ h2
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
  filter_upwards [EN, EE, ED, ET, hS] with s sN sE sD sT sS
  refine pg_mem_of (by norm_num) (fun n => rfl) (fun n => hiS_per m n) (hwp s) fun n hn => ⟨sN n
    (Finset.mem_range.mpr hn), sE n (Finset.mem_range.mpr hn),
    fun l h1 h2 => sD n (Finset.mem_range.mpr hn) l (Finset.mem_range.mpr (by omega)) h1 h2,
    fun l h1 h2 => ?_⟩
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
  exact (sT n (Finset.mem_range.mpr hn) l (Finset.mem_range.mpr (by omega)) h1 e42 e04).le

end Kepler

#print axioms Kepler.P5NF.pos
#print axioms Kepler.ps5_ev_mem
