import Kepler.Analytic.Local.QuadStrA

/-!
# The reflection of `4M6` (Section 7)

`qr v = (-v 1, -v 0, -v 3, -v 2)` (`4`-periodic): the order of the vertices is reversed and the points are negated,
so the determinants `det(v n, v (n+1), v (n+2))` keep their signs, the distinguished edge `v 0 v 1` stays in place
and `τ` is unchanged. Hence `qr` maps `4M6` (`QG lo6 hi6 3.01`) to itself (`qr_mem`) and minimizers to minimizers
(`qr_min`), and the mirror image `Q4G'` of Lemma `G` follows from `Q4G` (`q4G'_of_G`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- The reflection of a quadrilateral: `(v 0, v 1, v 2, v 3) ↦ (-v 1, -v 0, -v 3, -v 2)`. -/
def qr (v : ℕ → R3) : ℕ → R3 := fun n => -v (5 - n % 4)

theorem qr_per (v : ℕ → R3) (n : ℕ) : qr v (n + 4) = qr v n := by simp only [qr, Nat.add_mod_right]

theorem qr_0 (v : ℕ → R3) : qr v 0 = -v 5 := rfl
theorem qr_1 (v : ℕ → R3) : qr v 1 = -v 4 := rfl
theorem qr_2 (v : ℕ → R3) : qr v 2 = -v 3 := rfl
theorem qr_3 (v : ℕ → R3) : qr v 3 = -v 2 := rfl
theorem qr_4 (v : ℕ → R3) : qr v 4 = -v 5 := rfl
theorem qr_5 (v : ℕ → R3) : qr v 5 = -v 4 := rfl

theorem qr_det (a b c : R3) : det3 (-a) (-b) (-c) = det3 c b a := by
  simp only [det3, PiLp.neg_apply]
  ring

/-- The reflection preserves `4M6`. -/
theorem qr_mem {v : ℕ → R3} (hv : v ∈ QG lo6 hi6 3.01) : qr v ∈ QG lo6 hi6 3.01 := by
  obtain ⟨hp, hn, he, hd, hdet⟩ := hv
  have v4 : v 4 = v 0 := hp 0
  have v5 : v 5 = v 1 := hp 1
  have q0 : qr v 0 = -v 1 := by rw [qr_0, v5]
  have q1 : qr v 1 = -v 0 := by rw [qr_1, v4]
  have q4 : qr v 4 = -v 1 := by rw [qr_4, v5]
  have q5 : qr v 5 = -v 0 := by rw [qr_5, v4]
  have e01 : lo6 0 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ hi6 0 := he 0
  have e12 : lo6 1 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ hi6 1 := he 1
  have e23 : lo6 2 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤ hi6 2 := he 2
  have e30 : lo6 3 ≤ dist (v 3) (v 0) ∧ dist (v 3) (v 0) ≤ hi6 3 := by
    have h : lo6 3 ≤ dist (v 3) (v 4) ∧ dist (v 3) (v 4) ≤ hi6 3 := he 3
    rwa [v4] at h
  have d02 : 3.01 ≤ dist (v 0) (v 2) := hd 0
  have d13 : 3.01 ≤ dist (v 1) (v 3) := hd 1
  have t0 : 0 ≤ det3 (v 0) (v 1) (v 2) := hdet 0
  have t1 : 0 ≤ det3 (v 1) (v 2) (v 3) := hdet 1
  have t2 : 0 ≤ det3 (v 2) (v 3) (v 0) := by
    have h : 0 ≤ det3 (v 2) (v 3) (v 4) := hdet 2
    rwa [v4] at h
  have t3 : 0 ≤ det3 (v 3) (v 0) (v 1) := by
    have h : 0 ≤ det3 (v 3) (v 4) (v 5) := hdet 3
    rwa [v4, v5] at h
  refine qg_mem_of lo6_per hi6_per (qr_per v) fun n hn4 => ?_
  interval_cases n
  · show (2 ≤ ‖qr v 0‖ ∧ ‖qr v 0‖ ≤ 2 * h0) ∧
      (lo6 0 ≤ dist (qr v 0) (qr v 1) ∧ dist (qr v 0) (qr v 1) ≤ hi6 0) ∧
      3.01 ≤ dist (qr v 0) (qr v 2) ∧ 0 ≤ det3 (qr v 0) (qr v 1) (qr v 2)
    rw [q0, q1, qr_2, norm_neg, dist_neg_neg, dist_neg_neg, qr_det, dist_comm (v 1) (v 0)]
    exact ⟨hn 1, e01, d13, t3⟩
  · show (2 ≤ ‖qr v 1‖ ∧ ‖qr v 1‖ ≤ 2 * h0) ∧
      (lo6 1 ≤ dist (qr v 1) (qr v 2) ∧ dist (qr v 1) (qr v 2) ≤ hi6 1) ∧
      3.01 ≤ dist (qr v 1) (qr v 3) ∧ 0 ≤ det3 (qr v 1) (qr v 2) (qr v 3)
    rw [q1, qr_2, qr_3, norm_neg, dist_neg_neg, dist_neg_neg, qr_det, dist_comm (v 0) (v 3), lo6_1, hi6_1]
    rw [lo6_3, hi6_3] at e30
    exact ⟨hn 0, e30, d02, t2⟩
  · show (2 ≤ ‖qr v 2‖ ∧ ‖qr v 2‖ ≤ 2 * h0) ∧
      (lo6 2 ≤ dist (qr v 2) (qr v 3) ∧ dist (qr v 2) (qr v 3) ≤ hi6 2) ∧
      3.01 ≤ dist (qr v 2) (qr v 4) ∧ 0 ≤ det3 (qr v 2) (qr v 3) (qr v 4)
    rw [qr_2, qr_3, q4, norm_neg, dist_neg_neg, dist_neg_neg, qr_det, dist_comm (v 3) (v 2),
      dist_comm (v 3) (v 1)]
    exact ⟨hn 3, e23, d13, t1⟩
  · show (2 ≤ ‖qr v 3‖ ∧ ‖qr v 3‖ ≤ 2 * h0) ∧
      (lo6 3 ≤ dist (qr v 3) (qr v 4) ∧ dist (qr v 3) (qr v 4) ≤ hi6 3) ∧
      3.01 ≤ dist (qr v 3) (qr v 5) ∧ 0 ≤ det3 (qr v 3) (qr v 4) (qr v 5)
    rw [qr_3, q4, q5, norm_neg, dist_neg_neg, dist_neg_neg, qr_det, dist_comm (v 2) (v 1),
      dist_comm (v 2) (v 0), lo6_3, hi6_3]
    rw [lo6_1, hi6_1] at e12
    exact ⟨hn 2, e12, d02, t0⟩

/-- The reflection preserves `τ`. -/
theorem qr_tauD {v : ℕ → R3} (hp : ∀ n, v (n + 4) = v n) : tauD (qr v) 4 = tauD v 4 := by
  have v4 : v 4 = v 0 := hp 0
  have v5 : v 5 = v 1 := hp 1
  rw [qs_tauD4, qs_tauD4, qr_0, qr_1, qr_2, qr_3, qr_4, qr_5, v4, v5]
  simp only [norm_neg, qs_dihV_neg]
  rw [qs_dihV_comm (v 0) (v 3) (v 1), qs_dihV_comm (v 3) (v 2) (v 0), qs_dihV_comm (v 2) (v 1) (v 3),
    qs_dihV_comm (v 1) (v 0) (v 2)]
  ring

/-- The reflection of a minimizer of `τ` on `4M6` is a minimizer. -/
theorem qr_min {v : ℕ → R3} (hv : v ∈ QG lo6 hi6 3.01)
    (hmin : ∀ w ∈ QG lo6 hi6 3.01, tauD v 4 ≤ tauD w 4) : ∀ w ∈ QG lo6 hi6 3.01, tauD (qr v) 4 ≤ tauD w 4 := by
  intro w hw
  rw [qr_tauD hv.1, ← qr_tauD hw.1]
  exact hmin _ (qr_mem hw)

/-- **The mirror image of Lemma `G`** follows from Lemma `G`. -/
theorem q4G'_of_G (hG : Q4G) : Q4G' := by
  intro v hv a b ha hb h3 hd h12
  have hp := hv.1
  have v4 : v 4 = v 0 := hp 0
  have v5 : v 5 = v 1 := hp 1
  refine hG (qr v) (qr_mem hv) b a hb ha ?_ ?_ ?_
  · rw [qr_2, qr_1, qr_3, v4, h3]
    module
  · rw [qr_3, qr_0, qr_1, v4, v5, qr_det]
    exact hd
  · rw [qr_3, qr_0, v5, dist_neg_neg, dist_comm]
    exact h12

end Kepler

#print axioms Kepler.qr_mem
#print axioms Kepler.qr_tauD
#print axioms Kepler.qr_min
#print axioms Kepler.q4G'_of_G
