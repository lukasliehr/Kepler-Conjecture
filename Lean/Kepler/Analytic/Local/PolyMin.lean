import Kepler.Analytic.Local.PolyLat

/-!
# Minimizers of polygon systems (Section 7)

* `pg_mem_lfan`: a local fan satisfying the bounds is a configuration of `PG`; `pg_lfan`: a strictly convex
  configuration of `PG` (edges `≥ 2`, diagonals `≥ 2`) is a local fan.
* **`pg_edge_min`** (Lemma `lateral motions` (1) at any vertex): at a minimizer of `τ` among the strictly convex
  configurations of `PG k lo hi 3.01` whose diagonals all exceed `3.01`, the edge `v (m+1) v (m+2)` attains its lower
  bound if it is standard and the edge `v m v (m+1)` is `≤ 3.01` (`pg_lat1` for the shift by `m`).
-/

namespace Kepler

open Set Filter Topology
open scoped Real RealInnerProductSpace

/-- A local fan satisfying the bounds is a configuration of `PG`. -/
theorem pg_mem_lfan {k : ℕ} (hk : 3 ≤ k) {lo hi : ℕ → ℝ} {dl : ℝ} (hlo : ∀ n, lo (n + k) = lo n)
    (hhi : ∀ n, hi (n + k) = hi n) {x : ℕ → R3} (hL : LFan x k)
    (he : ∀ n < k, lo n ≤ dist (x n) (x (n + 1)) ∧ dist (x n) (x (n + 1)) ≤ hi n) (hD : DiagGe x k dl) :
    x ∈ PG k lo hi dl := by
  refine pg_mem_of (by omega) hlo hhi hL.conv.per fun n hn =>
    ⟨⟨hL.norm_ge n, hL.norm_le n⟩, he n hn, fun l h1 h2 => ?_, fun l h1 h2 => (hL.conv.convex n l h1 h2).le⟩
  rcases Nat.lt_or_ge (n + l) k with h | h
  · exact hD n (n + l) (by omega) h (by omega)
  · have e : x (n + l) = x (n + l - k) := by
      rw [← hL.conv.per (n + l - k), show n + l - k + k = n + l by omega]
    rw [e, dist_comm]
    exact hD (n + l - k) n (by omega) hn (by omega)

/-- A strictly convex configuration of `PG` with edges and diagonals `≥ 2` is a local fan. -/
theorem pg_lfan {k : ℕ} {lo hi : ℕ → ℝ} {dl : ℝ} {v : ℕ → R3} (hv : v ∈ PG k lo hi dl) (hc : ConvPoly v k)
    (hlo : ∀ n, 2 ≤ lo n) (hdl : 2 ≤ dl) : LFan v k := by
  have hk := hc.three
  have key : ∀ i j, i < j → j < k → 2 ≤ dist (v i) (v j) := by
    intro i j hij hj
    by_cases h1 : j = i + 1
    · subst h1
      exact le_trans (hlo i) (hv.2.2.1 i).1
    by_cases h2 : i = 0 ∧ j = k - 1
    · obtain ⟨rfl, rfl⟩ := h2
      have h := le_trans (hlo (k - 1)) (hv.2.2.1 (k - 1)).1
      rw [show k - 1 + 1 = 0 + k by omega, hv.1 0, dist_comm] at h
      exact h
    · have h := hv.2.2.2.1 i (j - i) (by omega) (by omega)
      rw [show i + (j - i) = j by omega] at h
      linarith
  refine ⟨hc, fun n => (hv.2.1 n).1, fun n => (hv.2.1 n).2, fun i j hi hj hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h hj
  · rw [dist_comm]
    exact key j i h hi

/-- **Lemma `lateral motions` (1) at the vertex `v (m+1)`**: at a minimizer of `τ` among the strictly convex
configurations of `PG k lo hi 3.01` whose diagonals all exceed `3.01`, a standard edge `v (m+1) v (m+2)` following an
edge `v m v (m+1) ≤ 3.01` attains its lower bound (entry `4828966562`). -/
theorem pg_edge_min (h087 : Ineq.Entry0087) {k : ℕ} (hk : 4 ≤ k) {lo hi : ℕ → ℝ}
    (hlo : ∀ n, lo (n + k) = lo n) (hhi : ∀ n, hi (n + k) = hi n) {v : ℕ → R3} (hv : v ∈ PG k lo hi 3.01)
    (hc : ConvPoly v k) (hmin : ∀ w ∈ PG k lo hi 3.01, ConvPoly w k → tauP v k ≤ tauP w k)
    (hsd : ∀ n l, 2 ≤ l → l + 2 ≤ k → 3.01 < dist (v n) (v (n + l))) {m : ℕ} (hm : m < k)
    (hl0 : 2 ≤ lo m) (hh0 : hi m ≤ 3.01) (hl1 : 2 ≤ lo (m + 1)) (hh1 : hi (m + 1) ≤ 2 * h0) :
    dist (v (m + 1)) (v (m + 2)) = lo (m + 1) := by
  by_contra hne
  have h12 : lo (m + 1) < dist (v (m + 1)) (v (m + 2)) := lt_of_le_of_ne (hv.2.2.1 (m + 1)).1 (Ne.symm hne)
  have plo : ∀ n, (fun n => lo (n + m)) (n + k) = (fun n => lo (n + m)) n := fun n => by
    show lo (n + k + m) = lo (n + m)
    rw [show n + k + m = (n + m) + k by ring, hlo]
  have phi : ∀ n, (fun n => hi (n + m)) (n + k) = (fun n => hi (n + m)) n := fun n => by
    show hi (n + k + m) = hi (n + m)
    rw [show n + k + m = (n + m) + k by ring, hhi]
  have hd1 : ∀ j, 3 ≤ j → j + 1 ≤ k →
      (3.01 : ℝ) < dist ((fun n => v (n + m)) 1) ((fun n => v (n + m)) j) := by
    intro j h3 hj
    show 3.01 < dist (v (1 + m)) (v (j + m))
    have h := hsd (1 + m) (j - 1) (by omega) (by omega)
    rwa [show 1 + m + (j - 1) = j + m by omega] at h
  obtain ⟨w', hw', hwc', hlt'⟩ := pg_lat1 h087 hk plo phi (pg_shift hv m) (hc.shift m) (by norm_num) hd1
    (show 2 ≤ lo (0 + m) by rwa [zero_add]) (show hi (0 + m) ≤ 3.01 by rwa [zero_add])
    (show 2 ≤ lo (1 + m) by rwa [add_comm]) (show hi (1 + m) ≤ 2 * h0 by rwa [add_comm])
    (show lo (1 + m) < dist (v (1 + m)) (v (2 + m)) by rw [add_comm 1 m, add_comm 2 m]; exact h12)
  rw [tauP_shift hc m] at hlt'
  have h := hmin _ (pg_unshift hlo hhi hm.le hw') (hwc'.shift (k - m))
  rw [tauP_shift hwc' (k - m)] at h
  linarith

end Kepler

#print axioms Kepler.pg_mem_lfan
#print axioms Kepler.pg_lfan
#print axioms Kepler.pg_edge_min
