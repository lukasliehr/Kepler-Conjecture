import Kepler.Analytic.Local.PStr5L

/-!
# `P5str`: lateral motions in the quadrilateral, continued (Section 7)

* **`ps5_latCD`**: at a minimizer, a standard edge `v 2 v 3` is `2` (turn `v 2` about `ℝ v 1`);
* `ps5_hsd_refl`: the reflection `pr5` keeps the strict diagonal bounds;
* **`ps5_latDA`**: a standard edge `v 3 v 4` is `2` (`ps5_latBC` for the reflection).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

set_option maxHeartbeats 1000000 in
/-- **The edge `v 2 v 3` is minimal** at a minimizer (if standard). -/
theorem ps5_latCD (h087 : Ineq.Entry0087) {m : ℕ} {v : ℕ → R3} {α β : ℝ} (h : P5NF m v α β)
    (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5)
    (hsd : ∀ n l, 2 ≤ l → l + 2 ≤ 5 → 3.01 < dist (v n) (v (n + l))) (hstd : dist (v 2) (v 3) ≤ 2 * h0) :
    dist (v 2) (v 3) = 2 := by
  by_contra hne
  have h23 : 2 < dist (v 2) (v 3) := lt_of_le_of_ne (h.edge 2).1 (Ne.symm hne)
  have a1 : v 1 ≠ 0 := fun h0' => by have := (h.nrm 1).1; rw [h0', norm_zero] at this; norm_num at this
  obtain ⟨u, hu, hu0, hun, hua, hub⟩ := q4_curve a1 h.d1.ne'
  have hF : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have E23 := q4_evF hF (f := fun s => dist (u s) (v 3)) (hu.dist continuous_const)
    (by simp only [hu0]; exact h23)
  have hmv := ps5_moveC h hsd hu hu0 hun hF (by
    filter_upwards [E23, hub] with s s1 s2
    refine ⟨?_, ⟨s1.le, le_trans s2.le (h.edge_hi 2)⟩⟩
    rw [dist_comm, hua s, dist_comm]; exact ⟨(h.edge 1).1, h.edge_hi 1⟩)
  obtain ⟨s, ⟨hs, hdet, hτ⟩, hs2, hs1⟩ := (hmv.and (hub.and E23)).exists
  have hle := hmin _ hs
  rw [hτ] at hle
  have hlt : tauTri (sx (u s) (v 1) (v 3)) < tauTri (sx (v 2) (v 1) (v 3)) := by
    rw [q4_tauTri_cyc (u s) (v 1) (v 3), q4_tauTri_cyc (v 2) (v 1) (v 3)]
    have hD : 0 < (sx (v 1) (v 3) (u s)).delta := by
      rw [delta_eq, det3_swap23, neg_sq]; have := hdet.ne'; positivity
    have hD' : 0 < (sx (v 1) (v 3) (v 2)).delta := by
      rw [delta_eq, det3_swap23, neg_sq]; have := h.d1.ne'; positivity
    have hus1 : ‖u s - v 1‖ = ‖v 2 - v 1‖ := by rw [← dist_eq_norm, ← dist_eq_norm, hua s]
    simp only [SX.delta, sx, hun s, hus1] at hD hD' ⊢
    have h44 : ‖u s - v 3‖ ^ 2 < ‖v 2 - v 3‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm]; exact ps_sq_lt dist_nonneg hs2
    have hb4 : 4 ≤ ‖u s - v 3‖ ^ 2 := q4_sq_ge4 (by rw [← dist_eq_norm]; linarith)
    have b4' : ‖v 2 - v 3‖ ^ 2 ≤ 6.3504 := q4_sq_le_std (norm_nonneg _) (by rw [← dist_eq_norm]; exact hstd)
    have b5 : 4 ≤ ‖v 2 - v 1‖ ^ 2 ∧ ‖v 2 - v 1‖ ^ 2 ≤ 3.01 * 3.01 :=
      ⟨q4_sq_ge4 (by rw [← dist_eq_norm, dist_comm]; exact (h.edge 1).1),
        q4_sq_le301 (norm_nonneg _) (by rw [← dist_eq_norm, dist_comm]; exact (h.edge 1).2)⟩
    have b6 : 9 ≤ ‖v 3 - v 1‖ ^ 2 := q4_sq_ge9 (by rw [← dist_eq_norm, dist_comm]; linarith [h.diag 1])
    have b6' := q4_tri_sq (v 3) (v 1)
    exact q4_mono' h087 (norm_sq_box (h.nrm 1).1 (h.nrm 1).2) (norm_sq_box (h.nrm 3).1 (h.nrm 3).2)
      (norm_sq_box (h.nrm 2).1 (h.nrm 2).2) hb4 h44 b4' b5 b6 b6' hD hD'
  linarith

/-- The reflection keeps the strict diagonal bounds. -/
theorem ps5_hsd_refl {v : ℕ → R3} (hp : ∀ n, v (n + 5) = v n)
    (hsd : ∀ n l, 2 ≤ l → l + 2 ≤ 5 → 3.01 < dist (v n) (v (n + l))) :
    ∀ n l, 2 ≤ l → l + 2 ≤ 5 → 3.01 < dist (pr5 v n) (pr5 v (n + l)) := by
  have v5 : v 5 = v 0 := by simpa using hp 0
  have v6 : v 6 = v 1 := by simpa using hp 1
  have hq : ∀ n, pr5 v n = pr5 v (n % 5) := fun n => by
    have := pg_rep_mod (pr5_per v) n 0; simpa using this
  have hq' : ∀ n j, pr5 v (n + j) = pr5 v (n % 5 + j) := pg_rep_mod (pr5_per v)
  intro n l h1 h2
  rw [hq n, hq' n l]
  have hn : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hl : l = 2 ∨ l = 3 := by omega
  generalize n % 5 = r at hn ⊢
  have d02 := hsd 0 2 le_rfl (by norm_num)
  have d13 := hsd 1 2 le_rfl (by norm_num)
  have d24 := hsd 2 2 le_rfl (by norm_num)
  have d03 := hsd 0 3 (by norm_num) le_rfl
  have d14 := hsd 1 3 (by norm_num) le_rfl
  simp only [zero_add, show (1 : ℕ) + 2 = 3 from rfl, show (2 : ℕ) + 2 = 4 from rfl,
    show (1 : ℕ) + 3 = 4 from rfl] at d02 d13 d24 d03 d14
  interval_cases r <;> rcases hl with rfl | rfl <;>
    simp only [zero_add, Nat.reduceAdd, pr5_0, pr5_1, pr5_2, pr5_3, pr5_4, pr5_5, pr5_6, pr5_7, pr5_dist] <;>
    first
    | exact d02 | exact d13 | exact d24 | exact d03 | exact d14
    | (rw [dist_comm]; first | exact d02 | exact d13 | exact d24 | exact d03 | exact d14)

/-- **The edge `v 3 v 4` is minimal** at a minimizer (if standard): the reflection of `ps5_latBC`. -/
theorem ps5_latDA (h087 : Ineq.Entry0087) {m : ℕ} {v : ℕ → R3} {α β : ℝ} (h : P5NF m v α β)
    (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5)
    (hsd : ∀ n l, 2 ≤ l → l + 2 ≤ 5 → 3.01 < dist (v n) (v (n + l))) (hstd : dist (v 3) (v 4) ≤ 2 * h0) :
    dist (v 3) (v 4) = 2 := by
  have e : dist (pr5 v 1) (pr5 v 2) = dist (v 3) (v 4) := by rw [pr5_1, pr5_2, pr5_dist, dist_comm]
  have := ps5_latBC h087 h.refl (pr5_min h.mem hmin) (ps5_hsd_refl h.per hsd) (by rw [e]; exact hstd)
  rwa [e] at this

end Kepler

#print axioms Kepler.ps5_latCD
#print axioms Kepler.ps5_latDA
