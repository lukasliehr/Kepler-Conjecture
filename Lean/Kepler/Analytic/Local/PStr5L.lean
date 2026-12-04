import Kepler.Analytic.Local.PStr5B

/-!
# `P5str`: lateral motions in the quadrilateral (Section 7, Lemma `lateral motions` (1))

In the normal form with all diagonals `> 3.01`, the vertex `v 0` stays straight when `v 2` moves:

* `qd_conv`: a quadrilateral with positive corner determinants is strictly convex;
* **`ps5_moveC`**: moving `v 2` along a curve with `|u s| = |v 2|` (the edges at `u s` within their bounds) keeps the
  configuration in the system, and `τ` changes by the change of `τ_tri(v 2, v 1, v 3)` (the slice of the
  quadrilateral `v 1, …, v 4` along `v 1 v 3`);
* **`ps5_latBC`**: at a minimizer, a standard edge `v 1 v 2` is `2` (turn `v 2` about `ℝ v 3`, entry `4828966562`);
* **`ps5_latCD`**: at a minimizer, a standard edge `v 2 v 3` is `2` (turn `v 2` about `ℝ v 1`);
* `ps5_latDA`: a standard edge `v 3 v 4` is `2` (the reflection of `ps5_latBC`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

theorem qd_conv {a b c d : R3} (t0 : 0 < det3 a b c) (t1 : 0 < det3 b c d) (t2 : 0 < det3 c d a)
    (t3 : 0 < det3 d a b) : ConvPoly (qd a b c d) 4 := by
  refine pg_conv_of_pos (by norm_num) (qd_per a b c d) fun n hn l h1 h2 => ?_
  have e3 : ∀ x y z : R3, det3 x y z = det3 z x y := fun x y z => by simp only [det3]; ring
  have hl : l = 2 ∨ l = 3 := by omega
  interval_cases n <;> rcases hl with rfl | rfl
  · exact t0
  · show 0 < det3 a b d; rw [e3]; exact t3
  · exact t1
  · show 0 < det3 b c a; rw [e3]; exact t0
  · exact t2
  · show 0 < det3 c d b; rw [e3]; exact t1
  · exact t3
  · show 0 < det3 d a c; rw [e3]; exact t2

/-- `v` with the vertex `v 2` replaced by `y`. -/
def rep2 (v : ℕ → R3) (y : R3) : ℕ → R3 := fun n => if n % 5 = 2 then y else v n

theorem rep2_2 (v : ℕ → R3) (y : R3) : rep2 v y 2 = y := rfl
theorem rep2_ne {v : ℕ → R3} {y : R3} {n : ℕ} (h : n % 5 ≠ 2) : rep2 v y n = v n := if_neg h

theorem rep2_per (v : ℕ → R3) (y : R3) (hp : ∀ n, v (n + 5) = v n) (n : ℕ) : rep2 v y (n + 5) = rep2 v y n := by
  simp only [rep2, Nat.add_mod_right, hp]

theorem rep2_self {v : ℕ → R3} (hp : ∀ n, v (n + 5) = v n) (n : ℕ) : rep2 v (v 2) n = v n := by
  unfold rep2
  split_ifs with h
  · have hm := pg_rep_mod hp n 0
    simp only [add_zero, h] at hm
    exact hm.symm
  · rfl

theorem delP_rep2 (v : ℕ → R3) (y : R3) : delP (rep2 v y) 5 = qd (v 1) y (v 3) (v 4) := by
  funext n
  unfold delP rep2 qd
  have : n % (5 - 1) < 4 := Nat.mod_lt _ (by norm_num)
  rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with e | e | e | e <;>
    simp [show 5 - 1 = 4 from rfl, e]

theorem delP_qd (v : ℕ → R3) : delP v 5 = qd (v 1) (v 2) (v 3) (v 4) := by
  funext n
  unfold delP qd
  have : n % (5 - 1) < 4 := Nat.mod_lt _ (by norm_num)
  rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with e | e | e | e <;>
    simp [show 5 - 1 = 4 from rfl, e]

set_option maxHeartbeats 2000000 in
/-- **Moving the vertex `v 2`** with `v 0` straight. -/
theorem ps5_moveC {m : ℕ} {v : ℕ → R3} {α β : ℝ} (h : P5NF m v α β)
    (hsd : ∀ n l, 2 ≤ l → l + 2 ≤ 5 → 3.01 < dist (v n) (v (n + l)))
    {u : ℝ → R3} (hu : Continuous u) (hu0 : u 0 = v 2) (hun : ∀ s, ‖u s‖ = ‖v 2‖) {F : Filter ℝ}
    (hF : F ≤ 𝓝 0)
    (hE : ∀ᶠ s in F, (2 ≤ dist (v 1) (u s) ∧ dist (v 1) (u s) ≤ hiS m 1) ∧
      (2 ≤ dist (u s) (v 3) ∧ dist (u s) (v 3) ≤ hiS m 2)) :
    ∀ᶠ s in F, rep2 v (u s) ∈ PG 5 loP (hiS m) 3.01 ∧ 0 < det3 (v 1) (u s) (v 3) ∧
      tauD (rep2 v (u s)) 5 = tauD v 5 + (tauTri (sx (u s) (v 1) (v 3)) - tauTri (sx (v 2) (v 1) (v 3))) := by
  have hp := h.per
  set w : ℝ → ℕ → R3 := fun s => rep2 v (u s) with hwdef
  have hw0 : ∀ n, w 0 n = v n := fun n => by simp only [hwdef, hu0]; exact rep2_self hp n
  have hwc : ∀ n, Continuous fun s => w s n := by
    intro n
    by_cases hn : n % 5 = 2
    · simp only [hwdef, rep2, hn, if_true]; exact hu
    · simp only [hwdef, rep2, hn, if_false]; exact continuous_const
  have hwp : ∀ s n, w s (n + 5) = w s n := fun s n => rep2_per v _ hp n
  have hmem := ps5_ev_mem h hsd hw0 hwc hwp hF
    (fun n hn => Filter.Eventually.of_forall fun s => by
      interval_cases n
      · simp only [hwdef]; rw [rep2_ne (by norm_num)]; exact h.nrm 0
      · simp only [hwdef]; rw [rep2_ne (by norm_num)]; exact h.nrm 1
      · simp only [hwdef]; rw [rep2_2, hun]; exact h.nrm 2
      · simp only [hwdef]; rw [rep2_ne (by norm_num)]; exact h.nrm 3
      · simp only [hwdef]; rw [rep2_ne (by norm_num)]; exact h.nrm 4)
    (fun n hn => by
      filter_upwards [hE] with s hs
      interval_cases n
      · show 2 ≤ dist (rep2 v (u s) 0) (rep2 v (u s) 1) ∧ _
        rw [rep2_ne (by norm_num), rep2_ne (by norm_num)]; exact ⟨(h.edge 0).1, h.edge_hi 0⟩
      · show 2 ≤ dist (rep2 v (u s) 1) (rep2 v (u s) 2) ∧ _
        rw [rep2_ne (by norm_num), rep2_2]; exact hs.1
      · show 2 ≤ dist (rep2 v (u s) 2) (rep2 v (u s) 3) ∧ _
        rw [rep2_2, rep2_ne (by norm_num)]; exact hs.2
      · show 2 ≤ dist (rep2 v (u s) 3) (rep2 v (u s) 4) ∧ _
        rw [rep2_ne (by norm_num), rep2_ne (by norm_num)]; exact ⟨(h.edge 3).1, h.edge_hi 3⟩
      · show 2 ≤ dist (rep2 v (u s) 4) (rep2 v (u s) 5) ∧ _
        rw [rep2_ne (by norm_num), rep2_ne (by norm_num)]; exact ⟨(h.edge 4).1, h.edge_hi 4⟩)
    (Filter.Eventually.of_forall fun s => by
      show 0 ≤ det3 (rep2 v (u s) 4) (rep2 v (u s) 0) (rep2 v (u s) 1)
      rw [rep2_ne (by norm_num), rep2_ne (by norm_num), rep2_ne (by norm_num)]
      have := h.det 4 2 le_rfl (by norm_num)
      rwa [show (4 : ℕ) + 1 = 5 from rfl, show (4 : ℕ) + 2 = 6 from rfl, h.v5, h.v6] at this)
  -- the corner determinants of the moved quadrilateral stay positive
  have hdc : ∀ (x y : R3) (f : ℝ → R3), Continuous f → Continuous fun s => det3 x (f s) y := by
    intro x y f hf; unfold det3; fun_prop
  have hdc2 : ∀ (x y : R3) (f : ℝ → R3), Continuous f → Continuous fun s => det3 (f s) x y := by
    intro x y f hf; unfold det3; fun_prop
  have hdc3 : ∀ (x y : R3) (f : ℝ → R3), Continuous f → Continuous fun s => det3 x y (f s) := by
    intro x y f hf; unfold det3; fun_prop
  have D1 := q4_evF hF (hdc (v 1) (v 3) u hu) (by simp only [hu0]; exact h.d1)
  have D2 := q4_evF hF (hdc2 (v 3) (v 4) u hu) (by simp only [hu0]; exact h.d2)
  have D4 := q4_evF hF (hdc3 (v 4) (v 1) u hu) (by simp only [hu0]; exact h.dABC)
  filter_upwards [hmem, D1, D2, D4] with s hs d1 d2 d4
  refine ⟨hs, d1, ?_⟩
  have hws0 : rep2 v (u s) 0 = α • rep2 v (u s) 4 + β • rep2 v (u s) 1 := by
    rw [rep2_ne (by norm_num), rep2_ne (by norm_num), rep2_ne (by norm_num)]; exact h.str
  have hτw : tauD (rep2 v (u s)) 5 =
      tauD (delP (rep2 v (u s)) 5) 4 + ((rho ‖rep2 v (u s) 0‖ - 1) * π - Ineq.sol0) :=
    ps5_tau (hiS_le m) hs h.ha h.hb hws0
  have hτv := ps5_tau (hiS_le m) h.mem h.ha h.hb h.str
  rw [delP_rep2, rep2_ne (by norm_num)] at hτw
  rw [delP_qd] at hτv
  have hc' : ConvPoly (qd (v 1) (u s) (v 3) (v 4)) 4 := qd_conv d1 d2 h.dDAB d4
  have hc : ConvPoly (qd (v 1) (v 2) (v 3) (v 4)) 4 := qd_conv h.d1 h.d2 h.dDAB h.dABC
  rw [tauD_eq_tauP hc', q4_split hc', qd_0, qd_1, qd_2, qd_3] at hτw
  rw [tauD_eq_tauP hc, q4_split hc, qd_0, qd_1, qd_2, qd_3] at hτv
  rw [hτw, hτv]
  ring

theorem ps_sq_lt {a b : ℝ} (ha : 0 ≤ a) (h : a < b) : a ^ 2 < b ^ 2 := by nlinarith

set_option maxHeartbeats 1000000 in
/-- **The edge `v 1 v 2` is minimal** at a minimizer (if standard). -/
theorem ps5_latBC (h087 : Ineq.Entry0087) {m : ℕ} {v : ℕ → R3} {α β : ℝ} (h : P5NF m v α β)
    (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5)
    (hsd : ∀ n l, 2 ≤ l → l + 2 ≤ 5 → 3.01 < dist (v n) (v (n + l))) (hstd : dist (v 1) (v 2) ≤ 2 * h0) :
    dist (v 1) (v 2) = 2 := by
  by_contra hne
  have h12 : 2 < dist (v 1) (v 2) := lt_of_le_of_ne (h.edge 1).1 (Ne.symm hne)
  have a3 : v 3 ≠ 0 := fun h0' => by have := (h.nrm 3).1; rw [h0', norm_zero] at this; norm_num at this
  have hd : det3 (v 3) (v 2) (v 1) ≠ 0 := by
    have e : det3 (v 3) (v 2) (v 1) = -det3 (v 1) (v 2) (v 3) := by simp only [det3]; ring
    rw [e]; exact neg_ne_zero.mpr h.d1.ne'
  obtain ⟨u, hu, hu0, hun, hua, hub⟩ := q4_curve a3 hd
  have hF : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have E12 := q4_evF hF (f := fun s => dist (v 1) (u s)) (continuous_const.dist hu)
    (by simp only [hu0]; exact h12)
  have hmv := ps5_moveC h hsd hu hu0 hun hF (by
    filter_upwards [E12, hub] with s s1 s2
    refine ⟨⟨s1.le, ?_⟩, ?_⟩
    · rw [dist_comm]; exact le_trans s2.le (by rw [dist_comm]; exact h.edge_hi 1)
    · rw [hua s]; exact ⟨(h.edge 2).1, h.edge_hi 2⟩)
  obtain ⟨s, ⟨hs, hdet, hτ⟩, hs2, hs1⟩ := (hmv.and (hub.and E12)).exists
  have hle := hmin _ hs
  rw [hτ] at hle
  -- the triangle `v 2, v 1, v 3`: the edge `|v 2 - v 1|` decreases, `|v 2 - v 3|` is fixed
  have hlt : tauTri (sx (u s) (v 1) (v 3)) < tauTri (sx (v 2) (v 1) (v 3)) := by
    rw [q4_tauTri_cyc (u s) (v 1) (v 3), q4_tauTri_cyc (v 1) (v 3) (u s), tauTri_swap (v 3) (v 1) (u s),
      q4_tauTri_cyc (v 2) (v 1) (v 3), q4_tauTri_cyc (v 1) (v 3) (v 2), tauTri_swap (v 3) (v 1) (v 2)]
    have hD : 0 < (sx (v 3) (v 1) (u s)).delta := by
      have e : det3 (v 3) (v 1) (u s) = det3 (v 1) (u s) (v 3) := by simp only [det3]; ring
      rw [delta_eq, e]; positivity
    have hD' : 0 < (sx (v 3) (v 1) (v 2)).delta := by
      have e : det3 (v 3) (v 1) (v 2) = det3 (v 1) (v 2) (v 3) := by simp only [det3]; ring
      rw [delta_eq, e]; have := h.d1; positivity
    have hus3 : ‖u s - v 3‖ = ‖v 2 - v 3‖ := by rw [← dist_eq_norm, ← dist_eq_norm, hua s]
    simp only [SX.delta, sx, hun s, hus3] at hD hD' ⊢
    have h44 : ‖u s - v 1‖ ^ 2 < ‖v 2 - v 1‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm (u s), dist_comm (v 2)]
      exact ps_sq_lt dist_nonneg (by rw [dist_comm (v 1), dist_comm (v 1)]; exact hs2)
    have hb4 : 4 ≤ ‖u s - v 1‖ ^ 2 := q4_sq_ge4 (by rw [← dist_eq_norm, dist_comm]; linarith)
    have b4' : ‖v 2 - v 1‖ ^ 2 ≤ 6.3504 :=
      q4_sq_le_std (norm_nonneg _) (by rw [← dist_eq_norm, dist_comm]; exact hstd)
    have b5 : 4 ≤ ‖v 2 - v 3‖ ^ 2 ∧ ‖v 2 - v 3‖ ^ 2 ≤ 3.01 * 3.01 :=
      ⟨q4_sq_ge4 (by rw [← dist_eq_norm]; exact (h.edge 2).1),
        q4_sq_le301 (norm_nonneg _) (by rw [← dist_eq_norm]; exact (h.edge 2).2)⟩
    have b6 : 9 ≤ ‖v 1 - v 3‖ ^ 2 := q4_sq_ge9 (by rw [← dist_eq_norm]; linarith [h.diag 1])
    have b6' := q4_tri_sq (v 1) (v 3)
    exact q4_mono' h087 (norm_sq_box (h.nrm 3).1 (h.nrm 3).2) (norm_sq_box (h.nrm 1).1 (h.nrm 1).2)
      (norm_sq_box (h.nrm 2).1 (h.nrm 2).2) hb4 h44 b4' b5 b6 b6' hD hD'
  linarith

end Kepler

#print axioms Kepler.ps5_moveC
#print axioms Kepler.ps5_latBC
