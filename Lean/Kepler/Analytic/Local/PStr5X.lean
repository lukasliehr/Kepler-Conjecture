import Kepler.Analytic.Local.PStr5P
import Kepler.Analytic.Local.P5eRot

/-!
# `P5str`: the ear rotation for the distinguished edge `v 1 v 2` (Section 7, "684")

In the normal form with all diagonals `> 3.01`, the edges at `v 0` and the edges `v 2 v 3`, `v 3 v 4` standard: turn
the ear `v 2, v 3` rigidly about the axis `ℝ v 4` (`rvRot`) in the sense that shortens `|v 1 - v 2|`. The vertex
`v 0` stays straight; in the slice of the quadrilateral `v 1, …, v 4` along `v 2 v 4` the triangle `v 3, v 2, v 4`
moves rigidly and `τ_tri(v 1, v 2, v 4)` decreases by "684" (`lat134_mono_pr`, entry `6843920790`; the projected
edges `v 4 v 1`, `v 4 v 2` lie in `[2.38, √15.53]` by `q4_latPr_diag` and `ps_latPr15`).

**`ps5_earBC`**: at a minimizer, `|v 1 - v 2| = 2`.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- `v` with the vertices `v 2`, `v 3` replaced by `y`, `z`. -/
def rep23 (v : ℕ → R3) (y z : R3) : ℕ → R3 := fun n => if n % 5 = 2 then y else if n % 5 = 3 then z else v n

theorem rep23_2 (v : ℕ → R3) (y z : R3) : rep23 v y z 2 = y := rfl
theorem rep23_3 (v : ℕ → R3) (y z : R3) : rep23 v y z 3 = z := rfl
theorem rep23_ne {v : ℕ → R3} {y z : R3} {n : ℕ} (h2 : n % 5 ≠ 2) (h3 : n % 5 ≠ 3) : rep23 v y z n = v n := by
  unfold rep23; rw [if_neg h2, if_neg h3]

theorem rep23_per (v : ℕ → R3) (y z : R3) (hp : ∀ n, v (n + 5) = v n) (n : ℕ) :
    rep23 v y z (n + 5) = rep23 v y z n := by
  simp only [rep23, Nat.add_mod_right, hp]

theorem rep23_self {v : ℕ → R3} (hp : ∀ n, v (n + 5) = v n) (n : ℕ) : rep23 v (v 2) (v 3) n = v n := by
  have hm := pg_rep_mod hp n 0
  simp only [add_zero] at hm
  unfold rep23
  split_ifs with h2 h3
  · rw [hm, h2]
  · rw [hm, h3]
  · rfl

theorem delP_rep23 (v : ℕ → R3) (y z : R3) : delP (rep23 v y z) 5 = qd (v 1) y z (v 4) := by
  funext n
  unfold delP rep23 qd
  have : n % (5 - 1) < 4 := Nat.mod_lt _ (by norm_num)
  rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with e | e | e | e <;>
    simp [show 5 - 1 = 4 from rfl, e]

set_option maxHeartbeats 4000000 in
/-- **The ear rotation for the edge `v 1 v 2`**: at a minimizer, `|v 1 - v 2| = 2`. -/
theorem ps5_earBC (h134 : Ineq.Entry0134) {m : ℕ} {v : ℕ → R3} {α β : ℝ} (h : P5NF m v α β)
    (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5)
    (hsd : ∀ n l, 2 ≤ l → l + 2 ≤ 5 → 3.01 < dist (v n) (v (n + l)))
    (hS4 : dist (v 4) (v 0) ≤ 2 * h0) (hS0 : dist (v 0) (v 1) ≤ 2 * h0) (h23 : dist (v 2) (v 3) ≤ 2 * h0)
    (h34 : dist (v 3) (v 4) ≤ 2 * h0) : dist (v 1) (v 2) = 2 := by
  by_contra hne
  have hp := h.per
  have h12 : 2 < dist (v 1) (v 2) := lt_of_le_of_ne (h.edge 1).1 (Ne.symm hne)
  have a4 : v 4 ≠ 0 := fun h0' => by have := (h.nrm 4).1; rw [h0', norm_zero] at this; norm_num at this
  have hσ : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have hσd : 0 < (-1) * det3 (v 4) (v 2) (v 1) := by
    have e : det3 (v 4) (v 2) (v 1) = -det3 (v 4) (v 1) (v 2) := by simp only [det3]; ring
    rw [e]; linarith [h.dABC]
  set R : ℝ → R3 → R3 := fun s x => rvRot (v 4) (-1) s x with hR
  have E1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), dist (R s (v 2)) (v 1) < dist (v 2) (v 1) := rv_dir a4 hσ hσd
  have hF : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hRc : ∀ x, Continuous fun s => R s x := fun x => rv_cont _ _ _
  have hR0 : ∀ x, R 0 x = x := fun x => rv_zero _ _ _
  have nR : ∀ s x, ‖R s x‖ = ‖x‖ := fun s x => rv_norm a4 hσ s x
  have dR : ∀ s x y, dist (R s x) (R s y) = dist x y := fun s x y => rv_dist a4 hσ s x y
  have dRa : ∀ s x, dist (v 4) (R s x) = dist (v 4) x := fun s x => rv_dist_axis a4 hσ s x
  set w : ℝ → ℕ → R3 := fun s => rep23 v (R s (v 2)) (R s (v 3)) with hwdef
  have hw0 : ∀ n, w 0 n = v n := fun n => by simp only [hwdef, hR0]; exact rep23_self hp n
  have hwc : ∀ n, Continuous fun s => w s n := by
    intro n
    by_cases h2 : n % 5 = 2
    · simp only [hwdef, rep23, h2, if_true]; exact hRc _
    by_cases h3 : n % 5 = 3
    · simp only [hwdef, rep23, h2, h3, if_true, if_false]; exact hRc _
    · simp only [hwdef, rep23, h2, h3, if_false]; exact continuous_const
  have hwp : ∀ s n, w s (n + 5) = w s n := fun s n => rep23_per v _ _ hp n
  have E2 := q4_evF hF (f := fun s => dist (v 1) (R s (v 2))) (continuous_const.dist (hRc _))
    (by simp only [hR0]; exact h12)
  have hmem := ps5_ev_mem h hsd hw0 hwc hwp hF
    (fun n hn => Filter.Eventually.of_forall fun s => by
      interval_cases n
      · show 2 ≤ ‖rep23 v (R s (v 2)) (R s (v 3)) 0‖ ∧ _
        rw [rep23_ne (by norm_num) (by norm_num)]; exact h.nrm 0
      · show 2 ≤ ‖rep23 v (R s (v 2)) (R s (v 3)) 1‖ ∧ _
        rw [rep23_ne (by norm_num) (by norm_num)]; exact h.nrm 1
      · show 2 ≤ ‖rep23 v (R s (v 2)) (R s (v 3)) 2‖ ∧ ‖rep23 v (R s (v 2)) (R s (v 3)) 2‖ ≤ 2 * h0
        rw [rep23_2, nR]; exact h.nrm 2
      · show 2 ≤ ‖rep23 v (R s (v 2)) (R s (v 3)) 3‖ ∧ ‖rep23 v (R s (v 2)) (R s (v 3)) 3‖ ≤ 2 * h0
        rw [rep23_3, nR]; exact h.nrm 3
      · show 2 ≤ ‖rep23 v (R s (v 2)) (R s (v 3)) 4‖ ∧ _
        rw [rep23_ne (by norm_num) (by norm_num)]; exact h.nrm 4)
    (fun n hn => by
      filter_upwards [E1, E2] with s s1 s2
      interval_cases n
      · show 2 ≤ dist (rep23 v (R s (v 2)) (R s (v 3)) 0) (rep23 v (R s (v 2)) (R s (v 3)) 1) ∧ _
        rw [rep23_ne (by norm_num) (by norm_num), rep23_ne (by norm_num) (by norm_num)]
        exact ⟨(h.edge 0).1, h.edge_hi 0⟩
      · show 2 ≤ dist (rep23 v (R s (v 2)) (R s (v 3)) 1) (rep23 v (R s (v 2)) (R s (v 3)) 2) ∧
          dist (rep23 v (R s (v 2)) (R s (v 3)) 1) (rep23 v (R s (v 2)) (R s (v 3)) 2) ≤ hiS m 1
        rw [rep23_ne (by norm_num) (by norm_num), rep23_2]
        refine ⟨s2.le, ?_⟩
        rw [dist_comm]; exact le_trans s1.le (by rw [dist_comm]; exact h.edge_hi 1)
      · show 2 ≤ dist (rep23 v (R s (v 2)) (R s (v 3)) 2) (rep23 v (R s (v 2)) (R s (v 3)) 3) ∧
          dist (rep23 v (R s (v 2)) (R s (v 3)) 2) (rep23 v (R s (v 2)) (R s (v 3)) 3) ≤ hiS m 2
        rw [rep23_2, rep23_3, dR]; exact ⟨(h.edge 2).1, h.edge_hi 2⟩
      · show 2 ≤ dist (rep23 v (R s (v 2)) (R s (v 3)) 3) (rep23 v (R s (v 2)) (R s (v 3)) 4) ∧
          dist (rep23 v (R s (v 2)) (R s (v 3)) 3) (rep23 v (R s (v 2)) (R s (v 3)) 4) ≤ hiS m 3
        rw [rep23_3, rep23_ne (by norm_num) (by norm_num), dist_comm, dRa, dist_comm]
        exact ⟨(h.edge 3).1, h.edge_hi 3⟩
      · show 2 ≤ dist (rep23 v (R s (v 2)) (R s (v 3)) 4) (rep23 v (R s (v 2)) (R s (v 3)) 5) ∧ _
        rw [rep23_ne (by norm_num) (by norm_num), rep23_ne (by norm_num) (by norm_num)]
        exact ⟨(h.edge 4).1, h.edge_hi 4⟩)
    (Filter.Eventually.of_forall fun s => by
      show 0 ≤ det3 (rep23 v (R s (v 2)) (R s (v 3)) 4) (rep23 v (R s (v 2)) (R s (v 3)) 0)
        (rep23 v (R s (v 2)) (R s (v 3)) 1)
      rw [rep23_ne (by norm_num) (by norm_num), rep23_ne (by norm_num) (by norm_num),
        rep23_ne (by norm_num) (by norm_num)]
      have := h.det 4 2 le_rfl (by norm_num)
      rwa [show (4 : ℕ) + 1 = 5 from rfl, show (4 : ℕ) + 2 = 6 from rfl, h.v5, h.v6] at this)
  -- the corner determinants of the moved quadrilateral
  have hdc : Continuous (fun p : R3 × R3 × R3 => det3 p.1 p.2.1 p.2.2) := by unfold det3; fun_prop
  have cont3 : ∀ f g k : ℝ → R3, Continuous f → Continuous g → Continuous k →
      Continuous fun s => det3 (f s) (g s) (k s) := fun f g k hf hg hk =>
    hdc.comp (hf.prodMk (hg.prodMk hk))
  have D1 := q4_evF hF (cont3 _ _ _ continuous_const (hRc (v 2)) (hRc (v 3)))
    (by simp only [hR0]; exact h.d1)
  have D2 := q4_evF hF (cont3 _ _ _ (hRc (v 2)) (hRc (v 3)) continuous_const)
    (by simp only [hR0]; exact h.d2)
  have D3 := q4_evF hF (cont3 _ _ _ (hRc (v 3)) continuous_const continuous_const)
    (by simp only [hR0]; exact h.dDAB)
  have D4 := q4_evF hF (cont3 _ _ _ continuous_const continuous_const (hRc (v 2)))
    (by simp only [hR0]; exact h.dABC)
  obtain ⟨s, ⟨hs, d1, d2, d3, d4⟩, s1, s2⟩ := ((hmem.and (D1.and (D2.and (D3.and D4)))).and (E1.and E2)).exists
  -- `τ` of both configurations
  have hws0 : rep23 v (R s (v 2)) (R s (v 3)) 0 =
      α • rep23 v (R s (v 2)) (R s (v 3)) 4 + β • rep23 v (R s (v 2)) (R s (v 3)) 1 := by
    rw [rep23_ne (by norm_num) (by norm_num), rep23_ne (by norm_num) (by norm_num),
      rep23_ne (by norm_num) (by norm_num)]; exact h.str
  have hτw : tauD (rep23 v (R s (v 2)) (R s (v 3))) 5 = tauD (delP (rep23 v (R s (v 2)) (R s (v 3))) 5) 4 +
      ((rho ‖rep23 v (R s (v 2)) (R s (v 3)) 0‖ - 1) * π - Ineq.sol0) :=
    ps5_tau (hiS_le m) hs h.ha h.hb hws0
  have hτv := ps5_tau (hiS_le m) h.mem h.ha h.hb h.str
  rw [delP_rep23, rep23_ne (by norm_num) (by norm_num)] at hτw
  rw [delP_qd] at hτv
  have hc' : ConvPoly (qd (v 1) (R s (v 2)) (R s (v 3)) (v 4)) 4 := qd_conv d1 d2 d3 d4
  have hc : ConvPoly (qd (v 1) (v 2) (v 3) (v 4)) 4 := qd_conv h.d1 h.d2 h.dDAB h.dABC
  rw [tauD_eq_tauP hc', q4_split13 hc', qd_0, qd_1, qd_2, qd_3] at hτw
  rw [tauD_eq_tauP hc, q4_split13 hc, qd_0, qd_1, qd_2, qd_3] at hτv
  -- the rigid triangle
  have eT : sx (R s (v 3)) (R s (v 2)) (v 4) = sx (v 3) (v 2) (v 4) := by
    have e1 : ‖v 4 - R s (v 2)‖ = ‖v 4 - v 2‖ := by rw [← dist_eq_norm, ← dist_eq_norm, dRa]
    have e2 : ‖v 4 - R s (v 3)‖ = ‖v 4 - v 3‖ := by rw [← dist_eq_norm, ← dist_eq_norm, dRa]
    have e3 : ‖R s (v 2) - R s (v 3)‖ = ‖v 2 - v 3‖ := by rw [← dist_eq_norm, ← dist_eq_norm, dR]
    simp only [sx, nR, e1, e2, e3]
  rw [eT] at hτw
  -- the triangle `v 4, v 2, v 1`: "684"
  set u := R s (v 2) with hu
  have hlt : tauTri (sx (v 1) u (v 4)) < tauTri (sx (v 1) (v 2) (v 4)) := by
    rw [q4_tauTri_cyc (v 1) u (v 4), q4_tauTri_cyc u (v 4) (v 1), tauTri_swap (v 4) u (v 1),
      q4_tauTri_cyc (v 1) (v 2) (v 4), q4_tauTri_cyc (v 2) (v 4) (v 1), tauTri_swap (v 4) (v 2) (v 1)]
    have hD : 0 < (sx (v 4) u (v 1)).delta := by
      rw [delta_eq, det3_swap23, neg_sq]; have := d4.ne'; positivity
    have hD' : 0 < (sx (v 4) (v 2) (v 1)).delta := by
      rw [delta_eq, det3_swap23, neg_sq]; have := h.dABC.ne'; positivity
    have nu : ‖u‖ = ‖v 2‖ := nR s (v 2)
    have hu4 : ‖u - v 4‖ = ‖v 2 - v 4‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm, dist_comm (v 2)]; exact dRa s (v 2)
    simp only [SX.delta, sx, nu, hu4] at hD hD' ⊢
    have h44 : ‖v 1 - u‖ ^ 2 < ‖v 1 - v 2‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm (v 1), dist_comm (v 1)]
      exact ps_sq_lt dist_nonneg s1
    have hb4 : 4 ≤ ‖v 1 - u‖ ^ 2 := q4_sq_ge4 (by rw [← dist_eq_norm]; linarith)
    have b4' : ‖v 1 - v 2‖ ^ 2 ≤ 3.01 * 3.01 :=
      q4_sq_le301 (norm_nonneg _) (by rw [← dist_eq_norm]; exact (h.edge 1).2)
    have l5 : 2.38 * 2.38 ≤ latPr (‖v 4‖ ^ 2) (‖v 1‖ ^ 2) (‖v 1 - v 4‖ ^ 2) ∧
        latPr (‖v 4‖ ^ 2) (‖v 1‖ ^ 2) (‖v 1 - v 4‖ ^ 2) ≤ 15.53 := by
      refine ⟨q4_latPr_diag (norm_sq_box (h.nrm 4).1 (h.nrm 4).2) (norm_sq_box (h.nrm 1).1 (h.nrm 1).2)
        (q4_sq_ge9 (by rw [← dist_eq_norm]; linarith [h.diag3 1])), ?_⟩
      rw [norm_sub_rev]
      exact ps_latPr15 (h.nrm 4) (h.nrm 0) (h.nrm 1) hS4 hS0
    have l6 : 2.38 * 2.38 ≤ latPr (‖v 4‖ ^ 2) (‖v 2‖ ^ 2) (‖v 2 - v 4‖ ^ 2) ∧
        latPr (‖v 4‖ ^ 2) (‖v 2‖ ^ 2) (‖v 2 - v 4‖ ^ 2) ≤ 15.53 := by
      refine ⟨q4_latPr_diag (norm_sq_box (h.nrm 4).1 (h.nrm 4).2) (norm_sq_box (h.nrm 2).1 (h.nrm 2).2)
        (q4_sq_ge9 (by rw [← dist_eq_norm]; linarith [h.diag 2])), ?_⟩
      rw [norm_sub_rev]
      exact ps_latPr15 (h.nrm 4) (h.nrm 3) (h.nrm 2) (by rw [dist_comm]; exact h34) (by rw [dist_comm]; exact h23)
    exact lat134_mono_pr h134 (norm_sq_box (h.nrm 4).1 (h.nrm 4).2) (norm_sq_box (h.nrm 2).1 (h.nrm 2).2)
      (norm_sq_box (h.nrm 1).1 (h.nrm 1).2) hb4 h44 b4' l5 l6 hD hD'
  have hle := hmin _ hs
  rw [hτw, hτv] at hle
  linarith

end Kepler

#print axioms Kepler.ps5_earBC
