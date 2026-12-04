import Kepler.Analytic.Local.PStr5E

/-!
# `P5str`: radial contraction of the straight vertex (Section 7, Lemma `radial contraction`)

* `rep0 v x`: `v` with the vertex `v 0` replaced by `x`; `ps5_tau_rep0`: if `x = a v 4 + b v 1` (`a, b > 0`), then
  `τ(rep0 v x) = τ(v 1, …, v 4) + (ρ(|x|) - 1) π - σ₀`.
* `ps_contract_dist`: `|(1 - s) S - B| ≤ |S - B|` for `0 ≤ s ≤ 0.1` (norms in `[2, 2.52]`, `|S - B| ≥ 2`).
* **`ps5_radial`**: at a minimizer in the normal form with all diagonals `> 3.01`, `|v 0| = 2` or an edge at `v 0` is
  `2`.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- `v` with the vertex `v 0` (and its periodic copies) replaced by `x`. -/
def rep0 (v : ℕ → R3) (x : R3) : ℕ → R3 := fun n => if n % 5 = 0 then x else v n

theorem rep0_0 (v : ℕ → R3) (x : R3) : rep0 v x 0 = x := rfl
theorem rep0_5 (v : ℕ → R3) (x : R3) : rep0 v x 5 = x := rfl
theorem rep0_ne {v : ℕ → R3} {x : R3} {n : ℕ} (h : n % 5 ≠ 0) : rep0 v x n = v n := if_neg h

theorem rep0_per (v : ℕ → R3) (x : R3) (hp : ∀ n, v (n + 5) = v n) (n : ℕ) : rep0 v x (n + 5) = rep0 v x n := by
  simp only [rep0, Nat.add_mod_right, hp]

theorem rep0_self {v : ℕ → R3} (hp : ∀ n, v (n + 5) = v n) (n : ℕ) : rep0 v (v 0) n = v n := by
  unfold rep0
  split_ifs with h
  · have hm := pg_rep_mod hp n 0
    simp only [add_zero, h] at hm
    exact hm.symm
  · rfl

theorem delP_rep0 (v : ℕ → R3) (x : R3) : delP (rep0 v x) 5 = delP v 5 := by
  funext n
  unfold delP
  apply rep0_ne
  have : n % (5 - 1) < 4 := Nat.mod_lt _ (by norm_num)
  omega

/-- `τ` after replacing the straight vertex. -/
theorem ps5_tau_rep0 {m : ℕ} {v : ℕ → R3} {x : R3} {a b : ℝ} (hw : rep0 v x ∈ PG 5 loP (hiS m) 3.01)
    (ha : 0 < a) (hb : 0 < b) (hx : x = a • v 4 + b • v 1) :
    tauD (rep0 v x) 5 = tauD (delP v 5) 4 + ((rho ‖x‖ - 1) * π - Ineq.sol0) := by
  have h := ps5_tau (hiS_le m) hw ha hb (by rw [rep0_0, rep0_ne (by norm_num), rep0_ne (by norm_num)]; exact hx)
  rwa [delP_rep0, rep0_0] at h

theorem ps_contract_dist {S B : R3} (nS : 2 ≤ ‖S‖ ∧ ‖S‖ ≤ 2 * h0) (nB : ‖B‖ ≤ 2 * h0) (hSB : 2 ≤ dist S B)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 0.1) : dist ((1 - s) • S) B ≤ dist S B := by
  have hh : h0 = 1.26 := rfl
  rw [hh] at nS nB
  have e1 : dist ((1 - s) • S) B ^ 2 = (1 - s) ^ 2 * ‖S‖ ^ 2 - 2 * (1 - s) * ⟪S, B⟫ + ‖B‖ ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, norm_smul, real_inner_smul_left, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have e2 : dist S B ^ 2 = ‖S‖ ^ 2 - 2 * ⟪S, B⟫ + ‖B‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have hS6 : ‖S‖ ^ 2 ≤ 6.3504 := by nlinarith [nS.1]
  have hB6 : ‖B‖ ^ 2 ≤ 6.3504 := by nlinarith [norm_nonneg B]
  have hSB4 : 4 ≤ dist S B ^ 2 := by nlinarith
  have hS4 : 4 ≤ ‖S‖ ^ 2 := by nlinarith [nS.1]
  -- the difference is `s (s |S|² - (|S|² + |S - B|² - |B|²)) ≤ 0`
  have hd : dist ((1 - s) • S) B ^ 2 ≤ dist S B ^ 2 := by
    have : dist ((1 - s) • S) B ^ 2 - dist S B ^ 2 = s * (s * ‖S‖ ^ 2 - (‖S‖ ^ 2 + dist S B ^ 2 - ‖B‖ ^ 2)) := by
      rw [e1, e2]; ring
    have h1 : s * ‖S‖ ^ 2 - (‖S‖ ^ 2 + dist S B ^ 2 - ‖B‖ ^ 2) ≤ 0 := by nlinarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hs0 h1]
  have h0' := dist_nonneg (x := (1 - s) • S) (y := B)
  have h1' := dist_nonneg (x := S) (y := B)
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **Radial contraction of the straight vertex** at a minimizer. -/
theorem ps5_radial {m : ℕ} {v : ℕ → R3} {α β : ℝ} (h : P5NF m v α β)
    (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5)
    (hsd : ∀ n l, 2 ≤ l → l + 2 ≤ 5 → 3.01 < dist (v n) (v (n + l))) :
    ‖v 0‖ = 2 ∨ dist (v 4) (v 0) = 2 ∨ dist (v 0) (v 1) = 2 := by
  by_contra hne
  push Not at hne
  obtain ⟨n0, n40, n01⟩ := hne
  have hp := h.per
  have hN0 : 2 < ‖v 0‖ := lt_of_le_of_ne (h.nrm 0).1 (Ne.symm n0)
  have hE4 : 2 < dist (v 4) (v 0) := lt_of_le_of_ne h.e40.1 (Ne.symm n40)
  have hE0 : 2 < dist (v 0) (v 1) := lt_of_le_of_ne (h.edge 0).1 (Ne.symm n01)
  set w : ℝ → ℕ → R3 := fun s => rep0 v ((1 - s) • v 0) with hwdef
  have hw0 : ∀ n, w 0 n = v n := fun n => by simp only [hwdef, sub_zero, one_smul]; exact rep0_self hp n
  have hu : Continuous fun s : ℝ => (1 - s) • v 0 := (continuous_const.sub continuous_id).smul continuous_const
  have hwc : ∀ n, Continuous fun s => w s n := by
    intro n
    by_cases hn : n % 5 = 0
    · simp only [hwdef, rep0, hn, if_true]; exact hu
    · simp only [hwdef, rep0, hn, if_false]; exact continuous_const
  have hwp : ∀ s n, w s (n + 5) = w s n := fun s n => rep0_per v _ hp n
  have F := (𝓝[>] (0 : ℝ))
  have hF : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have Es : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s ≤ 0.1 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 0.1 by norm_num)] with s hs
    exact ⟨hs.1, hs.2.le⟩
  have EN0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 < ‖(1 - s) • v 0‖ :=
    q4_evF hF (f := fun s => ‖(1 - s) • v 0‖) hu.norm (by simp only [sub_zero, one_smul]; exact hN0)
  have EE0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 < dist ((1 - s) • v 0) (v 1) :=
    q4_evF hF (f := fun s => dist ((1 - s) • v 0) (v 1)) (hu.dist continuous_const)
      (by simp only [sub_zero, one_smul]; exact hE0)
  have EE4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 < dist (v 4) ((1 - s) • v 0) :=
    q4_evF hF (f := fun s => dist (v 4) ((1 - s) • v 0)) (continuous_const.dist hu)
      (by simp only [sub_zero, one_smul]; exact hE4)
  have hmem := ps5_ev_mem h hsd hw0 hwc hwp hF
    (fun n hn => by
      filter_upwards [Es, EN0] with s hs hs0
      interval_cases n
      · show 2 ≤ ‖(1 - s) • v 0‖ ∧ ‖(1 - s) • v 0‖ ≤ 2 * h0
        refine ⟨hs0.le, ?_⟩
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.2])]
        nlinarith [(h.nrm 0).2, norm_nonneg (v 0), hs.1]
      all_goals (simp only [hwdef]; rw [rep0_ne (by norm_num)]; exact h.nrm _))
    (fun n hn => by
      filter_upwards [Es, EE0, EE4] with s hs hs0 hs4
      interval_cases n
      · show 2 ≤ dist ((1 - s) • v 0) (rep0 v ((1 - s) • v 0) 1) ∧
          dist ((1 - s) • v 0) (rep0 v ((1 - s) • v 0) 1) ≤ hiS m 0
        rw [rep0_ne (by norm_num)]
        exact ⟨hs0.le, le_trans (ps_contract_dist (h.nrm 0) (h.nrm 1).2 (h.edge 0).1 hs.1.le hs.2)
          (h.edge_hi 0)⟩
      · show 2 ≤ dist (rep0 v ((1 - s) • v 0) 1) (rep0 v ((1 - s) • v 0) 2) ∧ _
        rw [rep0_ne (by norm_num), rep0_ne (by norm_num)]; exact ⟨(h.edge 1).1, h.edge_hi 1⟩
      · show 2 ≤ dist (rep0 v ((1 - s) • v 0) 2) (rep0 v ((1 - s) • v 0) 3) ∧ _
        rw [rep0_ne (by norm_num), rep0_ne (by norm_num)]; exact ⟨(h.edge 2).1, h.edge_hi 2⟩
      · show 2 ≤ dist (rep0 v ((1 - s) • v 0) 3) (rep0 v ((1 - s) • v 0) 4) ∧ _
        rw [rep0_ne (by norm_num), rep0_ne (by norm_num)]; exact ⟨(h.edge 3).1, h.edge_hi 3⟩
      · show 2 ≤ dist (rep0 v ((1 - s) • v 0) 4) (rep0 v ((1 - s) • v 0) 5) ∧
          dist (rep0 v ((1 - s) • v 0) 4) (rep0 v ((1 - s) • v 0) 5) ≤ hiS m 4
        rw [rep0_ne (by norm_num), rep0_5]
        refine ⟨hs4.le, le_trans ?_ h.e40_hi⟩
        rw [dist_comm, dist_comm (v 4)]
        exact ps_contract_dist (h.nrm 0) (h.nrm 4).2 (by rw [dist_comm]; exact h.e40.1) hs.1.le hs.2)
    (Filter.Eventually.of_forall fun s => by
      show 0 ≤ det3 (rep0 v ((1 - s) • v 0) 4) (rep0 v ((1 - s) • v 0) 0) (rep0 v ((1 - s) • v 0) 1)
      rw [rep0_ne (by norm_num), rep0_0, rep0_ne (by norm_num), h.str]
      have : det3 (v 4) ((1 - s) • (α • v 4 + β • v 1)) (v 1) = 0 := by
        simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this])
  obtain ⟨s, hs, hsm⟩ := (Es.and hmem).exists
  have hx : (1 - s) • v 0 = ((1 - s) * α) • v 4 + ((1 - s) * β) • v 1 := by rw [h.str]; module
  have ht := ps5_tau_rep0 hsm (mul_pos (by linarith [hs.2]) h.ha) (mul_pos (by linarith [hs.2]) h.hb) hx
  have hτv := ps5_tau (hiS_le m) h.mem h.ha h.hb h.str
  have hle := hmin _ hsm
  rw [ht, hτv] at hle
  -- `ρ` is strictly increasing and `|(1 - s) v 0| < |v 0|`
  have hn : ‖(1 - s) • v 0‖ = (1 - s) * ‖v 0‖ := by rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.2])]
  have hρ : rho ‖(1 - s) • v 0‖ < rho ‖v 0‖ := by
    unfold rho
    rw [hn]
    have hs0 : 0 < Ineq.sol0 := by linarith [sol0_bounds.1]
    have hc : 0 < Ineq.sol0 / π * (1 / (2 * h0 - 2)) := by
      have : (0 : ℝ) < 2 * h0 - 2 := by rw [show h0 = 1.26 from rfl]; norm_num
      positivity
    have e : ∀ y : ℝ, Ineq.sol0 / π * ((y - 2) / (2 * h0 - 2)) = Ineq.sol0 / π * (1 / (2 * h0 - 2)) * (y - 2) :=
      fun y => by ring
    rw [e, e]
    have : (1 - s) * ‖v 0‖ < ‖v 0‖ := by nlinarith [hs.1, (h.nrm 0).1]
    nlinarith
  nlinarith [Real.pi_pos]

end Kepler

#print axioms Kepler.ps5_radial
