import Kepler.Analytic.Local.PStr5F

/-!
# `P5str`: moving the straight vertex in its plane (Section 7, Lemma `straight vertices`)

* **`ps5_moveS`**: at a minimizer (all diagonals `> 3.01`, `|v 0| > 2`), no direction `d = a v 4 + b v 1` with
  `⟨v 0, d⟩ < 0` keeps the two edges at `v 0` within their bounds (`v 0 + s d` stays straight and `τ` decreases with
  `|v 0|`).
* **`ps5_rotA`**: if `|v 4 - v 0| = 2` and `|v 0| > 2`, then `|v 0 - v 1| = 2` (move `v 0` orthogonally to
  `v 0 - v 4` in the plane `0, v 4, v 1`: `|v 0|` decreases, `|v 0 - v 4|` increases only to second order and
  `|v 0 - v 1|` decreases, since `α + β > 1`); `ps5_rotB`: the reflection.
* **`ps5_Sterm`**: at a minimizer with all diagonals `> 3.01`: `|v 0| = 2`, or both edges at `v 0` are `2`.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

set_option maxHeartbeats 2000000 in
/-- **Moving the straight vertex** in its plane decreases `τ` unless an edge at `v 0` blocks. -/
theorem ps5_moveS {m : ℕ} {v : ℕ → R3} {α β : ℝ} (h : P5NF m v α β)
    (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5)
    (hsd : ∀ n l, 2 ≤ l → l + 2 ≤ 5 → 3.01 < dist (v n) (v (n + l))) (hN : 2 < ‖v 0‖) {a b : ℝ}
    (hd : ⟪v 0, a • v 4 + b • v 1⟫ < 0)
    (hE : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (2 ≤ dist (v 4) (v 0 + s • (a • v 4 + b • v 1)) ∧ dist (v 4) (v 0 + s • (a • v 4 + b • v 1)) ≤ hiS m 4) ∧
      (2 ≤ dist (v 0 + s • (a • v 4 + b • v 1)) (v 1) ∧ dist (v 0 + s • (a • v 4 + b • v 1)) (v 1) ≤ hiS m 0)) :
    False := by
  have hp := h.per
  set d := a • v 4 + b • v 1 with hddef
  have hF : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hu : Continuous fun s : ℝ => v 0 + s • d := continuous_const.add (continuous_id.smul continuous_const)
  set w : ℝ → ℕ → R3 := fun s => rep0 v (v 0 + s • d) with hwdef
  have hw0 : ∀ n, w 0 n = v n := fun n => by simp only [hwdef, zero_smul, add_zero]; exact rep0_self hp n
  have hwc : ∀ n, Continuous fun s => w s n := by
    intro n
    by_cases hn : n % 5 = 0
    · simp only [hwdef, rep0, hn, if_true]; exact hu
    · simp only [hwdef, rep0, hn, if_false]; exact continuous_const
  have hwp : ∀ s n, w s (n + 5) = w s n := fun s n => rep0_per v _ hp n
  -- the norm decreases
  have hnsq : ∀ s : ℝ, ‖v 0 + s • d‖ ^ 2 = ‖v 0‖ ^ 2 + s * (2 * ⟪v 0, d⟫ + s * ‖d‖ ^ 2) := fun s => by
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have Edec : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ 2 * ⟪v 0, d⟫ + s * ‖d‖ ^ 2 < 0 := by
    have hc : Continuous fun s : ℝ => 2 * ⟪v 0, d⟫ + s * ‖d‖ ^ 2 := by fun_prop
    filter_upwards [self_mem_nhdsWithin, q4_evF' (c := 0) hF hc (by simp only [zero_mul, add_zero]; linarith)]
      with s hs1 hs2
    exact ⟨hs1, hs2⟩
  have EN : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 < ‖v 0 + s • d‖ :=
    q4_evF hF (f := fun s => ‖v 0 + s • d‖) hu.norm (by simp only [zero_smul, add_zero]; exact hN)
  have Ecoef : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < α + s * a ∧ 0 < β + s * b := by
    have c1 : Continuous fun s : ℝ => α + s * a := by fun_prop
    have c2 : Continuous fun s : ℝ => β + s * b := by fun_prop
    filter_upwards [q4_evF hF c1 (by simp only [zero_mul, add_zero]; exact h.ha),
      q4_evF hF c2 (by simp only [zero_mul, add_zero]; exact h.hb)] with s h1 h2
    exact ⟨h1, h2⟩
  have hS : ∀ s : ℝ, v 0 + s • d = (α + s * a) • v 4 + (β + s * b) • v 1 := fun s => by
    rw [hddef, h.str]; module
  have hlt : ∀ s, 0 < s ∧ 2 * ⟪v 0, d⟫ + s * ‖d‖ ^ 2 < 0 → ‖v 0 + s • d‖ < ‖v 0‖ := by
    intro s hs
    have e := hnsq s
    have : ‖v 0 + s • d‖ ^ 2 < ‖v 0‖ ^ 2 := by rw [e]; nlinarith [mul_neg_of_pos_of_neg hs.1 hs.2]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this
  have hmem := ps5_ev_mem h hsd hw0 hwc hwp hF
    (fun n hn => by
      filter_upwards [Edec, EN] with s hs hs0
      interval_cases n
      · show 2 ≤ ‖v 0 + s • d‖ ∧ ‖v 0 + s • d‖ ≤ 2 * h0
        exact ⟨hs0.le, le_trans (hlt s hs).le (h.nrm 0).2⟩
      all_goals (simp only [hwdef]; rw [rep0_ne (by norm_num)]; exact h.nrm _))
    (fun n hn => by
      filter_upwards [hE] with s hs
      interval_cases n
      · show 2 ≤ dist (v 0 + s • d) (rep0 v (v 0 + s • d) 1) ∧ _
        rw [rep0_ne (by norm_num)]; exact hs.2
      · show 2 ≤ dist (rep0 v (v 0 + s • d) 1) (rep0 v (v 0 + s • d) 2) ∧ _
        rw [rep0_ne (by norm_num), rep0_ne (by norm_num)]; exact ⟨(h.edge 1).1, h.edge_hi 1⟩
      · show 2 ≤ dist (rep0 v (v 0 + s • d) 2) (rep0 v (v 0 + s • d) 3) ∧ _
        rw [rep0_ne (by norm_num), rep0_ne (by norm_num)]; exact ⟨(h.edge 2).1, h.edge_hi 2⟩
      · show 2 ≤ dist (rep0 v (v 0 + s • d) 3) (rep0 v (v 0 + s • d) 4) ∧ _
        rw [rep0_ne (by norm_num), rep0_ne (by norm_num)]; exact ⟨(h.edge 3).1, h.edge_hi 3⟩
      · show 2 ≤ dist (rep0 v (v 0 + s • d) 4) (rep0 v (v 0 + s • d) 5) ∧ _
        rw [rep0_ne (by norm_num), rep0_5]; exact hs.1)
    (Filter.Eventually.of_forall fun s => by
      show 0 ≤ det3 (rep0 v (v 0 + s • d) 4) (rep0 v (v 0 + s • d) 0) (rep0 v (v 0 + s • d) 1)
      rw [rep0_ne (by norm_num), rep0_0, rep0_ne (by norm_num), hS s]
      have : det3 (v 4) ((α + s * a) • v 4 + (β + s * b) • v 1) (v 1) = 0 := by
        simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this])
  obtain ⟨s, ⟨hs, hsm⟩, hc⟩ := ((Edec.and hmem).and Ecoef).exists
  have ht := ps5_tau_rep0 hsm hc.1 hc.2 (hS s)
  have hτv := ps5_tau (hiS_le m) h.mem h.ha h.hb h.str
  have hle := hmin _ hsm
  rw [ht, hτv] at hle
  have hρ : rho ‖v 0 + s • d‖ < rho ‖v 0‖ := by
    unfold rho
    have hs0 : 0 < Ineq.sol0 := by linarith [sol0_bounds.1]
    have hc' : 0 < Ineq.sol0 / π * (1 / (2 * h0 - 2)) := by
      have : (0 : ℝ) < 2 * h0 - 2 := by rw [show h0 = 1.26 from rfl]; norm_num
      positivity
    have e : ∀ y : ℝ, Ineq.sol0 / π * ((y - 2) / (2 * h0 - 2)) = Ineq.sol0 / π * (1 / (2 * h0 - 2)) * (y - 2) :=
      fun y => by ring
    rw [e, e]
    have := hlt s hs
    nlinarith
  nlinarith [Real.pi_pos]

set_option maxHeartbeats 2000000 in
/-- **The edge `v 4 v 0 = 2` forces `v 0 v 1 = 2`** unless `|v 0| = 2`. -/
theorem ps5_rotA {m : ℕ} {v : ℕ → R3} {α β : ℝ} (h : P5NF m v α β)
    (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5)
    (hsd : ∀ n l, 2 ≤ l → l + 2 ≤ 5 → 3.01 < dist (v n) (v (n + l))) (hN : 2 < ‖v 0‖)
    (hA : dist (v 4) (v 0) = 2) : dist (v 0) (v 1) = 2 := by
  by_contra hne
  have hB2 : 2 < dist (v 0) (v 1) := lt_of_le_of_ne (h.edge 0).1 (Ne.symm hne)
  have hh : h0 = 1.26 := rfl
  set S := v 0 with hSdef
  set A := v 4 with hAdef
  set B := v 1 with hBdef
  have hAS : ‖S - A‖ ^ 2 = 4 := by rw [← dist_eq_norm, dist_comm, hA]; norm_num
  set c := ⟪S - A, S⟫ / ‖S - A‖ ^ 2 with hc
  -- the direction `d = c (S - A) - S = ((c - 1) α - c) A + (c - 1) β B`
  have hdef : (((c - 1) * α - c) • A + ((c - 1) * β) • B) = c • (S - A) - S := by
    rw [hSdef, h.str]; module
  have hSA0 : ‖S - A‖ ^ 2 ≠ 0 := by rw [hAS]; norm_num
  have hdA : ⟪S - A, c • (S - A) - S⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hc, div_mul_cancel₀ _ hSA0, sub_self]
  -- `⟨S, d⟩ < 0`: the Gram determinant of `S, A`
  have iSA : Indep2 S A :=
    SCS.indep_of_dist (h.nrm 0).1 (h.nrm 0).2 (h.nrm 4).1 (h.nrm 4).2 (by rw [dist_comm, hA])
      (by rw [dist_comm, hA]; norm_num)
  have hG : 0 < ‖S‖ ^ 2 * ‖S - A‖ ^ 2 - ⟪S, S - A⟫ ^ 2 := by
    have e : ‖S‖ ^ 2 * ‖S - A‖ ^ 2 - ⟪S, S - A⟫ ^ 2 = ‖S‖ ^ 2 * ‖A‖ ^ 2 - ⟪S, A⟫ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq]; ring
    rw [e]
    have hcs := real_inner_mul_inner_self_le S A
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
    have hne' : ‖S‖ ^ 2 * ‖A‖ ^ 2 - ⟪S, A⟫ ^ 2 ≠ 0 := iSA
    rcases lt_or_eq_of_le (show 0 ≤ ‖S‖ ^ 2 * ‖A‖ ^ 2 - ⟪S, A⟫ ^ 2 by nlinarith) with h1 | h1
    · exact h1
    · exact absurd h1.symm hne'
  have hdS : ⟪S, c • (S - A) - S⟫ < 0 := by
    have hpos : 0 < ‖S - A‖ ^ 2 := by rw [hAS]; norm_num
    have hcm : c * ‖S - A‖ ^ 2 = ⟪S, S - A⟫ := by rw [hc, div_mul_cancel₀ _ hSA0, real_inner_comm]
    have e : ⟪S, c • (S - A) - S⟫ * ‖S - A‖ ^ 2 = ⟪S, S - A⟫ ^ 2 - ‖S‖ ^ 2 * ‖S - A‖ ^ 2 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      calc (c * ⟪S, S - A⟫ - ‖S‖ ^ 2) * ‖S - A‖ ^ 2
          = ⟪S, S - A⟫ * (c * ‖S - A‖ ^ 2) - ‖S‖ ^ 2 * ‖S - A‖ ^ 2 := by ring
        _ = _ := by rw [hcm]; ring
    by_contra hc'
    push Not at hc'
    have := mul_nonneg hc' hpos.le
    linarith
  -- `⟨S - B, d⟩ = ⟨S, d⟩ (α + β - 1)/β < 0`
  have hbeyond := ps_beyond h.ha h.hb h.str (h.nrm 4).2 (h.nrm 1).2 (h.nrm 0).1 (by rw [dist_comm]; exact h.e40.1)
    (h.edge 0).1
  have hdB : ⟪S - B, c • (S - A) - S⟫ < 0 := by
    have eA : ⟪A, c • (S - A) - S⟫ = ⟪S, c • (S - A) - S⟫ := by
      have := hdA; rw [inner_sub_left] at this; linarith
    have hlin : ∀ x : R3, ⟪S, x⟫ = α * ⟪A, x⟫ + β * ⟪B, x⟫ := fun x => by
      rw [show S = α • A + β • B from h.str, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have eS : ⟪S, c • (S - A) - S⟫ = α * ⟪A, c • (S - A) - S⟫ + β * ⟪B, c • (S - A) - S⟫ := hlin _
    have eB : β * ⟪B, c • (S - A) - S⟫ = (1 - α) * ⟪S, c • (S - A) - S⟫ := by rw [eA] at eS; linarith
    rw [inner_sub_left]
    have : β * (⟪S, c • (S - A) - S⟫ - ⟪B, c • (S - A) - S⟫) = (α + β - 1) * ⟪S, c • (S - A) - S⟫ := by
      linarith
    have h2 : (α + β - 1) * ⟪S, c • (S - A) - S⟫ < 0 := mul_neg_of_pos_of_neg (by linarith) hdS
    by_contra hc'
    push Not at hc'
    have := mul_nonneg h.hb.le hc'
    linarith
  -- the edges along the motion
  have hF : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  set d := c • (S - A) - S with hd
  have eAs : ∀ s : ℝ, dist A (S + s • d) ^ 2 = 4 + s ^ 2 * ‖d‖ ^ 2 := fun s => by
    rw [dist_comm, dist_eq_norm, show S + s • d - A = (S - A) + s • d by abel, norm_add_sq_real, norm_smul,
      real_inner_smul_right, hdA, hAS, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have eBs : ∀ s : ℝ, dist (S + s • d) B ^ 2 = dist S B ^ 2 + s * (2 * ⟪S - B, d⟫ + s * ‖d‖ ^ 2) := fun s => by
    rw [dist_eq_norm, dist_eq_norm, show S + s • d - B = (S - B) + s • d by abel, norm_add_sq_real, norm_smul,
      real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hhi4 : (2.52 : ℝ) ≤ hiS m 4 := by
    unfold hiS hiP5; split_ifs <;> norm_num [hh]
  have c1 : Continuous fun s : ℝ => 4 + s ^ 2 * ‖d‖ ^ 2 := by fun_prop
  have c2 : Continuous fun s : ℝ => 2 * ⟪S - B, d⟫ + s * ‖d‖ ^ 2 := by fun_prop
  have hu : Continuous fun s : ℝ => S + s • d := continuous_const.add (continuous_id.smul continuous_const)
  have E1 := q4_evF' hF c1 (show (fun s : ℝ => 4 + s ^ 2 * ‖d‖ ^ 2) 0 < 2.52 ^ 2 by norm_num)
  have E2 := q4_evF' hF c2 (show (fun s : ℝ => 2 * ⟪S - B, d⟫ + s * ‖d‖ ^ 2) 0 < 0 by
    simp only [zero_mul, add_zero]; linarith)
  have E3 := q4_evF hF (f := fun s => dist (S + s • d) B) (hu.dist continuous_const)
    (by simp only [zero_smul, add_zero]; exact hB2)
  refine ps5_moveS h hmin hsd hN (a := (c - 1) * α - c) (b := (c - 1) * β)
    (by rw [hdef]; exact hdS) ?_
  rw [hdef]
  filter_upwards [self_mem_nhdsWithin, E1, E2, E3] with s hs0 hs1 hs2 hs3
  have hs0' : 0 < s := hs0
  refine ⟨⟨?_, ?_⟩, ⟨hs3.le, ?_⟩⟩
  · have e := eAs s
    have : 4 ≤ dist A (S + s • d) ^ 2 := by rw [e]; nlinarith [sq_nonneg s, sq_nonneg ‖d‖]
    nlinarith [dist_nonneg (x := A) (y := S + s • d)]
  · have e := eAs s
    have : dist A (S + s • d) ^ 2 < 2.52 ^ 2 := by rw [e]; exact hs1
    have : dist A (S + s • d) < 2.52 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) this
    linarith
  · have e := eBs s
    have h2 : dist (S + s • d) B ^ 2 ≤ dist S B ^ 2 := by rw [e]; nlinarith [mul_neg_of_pos_of_neg hs0' hs2]
    have h3 : dist (S + s • d) B ≤ dist S B := by
      nlinarith [dist_nonneg (x := S + s • d) (y := B), dist_nonneg (x := S) (y := B)]
    exact le_trans h3 (h.edge_hi 0)

end Kepler

#print axioms Kepler.ps5_moveS
#print axioms Kepler.ps5_rotA
