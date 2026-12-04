import Kepler.Analytic.Local.P5ND

/-!
# `P5TwoR2`: the standard edges have length `2` (Section 7)

Let `v` be a minimizer of `τ` on `PG 5 loP (hiS m) 3.01` in the normal form `P5TN` (`v 0`, `v 2` straight) with all
diagonals `> 3.01`.

* `p5n_obtuse`: the angle at `Q` between `P` and `R` is obtuse if `|R| = 2`, `|P - R| > 3.01`, `|Q - R|` standard,
  `|P - Q| ≤ 3.01` and (`|P| = 2` or `|P - Q| = 2`) (with `x = |Q|²`, `y = |P|²`:
  `2x(y - 5.0601) ≤ (x + y - 4)(x - 2.3504)` on `[4, 6.3504]²`, `p5n_obt_num`);
* **`p5n_E12`**: a standard edge `v 1 v 2` is `2` (`p5n_Sbig2` if `|v 2| > 2`; otherwise the lateral motion of `v 1`
  about `ℝ v 0`, `p5n_move1`, with the obtuse angle at `v 1`); **`p5n_E01`**: the reflection;
* **`p5n_E34`**: a standard edge `v 3 v 4` is `2` (lateral motion of `v 3` about `ℝ v 2`, the straight `v 2` becomes
  convex automatically);
* **`p5n_E40l`**: a standard edge `v 4 v 0` is `2` if `|v 3 - v 4| = 2` (lateral motion of `v 4` about `ℝ v 3`);
* **`p5n_E40s`**: a standard edge `v 4 v 0` is `2` if `v 0 v 1` is standard (a rotation of `v 0` towards `v 4` gives a
  minimizer with `|v 0 - v 1| > 2`, contradicting `p5n_E01`); **`p5n_E23s`**: the reflection.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- The polynomial inequality of the obtuse angle. -/
theorem p5n_obt_num {x y : ℝ} (hx : 4 ≤ x ∧ x ≤ 6.3504) (hy : 4 ≤ y ∧ y ≤ 6.3504) :
    2 * x * (y - 5.0601) ≤ (y + x - 4) * (x - 2.3504) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hy.2) (show (0 : ℝ) ≤ x + 2.3504 by linarith),
    mul_nonneg (sub_nonneg.2 hx.1) (show (0 : ℝ) ≤ x + 1.4194 by linarith)]

theorem p5n_dsq (x y : R3) : dist x y ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := by
  rw [dist_eq_norm, norm_sub_sq_real]

set_option maxHeartbeats 1000000 in
/-- **The obtuse angle at `Q`.** -/
theorem p5n_obtuse {P Q R : R3} (nP : 2 ≤ ‖P‖ ∧ ‖P‖ ≤ 2 * h0) (nQ : 2 ≤ ‖Q‖ ∧ ‖Q‖ ≤ 2 * h0) (nR : ‖R‖ = 2)
    (dPR : 3.01 < dist P R) (eQR : 2 ≤ dist Q R ∧ dist Q R ≤ 2 * h0) (ePQ : 2 ≤ dist P Q ∧ dist P Q ≤ 3.01)
    (hPQ : ‖P‖ = 2 ∨ dist P Q = 2) : ‖Q‖ ^ 2 * ⟪P, R⟫ < ⟪Q, P⟫ * ⟪Q, R⟫ := by
  have hh : h0 = 1.26 := rfl
  rw [hh] at nP nQ eQR
  set p := ‖P‖ with hp
  set q := ‖Q‖ with hq
  have hQP : ⟪Q, P⟫ = ⟪P, Q⟫ := real_inner_comm _ _
  have d1 := p5n_dsq P R
  have d2 := p5n_dsq Q R
  have d3 := p5n_dsq P Q
  rw [nR] at d1 d2
  rw [← hp] at d1 d3
  rw [← hq] at d2 d3
  have hpr : 9.0601 < dist P R ^ 2 := by nlinarith [dist_nonneg (x := P) (y := R)]
  have hqr1 : 4 ≤ dist Q R ^ 2 := by nlinarith [dist_nonneg (x := Q) (y := R)]
  have hqr2 : dist Q R ^ 2 ≤ 6.3504 := by nlinarith [dist_nonneg (x := Q) (y := R)]
  have hpq1 : 4 ≤ dist P Q ^ 2 := by nlinarith [dist_nonneg (x := P) (y := Q)]
  have hpq2 : dist P Q ^ 2 ≤ 9.0601 := by nlinarith [dist_nonneg (x := P) (y := Q)]
  have gPR : ⟪P, R⟫ < (p ^ 2 - 5.0601) / 2 := by linarith
  have gQR1 : (q ^ 2 - 2.3504) / 2 ≤ ⟪Q, R⟫ := by linarith
  have gQR2 : ⟪Q, R⟫ ≤ q ^ 2 / 2 := by linarith
  have q4 : 4 ≤ q ^ 2 := by nlinarith
  have q6 : q ^ 2 ≤ 6.3504 := by nlinarith
  have p4 : 4 ≤ p ^ 2 := by nlinarith
  have p6 : p ^ 2 ≤ 6.3504 := by nlinarith
  have gQRpos : 0 < ⟪Q, R⟫ := by linarith
  rw [hQP]
  rcases hPQ with e | e
  · -- `|P| = 2`
    rw [e] at gPR
    have gPQ : (q ^ 2 - 5.0601) / 2 ≤ ⟪P, Q⟫ := by rw [e] at d3; linarith
    have hneg : q ^ 2 * ⟪P, R⟫ < q ^ 2 * (-0.53) := by
      apply mul_lt_mul_of_pos_left _ (by linarith)
      norm_num at gPR ⊢; linarith
    rcases le_or_gt 0 ⟪P, Q⟫ with g | g
    · have := mul_nonneg g gQRpos.le
      linarith
    · have h1 : ⟪P, Q⟫ * (q ^ 2 / 2) ≤ ⟪P, Q⟫ * ⟪Q, R⟫ := mul_le_mul_of_nonpos_left gQR2 g.le
      have h2 : (q ^ 2 - 5.0601) / 2 * (q ^ 2 / 2) ≤ ⟪P, Q⟫ * (q ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right gPQ (by linarith)
      nlinarith
  · -- `|P - Q| = 2`
    rw [e] at d3
    have gPQ : ⟪P, Q⟫ = (p ^ 2 + q ^ 2 - 4) / 2 := by linarith
    have hn := p5n_obt_num ⟨q4, q6⟩ ⟨p4, p6⟩
    have h1 : q ^ 2 * ⟪P, R⟫ < q ^ 2 * ((p ^ 2 - 5.0601) / 2) := mul_lt_mul_of_pos_left gPR (by linarith)
    have h2 : (p ^ 2 + q ^ 2 - 4) / 2 * ((q ^ 2 - 2.3504) / 2) ≤ (p ^ 2 + q ^ 2 - 4) / 2 * ⟪Q, R⟫ :=
      mul_le_mul_of_nonneg_left gQR1 (by linarith)
    rw [gPQ]
    nlinarith

section
variable {m : ℕ} {v : ℕ → R3}

theorem p5n_k413 {α β γ δ : ℝ} (h : P5TN m v α β γ δ) : 0 < det3 (v 4) (v 1) (v 3) := by
  have h' := h.p1
  rw [h.s0, p5n_dl1, p5n_d0', mul_zero, add_zero, h.s2, p5n_dl3, p5n_d0'', mul_zero, zero_add] at h'
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h' h.hα.le) h.hδ.le

theorem p5n_p013 {α β γ δ : ℝ} (h : P5TN m v α β γ δ) : 0 < det3 (v 0) (v 1) (v 3) := by
  rw [h.s0, p5n_dl1, p5n_d0', mul_zero, add_zero]; exact mul_pos h.hα (p5n_k413 h)

theorem p5n_p124 {α β γ δ : ℝ} (h : P5TN m v α β γ δ) : 0 < det3 (v 1) (v 2) (v 4) := by
  rw [h.s2, p5n_dl2, p5n_d0', mul_zero, zero_add, det3_cyc]; exact mul_pos h.hδ (p5n_k413 h)

theorem p5n_p341 {α β γ δ : ℝ} (h : P5TN m v α β γ δ) : 0 < det3 (v 3) (v 4) (v 1) := by
  rw [← det3_cyc]; exact p5n_k413 h

theorem p5n_p230 {α β γ δ : ℝ} (h : P5TN m v α β γ δ) : 0 < det3 (v 2) (v 3) (v 0) := by
  rw [h.s2, p5n_dl1, p5n_d0', mul_zero, add_zero, det3_cyc]; exact mul_pos h.hγ (p5n_p013 h)

theorem p5n_p402 {α β γ δ : ℝ} (h : P5TN m v α β γ δ) : 0 < det3 (v 4) (v 0) (v 2) := by
  rw [h.s0, p5n_dl2, p5n_d0', mul_zero, zero_add, h.s2, p5n_dl3, p5n_d0'', mul_zero, zero_add]
  exact mul_pos h.hβ (mul_pos h.hδ (p5n_k413 h))

/-- The edge bound of the reflection. -/
theorem p5n_hiR (m n k : ℕ) (h : (n + (6 - m % 5 + 3)) % 5 = 0 ↔ (k + m) % 5 = 0) :
    hiS (6 - m % 5 + 3) n = hiS m k := p5n_hi_eq h

theorem p5n_hiSh (m n k j : ℕ) (h : (n + (m + k)) % 5 = 0 ↔ (j + m) % 5 = 0) : hiS (m + k) n = hiS m j :=
  p5n_hi_eq h

set_option maxHeartbeats 1000000 in
/-- **A standard edge `v 1 v 2` has length `2`.** -/
theorem p5n_E12 (h087 : Ineq.Entry0087) {α β γ δ : ℝ} (h : P5TN m v α β γ δ)
    (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5)
    (g02 : 3.01 < dist (v 0) (v 2)) (g03 : 3.01 < dist (v 0) (v 3)) (g24 : 3.01 < dist (v 2) (v 4))
    (hs1 : hiS m 1 ≤ 2 * h0) : dist (v 1) (v 2) = 2 := by
  by_contra hne
  have h12 : 2 < dist (v 1) (v 2) := lt_of_le_of_ne (h.edge 1).1 (Ne.symm hne)
  have hv := h.mem
  have hn := hv.2.1
  rcases (hn 2).1.lt_or_eq with hN2 | hN2
  · exact hne (p5n_Sbig2 h hmin g02 g24 hN2).1
  have hPQ : ‖v 0‖ = 2 ∨ dist (v 0) (v 1) = 2 := by
    rcases (hn 0).1.lt_or_eq with hN0 | hN0
    · exact Or.inr (p5n_Sbig0 h hmin g02 g03 hN0).2
    · exact Or.inl hN0.symm
  have hob := p5n_obtuse (hn 0) (hn 1) hN2.symm g02 ⟨(h.edge 1).1, le_trans (h.edge_hi 1) hs1⟩ (h.edge 0) hPQ
  obtain ⟨w, hw, hlt⟩ := p5n_move1 h087 hv h.p1 (p5n_p013 h) (p5n_p124 h) (p5n_p341 h) (Or.inr hob) h.far13
    h.far41 hs1 h12
  exact absurd (hmin w hw) (not_le.mpr hlt)

/-- **A standard edge `v 0 v 1` has length `2`** (the reflection). -/
theorem p5n_E01 (h087 : Ineq.Entry0087) {α β γ δ : ℝ} (h : P5TN m v α β γ δ)
    (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5)
    (g02 : 3.01 < dist (v 0) (v 2)) (g03 : 3.01 < dist (v 0) (v 3)) (g24 : 3.01 < dist (v 2) (v 4))
    (hs0 : hiS m 0 ≤ 2 * h0) : dist (v 0) (v 1) = 2 := by
  have r := p5n_E12 h087 (p5n_refl_TN h) (p5n_refl_min h.mem hmin)
    (by rw [p5nRf_0, p5nRf_2, pr5_dist, dist_comm]; exact g02) (by rw [p5nRf_0, p5nRf_3, pr5_dist]; exact g24)
    (by rw [p5nRf_2, p5nRf_4, pr5_dist]; exact g03)
    (by rw [p5n_hiR m 1 0 (by omega)]; exact hs0)
  rw [p5nRf_1, p5nRf_2, pr5_dist, dist_comm] at r
  exact r

set_option maxHeartbeats 1000000 in
/-- **A standard edge `v 3 v 4` has length `2`** (lateral motion of `v 3` about `ℝ v 2`). -/
theorem p5n_E34 (h087 : Ineq.Entry0087) {α β γ δ : ℝ} (h : P5TN m v α β γ δ)
    (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5)
    (g03 : 3.01 < dist (v 0) (v 3)) (hs3 : hiS m 3 ≤ 2 * h0) : dist (v 3) (v 4) = 2 := by
  by_contra hne
  have h34 : 2 < dist (v 3) (v 4) := lt_of_le_of_ne (h.edge 3).1 (Ne.symm hne)
  have hv := h.mem
  have v5 := h.v5
  have v6 : v 6 = v 1 := by simpa using hv.1 1
  have hv' := p5t_shift hv 2
  obtain ⟨w, hw, hlt⟩ := p5n_move1 (v := fun n => v (n + 2)) h087 hv' h.p3
    (show 0 < det3 (v 2) (v 3) (v 5) by rw [v5]; exact p5n_p230 h)
    (show 0 < det3 (v 3) (v 4) (v 6) by rw [v6]; exact p5n_p341 h)
    (show 0 < det3 (v 5) (v 6) (v 3) by rw [v5, v6]; exact p5n_p013 h)
    (Or.inl (show 0 < det3 (v 3) (v 4) (v 5) by rw [v5]; exact h.p4))
    (show 3.01 < dist (v 3) (v 5) by rw [v5, dist_comm]; exact g03)
    (show 3.01 < dist (v 6) (v 3) by rw [v6]; exact h.far13)
    (by rw [p5n_hiSh m 1 2 3 (by omega)]; exact hs3) h34
  have hτ : tauD (fun n => v (n + 2)) 5 = tauD v 5 := ps_tauD_shift hv.1 2
  have := p5n_shift_min hmin (k := 2) (by norm_num) hw
  linarith

set_option maxHeartbeats 1000000 in
/-- **A standard edge `v 4 v 0` has length `2` if `|v 3 - v 4| = 2`** (lateral motion of `v 4` about `ℝ v 3`). -/
theorem p5n_E40l (h087 : Ineq.Entry0087) {α β γ δ : ℝ} (h : P5TN m v α β γ δ)
    (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5)
    (g02 : 3.01 < dist (v 0) (v 2)) (g03 : 3.01 < dist (v 0) (v 3)) (g24 : 3.01 < dist (v 2) (v 4))
    (hs4 : hiS m 4 ≤ 2 * h0) (e34 : dist (v 3) (v 4) = 2) : dist (v 4) (v 0) = 2 := by
  by_contra hne
  have h40 : 2 < dist (v 4) (v 0) := lt_of_le_of_ne h.e40.1 (Ne.symm hne)
  have hv := h.mem
  have hn := hv.2.1
  have v5 := h.v5
  have v6 : v 6 = v 1 := by simpa using hv.1 1
  have v7 : v 7 = v 2 := by simpa using hv.1 2
  rcases (hn 0).1.lt_or_eq with hN0 | hN0
  · exact hne (p5n_Sbig0 h hmin g02 g03 hN0).1
  have hob := p5n_obtuse (hn 3) (hn 4) hN0.symm (by rw [dist_comm]; exact g03)
    ⟨h.e40.1, le_trans h.e40_hi hs4⟩ (h.edge 3) (Or.inr e34)
  have hv' := p5t_shift hv 3
  obtain ⟨w, hw, hlt⟩ := p5n_move1 (v := fun n => v (n + 3)) h087 hv'
    (show 0 < det3 (v 3) (v 4) (v 5) by rw [v5]; exact h.p4)
    (show 0 < det3 (v 3) (v 4) (v 6) by rw [v6]; exact p5n_p341 h)
    (show 0 < det3 (v 4) (v 5) (v 7) by rw [v5, v7]; exact p5n_p402 h)
    (show 0 < det3 (v 6) (v 7) (v 4) by rw [v6, v7]; exact p5n_p124 h)
    (Or.inr (show ‖v 4‖ ^ 2 * ⟪v 3, v 5⟫ < ⟪v 4, v 3⟫ * ⟪v 4, v 5⟫ by rw [v5]; exact hob))
    (show 3.01 < dist (v 4) (v 6) by rw [v6]; exact h.far41)
    (show 3.01 < dist (v 7) (v 4) by rw [v7]; exact g24)
    (by rw [p5n_hiSh m 1 3 4 (by omega)]; exact hs4)
    (show 2 < dist (v 4) (v 5) by rw [v5]; exact h40)
  have hτ : tauD (fun n => v (n + 3)) 5 = tauD v 5 := ps_tauD_shift hv.1 3
  have := p5n_shift_min hmin (k := 3) (by norm_num) hw
  linarith

set_option maxHeartbeats 1000000 in
/-- **A standard edge `v 4 v 0` has length `2` if `v 0 v 1` is standard** (a rotation step and `p5n_E01`). -/
theorem p5n_E40s (h087 : Ineq.Entry0087) {α β γ δ : ℝ} (h : P5TN m v α β γ δ)
    (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5)
    (g02 : 3.01 < dist (v 0) (v 2)) (g03 : 3.01 < dist (v 0) (v 3)) (g24 : 3.01 < dist (v 2) (v 4))
    (hs0 : hiS m 0 ≤ 2 * h0) : dist (v 4) (v 0) = 2 := by
  by_contra hne
  have h40 : 2 < dist (v 4) (v 0) := lt_of_le_of_ne h.e40.1 (Ne.symm hne)
  have hv := h.mem
  have hn := hv.2.1
  rcases (hn 0).1.lt_or_eq with hN0 | hN0
  · exact hne (p5n_Sbig0 h hmin g02 g03 hN0).1
  have e01 := p5n_E01 h087 h hmin g02 g03 g24 hs0
  have hA : 0 ≤ ⟪v 0, v 1⟫ := p5n_inner_pos (hn 0).1 (hn 1).1 e01
  have h01 : dist (v 0) (v 1) < hiS m 0 := by
    rw [e01]; have := p5n_hiS_ge m 0; have hh : h0 = 1.26 := rfl; rw [hh] at this; linarith
  obtain ⟨x, a, b, hT, hτ, hx, h1, h4, h4', hg2, hg3⟩ := p5n_slide0' h g02 g03 hA h40 h01
  have hmin' : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD (rep0 v x) 5 ≤ tauD w 5 := fun w hw => by
    rw [hτ]; exact hmin w hw
  have r1 : rep0 v x 1 = v 1 := rep0_ne (by norm_num)
  have r2 : rep0 v x 2 = v 2 := rep0_ne (by norm_num)
  have r3 : rep0 v x 3 = v 3 := rep0_ne (by norm_num)
  have r4 : rep0 v x 4 = v 4 := rep0_ne (by norm_num)
  have e := p5n_E01 h087 hT hmin' (by rw [r2]; exact hg2) (by rw [r3]; exact hg3) (by rw [r2, r4]; exact g24) hs0
  rw [r1] at e
  have e' : dist x (v 1) = 2 := e
  linarith

/-- **A standard edge `v 2 v 3` has length `2` if `v 1 v 2` is standard** (the reflection of `p5n_E40s`). -/
theorem p5n_E23s (h087 : Ineq.Entry0087) {α β γ δ : ℝ} (h : P5TN m v α β γ δ)
    (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5)
    (g02 : 3.01 < dist (v 0) (v 2)) (g03 : 3.01 < dist (v 0) (v 3)) (g24 : 3.01 < dist (v 2) (v 4))
    (hs1 : hiS m 1 ≤ 2 * h0) : dist (v 2) (v 3) = 2 := by
  have r := p5n_E40s h087 (p5n_refl_TN h) (p5n_refl_min h.mem hmin)
    (by rw [p5nRf_0, p5nRf_2, pr5_dist, dist_comm]; exact g02) (by rw [p5nRf_0, p5nRf_3, pr5_dist]; exact g24)
    (by rw [p5nRf_2, p5nRf_4, pr5_dist]; exact g03)
    (by rw [p5n_hiR m 0 1 (by omega)]; exact hs1)
  rw [p5nRf_4, p5nRf_0, pr5_dist, dist_comm] at r
  exact r

end

end Kepler

#print axioms Kepler.p5n_E12
#print axioms Kepler.p5n_E01
#print axioms Kepler.p5n_E34
#print axioms Kepler.p5n_E40l
#print axioms Kepler.p5n_E40s
#print axioms Kepler.p5n_E23s
