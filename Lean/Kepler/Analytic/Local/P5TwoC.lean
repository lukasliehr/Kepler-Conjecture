import Kepler.Analytic.Local.P5TwoB

/-!
# `P5Two`: the case distinction (Section 7)

In the normal form of `P5str` (`v 0 = α v 4 + β v 1`, `α, β > 0`) a second vanishing corner determinant gives one of:

* **adjacent straight vertices** (`v 1` or `v 4` straight; after a cyclic shift `v 0 = α v 4 + β v 1` and
  `v 1 = γ v 0 + δ v 2`): `v 2 = ((1 - βγ) v 0 - α v 4) / (βδ)`, so `det(v 2, v 3, v 4)` is `(1 - βγ)/(βδ)` times
  `det(v 3, v 4, v 0)`. If `βγ > 1`, both vanish, all five points lie in the plane `ℝ v 4 + ℝ v 0`, and
  `ps5_planar` gives `τ ≥ 1` (**`p5t_adj_planar`**). The case `βγ ≤ 1` (the four points `v 4, v 0, v 1, v 2` on an
  arc of at most a half turn) is the claim **`P5TwoR1`**: it is metrically impossible (numerically: the edges at
  `v 3` cannot reach `v 4` and `v 2` while its diagonals avoid `v 0` and `v 1`; margin `≥ 0.02` in length).
* **non-adjacent straight vertices** (`v 2` or `v 3` straight, by the reflection `pr5` the normal form `P5TN`): a
  diagonal `≤ 3.01` gives `τ ≥ 0.616` (`p5t_cut`); the case of all diagonals `> 3.01` at a minimizer is the claim
  **`P5TwoR2`**.

**`p5two_of`**: `P5Two` from `P5TwoR1` and `P5TwoR2`.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- Three vectors in the span of `a`, `b` have determinant `0`. -/
theorem p5t_det_span (a b : R3) (x1 x2 y1 y2 z1 z2 : ℝ) :
    det3 (x1 • a + x2 • b) (y1 • a + y2 • b) (z1 • a + z2 • b) = 0 := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem p5t_det_neg (a b c : R3) : det3 (-a) (-b) (-c) = -det3 a b c := by
  simp only [det3, PiLp.neg_apply]
  ring

/-- **The claim `R1`**: two adjacent straight vertices on an arc of at most a half turn are impossible. -/
def P5TwoR1 : Prop :=
  ∀ (m : ℕ), ∀ v ∈ PG 5 loP (hiS m) 3.01, ∀ α β γ δ : ℝ, 0 < α → 0 < β → 0 < γ → 0 < δ →
    v 0 = α • v 4 + β • v 1 → v 1 = γ • v 0 + δ • v 2 → β * γ ≤ 1 → False

/-- **The claim `R2`**: the non-adjacent normal form at a minimizer with all diagonals `> 3.01` has `τ ≥ 0.616`. -/
def P5TwoR2 : Prop :=
  ∀ (m : ℕ) (v : ℕ → R3) (α β γ δ : ℝ), P5TN m v α β γ δ →
    (∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5) → 3.01 < dist (v 0) (v 2) → 3.01 < dist (v 0) (v 3) →
    3.01 < dist (v 2) (v 4) → 0.616 ≤ tauD v 5

set_option maxHeartbeats 1000000 in
/-- **Adjacent straight vertices with `βγ > 1`**: the configuration is planar and `τ ≥ 1`. -/
theorem p5t_adj_planar {m : ℕ} {v : ℕ → R3} (hv : v ∈ PG 5 loP (hiS m) 3.01) {α β γ δ : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (h0 : v 0 = α • v 4 + β • v 1) (h1 : v 1 = γ • v 0 + δ • v 2)
    (hbg : 1 < β * γ) : 1 ≤ tauD v 5 := by
  have hp := hv.1
  have v5 : v 5 = v 0 := by simpa using hp 0
  have hn := hv.2.1
  have hdet := hv.2.2.2.2
  -- `β δ v 2 = (1 - βγ) v 0 - α v 4`
  have e1 : β • v 1 = v 0 - α • v 4 := by rw [h0]; abel
  have e2 : δ • v 2 = v 1 - γ • v 0 := by rw [h1]; abel
  have key : (β * δ) • v 2 = (1 - β * γ) • v 0 - α • v 4 := by
    calc (β * δ) • v 2 = β • (δ • v 2) := by rw [smul_smul]
      _ = β • v 1 - (β * γ) • v 0 := by rw [e2, smul_sub, smul_smul]
      _ = (1 - β * γ) • v 0 - α • v 4 := by rw [e1]; module
  -- the determinants at `v 3` and `v 4`
  have D3 : 0 ≤ det3 (v 2) (v 3) (v 4) := hdet 2 2 le_rfl (by norm_num)
  have D4 : 0 ≤ det3 (v 3) (v 4) (v 0) := by
    have t := hdet 3 2 le_rfl (by norm_num)
    rwa [show (3 : ℕ) + 1 = 4 from rfl, show (3 : ℕ) + 2 = 5 from rfl, v5] at t
  have hD : (β * δ) * det3 (v 2) (v 3) (v 4) = (1 - β * γ) * det3 (v 3) (v 4) (v 0) := by
    rw [← det3_smul1, key]
    simp only [det3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hbd : 0 < β * δ := mul_pos hβ hδ
  have Z4 : det3 (v 3) (v 4) (v 0) = 0 := by
    have a1 : 0 ≤ (β * δ) * det3 (v 2) (v 3) (v 4) := mul_nonneg hbd.le D3
    have a2 : (1 - β * γ) * det3 (v 3) (v 4) (v 0) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) D4
    have a3 : (1 - β * γ) * det3 (v 3) (v 4) (v 0) = 0 := by linarith
    rcases mul_eq_zero.mp a3 with h | h
    · linarith
    · exact h
  -- `v 3` lies in the plane of `v 4`, `v 0`
  have i40 : Indep2 (v 4) (v 0) := by
    have e := hv.2.2.1 4
    rw [show (4 : ℕ) + 1 = 5 from rfl, v5] at e
    exact SCS.indep_of_dist (hn 4).1 (hn 4).2 (hn 0).1 (hn 0).2 e.1
      (by have := hiS_le m 4; linarith [e.2])
  obtain ⟨p, q, hpq⟩ := qs_span (show det3 (v 4) (v 3) (v 0) = 0 by rw [det3_swap12, Z4, neg_zero]) i40
  -- every vertex is a combination of `v 4` and `v 0`
  have hb0 : β ≠ 0 := hβ.ne'
  have hbd0 : β * δ ≠ 0 := hbd.ne'
  have r1 : v 1 = (-(α / β)) • v 4 + (1 / β) • v 0 := by
    have : v 1 = β⁻¹ • (β • v 1) := by rw [smul_smul, inv_mul_cancel₀ hb0, one_smul]
    rw [this, e1]
    module
  have r2 : v 2 = (-(α / (β * δ))) • v 4 + ((1 - β * γ) / (β * δ)) • v 0 := by
    have : v 2 = (β * δ)⁻¹ • ((β * δ) • v 2) := by rw [smul_smul, inv_mul_cancel₀ hbd0, one_smul]
    rw [this, key]
    module
  have rep : ∀ n, ∃ c1 c2 : ℝ, v n = c1 • v 4 + c2 • v 0 := by
    intro n
    have e : v n = v (n % 5) := by simpa using pg_rep_mod hp n 0
    rw [e]
    have hn5 : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
    interval_cases (n % 5)
    · exact ⟨0, 1, by module⟩
    · exact ⟨_, _, r1⟩
    · exact ⟨_, _, r2⟩
    · exact ⟨p, q, hpq⟩
    · exact ⟨1, 0, by module⟩
  have hall : ∀ s, det3 (v s) (v (s + 1)) (v (s + 2)) = 0 := by
    intro s
    obtain ⟨a1, a2, ha⟩ := rep s
    obtain ⟨b1, b2, hb⟩ := rep (s + 1)
    obtain ⟨c1, c2, hc⟩ := rep (s + 2)
    rw [ha, hb, hc]
    exact p5t_det_span _ _ _ _ _ _ _ _
  exact ps5_planar (hiS_le m) (hiS_std m) hv hall

/-- **Adjacent straight vertices** `v 0 = α v 4 + β v 1`, `v 1 = γ v 0 + δ v 2`: `τ ≥ 0.616` (from `R1`). -/
theorem p5t_adj (R1 : P5TwoR1) {m : ℕ} {v : ℕ → R3} (hv : v ∈ PG 5 loP (hiS m) 3.01) {α β γ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (h0 : v 0 = α • v 4 + β • v 1)
    (h1 : v 1 = γ • v 0 + δ • v 2) : 0.616 ≤ tauD v 5 := by
  by_cases hbg : 1 < β * γ
  · have := p5t_adj_planar hv hα hβ hγ hδ h0 h1 hbg
    linarith
  · exact (R1 m v hv α β γ δ hα hβ hγ hδ h0 h1 (not_lt.mp hbg)).elim

/-- **The non-adjacent normal form at a minimizer**: `τ ≥ 0.616` (from `R2` and `p5t_cut`). -/
theorem p5t_na (h057 : Ineq.Entry0057) (h132 : Ineq.Entry0132)
    (hM6 : ∀ x ∈ QG lo6 hi6 3.01, 0.513 ≤ tauD x 4) (hM7 : ∀ x ∈ QG lo7 hi7 3.01, 0.513 ≤ tauD x 4)
    (hM8 : ∀ x ∈ QG lo8 hi8 3.01, 0.513 ≤ tauD x 4) (R2 : P5TwoR2) {m : ℕ} {v : ℕ → R3} {α β γ δ : ℝ}
    (h : P5TN m v α β γ δ) (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5) : 0.616 ≤ tauD v 5 := by
  by_cases hd : dist (v 0) (v 2) ≤ 3.01 ∨ dist (v 0) (v 3) ≤ 3.01 ∨ dist (v 2) (v 4) ≤ 3.01
  · exact p5t_cut h057 h132 hM6 hM7 hM8 h hd
  · push Not at hd
    exact R2 m v α β γ δ h hmin hd.1 hd.2.1 hd.2.2

/-- The cyclic shift of a configuration of `5M2`. -/
theorem p5t_shift {m : ℕ} {v : ℕ → R3} (hv : v ∈ PG 5 loP (hiS m) 3.01) (k : ℕ) :
    (fun n => v (n + k)) ∈ PG 5 loP (hiS (m + k)) 3.01 := by
  have h := pg_shift hv k
  have el : (fun n => loP (n + k)) = loP := rfl
  have eh : (fun n => hiS m (n + k)) = hiS (m + k) := by
    funext n
    unfold hiS
    rw [show n + k + m = n + (m + k) by ring]
  rwa [el, eh] at h

/-- A vanishing corner determinant of `5M2` gives a straight vertex. -/
theorem p5t_cone {m : ℕ} {v : ℕ → R3} (hv : v ∈ PG 5 loP (hiS m) 3.01) {s : ℕ}
    (h : det3 (v s) (v (s + 1)) (v (s + 2)) = 0) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ v (s + 1) = α • v s + β • v (s + 2) :=
  ps_cone (by norm_num) loP_two (hiS_le m) (hiS_std m) (le_refl _) hv h

set_option maxHeartbeats 1000000 in
/-- **`P5Two` from the claims `R1`, `R2`.** -/
theorem p5two_of (h057 : Ineq.Entry0057) (h132 : Ineq.Entry0132)
    (hM6 : ∀ x ∈ QG lo6 hi6 3.01, 0.513 ≤ tauD x 4) (hM7 : ∀ x ∈ QG lo7 hi7 3.01, 0.513 ≤ tauD x 4)
    (hM8 : ∀ x ∈ QG lo8 hi8 3.01, 0.513 ≤ tauD x 4) (R1 : P5TwoR1) (R2 : P5TwoR2) : P5Two := by
  intro m v hv hmin α β hα hβ h0 hz
  have hp := hv.1
  have v5 : v 5 = v 0 := by simpa using hp 0
  have v6 : v 6 = v 1 := by simpa using hp 1
  have v7 : v 7 = v 2 := by simpa using hp 2
  have v8 : v 8 = v 3 := by simpa using hp 3
  have hdet := hv.2.2.2.2
  have d0 : 0 ≤ det3 (v 0) (v 1) (v 2) := hdet 0 2 le_rfl (by norm_num)
  have d1 : 0 ≤ det3 (v 1) (v 2) (v 3) := hdet 1 2 le_rfl (by norm_num)
  have d2 : 0 ≤ det3 (v 2) (v 3) (v 4) := hdet 2 2 le_rfl (by norm_num)
  have d3 : 0 ≤ det3 (v 3) (v 4) (v 0) := by
    have h := hdet 3 2 le_rfl (by norm_num)
    rwa [show (3 : ℕ) + 1 = 4 from rfl, show (3 : ℕ) + 2 = 5 from rfl, v5] at h
  -- `v 1` straight: adjacent at `v 0`, `v 1`
  by_cases z0 : det3 (v 0) (v 1) (v 2) = 0
  · obtain ⟨γ, δ, hγ, hδ, h1⟩ := p5t_cone hv (s := 0) z0
    exact p5t_adj R1 hv hα hβ hγ hδ h0 h1
  -- `v 4` straight: adjacent at `v 4`, `v 0` (shift by `4`)
  by_cases z3 : det3 (v 3) (v 4) (v 0) = 0
  · have z3' : det3 (v 3) (v (3 + 1)) (v (3 + 2)) = 0 := by
      rw [show (3 : ℕ) + 1 = 4 from rfl, show (3 : ℕ) + 2 = 5 from rfl, v5]
      exact z3
    obtain ⟨γ, δ, hγ, hδ, h4⟩ := p5t_cone hv z3'
    have hw := p5t_shift hv 4
    have hτ := ps_tauD_shift hp 4
    rw [← hτ]
    refine p5t_adj R1 hw hγ hδ hα hβ ?_ ?_
    · show v (0 + 4) = γ • v (4 + 4) + δ • v (1 + 4)
      rw [show (0 : ℕ) + 4 = 3 + 1 from rfl, show (4 : ℕ) + 4 = 8 from rfl, v8, show (1 : ℕ) + 4 = 5 from rfl,
        h4, show (3 : ℕ) + 2 = 5 from rfl]
    · show v (1 + 4) = α • v (0 + 4) + β • v (2 + 4)
      rw [show (1 : ℕ) + 4 = 5 from rfl, v5, show (0 : ℕ) + 4 = 4 from rfl, show (2 : ℕ) + 4 = 6 from rfl, v6,
        h0]
  have p0 : 0 < det3 (v 0) (v 1) (v 2) := lt_of_le_of_ne d0 (Ne.symm z0)
  have p3 : 0 < det3 (v 3) (v 4) (v 0) := lt_of_le_of_ne d3 (Ne.symm z3)
  by_cases z1 : det3 (v 1) (v 2) (v 3) = 0
  · obtain ⟨γ, δ, hγ, hδ, h2⟩ := p5t_cone hv (s := 1) z1
    by_cases z2 : det3 (v 2) (v 3) (v 4) = 0
    · -- `v 2`, `v 3` straight: adjacent (shift by `2`)
      obtain ⟨γ', δ', hγ', hδ', h3⟩ := p5t_cone hv (s := 2) z2
      have hw := p5t_shift hv 2
      have hτ := ps_tauD_shift hp 2
      rw [← hτ]
      refine p5t_adj R1 hw hγ hδ hγ' hδ' ?_ ?_
      · show v (0 + 2) = γ • v (4 + 2) + δ • v (1 + 2)
        rw [show (0 : ℕ) + 2 = 1 + 1 from rfl, show (4 : ℕ) + 2 = 6 from rfl, v6, h2]
      · show v (1 + 2) = γ' • v (0 + 2) + δ' • v (2 + 2)
        rw [show (1 : ℕ) + 2 = 2 + 1 from rfl, h3, show (0 : ℕ) + 2 = 2 from rfl]
    · -- `v 0`, `v 2` straight: the normal form `P5TN`
      have p2 : 0 < det3 (v 2) (v 3) (v 4) := lt_of_le_of_ne d2 (Ne.symm z2)
      exact p5t_na h057 h132 hM6 hM7 hM8 R2 ⟨hv, hα, hβ, hγ, hδ, h0, h2, p0, p2, p3⟩ hmin
  · -- `v 0`, `v 3` straight: the reflection `pr5`
    have z2 : det3 (v 2) (v 3) (v 4) = 0 := by tauto
    have p1 : 0 < det3 (v 1) (v 2) (v 3) := lt_of_le_of_ne d1 (Ne.symm z1)
    obtain ⟨γ, δ, hγ, hδ, h3⟩ := p5t_cone hv (s := 2) z2
    have hN : P5TN (6 - m % 5) (pr5 v) β α δ γ := by
      refine ⟨pr5_mem hv, hβ, hα, hδ, hγ, ?_, ?_, ?_, ?_, ?_⟩
      · rw [pr5_0, pr5_4, pr5_1, h0]
        module
      · rw [pr5_2, pr5_1, pr5_3]
        have h3' : v 3 = γ • v 2 + δ • v 4 := h3
        rw [h3']
        module
      · rw [pr5_0, pr5_1, pr5_2, p5t_det_neg]
        have e : -det3 (v 0) (v 4) (v 3) = det3 (v 3) (v 4) (v 0) := by simp only [det3]; ring
        rw [e]
        exact p3
      · rw [pr5_2, pr5_3, pr5_4, p5t_det_neg]
        have e : -det3 (v 3) (v 2) (v 1) = det3 (v 1) (v 2) (v 3) := by simp only [det3]; ring
        rw [e]
        exact p1
      · rw [pr5_3, pr5_4, pr5_0, p5t_det_neg]
        have e : -det3 (v 2) (v 1) (v 0) = det3 (v 0) (v 1) (v 2) := by simp only [det3]; ring
        rw [e]
        exact p0
    have h := p5t_na h057 h132 hM6 hM7 hM8 R2 hN (pr5_min hv hmin)
    rwa [pr5_tauD hp] at h

end Kepler

#print axioms Kepler.p5t_adj_planar
#print axioms Kepler.p5two_of
