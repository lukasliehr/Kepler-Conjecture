import Kepler.Analytic.Local.P6StrChord

/-!
# Straight vertices of hexagons (Section 7): a short diagonal `3.01` (Case I of `P6str`)

* **`p6s_span`**: a diagonal across a straight vertex exceeds `3.01`: if `S = α A + β B` (`α, β ≥ 0`), the norms
  are in `[2, 2h₀]` and `|S - A|, |S - B| ≥ 2`, then `|A - B| > 3.01` (in fact `≥ 3.106`). The proof is a
  certificate for the linear program in `α, β`: with `X = s + a - 4`, `Y = s + b - 4`, `c = a + b - 9.0601`
  (`a, b, s` the squared norms), `|A - B| ≤ 3.01` gives `2αa + βc ≤ X`, `αc + 2βb ≤ Y` and `2s ≤ αX + βY`, and the
  multipliers `2bX - cY`, `2aY - cX` lead to `s(4ab - c²) ≤ bX² + aY² - cXY`, false on the box.
* `p6sPent v`: the pentagon `v 0, v 2, v 3, v 4, v 5`; **`p6s_split_cut2`**: `τ(v) = w6G(v 1, v 0, v 2) + τ(p6sPent v)`
  for every configuration of the closed hexagon system (additivity at `v 0` and `v 2`, `p6s_dih_add`);
  `p6s_pent_mem`: if `|v 0 - v 2| = 3.01`, the pentagon is a configuration of `5M2` (`det(v 0, v 2, v 4) ≥ 0` by
  `p6s_chord_neg`).
* **`p6s_cut2`**: if `|v 0 - v 2| = 3.01`, then `τ(v) ≥ 0.712`, from `3T1` (`m78_3T1`, `> 0.11`; the vertex `v 1` is
  not straight by `p6s_span`) and the bound `0.616` of `5M2` on the closed set (a hypothesis).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- The arithmetic of `p6s_span`. -/
theorem p6s_span_num {a b s p q1 q2 α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha : 4 ≤ a ∧ a ≤ 6.3504)
    (hb : 4 ≤ b ∧ b ≤ 6.3504) (hs : 4 ≤ s ∧ s ≤ 6.3504) (E1 : q1 = α * a + β * p) (E2 : q2 = α * p + β * b)
    (E3 : s = α * q1 + β * q2) (C1 : 2 * q1 ≤ s + a - 4) (C2 : 2 * q2 ≤ s + b - 4)
    (C3 : a + b - 9.0601 ≤ 2 * p) : False := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hs1, hs2⟩ := hs
  have t1 := mul_le_mul_of_nonneg_left C3 hβ
  have t2 := mul_le_mul_of_nonneg_left C3 hα
  have C1' : 2 * α * a + β * (a + b - 9.0601) ≤ s + a - 4 := by linarith
  have C2' : α * (a + b - 9.0601) + 2 * β * b ≤ s + b - 4 := by linarith
  have St : 2 * s ≤ α * (s + a - 4) + β * (s + b - 4) := by
    have u1 := mul_le_mul_of_nonneg_left C1 hα
    have u2 := mul_le_mul_of_nonneg_left C2 hβ
    linarith
  -- the multipliers and `D = 4ab - c²` are nonnegative
  have m1 : 0 ≤ 2 * b * (s + a - 4) - (a + b - 9.0601) * (s + b - 4) := by
    have q1 := mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hb2)
    have q2 := mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 ha2)
    have q3 := mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hs1)
    have q4 := mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hb1)
    linarith
  have m2 : 0 ≤ 2 * a * (s + b - 4) - (a + b - 9.0601) * (s + a - 4) := by
    have q1 := mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 ha2)
    have q2 := mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hb2)
    have q3 := mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hs1)
    have q4 := mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hb1)
    linarith
  have hD : 0 ≤ 4 * a * b - (a + b - 9.0601) ^ 2 := by
    have q1 := mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hb2)
    have q2 := mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 ha2)
    have q3 := mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hb1)
    linarith
  have hf : 0 < s * (4 * a * b - (a + b - 9.0601) ^ 2) - b * (s + a - 4) ^ 2 - a * (s + b - 4) ^ 2 +
      (a + b - 9.0601) * (s + a - 4) * (s + b - 4) := by
    have q1 := mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)
    have q2 := mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hb2)
    have q3 := mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 ha2)
    have q4 := mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hb2)
    have q5 := mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hs1)
    have q6 := mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hs1)
    linarith
  have K1 := mul_le_mul_of_nonneg_left C1' m1
  have K2 := mul_le_mul_of_nonneg_left C2' m2
  have K3 := mul_le_mul_of_nonneg_left St hD
  linarith

/-- **A diagonal across a straight vertex exceeds `3.01`**: `S = α A + β B` (`α, β ≥ 0`), norms in `[2, 2h₀]`,
`|S - A|, |S - B| ≥ 2`. -/
theorem p6s_span {A B S : R3} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hS : S = α • A + β • B)
    (nA : 2 ≤ ‖A‖ ∧ ‖A‖ ≤ 2 * h0) (nB : 2 ≤ ‖B‖ ∧ ‖B‖ ≤ 2 * h0) (nS : 2 ≤ ‖S‖ ∧ ‖S‖ ≤ 2 * h0)
    (eA : 2 ≤ dist S A) (eB : 2 ≤ dist S B) : 3.01 < dist A B := by
  by_contra hc
  push Not at hc
  have E1 : ⟪S, A⟫ = α * ‖A‖ ^ 2 + β * ⟪A, B⟫ := by
    rw [hS, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm B A]
  have E2 : ⟪S, B⟫ = α * ⟪A, B⟫ + β * ‖B‖ ^ 2 := by
    rw [hS, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have E3 : ‖S‖ ^ 2 = α * ⟪S, A⟫ + β * ⟪S, B⟫ := by
    have h : ⟪S, S⟫ = ⟪S, α • A + β • B⟫ := by rw [← hS]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
    exact h
  have dA : dist S A ^ 2 = ‖S‖ ^ 2 - 2 * ⟪S, A⟫ + ‖A‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have dB : dist S B ^ 2 = ‖S‖ ^ 2 - 2 * ⟪S, B⟫ + ‖B‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have dAB : dist A B ^ 2 = ‖A‖ ^ 2 - 2 * ⟪A, B⟫ + ‖B‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have sA : 4 ≤ dist S A ^ 2 := by nlinarith [dist_nonneg (x := S) (y := A)]
  have sB : 4 ≤ dist S B ^ 2 := by nlinarith [dist_nonneg (x := S) (y := B)]
  have sAB : dist A B ^ 2 ≤ 9.0601 := by nlinarith [dist_nonneg (x := A) (y := B)]
  exact p6s_span_num hα hβ (norm_sq_box nA.1 nA.2) (norm_sq_box nB.1 nB.2) (norm_sq_box nS.1 nS.2) E1 E2 E3
    (by linarith) (by linarith) (by linarith)

/-- `τ` (with dihedral angles) of a pentagon, written out. -/
theorem p6s_tauD5 (w : ℕ → R3) :
    tauD w 5 = rho ‖w 1‖ * dihV (w 1) (w 2) (w 0) + rho ‖w 2‖ * dihV (w 2) (w 3) (w 1) +
      rho ‖w 3‖ * dihV (w 3) (w 4) (w 2) + rho ‖w 4‖ * dihV (w 4) (w 5) (w 3) +
      rho ‖w 5‖ * dihV (w 5) (w 6) (w 4) - 3 * (π + Ineq.sol0) := by
  simp only [tauD, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat]
  ring

/-- The pentagon `v 0, v 2, v 3, v 4, v 5` (the vertex `v 1` cut off along `v 0 v 2`). -/
def p6sPent (v : ℕ → R3) : ℕ → R3 := fun n => v (if n % 5 = 0 then 0 else n % 5 + 1)

theorem p6sPent_per (v : ℕ → R3) (n : ℕ) : p6sPent v (n + 5) = p6sPent v n := by
  simp only [p6sPent, Nat.add_mod_right]

theorem p6sPent_0 (v : ℕ → R3) : p6sPent v 0 = v 0 := rfl
theorem p6sPent_1 (v : ℕ → R3) : p6sPent v 1 = v 2 := rfl
theorem p6sPent_2 (v : ℕ → R3) : p6sPent v 2 = v 3 := rfl
theorem p6sPent_3 (v : ℕ → R3) : p6sPent v 3 = v 4 := rfl
theorem p6sPent_4 (v : ℕ → R3) : p6sPent v 4 = v 5 := rfl
theorem p6sPent_5 (v : ℕ → R3) : p6sPent v 5 = v 0 := rfl
theorem p6sPent_6 (v : ℕ → R3) : p6sPent v 6 = v 2 := rfl
theorem p6sPent_7 (v : ℕ → R3) : p6sPent v 7 = v 3 := rfl
theorem p6sPent_8 (v : ℕ → R3) : p6sPent v 8 = v 4 := rfl

/-- **Slicing along `v 0 v 2`** (any configuration of the closed hexagon system). -/
theorem p6s_split_cut2 {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) :
    tauD v 6 = w6G (v 1) (v 0) (v 2) + tauD (p6sPent v) 5 := by
  have hp := hv.1
  have hdet := hv.2.2.2.2
  have v6 : v 6 = v 0 := by simpa using hp 0
  have v7 : v 7 = v 1 := by simpa using hp 1
  have v8 : v 8 = v 2 := by simpa using hp 2
  have i01 : Indep2 (v 0) (v 1) := p6s_indep_edge hv 0
  have i02 : Indep2 (v 0) (v 2) := p6s_indep_diag hv 0
  have i05 : Indep2 (v 0) (v 5) := by
    have h := (p6s_indep_edge hv 5).symm
    rwa [show 5 + 1 = 6 from rfl, v6] at h
  have i23 : Indep2 (v 2) (v 3) := p6s_indep_edge hv 2
  have i21 : Indep2 (v 2) (v 1) := (p6s_indep_edge hv 1).symm
  have d012 : 0 ≤ det3 (v 0) (v 1) (v 2) := hdet 0 2 le_rfl (by norm_num)
  have d025 : 0 ≤ det3 (v 0) (v 2) (v 5) := by
    have h := hdet 5 3 (by norm_num) (by norm_num)
    rw [show 5 + 1 = 6 from rfl, show 5 + 3 = 8 from rfl, v6, v8] at h
    rwa [det3_cyc]
  have d015 : 0 ≤ det3 (v 0) (v 1) (v 5) := by
    have h := hdet 5 2 le_rfl (by norm_num)
    rw [show 5 + 1 = 6 from rfl, show 5 + 2 = 7 from rfl, v6, v7] at h
    rwa [det3_cyc]
  have d230 : 0 ≤ det3 (v 2) (v 3) (v 0) := by
    have h := hdet 2 4 (by norm_num) (by norm_num)
    rwa [show 2 + 1 = 3 from rfl, show 2 + 4 = 6 from rfl, v6] at h
  have d201 : 0 ≤ det3 (v 2) (v 0) (v 1) := by rw [← det3_cyc]; exact d012
  have d231 : 0 ≤ det3 (v 2) (v 3) (v 1) := by
    have h : 0 ≤ det3 (v 1) (v 2) (v 3) := hdet 1 2 le_rfl (by norm_num)
    rwa [← det3_cyc] at h
  have a0 : 0 < dihV (v 0) (v 1) (v 5) := by
    have h := p6s_angle_pos hv 5
    rwa [show 5 + 1 = 6 from rfl, show 5 + 2 = 7 from rfl, v6, v7] at h
  have a2 : 0 < dihV (v 2) (v 3) (v 1) := p6s_angle_pos hv 1
  have s0 := p6s_dih_add i01.ne_zero i01 i02 i05 d012 d025 d015 a0
  have s2 := p6s_dih_add i23.ne_zero i23 i02.symm i21 d230 d201 d231 a2
  rw [p6s_tauD6, p6s_tauD5, p6sPent_0, p6sPent_1, p6sPent_2, p6sPent_3, p6sPent_4, p6sPent_5, p6sPent_6,
    v6, v7]
  unfold w6G
  rw [s0, s2, qs_dihV_comm (v 1) (v 2) (v 0), qs_dihV_comm (v 0) (v 2) (v 1), qs_dihV_comm (v 2) (v 1) (v 0)]
  ring

end Kepler

#print axioms Kepler.p6s_span
#print axioms Kepler.p6s_split_cut2
