import Kepler.Analytic.Local.T5Entries

/-!
# The table of Lemma `5T1` (Section 7)

The entries of the table, restated with `τ(S) = tauTri ⟨a₀, a₂, a₃, 4, t₃, t₂⟩` and `τ_d` of the outer simplices
`A = (a₀, a₂, t₂)` and `B = (a₀, a₃, t₃)` (`tdf`) at their special apex norms: `z = 2` (`L`), `z = 2h₀` (`U`), a point
with `Δ = 0` (`R0`) or `Δ = 20` (`R20`), or `τ_d > 0.12` (`P`).
-/

namespace Kepler

open Set Filter Topology Real
open scoped RealInnerProductSpace

section Table

variable {a0 a2 a3 t2 t3 : ℝ}

theorem t5_kS : Ineq.rhazimatn_x a0 a2 a3 4 t3 t2 + Ineq.rhazim2atn_x a0 a2 a3 4 t3 t2 +
    Ineq.rhazim3atn_x a0 a2 a3 4 t3 t2 = tauTri ⟨a0, a2, a3, 4, t3, t2⟩ + (π + Ineq.sol0) := by
  simp only [tauTri, const1_mul_pi]
  ring

theorem t5_kc : π * Ineq.const1 = Ineq.sol0 := by rw [mul_comm, const1_mul_pi]

theorem t5_kLA : Ineq.mu6_x (2 * 2) a0 a2 0 0 0 * √(Ineq.delta_126_x (2 * 2) (2 * 2) (2 * 2) a0 a2 a3 4 t3 t2) =
    tdf a0 a2 t2 2 + Ineq.sol0 := by
  rw [tdmu_eq_mu6 sqrt_four', d126_eq, tdD_two_eq, tdf_two]
  ring

theorem t5_kLB : Ineq.mu6_x (2 * 2) a0 a3 0 0 0 * √(Ineq.delta_135_x (2 * 2) (2 * 2) (2 * 2) a0 a2 a3 4 t3 t2) =
    tdf a0 a3 t3 2 + Ineq.sol0 := by
  rw [tdmu_eq_mu6 sqrt_four', d135_eq, tdD_two_eq, tdf_two]
  ring

theorem t5_kUA : Ineq.mu6_x (2 * 1.26 * 2 * 1.26) a0 a2 0 0 0 *
    √(Ineq.delta_126_x (2 * 1.26 * 2 * 1.26) (2 * 2) (2 * 2) a0 a2 a3 4 t3 t2) = tdf a0 a2 t2 2.52 := by
  rw [tdmu_eq_mu6 sqrt_6', d126_eq, tdD_252_eq, tdf_252]

theorem t5_kUB : Ineq.mu6_x (2 * 1.26 * 2 * 1.26) a0 a3 0 0 0 *
    √(Ineq.delta_135_x (2 * 1.26 * 2 * 1.26) (2 * 2) (2 * 2) a0 a2 a3 4 t3 t2) = tdf a0 a3 t3 2.52 := by
  rw [tdmu_eq_mu6 sqrt_6', d135_eq, tdD_252_eq, tdf_252]

theorem t5_dA : Ineq.delta_126_x (4 * 1.26 * 1.26) 4 4 a0 a2 a3 4 t3 t2 = tdD a0 a2 t2 2.52 := by
  rw [d126_eq, tdD_252_eq']

theorem t5_dB : Ineq.delta_135_x (4 * 1.26 * 1.26) 4 4 a0 a2 a3 4 t3 t2 = tdD a0 a3 t3 2.52 := by
  rw [d135_eq, tdD_252_eq']

variable (ba0 : 4 ≤ a0 ∧ a0 ≤ 6.3504) (ba2 : 4 ≤ a2 ∧ a2 ≤ 6.3504) (ba3 : 4 ≤ a3 ∧ a3 ≤ 6.3504)
  (bt2 : 3.01 * 3.01 ≤ t2 ∧ t2 ≤ 3.237 * 3.237) (bt3 : 3.01 * 3.01 ≤ t3 ∧ t3 ≤ 3.237 * 3.237)
include ba0 ba2 ba3 bt2 bt3

omit ba0 ba2 ba3 bt2 bt3 in
theorem t5_e4 : (4 : ℝ) ≤ 4 ∧ (4 : ℝ) ≤ 4 := ⟨le_rfl, le_rfl⟩

theorem t5_059 (h059 : Ineq.Entry0059) : 0.541 < tauTri ⟨a0, a2, a3, 4, t3, t2⟩ := by
  have e := h059 a0 a2 a3 4 t3 t2 ba0 ba2 ba3 t5_e4 bt3 bt2
  simp only [Ineq.unit6, one_mul] at e
  rw [const1_mul_pi] at e
  have k := t5_kS (a0 := a0) (a2 := a2) (a3 := a3) (t2 := t2) (t3 := t3)
  linarith

theorem t5_190 (h190 : Ineq.Entry0190) : 0.616 < tauTri ⟨a0, a2, a3, 4, t3, t2⟩ + tdf a0 a2 t2 2 + 0.12 := by
  have e := h190 a0 a2 a3 4 t3 t2 ba0 ba2 ba3 t5_e4 bt3 bt2
  simp only [Ineq.unit6, one_mul] at e
  rw [t5_kLA, const1_mul_pi, t5_kc] at e
  have k := t5_kS (a0 := a0) (a2 := a2) (a3 := a3) (t2 := t2) (t3 := t3)
  linarith

theorem t5_192 (h192 : Ineq.Entry0192) :
    0.616 < tauTri ⟨a0, a2, a3, 4, t3, t2⟩ + tdf a0 a2 t2 2 + tdf a0 a3 t3 2 := by
  have e := h192 a0 a2 a3 4 t3 t2 ba0 ba2 ba3 t5_e4 bt3 bt2
  simp only [Ineq.unit6, one_mul] at e
  rw [t5_kLA, t5_kLB, const1_mul_pi, t5_kc] at e
  have k := t5_kS (a0 := a0) (a2 := a2) (a3 := a3) (t2 := t2) (t3 := t3)
  linarith

theorem t5_031 (h031 : Ineq.Entry0031) : 0.616 < tauTri ⟨a0, a2, a3, 4, t3, t2⟩ + tdf a0 a3 t3 2 + 0.053 := by
  have e := h031 a0 a2 a3 4 t3 t2 ba0 ba2 ba3 t5_e4 bt3 bt2
  simp only [Ineq.unit6, one_mul] at e
  rw [t5_kLB, const1_mul_pi, t5_kc] at e
  have k := t5_kS (a0 := a0) (a2 := a2) (a3 := a3) (t2 := t2) (t3 := t3)
  linarith

theorem t5_097 (h097 : Ineq.Entry0097) (hA : tdD a0 a2 t2 2.52 ≤ 20) :
    0.616 < tauTri ⟨a0, a2, a3, 4, t3, t2⟩ + tdf a0 a3 t3 2 := by
  have e := h097 a0 a2 a3 4 t3 t2 ba0 ba2 ba3 t5_e4 bt3 bt2
  simp only [Ineq.unit6, one_mul] at e
  rw [t5_dA, t5_kLB, const1_mul_pi, t5_kc] at e
  have k := t5_kS (a0 := a0) (a2 := a2) (a3 := a3) (t2 := t2) (t3 := t3)
  rcases e with e | e
  · linarith
  · linarith

theorem t5_108 (h108 : Ineq.Entry0108) (hA : tdD a0 a2 t2 2.52 ≤ 20) :
    0.616 < tauTri ⟨a0, a2, a3, 4, t3, t2⟩ + 0.053 := by
  have e := h108 a0 a2 a3 4 t3 t2 ba0 ba2 ba3 t5_e4 bt3 bt2
  simp only [Ineq.unit6, one_mul] at e
  rw [t5_dA, const1_mul_pi] at e
  have k := t5_kS (a0 := a0) (a2 := a2) (a3 := a3) (t2 := t2) (t3 := t3)
  rcases e with e | e
  · linarith
  · linarith

omit ba3 bt3 in
/-- The data of a point with `Δ = d` (`d = 0` or `20`) of the simplex `A`. -/
theorem t5_rootA {d z : ℝ} (hd : d ≤ 20) (hz : 2 ≤ z ∧ z < 2.52) (hR : tdD a0 a2 t2 z = d) :
    z ^ 2 = Ineq.edge2_flatD_x1 d a0 a2 t2 4 4 ∧ tdD a0 a2 t2 2.52 < d := by
  have ht : 0 < t2 := by linarith [bt2.1]
  have h2 : d < tdD a0 a2 t2 2 := lt_of_le_of_lt hd (tdD_two_gt ba0 ba2 bt2)
  have r := td_root ht h2 hz.1 hR
  exact ⟨r.1, r.2 hz.2⟩

omit ba3 bt3 in
theorem t5_fA0 {z : ℝ} (hz : 2 ≤ z ∧ z < 2.52) (hR : tdD a0 a2 t2 z = 0) :
    Ineq.flat_term2_126_x 0 4 4 a0 a2 a3 4 t3 t2 = tdf a0 a2 t2 z :=
  tdf_root0 (by linarith [bt2.1]) (by linarith [tdD_two_gt ba0 ba2 bt2]) hz.1 hR

theorem t5_101 (h101 : Ineq.Entry0101) {z : ℝ} (hz : 2 ≤ z ∧ z < 2.52) (hR : tdD a0 a2 t2 z = 0) :
    0.616 < tauTri ⟨a0, a2, a3, 4, t3, t2⟩ + tdf a0 a2 t2 z + 0.12 := by
  have e := h101 a0 a2 a3 4 t3 t2 ba0 ba2 ba3 t5_e4 bt3 bt2
  simp only [Ineq.unit6, one_mul] at e
  rw [t5_dA, t5_fA0 (a3 := a3) (t3 := t3) ba0 ba2 bt2 hz hR, const1_mul_pi] at e
  have r := t5_rootA ba0 ba2 bt2 (by norm_num) hz hR
  have k := t5_kS (a0 := a0) (a2 := a2) (a3 := a3) (t2 := t2) (t3 := t3)
  rcases e with e | e
  · linarith
  · linarith [r.2]

theorem t5_040 (h040 : Ineq.Entry0040) {z : ℝ} (hz : 2 ≤ z ∧ z < 2.52) (hR : tdD a0 a2 t2 z = 0) :
    0.616 < tauTri ⟨a0, a2, a3, 4, t3, t2⟩ + tdf a0 a2 t2 z + tdf a0 a3 t3 2 := by
  have e := h040 a0 a2 a3 4 t3 t2 ba0 ba2 ba3 t5_e4 bt3 bt2
  simp only [Ineq.unit6, one_mul] at e
  rw [t5_dA, t5_fA0 (a3 := a3) (t3 := t3) ba0 ba2 bt2 hz hR, t5_kLB, const1_mul_pi, t5_kc] at e
  have r := t5_rootA ba0 ba2 bt2 (by norm_num) hz hR
  have k := t5_kS (a0 := a0) (a2 := a2) (a3 := a3) (t2 := t2) (t3 := t3)
  rcases e with e | e
  · linarith
  · linarith [r.2]

theorem t5_022 (h022 : Ineq.Entry0022) {z : ℝ} (hz : 2 ≤ z ∧ z < 2.52) (hR : tdD a0 a2 t2 z = 0)
    (hB : 20 ≤ tdD a0 a3 t3 2.52) :
    0.616 < tauTri ⟨a0, a2, a3, 4, t3, t2⟩ + tdf a0 a2 t2 z + tdf a0 a3 t3 2.52 := by
  have e := h022 a0 a2 a3 4 t3 t2 ba0 ba2 ba3 t5_e4 bt3 bt2
  simp only [Ineq.unit6, one_mul] at e
  rw [t5_dA, t5_dB, t5_fA0 (a3 := a3) (t3 := t3) ba0 ba2 bt2 hz hR, t5_kUB, const1_mul_pi] at e
  have r := t5_rootA ba0 ba2 bt2 (by norm_num) hz hR
  have k := t5_kS (a0 := a0) (a2 := a2) (a3 := a3) (t2 := t2) (t3 := t3)
  rcases e with e | e | e
  · linarith
  · linarith
  · linarith [r.2]

omit ba2 bt2 in
/-- The data of a point with `Δ = 20` of the simplex `B`: `φ` at the larger root, `Δ < 20` at `2h₀`, and the lower
bound of `τ_d`. -/
theorem t5_rootB20 {z : ℝ} (hz : 2 ≤ z ∧ z < 2.52) (hR : tdD a0 a3 t3 z = 20) :
    Ineq.flat_term2_135_x 20 4 4 a0 a2 a3 4 t3 t2 = Ineq.sol0 * (z - 2.52) / 0.52 ∧ tdD a0 a3 t3 2.52 < 20 ∧
      0.705 * (Ineq.sol0 * (z - 2.52) / 0.52) + 4.47 * (0.012 + 0.01 * (5.04 - √a0 - √a3)) ≤ tdf a0 a3 t3 z := by
  have ht : 0 < t3 := by linarith [bt3.1]
  have h2 : 20 < tdD a0 a3 t3 2 := tdD_two_gt ba0 ba3 bt3
  exact ⟨flat_root20 ht h2 hz.1 hR, (td_root ht h2 hz.1 hR).2 hz.2, tdf_R20 ba0 ba3 ⟨hz.1, hz.2.le⟩ hR⟩

theorem t5_000 (h000 : Ineq.Entry0000) {zA zB : ℝ} (hzA : 2 ≤ zA ∧ zA < 2.52) (hRA : tdD a0 a2 t2 zA = 0)
    (hzB : 2 ≤ zB ∧ zB < 2.52) (hRB : tdD a0 a3 t3 zB = 20) :
    0.616 < tauTri ⟨a0, a2, a3, 4, t3, t2⟩ + tdf a0 a2 t2 zA + tdf a0 a3 t3 zB := by
  have e := h000 a0 a2 a3 4 t3 t2 ba0 ba2 ba3 t5_e4 bt3 bt2
  obtain ⟨hfB, hB, hτB⟩ := t5_rootB20 (a2 := a2) (t2 := t2) ba0 ba3 bt3 hzB hRB
  have rA := t5_rootA ba0 ba2 bt2 (by norm_num) hzA hRA
  have s1 : Ineq.sqrt_x1 a0 a2 a3 4 t3 t2 = √a0 := rfl
  have s3 : Ineq.sqrt_x3 a0 a2 a3 4 t3 t2 = √a3 := rfl
  simp only [Ineq.unit6, one_mul] at e
  rw [t5_dA, t5_dB, t5_fA0 (a3 := a3) (t3 := t3) ba0 ba2 bt2 hzA hRA, hfB, s1, s3, const1_mul_pi] at e
  have k := t5_kS (a0 := a0) (a2 := a2) (a3 := a3) (t2 := t2) (t3 := t3)
  set φ := Ineq.sol0 * (zB - 2.52) / 0.52 with hφ
  rcases e with e | e | e
  · linarith
  · linarith
  · linarith [rA.2]

theorem t5_010 (h010 : Ineq.Entry0010) {zB : ℝ} (hzB : 2 ≤ zB ∧ zB < 2.52) (hRB : tdD a0 a3 t3 zB = 20)
    (hA1 : 0 ≤ tdD a0 a2 t2 2.52) (hA2 : tdD a0 a2 t2 2.52 ≤ 20) :
    0.616 < tauTri ⟨a0, a2, a3, 4, t3, t2⟩ + tdf a0 a3 t3 zB := by
  have e := h010 a0 a2 a3 4 t3 t2 ba0 ba2 ba3 t5_e4 bt3 bt2
  obtain ⟨hfB, hB, hτB⟩ := t5_rootB20 (a2 := a2) (t2 := t2) ba0 ba3 bt3 hzB hRB
  have s1 : Ineq.sqrt_x1 a0 a2 a3 4 t3 t2 = √a0 := rfl
  have s3 : Ineq.sqrt_x3 a0 a2 a3 4 t3 t2 = √a3 := rfl
  simp only [Ineq.unit6, one_mul] at e
  rw [t5_dA, t5_dB, hfB, s1, s3, const1_mul_pi] at e
  have k := t5_kS (a0 := a0) (a2 := a2) (a3 := a3) (t2 := t2) (t3 := t3)
  have hφ0 : Ineq.sol0 * (zB - 2.52) / 0.52 ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [sol0_bounds.1]) (by linarith [hzB.2])
  set φ := Ineq.sol0 * (zB - 2.52) / 0.52 with hφ
  rcases e with e | e | e | e
  · linarith
  · linarith
  · linarith
  · linarith

theorem t5_211 (h211 : Ineq.Entry0211) {zB : ℝ} (hzB : 2 ≤ zB ∧ zB < 2.52) (hRB : tdD a0 a3 t3 zB = 20)
    (hA : 20 ≤ tdD a0 a2 t2 2.52) :
    0.616 < tauTri ⟨a0, a2, a3, 4, t3, t2⟩ + tdf a0 a3 t3 zB + tdf a0 a2 t2 2.52 := by
  have e := h211 a0 a2 a3 4 t3 t2 ba0 ba2 ba3 t5_e4 bt3 bt2
  obtain ⟨hfB, hB, hτB⟩ := t5_rootB20 (a2 := a2) (t2 := t2) ba0 ba3 bt3 hzB hRB
  have s1 : Ineq.sqrt_x1 a0 a2 a3 4 t3 t2 = √a0 := rfl
  have s3 : Ineq.sqrt_x3 a0 a2 a3 4 t3 t2 = √a3 := rfl
  simp only [Ineq.unit6, one_mul] at e
  rw [t5_dA, t5_dB, hfB, s1, s3, t5_kUA, const1_mul_pi] at e
  have k := t5_kS (a0 := a0) (a2 := a2) (a3 := a3) (t2 := t2) (t3 := t3)
  have hφ0 : Ineq.sol0 * (zB - 2.52) / 0.52 ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [sol0_bounds.1]) (by linarith [hzB.2])
  set φ := Ineq.sol0 * (zB - 2.52) / 0.52 with hφ
  rcases e with e | e | e
  · linarith
  · linarith
  · linarith

end Table

end Kepler
