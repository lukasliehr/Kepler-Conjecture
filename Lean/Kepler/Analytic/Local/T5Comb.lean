import Kepler.Analytic.Local.T5Table

/-!
# Lemma `5T1` (Section 7): the combination of the types

With the minimizers of `τ_d` of the outer simplices `A`, `B` (Lemma `taud-min`, `d = 0`), the table of entries covers
all combinations of types (`t5_combI`: `A` of type `L` or `P`), and, when both are of type `U` or `R0`, the minimizer
of `B` with `d = 20` (one of the outer simplices has `Δ ≥ 20`, `t5_combII`). The two orientations of the entries are
related by `t5_swapS` (`τ(S)` is symmetric in `v 2 ↔ v 3`).

**`t5_comb`**: `τ(S) + τ_d(A) + τ_d(B) > 0.616` if `Δ(A) ≥ 20` or `Δ(B) ≥ 20`.
-/

namespace Kepler

open Set Filter Topology Real
open scoped RealInnerProductSpace

theorem t5_swapS (a0 a2 a3 t2 t3 : ℝ) : tauTri ⟨a0, a3, a2, 4, t2, t3⟩ = tauTri ⟨a0, a2, a3, 4, t3, t2⟩ :=
  tauTri_swapT ⟨a0, a2, a3, 4, t3, t2⟩

/-- The entries of the table of `5T1`. -/
structure T5E : Prop where
  e059 : Ineq.Entry0059
  e190 : Ineq.Entry0190
  e192 : Ineq.Entry0192
  e031 : Ineq.Entry0031
  e097 : Ineq.Entry0097
  e108 : Ineq.Entry0108
  e101 : Ineq.Entry0101
  e040 : Ineq.Entry0040
  e022 : Ineq.Entry0022
  e000 : Ineq.Entry0000
  e010 : Ineq.Entry0010
  e211 : Ineq.Entry0211
  e005 : Ineq.Entry0005
  e126 : Ineq.Entry0126

section Comb

variable {a0 a2 a3 t2 t3 : ℝ} (E : T5E) (ba0 : 4 ≤ a0 ∧ a0 ≤ 6.3504) (ba2 : 4 ≤ a2 ∧ a2 ≤ 6.3504)
  (ba3 : 4 ≤ a3 ∧ a3 ≤ 6.3504) (bt2 : 3.01 * 3.01 ≤ t2 ∧ t2 ≤ 3.237 * 3.237)
  (bt3 : 3.01 * 3.01 ≤ t3 ∧ t3 ≤ 3.237 * 3.237)
include E ba0 ba2 ba3 bt2 bt3

/-- `A` of type `L` (`z = 2`) or `P` (`τ_d > 0.12`). -/
theorem t5_combI {zA zB : ℝ} (hzB : 2 ≤ zB)
    (tA : zA = 2 ∨ 0.12 < tdf a0 a2 t2 zA)
    (tB : zB = 2 ∨ zB = 2.52 ∨ (zB < 2.52 ∧ tdD a0 a3 t3 zB = 0) ∨ 0.12 < tdf a0 a3 t3 zB) :
    0.616 < tauTri ⟨a0, a2, a3, 4, t3, t2⟩ + tdf a0 a2 t2 zA + tdf a0 a3 t3 zB := by
  have hS := t5_swapS a0 a2 a3 t2 t3
  have h059 := t5_059 ba0 ba2 ba3 bt2 bt3 E.e059
  rcases tA with hA | hA <;> rcases tB with hB | hB | ⟨hB1, hB2⟩ | hB
  · subst hA hB
    exact t5_192 ba0 ba2 ba3 bt2 bt3 E.e192
  · subst hA hB
    have hU := tdf_252_nonneg (t := t3) ba0 ba3
    by_cases hd : tdD a0 a3 t3 2.52 ≤ 20
    · have := t5_097 ba0 ba3 ba2 bt3 bt2 E.e097 hd
      linarith [hU.1]
    · have := t5_031 ba0 ba3 ba2 bt3 bt2 E.e031
      linarith [hU.2 (le_of_lt (not_le.mp hd))]
  · subst hA
    have := t5_040 ba0 ba3 ba2 bt3 bt2 E.e040 ⟨hzB, hB1⟩ hB2
    linarith
  · subst hA
    have := t5_190 ba0 ba2 ba3 bt2 bt3 E.e190
    linarith
  · subst hB
    have := t5_190 ba0 ba3 ba2 bt3 bt2 E.e190
    linarith
  · subst hB
    have hU := tdf_252_nonneg (t := t3) ba0 ba3
    linarith [hU.1]
  · have := t5_101 ba0 ba3 ba2 bt3 bt2 E.e101 ⟨hzB, hB1⟩ hB2
    linarith
  · linarith

/-- `A` of type `U` or `R0`, and `Δ(B) ≥ 20`: the minimizer of `B` with `d = 20`. -/
theorem t5_combII {zA zB : ℝ} (hzA : 2 ≤ zA)
    (hA0 : 0 ≤ tdD a0 a2 t2 zA) (tA : zA = 2.52 ∨ (zA < 2.52 ∧ tdD a0 a2 t2 zA = 0))
    (hzB : 2 ≤ zB ∧ zB ≤ 2.52) (hB20 : 20 ≤ tdD a0 a3 t3 zB) :
    0.616 < tauTri ⟨a0, a2, a3, 4, t3, t2⟩ + tdf a0 a2 t2 zA + tdf a0 a3 t3 zB := by
  obtain ⟨z, hz, hz20, hle, ht⟩ := taud_min E.e005 E.e126 ba0 ba3 bt3 (by norm_num) hzB hB20
  suffices h : 0.616 < tauTri ⟨a0, a2, a3, 4, t3, t2⟩ + tdf a0 a2 t2 zA + tdf a0 a3 t3 z by linarith
  have h059 := t5_059 ba0 ba2 ba3 bt2 bt3 E.e059
  have hUA := tdf_252_nonneg (t := t2) ba0 ba2
  have hUB := tdf_252_nonneg (t := t3) ba0 ba3
  rcases tA with hA | ⟨hA1, hA2⟩
  · subst hA
    rcases ht with h2 | h2 | h2 | h2
    · subst h2
      by_cases hd : tdD a0 a2 t2 2.52 ≤ 20
      · have := t5_097 ba0 ba2 ba3 bt2 bt3 E.e097 hd
        linarith [hUA.1]
      · have := t5_031 ba0 ba2 ba3 bt2 bt3 E.e031
        linarith [hUA.2 (le_of_lt (not_le.mp hd))]
    · subst h2
      have hB := hUB.2 hz20
      by_cases hd : tdD a0 a2 t2 2.52 ≤ 20
      · have := t5_108 ba0 ba2 ba3 bt2 bt3 E.e108 hd
        linarith [hUA.1]
      · linarith [hUA.2 (le_of_lt (not_le.mp hd))]
    · by_cases e : z = 2.52
      · subst e
        have hB := hUB.2 hz20
        by_cases hd : tdD a0 a2 t2 2.52 ≤ 20
        · have := t5_108 ba0 ba2 ba3 bt2 bt3 E.e108 hd
          linarith [hUA.1]
        · linarith [hUA.2 (le_of_lt (not_le.mp hd))]
      · have hz' : 2 ≤ z ∧ z < 2.52 := ⟨hz.1, lt_of_le_of_ne hz.2 e⟩
        by_cases hd : tdD a0 a2 t2 2.52 ≤ 20
        · have := t5_010 ba0 ba2 ba3 bt2 bt3 E.e010 hz' h2 hA0 hd
          linarith [hUA.1]
        · have := t5_211 ba0 ba2 ba3 bt2 bt3 E.e211 hz' h2 (le_of_lt (not_le.mp hd))
          linarith
    · linarith [hUA.1]
  · have hzA' : 2 ≤ zA ∧ zA < 2.52 := ⟨hzA, hA1⟩
    rcases ht with h2 | h2 | h2 | h2
    · subst h2
      have := t5_040 ba0 ba2 ba3 bt2 bt3 E.e040 hzA' hA2
      linarith
    · subst h2
      have := t5_022 ba0 ba2 ba3 bt2 bt3 E.e022 hzA' hA2 hz20
      linarith
    · by_cases e : z = 2.52
      · subst e
        have := t5_022 ba0 ba2 ba3 bt2 bt3 E.e022 hzA' hA2 hz20
        linarith
      · have hz' : 2 ≤ z ∧ z < 2.52 := ⟨hz.1, lt_of_le_of_ne hz.2 e⟩
        have := t5_000 ba0 ba2 ba3 bt2 bt3 E.e000 hzA' hA2 hz' h2
        linarith
    · have := t5_101 ba0 ba2 ba3 bt2 bt3 E.e101 hzA' hA2
      linarith

end Comb

/-- The type of a minimizer from Lemma `taud-min`. -/
theorem t5_type {a b t d z : ℝ} (hz : z ≤ 2.52)
    (h : z = 2 ∨ z = 2.52 ∨ tdD a b t z = d ∨ 0.12 < tdf a b t z) :
    (z = 2 ∨ 0.12 < tdf a b t z) ∨ (z = 2.52 ∨ (z < 2.52 ∧ tdD a b t z = d)) := by
  rcases h with h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
  · by_cases e : z = 2.52
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨lt_of_le_of_ne hz e, h⟩)
  · exact Or.inl (Or.inr h)

/-- **The combination**: `τ(S) + τ_d(A) + τ_d(B) > 0.616` if one of the outer simplices has `Δ ≥ 20`. -/
theorem t5_comb (E : T5E) {a0 a2 a3 t2 t3 zA zB : ℝ} (ba0 : 4 ≤ a0 ∧ a0 ≤ 6.3504) (ba2 : 4 ≤ a2 ∧ a2 ≤ 6.3504)
    (ba3 : 4 ≤ a3 ∧ a3 ≤ 6.3504) (bt2 : 3.01 * 3.01 ≤ t2 ∧ t2 ≤ 3.237 * 3.237)
    (bt3 : 3.01 * 3.01 ≤ t3 ∧ t3 ≤ 3.237 * 3.237) (hzA : 2 ≤ zA ∧ zA ≤ 2.52) (hzB : 2 ≤ zB ∧ zB ≤ 2.52)
    (hA0 : 0 ≤ tdD a0 a2 t2 zA) (hB0 : 0 ≤ tdD a0 a3 t3 zB)
    (h20 : 20 ≤ tdD a0 a2 t2 zA ∨ 20 ≤ tdD a0 a3 t3 zB) :
    0.616 < tauTri ⟨a0, a2, a3, 4, t3, t2⟩ + tdf a0 a2 t2 zA + tdf a0 a3 t3 zB := by
  have hS := t5_swapS a0 a2 a3 t2 t3
  obtain ⟨zA1, hzA1, hA1, hleA, htA⟩ := taud_min E.e005 E.e126 ba0 ba2 bt2 le_rfl hzA hA0
  obtain ⟨zB1, hzB1, hB1, hleB, htB⟩ := taud_min E.e005 E.e126 ba0 ba3 bt3 le_rfl hzB hB0
  rcases t5_type hzA1.2 htA with tA | tA
  · have := t5_combI E ba0 ba2 ba3 bt2 bt3 hzB1.1 tA
      (by
        rcases t5_type hzB1.2 htB with (h | h) | (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h)))
    linarith
  rcases t5_type hzB1.2 htB with tB | tB
  · have := t5_combI E ba0 ba3 ba2 bt3 bt2 hzA1.1 tB (Or.inr (tA.imp id Or.inl))
    linarith
  rcases h20 with h | h
  · have := t5_combII E ba0 ba3 ba2 bt3 bt2 hzB1.1 hB1 tB hzA h
    linarith
  · have := t5_combII E ba0 ba2 ba3 bt2 bt3 hzA1.1 hA1 tA hzB h
    linarith

end Kepler

#print axioms Kepler.t5_comb
