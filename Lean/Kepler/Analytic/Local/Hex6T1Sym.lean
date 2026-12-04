import Kepler.Analytic.Local.Hex6T1EntB

/-!
# Lemma `6T1` (Section 7): the symmetries of `C`

The entries `7550003505 a b c` assume `a ≤ b ≤ c` for the regimes of the outer simplices on the edges `234`, `126`,
`135` of `C` and order the bases when two regimes coincide (`h6_sorted`). A permutation of the vertices `v₀, v₂, v₄`
of `C` permutes `(x₁, x₂, x₃)` and `(x₄, x₅, x₆)` alike and the outer simplices with them, and leaves `τ(C)` and
`𝒜(C)` unchanged; ordering the outer simplices by (regime, base length) (`h6K`) gives **`h6_sym`**:
`τ(C) + β_{r₁} + β_{r₂} + β_{r₃} > 0.712` for any regimes `r₁, r₂, r₃` of the outer simplices on `234`, `126`, `135`.
-/

namespace Kepler

open Real

/-- The order of the outer simplices: by regime, then by the base length. -/
def h6K (r : ℕ) (u : ℝ) (r' : ℕ) (u' : ℝ) : Prop := r < r' ∨ (r = r' ∧ u ≤ u')

theorem h6K_total (r r' : ℕ) (u u' : ℝ) : h6K r u r' u' ∨ h6K r' u' r u := by
  rcases lt_trichotomy r r' with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total u u' with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

theorem h6K_le {r r' : ℕ} {u u' : ℝ} (h : h6K r u r' u') : r ≤ r' := by
  rcases h with h | ⟨h, _⟩ <;> omega

theorem h6K_eq {r r' : ℕ} {u u' : ℝ} (h : h6K r u r' u') : r = r' → u ≤ u' := by
  rcases h with h | ⟨_, h⟩
  · intro e
    omega
  · intro _
    exact h

/-! ## `τ(C)` and `𝒜(C)` under the permutations of the vertices -/

section Perm

variable (x1 x2 x3 x4 x5 x6 : ℝ)

theorem h6_tT_cyc : tauTri ⟨x2, x3, x1, x5, x6, x4⟩ = tauTri ⟨x1, x2, x3, x4, x5, x6⟩ := by
  simp only [tauTri, Ineq.rhazimatn_x, Ineq.rhazim2atn_x, Ineq.rhazim3atn_x]
  ring

theorem h6_tT_swap : tauTri ⟨x1, x3, x2, x4, x6, x5⟩ = tauTri ⟨x1, x2, x3, x4, x5, x6⟩ :=
  tauTri_swapT ⟨x1, x2, x3, x4, x5, x6⟩

theorem h6_tT_cyc2 : tauTri ⟨x3, x1, x2, x6, x4, x5⟩ = tauTri ⟨x1, x2, x3, x4, x5, x6⟩ :=
  (h6_tT_cyc x2 x3 x1 x5 x6 x4).trans (h6_tT_cyc x1 x2 x3 x4 x5 x6)

theorem h6_tT_p12 : tauTri ⟨x2, x1, x3, x5, x4, x6⟩ = tauTri ⟨x1, x2, x3, x4, x5, x6⟩ :=
  (h6_tT_swap x2 x3 x1 x5 x6 x4).trans (h6_tT_cyc x1 x2 x3 x4 x5 x6)

theorem h6_tT_p13 : tauTri ⟨x3, x2, x1, x6, x5, x4⟩ = tauTri ⟨x1, x2, x3, x4, x5, x6⟩ :=
  (h6_tT_swap x3 x1 x2 x6 x4 x5).trans (h6_tT_cyc2 x1 x2 x3 x4 x5 x6)

theorem h6_eA_swap : Ineq.eulerA_x x1 x3 x2 x4 x6 x5 = Ineq.eulerA_x x1 x2 x3 x4 x5 x6 := by
  unfold Ineq.eulerA_x
  ring

theorem h6_eA_cyc : Ineq.eulerA_x x2 x3 x1 x5 x6 x4 = Ineq.eulerA_x x1 x2 x3 x4 x5 x6 := by
  unfold Ineq.eulerA_x
  ring

theorem h6_eA_cyc2 : Ineq.eulerA_x x3 x1 x2 x6 x4 x5 = Ineq.eulerA_x x1 x2 x3 x4 x5 x6 := by
  unfold Ineq.eulerA_x
  ring

theorem h6_eA_p12 : Ineq.eulerA_x x2 x1 x3 x5 x4 x6 = Ineq.eulerA_x x1 x2 x3 x4 x5 x6 := by
  unfold Ineq.eulerA_x
  ring

theorem h6_eA_p13 : Ineq.eulerA_x x3 x2 x1 x6 x5 x4 = Ineq.eulerA_x x1 x2 x3 x4 x5 x6 := by
  unfold Ineq.eulerA_x
  ring

end Perm

/-- **The entries for any regimes**: `τ(C) + β_{r₁} + β_{r₂} + β_{r₃} > 0.712` for the outer simplices on the edges
`234`, `126`, `135` of `C` in the regimes `r₁`, `r₂`, `r₃`. -/
theorem h6_sym (H : H6Ents) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) {r1 r2 r3 : ℕ} (h1 : r1 ≤ 4) (h2 : r2 ≤ 4) (h3 : r3 ≤ 4)
    (c1 : h6RegC r1 x2 x3 x4) (c2 : h6RegC r2 x1 x2 x6) (c3 : h6RegC r3 x1 x3 x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB r1 x2 x3 x4 + h6RegB r2 x1 x2 x6 + h6RegB r3 x1 x3 x5 := by
  -- the keys `k₁ = (r₁, x₄)` (edge `234`), `k₂ = (r₃, x₅)` (edge `135`), `k₃ = (r₂, x₆)` (edge `126`)
  have c1' := (h6RegC_comm r1 x2 x3 x4).1 c1
  have c2' := (h6RegC_comm r2 x1 x2 x6).1 c2
  have c3' := (h6RegC_comm r3 x1 x3 x5).1 c3
  have e1 := h6RegB_comm r1 x3 x2 x4
  have e2 := h6RegB_comm r2 x2 x1 x6
  have e3 := h6RegB_comm r3 x3 x1 x5
  rcases h6K_total r1 r2 x4 x6 with k13 | k31
  · rcases h6K_total r2 r3 x6 x5 with k32 | k23
    · -- `k₁ ≤ k₃ ≤ k₂`
      exact h6_sorted H b1 b2 b3 b4 b5 b6 hA (h6K_le k13) (h6K_le k32) h3 c1 c2 c3 (h6K_eq k13) (h6K_eq k32)
    · rcases h6K_total r1 r3 x4 x5 with k12 | k21
      · -- `k₁ ≤ k₂ ≤ k₃`: the vertices `v₀, v₄, v₂`
        have h := h6_sorted H b1 b3 b2 b4 b6 b5 (by rw [h6_eA_swap]; exact hA) (h6K_le k12) (h6K_le k23) h2
          c1' c3 c2 (h6K_eq k12) (h6K_eq k23)
        have t := h6_tT_swap x1 x2 x3 x4 x5 x6
        linarith
      · -- `k₂ ≤ k₁ ≤ k₃`: the vertices `v₂, v₄, v₀`
        have h := h6_sorted H b2 b3 b1 b5 b6 b4 (by rw [h6_eA_cyc]; exact hA) (h6K_le k21) (h6K_le k13) h2
          c3' c1 c2' (h6K_eq k21) (h6K_eq k13)
        have t := h6_tT_cyc x1 x2 x3 x4 x5 x6
        linarith
  · rcases h6K_total r3 r2 x5 x6 with k23 | k32
    · -- `k₂ ≤ k₃ ≤ k₁`: the vertices `v₂, v₀, v₄`
      have h := h6_sorted H b2 b1 b3 b5 b4 b6 (by rw [h6_eA_p12]; exact hA) (h6K_le k23) (h6K_le k31) h1
        c3 c2' c1 (h6K_eq k23) (h6K_eq k31)
      have t := h6_tT_p12 x1 x2 x3 x4 x5 x6
      linarith
    · rcases h6K_total r1 r3 x4 x5 with k12 | k21
      · -- `k₃ ≤ k₁ ≤ k₂`: the vertices `v₄, v₂, v₀`
        have h := h6_sorted H b3 b2 b1 b6 b5 b4 (by rw [h6_eA_p13]; exact hA) (h6K_le k31) (h6K_le k12) h3
          c2' c1' c3' (h6K_eq k31) (h6K_eq k12)
        have t := h6_tT_p13 x1 x2 x3 x4 x5 x6
        linarith
      · -- `k₃ ≤ k₂ ≤ k₁`: the vertices `v₄, v₀, v₂`
        have h := h6_sorted H b3 b1 b2 b6 b4 b5 (by rw [h6_eA_cyc2]; exact hA) (h6K_le k32) (h6K_le k21) h1
          c2 c3' c1' (h6K_eq k32) (h6K_eq k21)
        have t := h6_tT_cyc2 x1 x2 x3 x4 x5 x6
        linarith

end Kepler

#print axioms Kepler.h6_sym
