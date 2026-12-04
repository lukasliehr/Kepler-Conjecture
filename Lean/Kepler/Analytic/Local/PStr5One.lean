import Kepler.Analytic.Local.PStr5Z

/-!
# `P5str`: one straight vertex (Section 7)

**`p5One_of`**: `P5One` (`Local/PStr5Two.lean`) from the entries, the closed-set versions of `4M6`, `4M7`, `4M8` and
the claim **`P5DS`** below. Let `v` be a minimizer in the normal form with `v 0` the only straight vertex and suppose
`τ(v) < 0.616`.

* A diagonal `≤ 3.01`: the slices (`ps5_cut`) give `τ ≥ 0.616`.
* Otherwise all diagonals exceed `3.01`. The standard edges among `v 1 v 2`, `v 2 v 3`, `v 3 v 4` are `2` by the
  lateral motions (`ps5_latBC`, `ps5_latCD`, `ps5_latDA`, entry `4828966562`), the distinguished edge among them is
  `2` by the ear rotations (`ps5_earBC`, `ps5_earCD`, `ps5_earDA`, entry `6843920790`). By `ps5_Sterm`, `|v 0| = 2` or
  both edges at `v 0` are `2`. If both edges at `v 0` are standard, `ps5_CD` gives `|v 2 - v 3| > 2`, a contradiction.
* `P5DS`: the distinguished edge at `v 0` longer than `2h₀` and `|v 0| = 2` (by the reflection we may take it to be
  `v 0 v 1`; the minimum of `|v 2 - v 3|` there is `2.033 > 2`, the projection of `ps5_CD` is not sharp enough). It is
  proved in `Local/PStr5W.lean` (`p5DS`: an ear rotation with entry `6843920790` if the dihedral angle at `v 1` is
  obtuse, the sharper projection `ps5_CDac` of `Local/PStr5V.lean` otherwise), and `p5One_ent` gives `P5One` from
  the entries and the closed-set quadrilateral bounds.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- **The remaining case**: `|v 0| = 2`, the distinguished edge `v 0 v 1` longer than `2h₀`, the edges `v 1 v 2`,
`v 2 v 3`, `v 3 v 4` of length `2` and all diagonals `> 3.01` do not occur at a minimizer in the normal form. -/
def P5DS : Prop :=
  ∀ (m : ℕ) (v : ℕ → R3) (α β : ℝ), P5NF m v α β → (∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5) →
    (∀ n l, 2 ≤ l → l + 2 ≤ 5 → 3.01 < dist (v n) (v (n + l))) →
    dist (v 1) (v 2) = 2 → dist (v 2) (v 3) = 2 → dist (v 3) (v 4) = 2 → ‖v 0‖ = 2 →
    dist (v 4) (v 0) ≤ 2 * h0 → 2 * h0 < dist (v 0) (v 1) → False

/-- All diagonals from the five pairs. -/
theorem ps5_hsd_of {v : ℕ → R3} (hp : ∀ n, v (n + 5) = v n) (d02 : 3.01 < dist (v 0) (v 2))
    (d13 : 3.01 < dist (v 1) (v 3)) (d24 : 3.01 < dist (v 2) (v 4)) (d03 : 3.01 < dist (v 0) (v 3))
    (d14 : 3.01 < dist (v 1) (v 4)) : ∀ n l, 2 ≤ l → l + 2 ≤ 5 → 3.01 < dist (v n) (v (n + l)) := by
  have v5 : v 5 = v 0 := by simpa using hp 0
  have v6 : v 6 = v 1 := by simpa using hp 1
  have v7 : v 7 = v 2 := by simpa using hp 2
  have hq : ∀ n, v n = v (n % 5) := fun n => by have := pg_rep_mod hp n 0; simpa using this
  have hq' : ∀ n j, v (n + j) = v (n % 5 + j) := pg_rep_mod hp
  intro n l h1 h2
  rw [hq n, hq' n l]
  have hn : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hl : l = 2 ∨ l = 3 := by omega
  generalize n % 5 = r at hn ⊢
  interval_cases r <;> rcases hl with rfl | rfl <;> simp only [Nat.reduceAdd, v5, v6, v7] <;>
    first
    | exact d02 | exact d13 | exact d24 | exact d03 | exact d14
    | (rw [dist_comm]; first | exact d02 | exact d13 | exact d24 | exact d03 | exact d14)

theorem hiS_val (m n : ℕ) : hiS m n = if (n + m) % 5 = 0 then 3.01 else 2 * h0 := rfl

set_option maxHeartbeats 4000000 in
/-- **`P5One`** from the entries, the closed-set quadrilateral bounds and `P5DS`. -/
theorem p5One_of (h057 : Ineq.Entry0057) (h132 : Ineq.Entry0132) (h087 : Ineq.Entry0087)
    (h134 : Ineq.Entry0134) (hM6 : ∀ x ∈ QG lo6 hi6 3.01, 0.513 ≤ tauD x 4)
    (hM7 : ∀ x ∈ QG lo7 hi7 3.01, 0.513 ≤ tauD x 4) (hM8 : ∀ x ∈ QG lo8 hi8 3.01, 0.513 ≤ tauD x 4)
    (hDS : P5DS) : P5One := by
  intro m v hv hmin α β hα hβ hstr d0 d1 d2 d3
  have h : P5NF m v α β := ⟨hv, hα, hβ, hstr, d0, d1, d2, d3⟩
  by_contra hlt
  push Not at hlt
  -- a diagonal `≤ 3.01`
  by_cases hc : dist (v 0) (v 2) ≤ 3.01 ∨ dist (v 1) (v 3) ≤ 3.01 ∨ dist (v 2) (v 4) ≤ 3.01 ∨
      dist (v 0) (v 3) ≤ 3.01 ∨ dist (v 1) (v 4) ≤ 3.01
  · have := ps5_cut h057 h132 hM6 hM7 hM8 h hc
    linarith
  push Not at hc
  obtain ⟨c02, c13, c24, c03, c14⟩ := hc
  have hsd := ps5_hsd_of h.per c02 c13 c24 c03 c14
  -- the edges
  have hh : h0 = 1.26 := rfl
  have e01 := h.edge 0
  have e12 := h.edge 1
  have e23 := h.edge 2
  have e34 := h.edge 3
  have e40 := h.e40
  have u0 : dist (v 0) (v 1) ≤ hiS m 0 := h.edge_hi 0
  have u1 : dist (v 1) (v 2) ≤ hiS m 1 := h.edge_hi 1
  have u2 : dist (v 2) (v 3) ≤ hiS m 2 := h.edge_hi 2
  have u3 : dist (v 3) (v 4) ≤ hiS m 3 := h.edge_hi 3
  have u4 : dist (v 4) (v 0) ≤ hiS m 4 := h.e40_hi
  rw [hiS_val] at u0 u1 u2 u3 u4
  -- the final contradiction from `|v 2 - v 3| > 2`
  have fin : dist (v 4) (v 0) ≤ 2 * h0 → dist (v 0) (v 1) ≤ 2 * h0 → dist (v 1) (v 2) = 2 →
      dist (v 2) (v 3) = 2 → dist (v 3) (v 4) = 2 → False := by
    intro s4 s0 b c d
    have hst := ps5_Sterm h hmin hsd
    have hc' : ‖v 0‖ = 2 ∨ (dist (v 0) (v 4) = 2 ∧ dist (v 0) (v 1) = 2) := by
      rcases hst with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨by rw [dist_comm]; exact h'.1, h'.2⟩
    have := ps5_CD h.ha h.hb h.str (h.nrm 4) (h.nrm 1) (h.nrm 0) (h.nrm 2) (h.nrm 3)
      ⟨by rw [dist_comm]; exact e40.1, by rw [dist_comm]; exact s4⟩ ⟨e01.1, s0⟩ b (by rw [dist_comm]; exact d)
      (le_of_lt c02) (le_of_lt c03) hc'
    linarith
  have hm5 : m % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have key : ∀ i : ℕ, i < 5 → (i + m) % 5 ≠ 0 → (i + m) % 5 = (i + m % 5) % 5 := fun i _ _ => by omega
  -- the position of the distinguished edge
  rcases (show m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 by omega) with hm | hm | hm | hm | hm
  · -- distinguished edge `v 0 v 1`
    have s12 : dist (v 1) (v 2) ≤ 2 * h0 := by rw [if_neg (by omega)] at u1; exact u1
    have s23 : dist (v 2) (v 3) ≤ 2 * h0 := by rw [if_neg (by omega)] at u2; exact u2
    have s34 : dist (v 3) (v 4) ≤ 2 * h0 := by rw [if_neg (by omega)] at u3; exact u3
    have s40 : dist (v 4) (v 0) ≤ 2 * h0 := by rw [if_neg (by omega)] at u4; exact u4
    have b := ps5_latBC h087 h hmin hsd s12
    have c := ps5_latCD h087 h hmin hsd s23
    have d := ps5_latDA h087 h hmin hsd s34
    rcases le_or_gt (dist (v 0) (v 1)) (2 * h0) with s01 | s01
    · exact fin s40 s01 b c d
    rcases ps5_Sterm h hmin hsd with hN | ⟨hA, hB⟩
    · exact hDS m v α β h hmin hsd b c d hN s40 s01
    · exact fin s40 (by rw [hB, hh]; norm_num) b c d
  · -- distinguished edge `v 4 v 0`
    have s01 : dist (v 0) (v 1) ≤ 2 * h0 := by rw [if_neg (by omega)] at u0; exact u0
    have s12 : dist (v 1) (v 2) ≤ 2 * h0 := by rw [if_neg (by omega)] at u1; exact u1
    have s23 : dist (v 2) (v 3) ≤ 2 * h0 := by rw [if_neg (by omega)] at u2; exact u2
    have s34 : dist (v 3) (v 4) ≤ 2 * h0 := by rw [if_neg (by omega)] at u3; exact u3
    have b := ps5_latBC h087 h hmin hsd s12
    have c := ps5_latCD h087 h hmin hsd s23
    have d := ps5_latDA h087 h hmin hsd s34
    rcases le_or_gt (dist (v 4) (v 0)) (2 * h0) with s40 | s40
    · exact fin s40 s01 b c d
    rcases ps5_Sterm h hmin hsd with hN | ⟨hA, hB⟩
    · -- the reflection: the distinguished edge becomes `v 0 v 1`
      have hr := h.refl
      have e : ∀ a b : R3, dist (-a) (-b) = dist b a := fun a b => by rw [pr5_dist, dist_comm]
      exact hDS _ _ _ _ hr (pr5_min h.mem hmin) (ps5_hsd_refl h.per hsd)
        (by rw [pr5_1, pr5_2, e]; exact d) (by rw [pr5_2, pr5_3, e]; exact c)
        (by rw [pr5_3, pr5_4, e]; exact b) (by rw [pr5_0, norm_neg]; exact hN)
        (by rw [pr5_4, pr5_0, e]; exact s01) (by rw [pr5_0, pr5_1, e]; exact s40)
    · exact fin (by rw [hA, hh]; norm_num) s01 b c d
  · -- distinguished edge `v 3 v 4`
    have s01 : dist (v 0) (v 1) ≤ 2 * h0 := by rw [if_neg (by omega)] at u0; exact u0
    have s12 : dist (v 1) (v 2) ≤ 2 * h0 := by rw [if_neg (by omega)] at u1; exact u1
    have s23 : dist (v 2) (v 3) ≤ 2 * h0 := by rw [if_neg (by omega)] at u2; exact u2
    have s40 : dist (v 4) (v 0) ≤ 2 * h0 := by rw [if_neg (by omega)] at u4; exact u4
    exact fin s40 s01 (ps5_latBC h087 h hmin hsd s12) (ps5_latCD h087 h hmin hsd s23)
      (ps5_earDA h134 h hmin hsd s40 s01 s12 s23)
  · -- distinguished edge `v 2 v 3`
    have s01 : dist (v 0) (v 1) ≤ 2 * h0 := by rw [if_neg (by omega)] at u0; exact u0
    have s12 : dist (v 1) (v 2) ≤ 2 * h0 := by rw [if_neg (by omega)] at u1; exact u1
    have s34 : dist (v 3) (v 4) ≤ 2 * h0 := by rw [if_neg (by omega)] at u3; exact u3
    have s40 : dist (v 4) (v 0) ≤ 2 * h0 := by rw [if_neg (by omega)] at u4; exact u4
    exact fin s40 s01 (ps5_latBC h087 h hmin hsd s12) (ps5_earCD h134 h hmin hsd s40 s01 s12 s34)
      (ps5_latDA h087 h hmin hsd s34)
  · -- distinguished edge `v 1 v 2`
    have s01 : dist (v 0) (v 1) ≤ 2 * h0 := by rw [if_neg (by omega)] at u0; exact u0
    have s23 : dist (v 2) (v 3) ≤ 2 * h0 := by rw [if_neg (by omega)] at u2; exact u2
    have s34 : dist (v 3) (v 4) ≤ 2 * h0 := by rw [if_neg (by omega)] at u3; exact u3
    have s40 : dist (v 4) (v 0) ≤ 2 * h0 := by rw [if_neg (by omega)] at u4; exact u4
    exact fin s40 s01 (ps5_earBC h134 h hmin hsd s40 s01 s23 s34) (ps5_latCD h087 h hmin hsd s23)
      (ps5_latDA h087 h hmin hsd s34)

end Kepler

#print axioms Kepler.p5One_of
