import Kepler.Analytic.Cells.ClusterData

/-!
# The proof of the cluster inequality (Section 5.6)

`ClusterData.sum_g_nonneg`: for valid cluster data and the claims (Q1)-(Q13), `Σ gᵢ ≥ 0`, that is `Γ(e) ≥ 0`.

Proof. Suppose `Σ g < 0`. By `cancel` (Step 1) some quarter `Q` with `g_Q < 0` has 4-cells on both sides; then
`n ≥ 3` (every 4-cell has `α < 2.8`) and there are `k ≥ 3` 4-cells. By `lower_sum`, `k ≤ 4`, `k = 4` forces at
most one 23-cell and `k = 3` at most three. The configurations that remain (the 4-cells consecutive):

* `C_{3,3}` (`conf33`, Step 5 of the text), `C_{4,4}` (`conf44`, Steps 2 and 6), `C_{4,3}` (`conf43`, Steps 2
  and 4), `C_{5,4}` (`conf54`, Steps 2 and 3);
* `C_{5,3}` and `C_{6,3}` (`conf53`, `conf63`): the text's Step 1 does not treat them; they are handled like
  `C_{5,4}`: the neighbours of `Q` are quarters (otherwise they cancel `Q`, Q5, Q9), their leaves next to the
  23-cells are small and of type `η⁻` (otherwise they cancel `Q`, Q3), and then (Q10), (Q7), (Q8) give `Σ g > 0`.
-/

namespace Kepler

open scoped Real

namespace Cells

namespace ClusterData

theorem consts : eps = 0.0057 ∧ a5 = 0.0560305 ∧ b5 = -0.0445813 := ⟨rfl, rfl, rfl⟩

section Configurations

variable {D : ClusterData} (hD : D.Valid) (hQ : ClusterClaims)
include hD hQ

/-- `C_{3,3}` (Step 5 of the text). -/
theorem conf33 (hn : D.n = 3) (t : ℤ) (h0 : D.is4 t = true) (h1 : D.is4 (t + 1) = true)
    (h2 : D.is4 (t + 2) = true) (hq1 : D.Qd (t + 1)) (hg1 : D.g (t + 1) < 0)
    (hneg : ∑ i ∈ Finset.range D.n, D.g i < 0) : False := by
  obtain ⟨heps, ha5, hb5⟩ := consts
  have hS : D.g t + D.g (t + 1) + D.g (t + 2) < 0 := by
    have := sum_g_window hD t
    rw [hn, sum_range3] at this
    rw [hn] at hneg
    linarith
  have hA : D.α t + D.α (t + 1) + D.α (t + 2) = 2 * π := by
    have := sum_α_window hD t
    rwa [hn, sum_range3] at this
  have e0 : D.LE1 t (t + 1) := D.LE1_of_eq rfl
  have e2 : D.LE1 (t + 2) t := LE1_wrap hD (by rw [hn]; push_cast; ring)
  have a0 := f_alpha4 hD hQ h0
  have a2 := f_alpha4 hD hQ h2
  have q1 := f_q2 hD hQ h1 hq1
  have q1' := f_q1 hD hQ h1 hq1
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  by_cases hq0 : D.Qd t <;> by_cases hq2 : D.Qd (t + 2)
  · have := (f_q2 hD hQ h0 hq0).1
    have := (f_q2 hD hQ h2 hq2).1
    linarith [q1.1]
  · have := (f_q2 hD hQ h0 hq0).1
    have := (f_q5 hD hQ e2 h2 hq2).1
    linarith [q1.1]
  · have := (f_q5 hD hQ e0 h0 hq0).1
    have := (f_q2 hD hQ h2 hq2).1
    linarith [q1.1]
  · have f0 := f_q5 hD hQ e0 h0 hq0
    have f2 := f_q5 hD hQ e2 h2 hq2
    by_cases hα0 : 2.3 ≤ D.α t
    · have := f0.2.1 hα0
      linarith [f2.1]
    by_cases hα2 : 2.3 ≤ D.α (t + 2)
    · have := f2.2.1 hα2
      linarith [f0.1]
    push Not at hα0 hα2
    linarith [q1.1]

/-- A leaf that is not small, in `C_{4,4}` (Step 2 of the text): the two non-quarters at it have exactly one
small leaf each if their other neighbours are quarters, and cancel them. -/
theorem conf44_nonsmall (hn : D.n = 4) (p : ℤ) (h0 : D.is4 p = true) (h1 : D.is4 (p + 1) = true)
    (h2 : D.is4 (p + 2) = true) (h3 : D.is4 (p + 3) = true) (hns : ¬ D.sm p)
    (hneg : ∑ i ∈ Finset.range D.n, D.g i < 0) : False := by
  obtain ⟨heps, ha5, hb5⟩ := consts
  have hS : D.g p + D.g (p + 1) + D.g (p + 2) + D.g (p + 3) < 0 := by
    have := sum_g_window hD p
    rw [hn, sum_range4] at this
    rw [hn] at hneg
    linarith
  have e0 : D.LE1 p (p + 1) := D.LE1_of_eq rfl
  have e1 : D.LE1 (p + 1) (p + 2) := D.LE1_of_eq (by ring)
  have e2 : D.LE1 (p + 2) (p + 3) := D.LE1_of_eq (by ring)
  have e3 : D.LE1 (p + 3) p := LE1_wrap hD (by rw [hn]; push_cast; ring)
  -- the wedges `p` and `p + 3` are non-quarters
  have hq0 : ¬ D.Qd p := fun h => hns (D.qd_sm e0 h).1
  have hq3 : ¬ D.Qd (p + 3) := fun h => hns (D.qd_sm e3 h).2
  have f0 := f_q5 hD hQ e0 h0 hq0
  have f3 := f_q5 hD hQ e3 h3 hq3
  have lb1 : 0 ≤ D.g (p + 1) ∨ (D.Qd (p + 1) ∧ -0.00569 < D.g (p + 1)) := by
    by_cases hq : D.Qd (p + 1)
    · exact Or.inr ⟨hq, f_q1 hD hQ h1 hq⟩
    · exact Or.inl (f_q5 hD hQ e1 h1 hq).1
  have lb2 : 0 ≤ D.g (p + 2) ∨ (D.Qd (p + 2) ∧ -0.00569 < D.g (p + 2)) := by
    by_cases hq : D.Qd (p + 2)
    · exact Or.inr ⟨hq, f_q1 hD hQ h2 hq⟩
    · exact Or.inl (f_q5 hD hQ e2 h2 hq).1
  rcases lb1 with lb1 | ⟨hq1, lb1⟩ <;> rcases lb2 with lb2 | ⟨hq2, lb2⟩
  · linarith [f0.1, f3.1]
  · -- the quarter `p + 2` has the small leaf `p + 3`: the wedge `p + 3` has exactly one small leaf
    have hs3 := (D.qd_sm e2 hq2).2
    have := f3.2.2 (fun h => hns (h.mp hs3))
    linarith [f0.1]
  · have hs1 := (D.qd_sm e1 hq1).1
    have := f0.2.2 (fun h => hns (h.mpr hs1))
    linarith [f3.1]
  · have hs3 := (D.qd_sm e2 hq2).2
    have hs1 := (D.qd_sm e1 hq1).1
    have := f3.2.2 (fun h => hns (h.mp hs3))
    have := f0.2.2 (fun h => hns (h.mpr hs1))
    linarith

/-- (Q13) for four 4-cells around the spine, the `β`-cell at the position `j`. -/
theorem q13_at (hn : D.n = 4) (j : ℤ) (h0 : D.is4 j = true) (h1 : D.is4 (j + 1) = true)
    (h2 : D.is4 (j + 2) = true) (h3 : D.is4 (j + 3) = true) (hq0 : ¬ D.Qd j) (hs0 : D.sm j)
    (hs1 : D.sm (j + 1)) (hb : ¬ D.bigc j) (hq1 : D.Qd (j + 1)) (hq2 : D.Qd (j + 2)) (hq3 : D.Qd (j + 3)) :
    0 < D.g j + D.g (j + 1) + D.g (j + 2) + D.g (j + 3) := by
  have hA : D.α j + D.α (j + 1) + D.α (j + 2) + D.α (j + 3) = 2 * π := by
    have := sum_α_window hD j
    rwa [hn, sum_range4] at this
  have w4a : D.a (j + 3 + 1) = D.a j := by
    rw [show j + 3 + 1 = j + D.n by rw [hn]; push_cast; ring, hD.per_a]
  have w4b : D.b (j + 3 + 1) = D.b j := by
    rw [show j + 3 + 1 = j + D.n by rw [hn]; push_cast; ring, hD.per_b]
  have e1 : j + 1 + 1 = j + 2 := by ring
  have e2 : j + 2 + 1 = j + 3 := by ring
  obtain ⟨c0, α0⟩ := hD.cell4 j h0
  obtain ⟨c1, α1⟩ := hD.cell4 (j + 1) h1
  obtain ⟨c2, α2⟩ := hD.cell4 (j + 2) h2
  obtain ⟨c3, α3⟩ := hD.cell4 (j + 3) h3
  rw [e1] at c1 α1
  rw [e2] at c2 α2
  rw [w4a, w4b] at c3 α3
  rw [D.g_of4 h0, D.g_of4 h1, D.g_of4 h2, D.g_of4 h3, e1, e2, w4a, w4b]
  unfold Qd at hq0 hq1 hq2 hq3
  rw [e1] at hq1
  rw [e2] at hq2
  rw [w4a, w4b] at hq3
  unfold bigc at hb
  push Not at hb
  exact hQ.q13 _ _ _ _ _ _ _ _ _ _ _ _ _ c0 c1 c2 c3 (by rw [← α0, ← α1, ← α2, ← α3]; exact hA) hs0 hs1 hb hq0
    hq1 hq2 hq3

/-- `C_{4,4}` (Steps 2 and 6 of the text). -/
theorem conf44 (hn : D.n = 4) (t : ℤ) (h0 : D.is4 t = true) (h1 : D.is4 (t + 1) = true)
    (h2 : D.is4 (t + 2) = true) (h3 : D.is4 (t + 3) = true)
    (hneg : ∑ i ∈ Finset.range D.n, D.g i < 0) : False := by
  obtain ⟨heps, ha5, hb5⟩ := consts
  have p4 : ∀ i : ℤ, D.is4 (i + 4) = D.is4 i := fun i => by simpa [hn] using hD.per_is4 i
  have hS : D.g t + D.g (t + 1) + D.g (t + 2) + D.g (t + 3) < 0 := by
    have := sum_g_window hD t
    rw [hn, sum_range4] at this
    rw [hn] at hneg
    linarith
  have hA : D.α t + D.α (t + 1) + D.α (t + 2) + D.α (t + 3) = 2 * π := by
    have := sum_α_window hD t
    rwa [hn, sum_range4] at this
  -- a leaf that is not small
  by_cases hs : D.sm t ∧ D.sm (t + 1) ∧ D.sm (t + 2) ∧ D.sm (t + 3)
  swap
  · have h4 : D.is4 (t + 1 + 3) = true := by rw [show t + 1 + 3 = t + 4 by ring, p4]; exact h0
    have h5 : D.is4 (t + 2 + 2) = true := by rw [show t + 2 + 2 = t + 4 by ring, p4]; exact h0
    have h6 : D.is4 (t + 2 + 3) = true := by rw [show t + 2 + 3 = t + 1 + 4 by ring, p4]; exact h1
    have h7 : D.is4 (t + 3 + 1) = true := by rw [show t + 3 + 1 = t + 4 by ring, p4]; exact h0
    have h8 : D.is4 (t + 3 + 2) = true := by rw [show t + 3 + 2 = t + 1 + 4 by ring, p4]; exact h1
    have h9 : D.is4 (t + 3 + 3) = true := by rw [show t + 3 + 3 = t + 2 + 4 by ring, p4]; exact h2
    simp only [not_and_or] at hs
    rcases hs with hs | hs | hs | hs
    · exact conf44_nonsmall hD hQ hn t h0 h1 h2 h3 hs hneg
    · exact conf44_nonsmall hD hQ hn (t + 1) h1 (by rwa [show t + 1 + 1 = t + 2 by ring])
        (by rwa [show t + 1 + 2 = t + 3 by ring]) h4 hs hneg
    · exact conf44_nonsmall hD hQ hn (t + 2) h2 (by rwa [show t + 2 + 1 = t + 3 by ring]) h5 h6 hs hneg
    · exact conf44_nonsmall hD hQ hn (t + 3) h3 h7 h8 h9 hs hneg
  obtain ⟨s0, s1, s2, s3⟩ := hs
  have e0 : D.LE1 t (t + 1) := D.LE1_of_eq rfl
  have e1 : D.LE1 (t + 1) (t + 2) := D.LE1_of_eq (by ring)
  have e2 : D.LE1 (t + 2) (t + 3) := D.LE1_of_eq (by ring)
  have e3 : D.LE1 (t + 3) t := LE1_wrap hD (by rw [hn]; push_cast; ring)
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  -- the β-cell case uses (Q13)
  have Qper : ∀ i : ℤ, D.Qd (i + 4) ↔ D.Qd i := fun i => by
    have := Qd_per hD i
    simpa [hn] using this
  have smper : ∀ i : ℤ, D.sm (i + 4) ↔ D.sm i := fun i => by
    unfold sm
    have ha := hD.per_a i
    have hb := hD.per_b i
    simp only [hn] at ha hb
    push_cast at ha hb
    rw [ha, hb]
  have gper : ∀ i : ℤ, D.g (i + 4) = D.g i := fun i => by simpa [hn] using g_per hD i
  by_cases hq0 : D.Qd t <;> by_cases hq1 : D.Qd (t + 1) <;> by_cases hq2 : D.Qd (t + 2) <;>
    by_cases hq3 : D.Qd (t + 3)
  -- four quarters
  · have := (f_q2 hD hQ h0 hq0).1
    have := (f_q2 hD hQ h1 hq1).1
    have := (f_q2 hD hQ h2 hq2).1
    have := (f_q2 hD hQ h3 hq3).1
    linarith
  -- three quarters: the fourth cell is a β-cell (Q13) or has `y₄ > 2h₊` (Q2, Q6)
  · by_cases hb : D.bigc (t + 3)
    · have := (f_q2 hD hQ h0 hq0).2.1
      have := (f_q2 hD hQ h1 hq1).2.1
      have := (f_q2 hD hQ h2 hq2).2.1
      have := (f_q6 hD hQ e3 h3 hq3 s3 s0).2 hb
      linarith
    · have := q13_at hD hQ hn (t + 3) h3 (by rw [show t + 3 + 1 = t + 4 by ring, p4]; exact h0)
        (by rw [show t + 3 + 2 = t + 1 + 4 by ring, p4]; exact h1)
        (by rw [show t + 3 + 3 = t + 2 + 4 by ring, p4]; exact h2) hq3 s3
        (by rw [show t + 3 + 1 = t + 4 by ring, smper]; exact s0) hb
        (by rw [show t + 3 + 1 = t + 4 by ring, Qper]; exact hq0)
        (by rw [show t + 3 + 2 = t + 1 + 4 by ring, Qper]; exact hq1)
        (by rw [show t + 3 + 3 = t + 2 + 4 by ring, Qper]; exact hq2)
      rw [show t + 3 + 1 = t + 4 by ring, show t + 3 + 2 = t + 1 + 4 by ring,
        show t + 3 + 3 = t + 2 + 4 by ring, gper, gper, gper] at this
      linarith
  · by_cases hb : D.bigc (t + 2)
    · have := (f_q2 hD hQ h0 hq0).2.1
      have := (f_q2 hD hQ h1 hq1).2.1
      have := (f_q2 hD hQ h3 hq3).2.1
      have := (f_q6 hD hQ e2 h2 hq2 s2 s3).2 hb
      linarith
    · have := q13_at hD hQ hn (t + 2) h2 (by rwa [show t + 2 + 1 = t + 3 by ring])
        (by rw [show t + 2 + 2 = t + 4 by ring, p4]; exact h0)
        (by rw [show t + 2 + 3 = t + 1 + 4 by ring, p4]; exact h1) hq2 s2
        (by rwa [show t + 2 + 1 = t + 3 by ring]) hb
        (by rwa [show t + 2 + 1 = t + 3 by ring])
        (by rw [show t + 2 + 2 = t + 4 by ring, Qper]; exact hq0)
        (by rw [show t + 2 + 3 = t + 1 + 4 by ring, Qper]; exact hq1)
      rw [show t + 2 + 1 = t + 3 by ring, show t + 2 + 2 = t + 4 by ring,
        show t + 2 + 3 = t + 1 + 4 by ring, gper, gper] at this
      linarith
  · -- two quarters
    have := (f_q2 hD hQ h0 hq0).2.2
    have := (f_q2 hD hQ h1 hq1).2.2
    have := (f_q6 hD hQ e2 h2 hq2 s2 s3).1
    have := (f_q6 hD hQ e3 h3 hq3 s3 s0).1
    linarith
  · by_cases hb : D.bigc (t + 1)
    · have := (f_q2 hD hQ h0 hq0).2.1
      have := (f_q2 hD hQ h2 hq2).2.1
      have := (f_q2 hD hQ h3 hq3).2.1
      have := (f_q6 hD hQ e1 h1 hq1 s1 s2).2 hb
      linarith
    · have := q13_at hD hQ hn (t + 1) h1 (by rwa [show t + 1 + 1 = t + 2 by ring])
        (by rwa [show t + 1 + 2 = t + 3 by ring])
        (by rw [show t + 1 + 3 = t + 4 by ring, p4]; exact h0) hq1 s1
        (by rwa [show t + 1 + 1 = t + 2 by ring]) hb
        (by rwa [show t + 1 + 1 = t + 2 by ring])
        (by rwa [show t + 1 + 2 = t + 3 by ring])
        (by rw [show t + 1 + 3 = t + 4 by ring, Qper]; exact hq0)
      rw [show t + 1 + 1 = t + 2 by ring, show t + 1 + 2 = t + 3 by ring,
        show t + 1 + 3 = t + 4 by ring, gper] at this
      linarith
  · have := (f_q2 hD hQ h0 hq0).2.2
    have := (f_q6 hD hQ e1 h1 hq1 s1 s2).1
    have := (f_q2 hD hQ h2 hq2).2.2
    have := (f_q6 hD hQ e3 h3 hq3 s3 s0).1
    linarith
  · have := (f_q2 hD hQ h0 hq0).2.2
    have := (f_q6 hD hQ e1 h1 hq1 s1 s2).1
    have := (f_q6 hD hQ e2 h2 hq2 s2 s3).1
    have := (f_q2 hD hQ h3 hq3).2.2
    linarith
  · have := (f_q2 hD hQ h0 hq0).2.2
    have := (f_q6 hD hQ e1 h1 hq1 s1 s2).1
    have := (f_q6 hD hQ e2 h2 hq2 s2 s3).1
    have := (f_q6 hD hQ e3 h3 hq3 s3 s0).1
    linarith
  · by_cases hb : D.bigc t
    · have := (f_q2 hD hQ h1 hq1).2.1
      have := (f_q2 hD hQ h2 hq2).2.1
      have := (f_q2 hD hQ h3 hq3).2.1
      have := (f_q6 hD hQ e0 h0 hq0 s0 s1).2 hb
      linarith
    · have := q13_at hD hQ hn t h0 h1 h2 h3 hq0 s0 s1 hb hq1 hq2 hq3
      linarith
  · have := (f_q6 hD hQ e0 h0 hq0 s0 s1).1
    have := (f_q2 hD hQ h1 hq1).2.2
    have := (f_q2 hD hQ h2 hq2).2.2
    have := (f_q6 hD hQ e3 h3 hq3 s3 s0).1
    linarith
  · have := (f_q6 hD hQ e0 h0 hq0 s0 s1).1
    have := (f_q2 hD hQ h1 hq1).2.2
    have := (f_q6 hD hQ e2 h2 hq2 s2 s3).1
    have := (f_q2 hD hQ h3 hq3).2.2
    linarith
  · have := (f_q6 hD hQ e0 h0 hq0 s0 s1).1
    have := (f_q2 hD hQ h1 hq1).2.2
    have := (f_q6 hD hQ e2 h2 hq2 s2 s3).1
    have := (f_q6 hD hQ e3 h3 hq3 s3 s0).1
    linarith
  · have := (f_q6 hD hQ e0 h0 hq0 s0 s1).1
    have := (f_q6 hD hQ e1 h1 hq1 s1 s2).1
    have := (f_q2 hD hQ h2 hq2).2.2
    have := (f_q2 hD hQ h3 hq3).2.2
    linarith
  · have := (f_q6 hD hQ e0 h0 hq0 s0 s1).1
    have := (f_q6 hD hQ e1 h1 hq1 s1 s2).1
    have := (f_q2 hD hQ h2 hq2).2.2
    have := (f_q6 hD hQ e3 h3 hq3 s3 s0).1
    linarith
  · have := (f_q6 hD hQ e0 h0 hq0 s0 s1).1
    have := (f_q6 hD hQ e1 h1 hq1 s1 s2).1
    have := (f_q6 hD hQ e2 h2 hq2 s2 s3).1
    have := (f_q2 hD hQ h3 hq3).2.2
    linarith
  · have := (f_q6 hD hQ e0 h0 hq0 s0 s1).1
    have := (f_q6 hD hQ e1 h1 hq1 s1 s2).1
    have := (f_q6 hD hQ e2 h2 hq2 s2 s3).1
    have := (f_q6 hD hQ e3 h3 hq3 s3 s0).1
    linarith

/-- `C_{4,3}` (Steps 2 and 4 of the text): cells `A = t`, `B = t + 1` (a quarter with `g < 0`), `C = t + 2`, the
23-cell `t + 3`. -/
theorem conf43 (hn : D.n = 4) (t : ℤ) (h0 : D.is4 t = true) (h1 : D.is4 (t + 1) = true)
    (h2 : D.is4 (t + 2) = true) (h3 : D.is4 (t + 3) = false) (hq1 : D.Qd (t + 1)) (hg1 : D.g (t + 1) < 0)
    (hneg : ∑ i ∈ Finset.range D.n, D.g i < 0) : False := by
  obtain ⟨heps, ha5, hb5⟩ := consts
  have hS : D.g t + D.g (t + 1) + D.g (t + 2) + D.g (t + 3) < 0 := by
    have := sum_g_window hD t
    rw [hn, sum_range4] at this
    rw [hn] at hneg
    linarith
  have hA : D.α t + D.α (t + 1) + D.α (t + 2) + D.α (t + 3) = 2 * π := by
    have := sum_α_window hD t
    rwa [hn, sum_range4] at this
  have e0 : D.LE1 t (t + 1) := D.LE1_of_eq rfl
  have e1 : D.LE1 (t + 1) (t + 2) := D.LE1_of_eq (by ring)
  have e2 : D.LE1 (t + 2) (t + 3) := D.LE1_of_eq (by ring)
  have e3 : D.LE1 (t + 3) t := LE1_wrap hD (by rw [hn]; push_cast; ring)
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  have q1' := f_q1 hD hQ h1 hq1
  obtain ⟨sB1, sB2⟩ := D.qd_sm e1 hq1
  obtain ⟨d8a, d8b, dT3, dT0⟩ := f_q8 hD hQ e3 h3
  have fA9 := f_q9 hD hQ e0 h0
  have fC9 := f_q9 hD hQ e2 h2
  have hAnn : 0 ≤ D.g t + D.T t := by
    by_cases hqA : D.Qd t
    · exact (fA9.1 hqA).1.le
    · linarith [(f_q5 hD hQ e0 h0 hqA).1]
  have hCnn : 0 ≤ D.g (t + 2) + D.T (t + 3) := by
    by_cases hqC : D.Qd (t + 2)
    · exact (fC9.1 hqC).2.le
    · linarith [(f_q5 hD hQ e2 h2 hqC).1]
  by_cases hqA : D.Qd t
  swap
  · -- `A` is a non-quarter: it cancels `B`
    have hres : eps < D.g t + D.T t := by
      by_cases sA : D.sm t
      · exact (fA9.2 hqA sA sB1).1
      · have := (f_q5 hD hQ e0 h0 hqA).2.2 (fun h => sA (h.mpr sB1))
        linarith
    linarith
  by_cases hqC : D.Qd (t + 2)
  swap
  · have hres : eps < D.g (t + 2) + D.T (t + 3) := by
      by_cases sC : D.sm (t + 3)
      · exact (fC9.2 hqC sB2 sC).2
      · have := (f_q5 hD hQ e2 h2 hqC).2.2 (fun h => sC (h.mp sB2))
        linarith
    linarith
  -- `A, B, C` are quarters
  obtain ⟨sA0, -⟩ := D.qd_sm e0 hqA
  obtain ⟨-, sC3⟩ := D.qd_sm e2 hqC
  by_cases epA : D.ep t
  · have := f_q3 hD hQ e0 h0 hqA (Or.inl epA)
    linarith
  by_cases epC : D.ep (t + 3)
  · have := f_q3 hD hQ e2 h2 hqC (Or.inr epC)
    linarith
  have qA := f_q2 hD hQ h0 hqA
  have qB := f_q2 hD hQ h1 hq1
  have qC := f_q2 hD hQ h2 hqC
  by_cases hα1 : 2.089 ≤ D.α (t + 3)
  · linarith [qA.2.2, qB.2.2, qC.2.2]
  by_cases hα2 : D.α (t + 3) ≤ 1.946
  · linarith [qA.1, qB.1, qC.1]
  push Not at hα1 hα2
  have := f_q11 hD hQ e3 h3 sC3 epC sA0 epA hα2.le hα1.le
  have := f_q1 hD hQ h0 hqA
  have := f_q1 hD hQ h2 hqC
  linarith

/-- `C_{5,3}` (not treated in the text's Step 1): cells `A = t`, `Q = t + 1` (a quarter with `g < 0`), `C = t + 2`,
the 23-cells `t + 3`, `t + 4`. -/
theorem conf53 (hn : D.n = 5) (t : ℤ) (h0 : D.is4 t = true) (h1 : D.is4 (t + 1) = true)
    (h2 : D.is4 (t + 2) = true) (h3 : D.is4 (t + 3) = false) (h4 : D.is4 (t + 4) = false)
    (hq1 : D.Qd (t + 1)) (hg1 : D.g (t + 1) < 0) (hneg : ∑ i ∈ Finset.range D.n, D.g i < 0) : False := by
  obtain ⟨heps, ha5, hb5⟩ := consts
  have hS : D.g t + D.g (t + 1) + D.g (t + 2) + D.g (t + 3) + D.g (t + 4) < 0 := by
    have := sum_g_window hD t
    rw [hn, sum_range5] at this
    rw [hn] at hneg
    linarith
  have hA : D.α t + D.α (t + 1) + D.α (t + 2) + D.α (t + 3) + D.α (t + 4) = 2 * π := by
    have := sum_α_window hD t
    rwa [hn, sum_range5] at this
  have e0 : D.LE1 t (t + 1) := D.LE1_of_eq rfl
  have e1 : D.LE1 (t + 1) (t + 2) := D.LE1_of_eq (by ring)
  have e2 : D.LE1 (t + 2) (t + 3) := D.LE1_of_eq (by ring)
  have e3 : D.LE1 (t + 3) (t + 4) := D.LE1_of_eq (by ring)
  have e4 : D.LE1 (t + 4) t := LE1_wrap hD (by rw [hn]; push_cast; ring)
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  have q1' := f_q1 hD hQ h1 hq1
  obtain ⟨sB1, sB2⟩ := D.qd_sm e1 hq1
  obtain ⟨d3a, d3b, dT3, dT4⟩ := f_q8 hD hQ e3 h3
  obtain ⟨d4a, d4b, -, dT0⟩ := f_q8 hD hQ e4 h4
  have fA9 := f_q9 hD hQ e0 h0
  have fC9 := f_q9 hD hQ e2 h2
  have hAnn : 0 ≤ D.g t + D.T t := by
    by_cases hqA : D.Qd t
    · exact (fA9.1 hqA).1.le
    · linarith [(f_q5 hD hQ e0 h0 hqA).1]
  have hCnn : 0 ≤ D.g (t + 2) + D.T (t + 3) := by
    by_cases hqC : D.Qd (t + 2)
    · exact (fC9.1 hqC).2.le
    · linarith [(f_q5 hD hQ e2 h2 hqC).1]
  by_cases hqA : D.Qd t
  swap
  · have hres : eps < D.g t + D.T t := by
      by_cases sA : D.sm t
      · exact (fA9.2 hqA sA sB1).1
      · have := (f_q5 hD hQ e0 h0 hqA).2.2 (fun h => sA (h.mpr sB1))
        linarith
    linarith
  by_cases hqC : D.Qd (t + 2)
  swap
  · have hres : eps < D.g (t + 2) + D.T (t + 3) := by
      by_cases sC : D.sm (t + 3)
      · exact (fC9.2 hqC sB2 sC).2
      · have := (f_q5 hD hQ e2 h2 hqC).2.2 (fun h => sC (h.mp sB2))
        linarith
    linarith
  obtain ⟨sA0, -⟩ := D.qd_sm e0 hqA
  obtain ⟨-, sC3⟩ := D.qd_sm e2 hqC
  by_cases epA : D.ep t
  · have := f_q3 hD hQ e0 h0 hqA (Or.inl epA)
    linarith
  by_cases epC : D.ep (t + 3)
  · have := f_q3 hD hQ e2 h2 hqC (Or.inr epC)
    linarith
  have qA := f_q7 hD hQ h0
  have qB := f_q7 hD hQ h1
  have qC := f_q7 hD hQ h2
  rw [ha5, hb5] at qA qB qC
  have r3 := f_q4b hD hQ h3
  have r4 := f_q4b hD hQ h4
  by_cases hα3 : D.α (t + 3) ≤ 1.074 <;> by_cases hα4 : D.α (t + 4) ≤ 1.074
  · have := f_q10 hD hQ e3 h3 hα3 (Or.inl ⟨sC3, epC⟩)
    rw [ha5, hb5] at this
    have := f_q10 hD hQ e4 h4 hα4 (Or.inr ⟨sA0, epA⟩)
    rw [ha5, hb5] at this
    linarith
  · have := f_q10 hD hQ e3 h3 hα3 (Or.inl ⟨sC3, epC⟩)
    rw [ha5, hb5] at this
    push Not at hα4
    linarith
  · have := f_q10 hD hQ e4 h4 hα4 (Or.inr ⟨sA0, epA⟩)
    rw [ha5, hb5] at this
    push Not at hα3
    linarith
  · push Not at hα3 hα4
    linarith

/-- `C_{6,3}` (not treated in the text's Step 1): as `C_{5,3}` with three 23-cells `t + 3`, `t + 4`, `t + 5`. -/
theorem conf63 (hn : D.n = 6) (t : ℤ) (h0 : D.is4 t = true) (h1 : D.is4 (t + 1) = true)
    (h2 : D.is4 (t + 2) = true) (h3 : D.is4 (t + 3) = false) (h4 : D.is4 (t + 4) = false)
    (h5 : D.is4 (t + 5) = false) (hq1 : D.Qd (t + 1)) (hg1 : D.g (t + 1) < 0)
    (hneg : ∑ i ∈ Finset.range D.n, D.g i < 0) : False := by
  obtain ⟨heps, ha5, hb5⟩ := consts
  have hS : D.g t + D.g (t + 1) + D.g (t + 2) + D.g (t + 3) + D.g (t + 4) + D.g (t + 5) < 0 := by
    have := sum_g_window hD t
    rw [hn, sum_range6] at this
    rw [hn] at hneg
    linarith
  have hA : D.α t + D.α (t + 1) + D.α (t + 2) + D.α (t + 3) + D.α (t + 4) + D.α (t + 5) = 2 * π := by
    have := sum_α_window hD t
    rwa [hn, sum_range6] at this
  have e0 : D.LE1 t (t + 1) := D.LE1_of_eq rfl
  have e1 : D.LE1 (t + 1) (t + 2) := D.LE1_of_eq (by ring)
  have e2 : D.LE1 (t + 2) (t + 3) := D.LE1_of_eq (by ring)
  have e3 : D.LE1 (t + 3) (t + 4) := D.LE1_of_eq (by ring)
  have e4 : D.LE1 (t + 4) (t + 5) := D.LE1_of_eq (by ring)
  have e5 : D.LE1 (t + 5) t := LE1_wrap hD (by rw [hn]; push_cast; ring)
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  have q1' := f_q1 hD hQ h1 hq1
  obtain ⟨sB1, sB2⟩ := D.qd_sm e1 hq1
  obtain ⟨d3a, d3b, dT3, dT4⟩ := f_q8 hD hQ e3 h3
  obtain ⟨d4a, d4b, -, dT5⟩ := f_q8 hD hQ e4 h4
  obtain ⟨d5a, d5b, -, dT0⟩ := f_q8 hD hQ e5 h5
  have fA9 := f_q9 hD hQ e0 h0
  have fC9 := f_q9 hD hQ e2 h2
  have hAnn : 0 ≤ D.g t + D.T t := by
    by_cases hqA : D.Qd t
    · exact (fA9.1 hqA).1.le
    · linarith [(f_q5 hD hQ e0 h0 hqA).1]
  have hCnn : 0 ≤ D.g (t + 2) + D.T (t + 3) := by
    by_cases hqC : D.Qd (t + 2)
    · exact (fC9.1 hqC).2.le
    · linarith [(f_q5 hD hQ e2 h2 hqC).1]
  by_cases hqA : D.Qd t
  swap
  · have hres : eps < D.g t + D.T t := by
      by_cases sA : D.sm t
      · exact (fA9.2 hqA sA sB1).1
      · have := (f_q5 hD hQ e0 h0 hqA).2.2 (fun h => sA (h.mpr sB1))
        linarith
    linarith
  by_cases hqC : D.Qd (t + 2)
  swap
  · have hres : eps < D.g (t + 2) + D.T (t + 3) := by
      by_cases sC : D.sm (t + 3)
      · exact (fC9.2 hqC sB2 sC).2
      · have := (f_q5 hD hQ e2 h2 hqC).2.2 (fun h => sC (h.mp sB2))
        linarith
    linarith
  obtain ⟨sA0, -⟩ := D.qd_sm e0 hqA
  obtain ⟨-, sC3⟩ := D.qd_sm e2 hqC
  by_cases epA : D.ep t
  · have := f_q3 hD hQ e0 h0 hqA (Or.inl epA)
    linarith
  by_cases epC : D.ep (t + 3)
  · have := f_q3 hD hQ e2 h2 hqC (Or.inr epC)
    linarith
  have qA := f_q7 hD hQ h0
  have qB := f_q7 hD hQ h1
  have qC := f_q7 hD hQ h2
  rw [ha5, hb5] at qA qB qC
  have r3 := f_q4b hD hQ h3
  have r4 := f_q4b hD hQ h4
  have r5 := f_q4b hD hQ h5
  by_cases hα3 : D.α (t + 3) ≤ 1.074 <;> by_cases hα5 : D.α (t + 5) ≤ 1.074
  · have := f_q10 hD hQ e3 h3 hα3 (Or.inl ⟨sC3, epC⟩)
    rw [ha5, hb5] at this
    have := f_q10 hD hQ e5 h5 hα5 (Or.inr ⟨sA0, epA⟩)
    rw [ha5, hb5] at this
    linarith
  · have := f_q10 hD hQ e3 h3 hα3 (Or.inl ⟨sC3, epC⟩)
    rw [ha5, hb5] at this
    push Not at hα5
    linarith
  · have := f_q10 hD hQ e5 h5 hα5 (Or.inr ⟨sA0, epA⟩)
    rw [ha5, hb5] at this
    push Not at hα3
    linarith
  · push Not at hα3 hα5
    linarith

/-- `C_{5,4}` (Steps 2 and 3 of the text, reorganized): the 4-cells `A = t`, `B = t + 1`, `C = t + 2`, `D = t + 3`
and the 23-cell `E = t + 4`. If `α_E > 1.074`, (Q7) and (Q8) suffice; if `α_E ≤ 1.074` and `E` has a small leaf of
type `η⁻`, (Q10); otherwise both leaves of `E` are of type `η⁺` (Q12), and `A` (resp. `D`) cancels a quarter `B`
(resp. `C`) (Q3, Q5, Q9). -/
theorem conf54 (hn : D.n = 5) (t : ℤ) (h0 : D.is4 t = true) (h1 : D.is4 (t + 1) = true)
    (h2 : D.is4 (t + 2) = true) (h3 : D.is4 (t + 3) = true) (h4 : D.is4 (t + 4) = false)
    (hneg : ∑ i ∈ Finset.range D.n, D.g i < 0) : False := by
  obtain ⟨heps, ha5, hb5⟩ := consts
  have hS : D.g t + D.g (t + 1) + D.g (t + 2) + D.g (t + 3) + D.g (t + 4) < 0 := by
    have := sum_g_window hD t
    rw [hn, sum_range5] at this
    rw [hn] at hneg
    linarith
  have hA : D.α t + D.α (t + 1) + D.α (t + 2) + D.α (t + 3) + D.α (t + 4) = 2 * π := by
    have := sum_α_window hD t
    rwa [hn, sum_range5] at this
  have e0 : D.LE1 t (t + 1) := D.LE1_of_eq rfl
  have e1 : D.LE1 (t + 1) (t + 2) := D.LE1_of_eq (by ring)
  have e2 : D.LE1 (t + 2) (t + 3) := D.LE1_of_eq (by ring)
  have e3 : D.LE1 (t + 3) (t + 4) := D.LE1_of_eq (by ring)
  have e4 : D.LE1 (t + 4) t := LE1_wrap hD (by rw [hn]; push_cast; ring)
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  obtain ⟨d4a, d4b, dT4, dT0⟩ := f_q8 hD hQ e4 h4
  have qA := f_q7 hD hQ h0
  have qB := f_q7 hD hQ h1
  have qC := f_q7 hD hQ h2
  have qD := f_q7 hD hQ h3
  rw [ha5, hb5] at qA qB qC qD
  -- (i) a large azimuth of `E`
  by_cases hαE : D.α (t + 4) ≤ 1.074
  swap
  · push Not at hαE
    linarith
  -- (ii) a small leaf of type `η⁻` at `E`
  by_cases hsE : (D.sm (t + 4) ∧ ¬ D.ep (t + 4)) ∨ (D.sm t ∧ ¬ D.ep t)
  · have := f_q10 hD hQ e4 h4 hαE hsE
    rw [ha5, hb5] at this
    linarith
  -- (iii) both leaves of `E` are of type `η⁺`
  push Not at hsE
  obtain ⟨hs4, hs0⟩ := hsE
  have ep4 : D.ep (t + 4) := by
    by_cases h : D.sm (t + 4)
    · exact hs4 h
    · exact f_q12 hD hQ (t + 4) h
  have ep0 : D.ep t := by
    by_cases h : D.sm t
    · exact hs0 h
    · exact f_q12 hD hQ t h
  have fA9 := f_q9 hD hQ e0 h0
  have fD9 := f_q9 hD hQ e3 h3
  have hA1 : 0 ≤ D.g t := by
    by_cases hqA : D.Qd t
    · have := f_q3 hD hQ e0 h0 hqA (Or.inl ep0)
      linarith
    · exact (f_q5 hD hQ e0 h0 hqA).1
  have hA2 : D.sm (t + 1) → eps < D.g t + D.T t := by
    intro s1
    by_cases hqA : D.Qd t
    · have := f_q3 hD hQ e0 h0 hqA (Or.inl ep0)
      linarith
    · by_cases s0 : D.sm t
      · exact (fA9.2 hqA s0 s1).1
      · have := (f_q5 hD hQ e0 h0 hqA).2.2 (fun h => s0 (h.mpr s1))
        linarith
  have hD1 : 0 ≤ D.g (t + 3) := by
    by_cases hqD : D.Qd (t + 3)
    · have := f_q3 hD hQ e3 h3 hqD (Or.inr ep4)
      linarith
    · exact (f_q5 hD hQ e3 h3 hqD).1
  have hD2 : D.sm (t + 3) → eps < D.g (t + 3) + D.T (t + 4) := by
    intro s3
    by_cases hqD : D.Qd (t + 3)
    · have := f_q3 hD hQ e3 h3 hqD (Or.inr ep4)
      linarith
    · by_cases s4 : D.sm (t + 4)
      · exact (fD9.2 hqD s3 s4).2
      · have := (f_q5 hD hQ e3 h3 hqD).2.2 (fun h => s4 (h.mp s3))
        linarith
  by_cases hqB : D.Qd (t + 1) <;> by_cases hqC : D.Qd (t + 2)
  · have := f_q1 hD hQ h1 hqB
    have := f_q1 hD hQ h2 hqC
    have := hA2 (D.qd_sm e1 hqB).1
    have := hD2 (D.qd_sm e2 hqC).2
    linarith
  · have := f_q1 hD hQ h1 hqB
    have := (f_q5 hD hQ e2 h2 hqC).1
    have := hA2 (D.qd_sm e1 hqB).1
    linarith
  · have := (f_q5 hD hQ e1 h1 hqB).1
    have := f_q1 hD hQ h2 hqC
    have := hD2 (D.qd_sm e2 hqC).2
    linarith
  · have := (f_q5 hD hQ e1 h1 hqB).1
    have := (f_q5 hD hQ e2 h2 hqC).1
    linarith

end Configurations

theorem sum_range1 (f : ℤ → ℝ) (t : ℤ) : ∑ i ∈ Finset.range 1, f ((i : ℤ) + t) = f t := by
  simp

theorem sum_range2 (f : ℤ → ℝ) (t : ℤ) : ∑ i ∈ Finset.range 2, f ((i : ℤ) + t) = f t + f (t + 1) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring_nf

theorem ind_zero {b : Bool} (h : (if b then (1 : ℝ) else 0) = 0) : b = false := by
  cases b <;> simp_all

theorem ind_one {b : Bool} (h : (if b then (1 : ℝ) else 0) = 1) : b = true := by
  cases b <;> simp_all

/-- **The cluster inequality** (Theorem `cluster` (2), Section 5.6): for the data of a cluster and the claims
(Q1)-(Q13), `Γ(e) = Σ gᵢ ≥ 0`. -/
theorem sum_g_nonneg {D : ClusterData} (hD : D.Valid) (hQ : ClusterClaims) :
    0 ≤ ∑ i ∈ Finset.range D.n, D.g i := by
  classical
  obtain ⟨heps, ha5, hb5⟩ := consts
  by_contra hneg
  push Not at hneg
  -- Step 1: a quarter with `g < 0` with 4-cells on both sides
  obtain ⟨i0, h4, hq, hg, hl, hr⟩ : ∃ i : ℤ, D.is4 i = true ∧ D.Qd i ∧ D.g i < 0 ∧
      D.is4 (i - 1) = true ∧ D.is4 (i + 1) = true := by
    by_contra hc
    refine absurd (cancel hD hQ fun i h1 h2 h3 => ?_) (not_le.mpr hneg)
    by_contra h'
    apply hc
    refine ⟨i, h1, h2, h3, ?_, ?_⟩
    · by_contra hx
      exact h' (Or.inl (by simpa using hx))
    · by_contra hx
      exact h' (Or.inr (by simpa using hx))
  set t := i0 - 1 with ht
  have h0 : D.is4 t = true := hl
  have h1 : D.is4 (t + 1) = true := by rw [ht, sub_add_cancel]; exact h4
  have h2 : D.is4 (t + 2) = true := by rw [show t + 2 = i0 + 1 by rw [ht]; ring]; exact hr
  have hq1 : D.Qd (t + 1) := by rw [ht, sub_add_cancel]; exact hq
  have hg1 : D.g (t + 1) < 0 := by rw [ht, sub_add_cancel]; exact hg
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  -- `n ≥ 3`, since every 4-cell has `α < 2.8`
  have hn3 : 3 ≤ D.n := by
    have hpos := hD.n_pos
    have a0 := f_alpha4 hD hQ h0
    have a1 := f_alpha4 hD hQ h1
    by_contra hlt
    push Not at hlt
    have : D.n = 1 ∨ D.n = 2 := by omega
    rcases this with hn | hn
    · have := sum_α_window hD t
      rw [hn, sum_range1] at this
      linarith
    · have := sum_α_window hD t
      rw [hn, sum_range2] at this
      linarith
  -- the number of 4-cells
  set kN := ((Finset.range D.n).filter (fun i : ℕ => D.is4 (i : ℤ) = true)).card with hkN
  set dN := ((Finset.range D.n).filter (fun i : ℕ => ¬ D.is4 (i : ℤ) = true)).card with hdN
  have hK : ∑ i ∈ Finset.range D.n, (if D.is4 (i : ℤ) then (1 : ℝ) else 0) = kN := by
    rw [hkN, Finset.sum_boole]
  have hDd : ∑ i ∈ Finset.range D.n, (if D.is4 (i : ℤ) then (0 : ℝ) else 1) = dN := by
    rw [hdN, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : D.is4 (i : ℤ) = true <;> simp [h]
  have hkd : kN + dN = D.n := by
    rw [hkN, hdN, Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hlow := lower_sum hD hQ
  rw [hK, hDd] at hlow
  rw [ha5, hb5] at hlow
  have hd0 : (0 : ℝ) ≤ dN := Nat.cast_nonneg _
  -- `k ≥ 3`: the window at `t` starts with three 4-cells
  have hw := sum_is4_window hD t
  rw [hK] at hw
  have hk3 : 3 ≤ kN := by
    obtain ⟨m, hm⟩ : ∃ m, D.n = 3 + m := ⟨D.n - 3, by omega⟩
    rw [hm, Finset.sum_range_add] at hw
    rw [show (∑ i ∈ Finset.range 3, if D.is4 ((i : ℤ) + t) then (1 : ℝ) else 0) =
      (if D.is4 t then (1 : ℝ) else 0) + (if D.is4 (t + 1) then (1 : ℝ) else 0) +
        (if D.is4 (t + 2) then (1 : ℝ) else 0) from sum_range3 (fun j => if D.is4 j then (1 : ℝ) else 0) t,
      h0, h1, h2] at hw
    have hnn : 0 ≤ ∑ x ∈ Finset.range m, (if D.is4 (((3 + x : ℕ) : ℤ) + t) then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have : (3 : ℝ) ≤ kN := by
      simp only [if_true] at hw
      linarith
    exact_mod_cast this
  -- the estimate `lower_sum`: `k ≤ 4`, at most one 23-cell if `k = 4`, at most three if `k = 3`
  have hk4 : kN ≤ 4 := by
    by_contra h
    push Not at h
    have : (5 : ℝ) ≤ kN := by exact_mod_cast h
    linarith
  have hd4 : kN = 4 → dN ≤ 1 := by
    intro hk
    by_contra h
    push Not at h
    have : (2 : ℝ) ≤ dN := by exact_mod_cast h
    have : (kN : ℝ) = 4 := by exact_mod_cast hk
    linarith
  have hd3 : kN = 3 → dN ≤ 3 := by
    intro hk
    by_contra h
    push Not at h
    have : (4 : ℝ) ≤ dN := by exact_mod_cast h
    have : (kN : ℝ) = 3 := by exact_mod_cast hk
    linarith
  -- the configurations
  have hwin : ∀ j : ℤ, (if D.is4 j then (1 : ℝ) else 0) = if D.is4 j then (1 : ℝ) else 0 := fun _ => rfl
  have ek : kN = 3 ∨ kN = 4 := by omega
  rcases ek with ek | ek
  · have hdn := hd3 ek
    have hkR : (kN : ℝ) = 3 := by exact_mod_cast ek
    have : D.n = 3 ∨ D.n = 4 ∨ D.n = 5 ∨ D.n = 6 := by omega
    rcases this with hn | hn | hn | hn
    · exact conf33 hD hQ hn t h0 h1 h2 hq1 hg1 hneg
    · rw [hn, show (∑ i ∈ Finset.range 4, if D.is4 ((i : ℤ) + t) then (1 : ℝ) else 0) = _ from
        sum_range4 (fun j => if D.is4 j then (1 : ℝ) else 0) t, h0, h1, h2] at hw
      simp only [if_true] at hw
      have h3 := ind_zero (b := D.is4 (t + 3)) (by linarith)
      exact conf43 hD hQ hn t h0 h1 h2 h3 hq1 hg1 hneg
    · rw [hn, show (∑ i ∈ Finset.range 5, if D.is4 ((i : ℤ) + t) then (1 : ℝ) else 0) = _ from
        sum_range5 (fun j => if D.is4 j then (1 : ℝ) else 0) t, h0, h1, h2] at hw
      simp only [if_true] at hw
      have i3 : 0 ≤ (if D.is4 (t + 3) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have i4 : 0 ≤ (if D.is4 (t + 4) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have h3 := ind_zero (b := D.is4 (t + 3)) (by linarith)
      have h4 := ind_zero (b := D.is4 (t + 4)) (by linarith)
      exact conf53 hD hQ hn t h0 h1 h2 h3 h4 hq1 hg1 hneg
    · rw [hn, show (∑ i ∈ Finset.range 6, if D.is4 ((i : ℤ) + t) then (1 : ℝ) else 0) = _ from
        sum_range6 (fun j => if D.is4 j then (1 : ℝ) else 0) t, h0, h1, h2] at hw
      simp only [if_true] at hw
      have i3 : 0 ≤ (if D.is4 (t + 3) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have i4 : 0 ≤ (if D.is4 (t + 4) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have i5 : 0 ≤ (if D.is4 (t + 5) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have h3 := ind_zero (b := D.is4 (t + 3)) (by linarith)
      have h4 := ind_zero (b := D.is4 (t + 4)) (by linarith)
      have h5 := ind_zero (b := D.is4 (t + 5)) (by linarith)
      exact conf63 hD hQ hn t h0 h1 h2 h3 h4 h5 hq1 hg1 hneg
  · have hdn := hd4 ek
    have hkR : (kN : ℝ) = 4 := by exact_mod_cast ek
    have : D.n = 4 ∨ D.n = 5 := by omega
    rcases this with hn | hn
    · rw [hn, show (∑ i ∈ Finset.range 4, if D.is4 ((i : ℤ) + t) then (1 : ℝ) else 0) = _ from
        sum_range4 (fun j => if D.is4 j then (1 : ℝ) else 0) t, h0, h1, h2] at hw
      simp only [if_true] at hw
      have h3 := ind_one (b := D.is4 (t + 3)) (by linarith)
      exact conf44 hD hQ hn t h0 h1 h2 h3 hneg
    · rw [hn, show (∑ i ∈ Finset.range 5, if D.is4 ((i : ℤ) + t) then (1 : ℝ) else 0) = _ from
        sum_range5 (fun j => if D.is4 j then (1 : ℝ) else 0) t, h0, h1, h2] at hw
      simp only [if_true] at hw
      have p5 : ∀ i : ℤ, D.is4 (i + 5) = D.is4 i := fun i => by simpa [hn] using hD.per_is4 i
      cases e3 : D.is4 (t + 3) <;> cases e4 : D.is4 (t + 4) <;> simp only [e3, e4] at hw
      · norm_num at hw
        linarith
      · -- the 4-cells `t + 4, t, t + 1, t + 2`, the 23-cell `t + 3`
        exact conf54 hD hQ hn (t + 4) e4 (by rw [show t + 4 + 1 = t + 5 by ring, p5]; exact h0)
          (by rw [show t + 4 + 2 = t + 1 + 5 by ring, p5]; exact h1)
          (by rw [show t + 4 + 3 = t + 2 + 5 by ring, p5]; exact h2)
          (by rw [show t + 4 + 4 = t + 3 + 5 by ring, p5]; exact e3) hneg
      · exact conf54 hD hQ hn t h0 h1 h2 e3 e4 hneg
      · norm_num at hw
        linarith

end ClusterData

end Cells

end Kepler
