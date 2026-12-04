import Kepler.Analytic.Local.PStr5R

/-!
# `P5str`: the pieces of a slice (Section 7)

* `qd a b c d`: the `4`-periodic quadrilateral `a, b, c, d`; `qd_mem` (membership in `QG lo hi dl` from the
  conditions at the four positions), `qd_tauD`, `qd_rot`.
* **`ps_quad513`**: a quadrilateral (closed conditions) with the edge `a b ∈ [2h₀, 3.01]`, the other edges in
  `[2, 3.01]` of which at most one exceeds `2h₀`, both diagonals `≥ 3.01` and nonnegative determinants has
  `τ ≥ 0.513`, from the closed-set versions of `4M6`, `4M7`, `4M8` (`m7_q4M6c`, `m7_q4M7c`, `m78_q4M8c`, taken as
  hypotheses `hM6`, `hM7`, `hM8`).
* **`ps_tri011`**: a triangle with an edge `3.01` and two edges in `[2, 3.01]`, at least one standard, has
  `τ_tri > 0.11` (`3T1` via `m78_3T1`, or `3T4` via `tri_3T4`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- The quadrilateral `a, b, c, d`. -/
def qd (a b c d : R3) : ℕ → R3 := fun n =>
  if n % 4 = 0 then a else if n % 4 = 1 then b else if n % 4 = 2 then c else d

theorem qd_0 (a b c d : R3) : qd a b c d 0 = a := rfl
theorem qd_1 (a b c d : R3) : qd a b c d 1 = b := rfl
theorem qd_2 (a b c d : R3) : qd a b c d 2 = c := rfl
theorem qd_3 (a b c d : R3) : qd a b c d 3 = d := rfl
theorem qd_4 (a b c d : R3) : qd a b c d 4 = a := rfl
theorem qd_5 (a b c d : R3) : qd a b c d 5 = b := rfl

theorem qd_per (a b c d : R3) (n : ℕ) : qd a b c d (n + 4) = qd a b c d n := by
  simp only [qd, Nat.add_mod_right]

theorem qd_mem {lo hi : ℕ → ℝ} {dl : ℝ} (hlo : ∀ n, lo (n + 4) = lo n) (hhi : ∀ n, hi (n + 4) = hi n)
    {a b c d : R3} (na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 2 * h0) (nb : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 2 * h0) (nc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 2 * h0)
    (nd : 2 ≤ ‖d‖ ∧ ‖d‖ ≤ 2 * h0)
    (e0 : lo 0 ≤ dist a b ∧ dist a b ≤ hi 0) (e1 : lo 1 ≤ dist b c ∧ dist b c ≤ hi 1)
    (e2 : lo 2 ≤ dist c d ∧ dist c d ≤ hi 2) (e3 : lo 3 ≤ dist d a ∧ dist d a ≤ hi 3)
    (dac : dl ≤ dist a c) (dbd : dl ≤ dist b d)
    (t0 : 0 ≤ det3 a b c) (t1 : 0 ≤ det3 b c d) (t2 : 0 ≤ det3 c d a) (t3 : 0 ≤ det3 d a b) :
    qd a b c d ∈ QG lo hi dl := by
  refine qg_mem_of hlo hhi (qd_per a b c d) fun n hn => ?_
  interval_cases n
  · exact ⟨na, e0, dac, t0⟩
  · exact ⟨nb, e1, dbd, t1⟩
  · exact ⟨nc, e2, by rw [show (2 : ℕ) + 2 = 4 from rfl, qd_4, qd_2, dist_comm]; exact dac, t2⟩
  · exact ⟨nd, e3, by rw [show (3 : ℕ) + 2 = 5 from rfl, qd_5, qd_3, dist_comm]; exact dbd, t3⟩

theorem qd_tauD (a b c d : R3) :
    tauD (qd a b c d) 4 = rho ‖b‖ * dihV b c a + rho ‖c‖ * dihV c d b + rho ‖d‖ * dihV d a c +
      rho ‖a‖ * dihV a b d - 2 * (π + Ineq.sol0) := by
  rw [qs_tauD4]
  rfl

theorem qd_rot (a b c d : R3) : tauD (qd b c d a) 4 = tauD (qd a b c d) 4 := by
  rw [qd_tauD, qd_tauD]
  ring

/-- **A quadrilateral with a nonstandard edge `a b`** (closed conditions) has `τ ≥ 0.513`. -/
theorem ps_quad513 (hM6 : ∀ x ∈ QG lo6 hi6 3.01, 0.513 ≤ tauD x 4)
    (hM7 : ∀ x ∈ QG lo7 hi7 3.01, 0.513 ≤ tauD x 4) (hM8 : ∀ x ∈ QG lo8 hi8 3.01, 0.513 ≤ tauD x 4)
    {a b c d : R3} (na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 2 * h0) (nb : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 2 * h0) (nc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 2 * h0)
    (nd : 2 ≤ ‖d‖ ∧ ‖d‖ ≤ 2 * h0) (hab : 2 * h0 ≤ dist a b ∧ dist a b ≤ 3.01)
    (hbc : 2 ≤ dist b c ∧ dist b c ≤ 3.01) (hcd : 2 ≤ dist c d ∧ dist c d ≤ 3.01)
    (hda : 2 ≤ dist d a ∧ dist d a ≤ 3.01)
    (hlong : (dist b c ≤ 2 * h0 ∧ dist c d ≤ 2 * h0) ∨ (dist b c ≤ 2 * h0 ∧ dist d a ≤ 2 * h0) ∨
      (dist c d ≤ 2 * h0 ∧ dist d a ≤ 2 * h0))
    (dac : 3.01 ≤ dist a c) (dbd : 3.01 ≤ dist b d)
    (t0 : 0 ≤ det3 a b c) (t1 : 0 ≤ det3 b c d) (t2 : 0 ≤ det3 c d a) (t3 : 0 ≤ det3 d a b) :
    0.513 ≤ tauD (qd a b c d) 4 := by
  have l6 : ∀ n, lo6 (n + 4) = lo6 n := lo6_per
  have u6 : ∀ n, hi6 (n + 4) = hi6 n := fun n => by simp only [hi6, Nat.add_mod_right]
  have l60 : lo6 0 = 2 * h0 := by norm_num [lo6]
  have l61 : lo6 1 = 2 := by norm_num [lo6]
  have l62 : lo6 2 = 2 := by norm_num [lo6]
  have l63 : lo6 3 = 2 := by norm_num [lo6]
  have u60 : hi6 0 = 3.01 := by norm_num [hi6]
  have u61 : hi6 1 = 2 * h0 := by norm_num [hi6]
  have u62 : hi6 2 = 2 * h0 := by norm_num [hi6]
  have u63 : hi6 3 = 2 * h0 := by norm_num [hi6]
  rcases le_or_gt (dist d a) (2 * h0) with h3 | h3
  · rcases le_or_gt (dist b c) (2 * h0) with h1 | h1
    · rcases le_or_gt (dist c d) (2 * h0) with h2 | h2
      · -- `4M6`
        apply hM6
        refine qd_mem l6 u6 na nb nc nd ?_ ?_ ?_ ?_ dac dbd t0 t1 t2 t3
        · rw [l60, u60]; exact hab
        · rw [l61, u61]; exact ⟨hbc.1, h1⟩
        · rw [l62, u62]; exact ⟨hcd.1, h2⟩
        · rw [l63, u63]; exact ⟨hda.1, h3⟩
      · -- `4M8`: the edges `a b`, `c d`
        apply hM8
        refine qd_mem lo8_per hi8_per na nb nc nd ?_ ?_ ?_ ?_ dac dbd t0 t1 t2 t3
        · rw [lo8_0, hi8_0]; exact hab
        · rw [lo8_1, hi8_1]; exact ⟨hbc.1, h1⟩
        · rw [lo8_2, hi8_2]; exact ⟨h2.le, hcd.2⟩
        · rw [lo8_3, hi8_3]; exact ⟨hda.1, h3⟩
    · -- `4M7` at `b`: the edges `b c`, `a b`
      have h2 : dist c d ≤ 2 * h0 := by
        rcases hlong with h | h | h
        · exact absurd h.1 (not_le.mpr h1)
        · exact absurd h.1 (not_le.mpr h1)
        · exact h.1
      rw [← qd_rot]
      apply hM7
      refine qd_mem lo7_per hi7_per nb nc nd na ?_ ?_ ?_ ?_ dbd
        (by rw [dist_comm]; exact dac) t1 t2 t3 t0
      · rw [lo7_0, hi7_0]; exact ⟨h1.le, hbc.2⟩
      · rw [lo7_1, hi7_1]; exact ⟨hcd.1, h2⟩
      · rw [lo7_2, hi7_2]; exact ⟨hda.1, h3⟩
      · rw [lo7_3, hi7_3]; exact hab
  · -- `4M7` at `a`: the edges `a b`, `d a`
    have h12 : dist b c ≤ 2 * h0 ∧ dist c d ≤ 2 * h0 := by
      rcases hlong with h | h | h
      · exact h
      · exact absurd h.2 (not_le.mpr h3)
      · exact absurd h.2 (not_le.mpr h3)
    apply hM7
    refine qd_mem lo7_per hi7_per na nb nc nd ?_ ?_ ?_ ?_ dac dbd t0 t1 t2 t3
    · rw [lo7_0, hi7_0]; exact hab
    · rw [lo7_1, hi7_1]; exact ⟨hbc.1, h12.1⟩
    · rw [lo7_2, hi7_2]; exact ⟨hcd.1, h12.2⟩
    · rw [lo7_3, hi7_3]; exact ⟨h3.le, hda.2⟩

/-- **A triangle with an edge `3.01`** and two edges in `[2, 3.01]`, one of them standard: `τ_tri > 0.11`. -/
theorem ps_tri011 (h057 : Ineq.Entry0057) (h132 : Ineq.Entry0132) {p q r : R3}
    (np : 2 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * h0) (nq : 2 ≤ ‖q‖ ∧ ‖q‖ ≤ 2 * h0) (nr : 2 ≤ ‖r‖ ∧ ‖r‖ ≤ 2 * h0)
    (hpq : 2 ≤ dist p q ∧ dist p q ≤ 3.01) (hpr : 2 ≤ dist p r ∧ dist p r ≤ 3.01)
    (hstd : dist p q ≤ 2 * h0 ∨ dist p r ≤ 2 * h0) (hqr : dist q r = 3.01) : 0.11 < tauTri (sx p q r) := by
  have hh : h0 = 1.26 := rfl
  have h301 : (2 * h0 : ℝ) ≤ 3.01 := by rw [hh]; norm_num
  rcases le_or_gt (dist p q) (2 * h0) with h1 | h1 <;> rcases le_or_gt (dist p r) (2 * h0) with h2 | h2
  · exact m78_3T1 h057 np nq nr ⟨hpq.1, h1⟩ ⟨hpr.1, h2⟩ hqr
  · -- the vertex `r` has the two long edges
    have t := tri_3T4 h132 nr np nq ⟨hpq.1, h1⟩ ⟨by rw [dist_comm]; exact h2.le, by rw [dist_comm]; exact hpr.2⟩
      ⟨by rw [dist_comm, hqr]; exact h301, by rw [dist_comm, hqr]⟩
    rw [q4_tauTri_cyc] at t
    linarith
  · -- the vertex `q` has the two long edges
    have t := tri_3T4 h132 nq np nr ⟨hpr.1, h2⟩ ⟨by rw [dist_comm]; exact h1.le, by rw [dist_comm]; exact hpq.2⟩
      ⟨by rw [hqr]; exact h301, by rw [hqr]⟩
    rw [← tauTri_swap q p r, ← q4_tauTri_cyc] at t
    linarith
  · rcases hstd with h | h
    · exact absurd h (not_le.mpr h1)
    · exact absurd h (not_le.mpr h2)

end Kepler

#print axioms Kepler.ps_quad513
#print axioms Kepler.ps_tri011
