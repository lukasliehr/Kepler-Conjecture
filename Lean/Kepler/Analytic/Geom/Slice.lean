import Kepler.Analytic.Local.Statement

/-!
# Slicing a convex polygon along a diagonal

For a strictly convex spherical polygon `x` (`ConvPoly x k`):

* `ConvPoly.shift`: the polygon started at another vertex;
* `ConvPoly.chord_pos`: `det(x a, x i, x b) > 0` for `a < i < b < a + k` (the vertices between `a` and `b` lie to
  the left of the chord from `x a` to `x b`);
* `ConvPoly.sub`: the polygon `x a, x (a+1), …, x b` (`subP x a b`, with `b - a + 1` vertices) is strictly convex;
* **`tauP_split`**: `τ` is additive when the polygon is cut along the diagonal `x 0 x m`: the interior angles at
  `x 0` and `x m` are the sums of the interior angles of the two pieces.
-/

namespace Kepler

open Set Classical GGraph
open scoped Real RealInnerProductSpace

/-- The polygon `x a, x (a+1), …, x b`, with `b - a + 1` vertices. -/
def subP (x : ℕ → R3) (a b : ℕ) : ℕ → R3 := fun n => x (a + n % (b - a + 1))

theorem subP_of_le {x : ℕ → R3} {a b n : ℕ} (h : n ≤ b - a) : subP x a b n = x (a + n) := by
  unfold subP; rw [Nat.mod_eq_of_lt (by omega)]

theorem subP_last {x : ℕ → R3} {a b : ℕ} : subP x a b (b - a + 1) = x a := by
  unfold subP; rw [Nat.mod_self, add_zero]

theorem subP_last1 {x : ℕ → R3} {a b : ℕ} (h : 1 ≤ b - a) : subP x a b (b - a + 2) = x (a + 1) := by
  unfold subP
  rw [show b - a + 2 = 1 + (b - a + 1) by ring, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

namespace ConvPoly

variable {x : ℕ → R3} {k : ℕ}

theorem shift (hw : ConvPoly x k) (a : ℕ) : ConvPoly (fun n => x (n + a)) k where
  three := hw.three
  per n := by rw [show n + k + a = (n + a) + k by ring, hw.per]
  convex j l h1 h2 := by
    have := hw.convex (j + a) l h1 h2
    rwa [show j + 1 + a = j + a + 1 by ring, show j + l + a = j + a + l by ring]

/-- The azimuths from `x 0` increase strictly. -/
theorem phi_strict (hw : ConvPoly x k) {i l : ℕ} (h1 : 1 ≤ i) (h2 : i < l) (h3 : l + 1 ≤ k) :
    azim (x 0) (x 1) (x i) < azim (x 0) (x 1) (x l) := by
  obtain ⟨d, rfl⟩ : ∃ d, l = i + 1 + d := ⟨l - i - 1, by omega⟩
  induction d with
  | zero =>
    rw [add_zero, hw.fan_add h1 (by omega)]
    have := ((azim_pos_lt_pi_iff (hw.indep0 h1 (by omega)) _).2 (hw.det0 h1 (by omega))).1
    linarith
  | succ d ih =>
    have ih' := ih (by omega) (by omega)
    rw [show i + 1 + (d + 1) = (i + 1 + d) + 1 by ring, hw.fan_add (show 1 ≤ i + 1 + d by omega) (by omega)]
    have := ((azim_pos_lt_pi_iff (hw.indep0 (show 1 ≤ i + 1 + d by omega) (by omega)) _).2
      (hw.det0 (show 1 ≤ i + 1 + d by omega) (by omega))).1
    linarith

theorem det0_pos (hw : ConvPoly x k) {i l : ℕ} (h1 : 1 ≤ i) (h2 : i < l) (h3 : l + 1 ≤ k) :
    0 < det3 (x 0) (x i) (x l) := by
  refine (azim_pos_lt_pi_iff (hw.indep0 h1 (by omega)) _).1 ⟨?_, ?_⟩
  · rw [hw.phi_diff h1 h2.le h3]; linarith [hw.phi_strict h1 h2 h3]
  · rw [hw.phi_diff h1 h2.le h3]
    linarith [hw.phi_le (show 1 ≤ l by omega) h3, hw.corner0_azim.2, (azim_mem (x 0) (x 1) (x i)).1]

/-- **The chords of a convex polygon.** -/
theorem chord_pos (hw : ConvPoly x k) {a i b : ℕ} (h1 : a < i) (h2 : i < b) (h3 : b < a + k) :
    0 < det3 (x a) (x i) (x b) := by
  have := (hw.shift a).det0_pos (i := i - a) (l := b - a) (by omega) (by omega) (by omega)
  rwa [zero_add, Nat.sub_add_cancel h1.le, Nat.sub_add_cancel (by omega)] at this

/-- The edges of the window `[a, a + N)`, `N ≤ k`. -/
theorem det_window (hw : ConvPoly x k) {a j i N : ℕ} (hN : N ≤ k) (hj : j + 1 < N) (hi : i < N) (h1 : i ≠ j)
    (h2 : i ≠ j + 1) : 0 < det3 (x (a + j)) (x (a + j + 1)) (x (a + i)) := by
  have := (hw.shift a).det_pos (i := j) (l := i) (by omega) (by omega) h1 h2 (by omega)
  rwa [add_comm j a, show j + 1 + a = a + j + 1 by ring, add_comm i a] at this

/-- **A piece of a convex polygon is convex.** -/
theorem sub (hw : ConvPoly x k) {a b : ℕ} (h1 : 2 ≤ b - a) (h2 : b < a + k) : ConvPoly (subP x a b) (b - a + 1) where
  three := by omega
  per n := by unfold subP; rw [Nat.add_mod_right]
  convex := by
    set N := b - a + 1 with hN
    have hNk : N ≤ k := by omega
    -- it suffices to check the edges `j < N`
    have key : ∀ j l, j < N → 2 ≤ l → l + 1 ≤ N → 0 < det3 (subP x a b j) (subP x a b (j + 1)) (subP x a b (j + l)) := by
      intro j l hj hl1 hl2
      have hjl : subP x a b (j + l) = x (a + (if j + l < N then j + l else j + l - N)) := by
        unfold subP
        split_ifs with h
        · rw [Nat.mod_eq_of_lt h]
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [subP_of_le (show j ≤ b - a by omega), hjl]
      rcases (show j + 1 < N ∨ j + 1 = N by omega) with hj1 | hj1
      · rw [subP_of_le (show j + 1 ≤ b - a by omega), ← add_assoc]
        apply hw.det_window hNk hj1
        · split_ifs <;> omega
        · split_ifs <;> omega
        · split_ifs <;> omega
      · -- the closing edge `x b → x a`
        rw [hj1, subP_last, if_neg (by omega), show a + j = b by omega]
        rw [← det3_cyc]
        exact hw.chord_pos (by omega) (by omega) h2
    intro j l hl1 hl2
    have hNpos : 0 < N := by omega
    have e : ∀ n, subP x a b n = subP x a b (n % N) := by
      intro n; unfold subP; rw [Nat.mod_mod]
    rw [e j, e (j + 1), e (j + l), Nat.add_mod j 1, Nat.add_mod j l]
    have hjN : j % N < N := Nat.mod_lt _ hNpos
    have := key (j % N) l hjN hl1 hl2
    rw [e (j % N + 1), e (j % N + l)] at this
    rwa [Nat.mod_eq_of_lt (show l < N by omega), Nat.mod_eq_of_lt (show 1 < N by omega)]

end ConvPoly

/-! ## `τ` is additive -/

/-- The summand of `τ` at the vertex `x (i+1)`. -/
noncomputable def tauT (x : ℕ → R3) (i : ℕ) : ℝ := rho ‖x (i + 1)‖ * azim (x (i + 1)) (x (i + 2)) (x i)

theorem tauP_eq (x : ℕ → R3) (k : ℕ) : tauP x k = ∑ i ∈ Finset.range k, tauT x i - (π + Ineq.sol0) * (k - 2) := rfl

/-- **`τ` is additive** when a convex polygon is cut along the diagonal `x 0 x m`. -/
theorem tauP_split {x : ℕ → R3} {k m : ℕ} (hw : ConvPoly x k) (h1 : 2 ≤ m) (h2 : m + 2 ≤ k) :
    tauP x k = tauP (subP x 0 m) (m + 1) + tauP (subP x m k) (k - m + 1) := by
  have h3 := hw.three
  -- the pieces near the cut
  have hx' : ∀ n, n ≤ m → subP x 0 m n = x n := fun n hn => by rw [subP_of_le (by omega), zero_add]
  have hx'' : ∀ n, n ≤ k - m → subP x m k n = x (m + n) := fun n hn => subP_of_le (by omega)
  have hxk : x k = x 0 := hw.x_k
  -- angle additivity at `x 0` and at `x m`
  have hadd0 : azim (x 0) (x 1) (x (k - 1)) = azim (x 0) (x 1) (x m) + azim (x 0) (x m) (x (k - 1)) := by
    rw [hw.phi_diff (show 1 ≤ m by omega) (by omega) (by omega)]; ring
  have haddm : azim (x m) (x (m + 1)) (x (m - 1)) =
      azim (x m) (x (m + 1)) (x 0) + azim (x m) (x 0) (x (m - 1)) := by
    have hs := hw.shift m
    have := hs.phi_diff (i := k - m) (l := k - 1) (by omega) (by omega) (by omega)
    rw [zero_add, show k - m + m = k by omega, hxk, show k - 1 + m = (m - 1) + k by omega, hw.per,
      show 1 + m = m + 1 by ring] at this
    rw [this]; ring
  -- the three sums
  have eS : ∑ i ∈ Finset.range k, tauT x i =
      ∑ i ∈ Finset.range (m - 1), tauT x i + tauT x (m - 1) + ∑ i ∈ Finset.range (k - m - 1), tauT x (m + i) +
        tauT x (k - 1) := by
    have e1 : k = (m - 1) + 1 + (k - m - 1) + 1 := by omega
    conv_lhs => rw [e1]
    rw [Finset.sum_range_succ, Finset.sum_range_add, Finset.sum_range_succ]
    rw [show m - 1 + 1 + (k - m - 1) = k - 1 by omega]
    congr 2
    apply Finset.sum_congr rfl; intro i _; rw [show m - 1 + 1 + i = m + i by omega]
  have eS' : ∑ i ∈ Finset.range (m + 1), tauT (subP x 0 m) i =
      ∑ i ∈ Finset.range (m - 1), tauT x i + rho ‖x m‖ * azim (x m) (x 0) (x (m - 1)) +
        rho ‖x 0‖ * azim (x 0) (x 1) (x m) := by
    rw [show m + 1 = (m - 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    congr 1
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      unfold tauT
      rw [hx' (i + 1) (by omega), hx' (i + 2) (by omega), hx' i (by omega)]
    · unfold tauT
      rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega, hx' m le_rfl, hx' (m - 1) (by omega)]
      have : subP x 0 m (m + 1) = x 0 := by
        have := subP_last (x := x) (a := 0) (b := m); rwa [Nat.sub_zero] at this
      rw [this]
    · unfold tauT
      rw [show m - 1 + 1 + 1 = m + 1 by omega, show m - 1 + 1 + 2 = m + 2 by omega, show m - 1 + 1 = m by omega,
        hx' m le_rfl]
      have e1 : subP x 0 m (m + 1) = x 0 := by
        have := subP_last (x := x) (a := 0) (b := m); rwa [Nat.sub_zero] at this
      have e2 : subP x 0 m (m + 2) = x 1 := by
        have := subP_last1 (x := x) (a := 0) (b := m) (by omega); rwa [Nat.sub_zero, zero_add] at this
      rw [e1, e2]
  have eS'' : ∑ i ∈ Finset.range (k - m + 1), tauT (subP x m k) i =
      ∑ i ∈ Finset.range (k - m - 1), tauT x (m + i) + rho ‖x 0‖ * azim (x 0) (x m) (x (k - 1)) +
        rho ‖x m‖ * azim (x m) (x (m + 1)) (x 0) := by
    rw [show k - m + 1 = (k - m - 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    congr 1
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      unfold tauT
      rw [hx'' (i + 1) (by omega), hx'' (i + 2) (by omega), hx'' i (by omega)]
      rw [show m + (i + 1) = m + i + 1 by ring, show m + (i + 2) = m + i + 2 by ring]
    · unfold tauT
      rw [show k - m - 1 + 1 = k - m by omega, show k - m - 1 + 2 = k - m + 1 by omega,
        hx'' (k - m) le_rfl, hx'' (k - m - 1) (by omega), show m + (k - m) = k by omega,
        show m + (k - m - 1) = k - 1 by omega, hxk]
      have : subP x m k (k - m + 1) = x m := subP_last
      rw [this]
    · unfold tauT
      rw [show k - m - 1 + 1 + 1 = k - m + 1 by omega, show k - m - 1 + 1 + 2 = k - m + 2 by omega,
        show k - m - 1 + 1 = k - m by omega, hx'' (k - m) le_rfl, show m + (k - m) = k by omega, hxk]
      have e1 : subP x m k (k - m + 1) = x m := subP_last
      have e2 : subP x m k (k - m + 2) = x (m + 1) := subP_last1 (by omega)
      rw [e1, e2]
  -- the vertex terms of `x` at `x m` and `x 0`
  have tm : tauT x (m - 1) = rho ‖x m‖ * azim (x m) (x (m + 1)) (x (m - 1)) := by
    unfold tauT; rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega]
  have t0 : tauT x (k - 1) = rho ‖x 0‖ * azim (x 0) (x 1) (x (k - 1)) := by
    unfold tauT
    rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega, hxk, hw.x_k1]
  rw [tauP_eq, tauP_eq, tauP_eq, eS, eS', eS'', tm, t0, hadd0, haddm]
  push_cast [show 1 ≤ k - m by omega, show m ≤ k by omega]
  ring

end Kepler

#print axioms Kepler.ConvPoly.sub
#print axioms Kepler.tauP_split
