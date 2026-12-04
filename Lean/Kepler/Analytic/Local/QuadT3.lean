import Kepler.Analytic.Local.QuadM6
import Kepler.Analytic.Local.Outer
import Kepler.Analytic.Local.QuadCayley

/-!
# Lemma `4T3` (Section 7)

A quadrilateral with the edges `2, 2, 3.01, 2` and both diagonals `> 3.01` has `τ > 0.513`. In the labeling of the
text (`q4_T3_core`): the edges `p0 p1`, `p1 p2`, `p3 p0` of length `2`, the distinguished edge `p2 p3` of length `3.01`,
and `y = |p0 - p2|` the shorter diagonal; `S₁ = sx p1 p2 p0` (the outer simplex with apex `p1`) and `S₂ = sx p3 p0 p2`.

* (a) `y < 3.166`: otherwise the four points violate `4680581274 delta top issue` (`Δ < 0`).
* (b) `Δ(S₁) > 10`: the five points `0, p0, …, p3` lie in `ℝ³`, so the Gram determinant of `p0, …, p3` vanishes; as a
  function of the squared cross diagonal `X = |p1 - p3|²` this is the quadratic `q(X)` of the list
  (`q4_cayley`: `q(X) = υ (X - 3.01²)² + q'(3.01²) (X - 3.01²) + q(3.01²)` with `q'(3.01²) = 2·3.01² υ + cayleytr6u`,
  `q(3.01²) = cayleyR6u`). If `Δ(S₁) ≤ 10`, the entries `4680581274 delta issue-cayleytr`, `… issue-cayleyR` give
  `q'(3.01²) > 0`, `q(3.01²) > 0` (the apex of `S₁` is obtuse, `outer signs`), so `q(X) > 0` for `X ≥ 3.01²`.
* (c) `τ(S₁) > τ_d(S₁)` (entry `2314572187` if `Δ(S₁) ≥ 80`; otherwise `7796879304` with `τ = φ + √Δ · R`,
  `outer_tau_eq`), `τ_d(S₁) > -0.028` (`4680581274 1x`), `τ(S₂) > 0.541` (`4680581274 2x`).

**`q4_T3`**: the claim `Q4T3` of `Local/QuadM6.lean` (with `0.513`).
-/

namespace Kepler

open Set
open scoped Real RealInnerProductSpace

/-! ## Lemma `4T3` -/

theorem q4_ups_pos {a c : R3} (ha1 : 2 ≤ ‖a‖) (ha2 : ‖a‖ ≤ 2 * h0) (hc1 : 2 ≤ ‖c‖) (hc2 : ‖c‖ ≤ 2 * h0)
    (h1 : 2 ≤ dist a c) (h2 : dist a c < 4) : 0 < Ineq.ups_x (‖a‖ ^ 2) (‖c‖ ^ 2) (‖a - c‖ ^ 2) := by
  have hind := SCS.indep_of_dist ha1 ha2 hc1 hc2 h1 h2
  have e : Ineq.ups_x (‖a‖ ^ 2) (‖c‖ ^ 2) (‖a - c‖ ^ 2) = 4 * ‖cross a c‖ ^ 2 := by
    rw [norm_cross_sq, norm_sub_sq_real]
    unfold Ineq.ups_x
    ring
  rw [e]
  have h0 : ‖cross a c‖ ^ 2 ≠ 0 := by rw [norm_cross_sq]; exact hind
  have := sq_nonneg ‖cross a c‖
  positivity

theorem q4_flat (a : ℝ) : Ineq.flat_term_x a = Ineq.sol0 * (√a - 2.52) / 0.52 := by
  unfold Ineq.flat_term_x Ineq.flat_term
  norm_num

set_option maxHeartbeats 2000000 in
/-- **Lemma `4T3`** in the labeling of the text: the distinguished edge `p2 p3` of length `3.01`, the other edges of
length `2`, and `p0 p2` the shorter diagonal. -/
theorem q4_T3_core (h083 : Ineq.Entry0083) (h080 : Ineq.Entry0080) (h081 : Ineq.Entry0081)
    (h078 : Ineq.Entry0078) (h079 : Ineq.Entry0079) (h030 : Ineq.Entry0030) (h185 : Ineq.Entry0185)
    (h820 : Ineq.Entry0820) (h821 : Ineq.Entry0821) (h822 : Ineq.Entry0822) {p0 p1 p2 p3 : R3}
    (n0 : 2 ≤ ‖p0‖ ∧ ‖p0‖ ≤ 2 * h0) (n1 : 2 ≤ ‖p1‖ ∧ ‖p1‖ ≤ 2 * h0) (n2 : 2 ≤ ‖p2‖ ∧ ‖p2‖ ≤ 2 * h0)
    (n3 : 2 ≤ ‖p3‖ ∧ ‖p3‖ ≤ 2 * h0)
    (e01 : dist p0 p1 = 2) (e12 : dist p1 p2 = 2) (e23 : dist p2 p3 = 3.01) (e30 : dist p3 p0 = 2)
    (hy : 3.01 ≤ dist p0 p2) (hX : 3.01 ≤ dist p1 p3) (hyX : dist p0 p2 ≤ dist p1 p3) :
    0.513 < tauTri (sx p1 p2 p0) + tauTri (sx p3 p0 p2) := by
  have hh : h0 = 1.26 := rfl
  have b0 := norm_sq_box n0.1 n0.2
  have b1 := norm_sq_box n1.1 n1.2
  have b2 := norm_sq_box n2.1 n2.2
  have b3 := norm_sq_box n3.1 n3.2
  have bx : ∀ {t : ℝ}, 4 ≤ t ∧ t ≤ 6.3504 → 4 ≤ t ∧ t ≤ 2 * 1.26 * 2 * 1.26 := fun ht => ⟨ht.1, by linarith [ht.2]⟩
  have sqd : ∀ {P Q : R3} {r : ℝ}, dist P Q = r → ‖P - Q‖ ^ 2 = r ^ 2 := fun h => by rw [← dist_eq_norm, h]
  have sqd' : ∀ {P Q : R3} {r : ℝ}, dist P Q = r → ‖Q - P‖ ^ 2 = r ^ 2 := fun h => by
    rw [norm_sub_rev, ← dist_eq_norm, h]
  have q01 : ‖p0 - p1‖ ^ 2 = 4 := by rw [sqd e01]; norm_num
  have q10 : ‖p1 - p0‖ ^ 2 = 4 := by rw [sqd' e01]; norm_num
  have q21 : ‖p2 - p1‖ ^ 2 = 4 := by rw [sqd' e12]; norm_num
  have q23 : ‖p2 - p3‖ ^ 2 = 3.01 * 3.01 := by rw [sqd e23]; norm_num
  have q03 : ‖p0 - p3‖ ^ 2 = 4 := by rw [sqd' e30]; norm_num
  set y := dist p0 p2 with hydef
  have qy : ‖p0 - p2‖ ^ 2 = y ^ 2 := sqd rfl
  have qy' : ‖p2 - p0‖ ^ 2 = y ^ 2 := sqd' rfl
  have hy4 : y ≤ 4 := by
    have := dist_triangle p0 p1 p2
    rw [e01, e12] at this
    linarith
  have hX4 : dist p1 p3 ≤ 4 := by
    have := dist_triangle p1 p0 p3
    rw [dist_comm p1 p0, e01, dist_comm p0 p3, e30] at this
    linarith
  -- (a) the shorter diagonal is `< 3.166` (entry `4680581274 delta top issue`)
  have hy2 : y < 3.166 := by
    by_contra hc
    push Not at hc
    have hd := delta_nonneg (p1 - p3) (p2 - p3) (p0 - p3)
    simp only [SX.delta, sx, sub_sub_sub_cancel_right] at hd
    have hX1 : 3.166 ≤ ‖p1 - p3‖ := by rw [← dist_eq_norm]; linarith
    have hX2 : ‖p1 - p3‖ ≤ 4 := by rw [← dist_eq_norm]; exact hX4
    have h := h083 (‖p1 - p3‖ ^ 2) (‖p2 - p3‖ ^ 2) (‖p0 - p3‖ ^ 2) (‖p0 - p2‖ ^ 2) (‖p0 - p1‖ ^ 2) (‖p2 - p1‖ ^ 2)
      ⟨by rw [sq]; exact mul_self_le_mul_self (by norm_num) hX1,
        by rw [sq]; exact mul_self_le_mul_self (norm_nonneg _) hX2⟩ ⟨le_of_eq q23.symm, le_of_eq q23⟩
      ⟨le_of_eq q03.symm, le_of_eq q03⟩
      ⟨by rw [qy, sq]; exact mul_self_le_mul_self (by norm_num) hc,
        by rw [qy, sq]; exact mul_self_le_mul_self dist_nonneg hy4⟩
      ⟨le_of_eq q01.symm, le_of_eq q01⟩ ⟨le_of_eq q21.symm, le_of_eq q21⟩
    linarith
  -- the two simplices
  have S1 : sx p1 p2 p0 = ⟨‖p1‖ ^ 2, ‖p2‖ ^ 2, ‖p0‖ ^ 2, y ^ 2, 4, 4⟩ := by simp only [sx, qy, q01, q21]
  have S2 : sx p3 p0 p2 = ⟨‖p3‖ ^ 2, ‖p0‖ ^ 2, ‖p2‖ ^ 2, y ^ 2, 3.01 * 3.01, 4⟩ := by simp only [sx, qy', q23, q03]
  rw [S1, S2]
  set a0 := ‖p0‖ ^ 2 with ha0
  set a1 := ‖p1‖ ^ 2 with ha1
  set a2 := ‖p2‖ ^ 2 with ha2
  set a3 := ‖p3‖ ^ 2 with ha3
  set t := y ^ 2 with ht
  have ty : 3.01 * 3.01 ≤ t ∧ t ≤ 3.166 * 3.166 :=
    ⟨by rw [ht, sq]; exact mul_self_le_mul_self (by norm_num) hy,
      by rw [ht, sq]; exact (mul_self_lt_mul_self dist_nonneg hy2).le⟩
  have ty' : 3.01 * 3.01 ≤ t ∧ t ≤ 3.915 * 3.915 := ⟨ty.1, by linarith [ty.2]⟩
  have e4 : (4 : ℝ) ≤ 4 ∧ (4 : ℝ) ≤ 4 := ⟨le_rfl, le_rfl⟩
  -- the signs of the outer simplex `S₁` (entries `outer signs`)
  have s1 : Ineq.delta_x4 a1 a2 a0 t 4 4 < 0 := h820 a1 a2 a0 t 4 4 b1 b2 b0 ty' e4 e4
  have s2 : 0 < Ineq.delta_x4 a2 a0 a1 4 4 t := by
    have := h821 a1 a2 a0 t 4 4 b1 b2 b0 ty' e4 e4
    linarith
  have s3 : 0 < Ineq.delta_x4 a0 a1 a2 4 t 4 := by
    have := h822 a1 a2 a0 t 4 4 b1 b2 b0 ty' e4 e4
    linarith
  -- (b) `Δ(S₁) > 10` (the quadratic of the cross diagonal)
  have hΔ10 : 10 < Ineq.delta_x a1 a2 a0 t 4 4 := by
    by_contra hc
    push Not at hc
    have hR := h080 a1 a2 a0 t 4 a3 (bx b1) (bx b2) (bx b0) ty e4 (bx b3)
    have hT := h081 a1 a2 a0 t 4 a3 (bx b1) (bx b2) (bx b0) ty e4 (bx b3)
    simp only [Ineq.unit6, Ineq.deltaL_x, Ineq.deltaL_x4, Ineq.ups234_x] at hR hT
    have R0 : 0 < Ineq.cayleyR6u a1 a2 a0 t 4 a3 := by
      rcases hR with h | h | h <;> linarith
    have T0 : 0 < 2 * (3.01 * 3.01) * Ineq.ups_x a2 a0 t + Ineq.cayleytr6u a1 a2 a0 t 4 a3 := by
      rcases hT with h | h | h <;> linarith
    have U0 : 0 < Ineq.ups_x a2 a0 t := by
      have h := q4_ups_pos n2.1 n2.2 n0.1 n0.2 (by rw [dist_comm]; linarith) (by rw [dist_comm]; linarith)
      rwa [qy'] at h
    have hq := q4_cayley p2 p1 p0 p3 q21 q10 q23 q03
    rw [qy'] at hq
    have hX' : 3.01 * 3.01 ≤ ‖p1 - p3‖ ^ 2 := by
      rw [sqd rfl, sq]
      exact mul_self_le_mul_self (by norm_num) hX
    linarith [mul_nonneg U0.le (sq_nonneg (‖p1 - p3‖ ^ 2 - 3.01 * 3.01)),
      mul_nonneg T0.le (sub_nonneg.2 hX')]
  have hΔ0 : 0 < Ineq.delta_x a1 a2 a0 t 4 4 := by linarith
  -- (c) `τ(S₁) > τ_d(S₁)` (entries `2314572187`, `7796879304`)
  have hτd : Ineq.taud_x' a1 a2 a0 t 4 4 < tauTri ⟨a1, a2, a0, t, 4, 4⟩ := by
    rcases le_or_gt 80 (Ineq.delta_x a1 a2 a0 t 4 4) with h80 | h80
    · have e := h030 a1 a2 a0 t 4 4 b1 b2 b0 ty' e4 e4
      simp only [Ineq.unit6] at e
      rcases e with e | e
      · simp only [tauTri]
        linarith
      · linarith
    · have e := h185 a1 a2 a0 t 4 4 b1 b2 b0 ty' e4 e4
      simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3] at e
      rcases e with e | e | e
      · linarith
      · linarith
      · have hpos1 : 0 < a1 := by linarith [b1.1]
        have hpos2 : 0 < a2 := by linarith [b2.1]
        have hpos0 : 0 < a0 := by linarith [b0.1]
        have hout := outer_tau_eq hpos1 hpos2 hpos0 hΔ0 s1 s2 s3
        have hs : 0 < √(Ineq.delta_x a1 a2 a0 t 4 4) := Real.sqrt_pos.mpr hΔ0
        have hmu : Ineq.mu_y (√a1) (√a2) (√a0) < Ineq.tau_residual_x a1 a2 a0 t 4 4 := by
          unfold Ineq.mu_y
          linarith
        have hm := mul_lt_mul_of_pos_left hmu hs
        simp only [tauTri]
        rw [hout]
        unfold Ineq.taud_x'
        rw [q4_flat]
        linarith
  -- `τ_d(S₁) > -0.028` (entry `4680581274 1x`)
  have hτd2 : -0.028 < Ineq.taud_x' a1 a2 a0 t 4 4 := by
    have e := h078 a1 a2 a0 t 4 4 (bx b1) (bx b2) (bx b0) ty e4 e4
    simp only [Ineq.unit6] at e
    rcases e with e | e <;> linarith
  -- `τ(S₂) > 0.541` (entry `4680581274 2x`)
  have hS2 : 0.541 < tauTri ⟨a3, a0, a2, t, 3.01 * 3.01, 4⟩ := by
    have e := h079 a3 a0 a2 t (3.01 * 3.01) 4 (bx b3) (bx b0) (bx b2) ty ⟨le_rfl, le_rfl⟩ e4
    simp only [Ineq.unit6] at e
    simp only [tauTri]
    linarith
  linarith

/-- **Lemma `4T3`**: the claim `Q4T3` (the edge `v 0 v 1` of length `3.01`, the other edges `2`, both diagonals
`> 3.01`), with the constant `0.513` of the text. -/
theorem q4_T3' (h083 : Ineq.Entry0083) (h080 : Ineq.Entry0080) (h081 : Ineq.Entry0081)
    (h078 : Ineq.Entry0078) (h079 : Ineq.Entry0079) (h030 : Ineq.Entry0030) (h185 : Ineq.Entry0185)
    (h820 : Ineq.Entry0820) (h821 : Ineq.Entry0821) (h822 : Ineq.Entry0822) {v : ℕ → R3} (hc : ConvPoly v 4)
    (hn : ∀ n, 2 ≤ ‖v n‖ ∧ ‖v n‖ ≤ 2 * h0) (e01 : dist (v 0) (v 1) = 3.01) (e12 : dist (v 1) (v 2) = 2)
    (e23 : dist (v 2) (v 3) = 2) (e30 : dist (v 3) (v 0) = 2) (d02 : 3.01 < dist (v 0) (v 2))
    (d13 : 3.01 < dist (v 1) (v 3)) : 0.513 < tauP v 4 := by
  rcases le_total (dist (v 0) (v 2)) (dist (v 1) (v 3)) with h | h
  · -- the text's `p0, p1, p2, p3` are `v 2, v 3, v 0, v 1`
    have := q4_T3_core h083 h080 h081 h078 h079 h030 h185 h820 h821 h822 (hn 2) (hn 3) (hn 0) (hn 1) e23
      e30 e01 e12 (by rw [dist_comm]; exact d02.le)
      (by rw [dist_comm]; exact d13.le) (by rw [dist_comm (v 2), dist_comm (v 3)]; exact h)
    rw [q4_split hc, ← tauTri_swap (v 1) (v 0) (v 2)]
    linarith
  · -- the text's `p0, p1, p2, p3` are `v 3, v 2, v 1, v 0`
    have := q4_T3_core h083 h080 h081 h078 h079 h030 h185 h820 h821 h822 (hn 3) (hn 2) (hn 1) (hn 0)
      (by rw [dist_comm]; exact e23) (by rw [dist_comm]; exact e12) (by rw [dist_comm]; exact e01)
      (by rw [dist_comm]; exact e30) (by rw [dist_comm]; exact d13.le) (by rw [dist_comm]; exact d02.le)
      (by rw [dist_comm (v 3), dist_comm (v 2)]; exact h)
    have hs := q4_split (hc.shift 1)
    rw [tauP_shift hc 1] at hs
    have y0 : v (0 + 1) = v 1 := rfl
    have y1 : v (1 + 1) = v 2 := rfl
    have y2 : v (2 + 1) = v 3 := rfl
    have y3 : v (3 + 1) = v 0 := hc.x_k
    simp only [y0, y1, y2, y3] at hs
    rw [hs, ← tauTri_swap (v 0) (v 1) (v 3)]
    linarith

theorem q4_T3 (h083 : Ineq.Entry0083) (h080 : Ineq.Entry0080) (h081 : Ineq.Entry0081)
    (h078 : Ineq.Entry0078) (h079 : Ineq.Entry0079) (h030 : Ineq.Entry0030) (h185 : Ineq.Entry0185)
    (h820 : Ineq.Entry0820) (h821 : Ineq.Entry0821) (h822 : Ineq.Entry0822) : Q4T3 := by
  intro v hc hn e01 e12 e23 e30 d02 d13
  have := q4_T3' h083 h080 h081 h078 h079 h030 h185 h820 h821 h822 hc hn e01 e12 e23 e30 d02 d13
  linarith

end Kepler

#print axioms Kepler.q4_T3
