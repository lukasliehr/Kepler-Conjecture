import Kepler.Analytic.Local.P5TwoA

/-!
# `P5NGeoD02`: the diagonal `v 0 v 2` is at most the edge `v 3 v 4` (Section 7)

Two straight vertices `v 0 = α v 4 + β v 1`, `v 2 = γ v 1 + δ v 3` (coefficients `> 0`), norms in `[2, 2.52]`, the
four edges at `v 0`, `v 2` of length `2` and the diagonals `v 2 v 4`, `v 0 v 3` at least `3.01` give
`|v 0 - v 2| ≤ |v 3 - v 4|` (**`p5i_pts`**, and **`p5i_d02`** for the normal form `P5TN`). Equality holds at all norms
`2`: then `v 0 = v 4 + v 1`, `v 2 = v 1 + v 3`, so `v 0 - v 2 = v 4 - v 3`. The proof is exact.

With the squared norms `A2, B2, C2, P, Q` of `v 4, v 1, v 3, v 0, v 2`:

* `p5i_side`: at a straight vertex, `|v 0 - α v 4| = |β v 1|` and `|v 0 - β v 1| = |α v 4|` give
  `β² B2 = P - α (P + A2 - 4) + α² A2` and `α² A2 = P - β (P + B2 - 4) + β² B2`; these force `α ≤ 1` and
  `β B2 ≥ 3` (`4 A2 (β² B2 - 9/4)` is a square plus a quadratic `≥ 4.12` on the box);
* `η = (v 4 - v 3) - (v 0 - v 2) = (γ - β) v 1 + (1 - α) v 4 - (1 - δ) v 3`, so
  `|v 3 - v 4|² - |v 0 - v 2|² = 2 ⟨v 0 - v 2, η⟩ + |η|² ≥ (γ - β)(P - Q) + (1 - α) X + (1 - δ) Y` with
  `X = 2 ⟨v 0 - v 2, v 4⟩ ≥ P - Q + 5.0601` and `Y = -2 ⟨v 0 - v 2, v 3⟩ ≥ Q - P + 5.0601` (the diagonals);
* `p5i_core`: with `W = B2 (β + γ) ≥ 6`, the difference of the relations for `γ² B2` and `β² B2` is
  `W (γ - β) = (4 + α A2 - P)(1 - α) - (4 + δ C2 - Q)(1 - δ)`, hence
  `W ((γ - β)(P - Q) + (1 - α) X + (1 - δ) Y) = (1 - α) [W (P - Q + 5.0601) + (P - Q)(4 + α A2 - P)] +
  (1 - δ) [mirror] + (terms ≥ 0)`, and the brackets are `≥ 0` (`p5i_br`, minimum `1.33`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- `X ≤ Y` from `X² ≤ Y²` and `Y ≥ 0`. -/
theorem p5i_sqle {X Y : ℝ} (hY : 0 ≤ Y) (h : X ^ 2 ≤ Y ^ 2) : X ≤ Y := by
  nlinarith

theorem p5i_dsq (x y : R3) : dist x y ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := by
  rw [dist_eq_norm, norm_sub_sq_real]

set_option maxHeartbeats 1000000 in
/-- **One straight vertex** `v 0 = α v 4 + β v 1` with both edges `2` (`A2 = |v 4|²`, `B2 = |v 1|²`, `P = |v 0|²` in
`[4, 6.3504]`): `α ≤ 1` and `β B2 ≥ 3`. -/
theorem p5i_side {A2 B2 P α β : ℝ} (hA : 4 ≤ A2 ∧ A2 ≤ 6.3504) (hB : 4 ≤ B2 ∧ B2 ≤ 6.3504)
    (hP : 4 ≤ P ∧ P ≤ 6.3504) (hβ : 0 < β)
    (L1 : β ^ 2 * B2 = P - α * (P + A2 - 4) + α ^ 2 * A2)
    (L2 : α ^ 2 * A2 = P - β * (P + B2 - 4) + β ^ 2 * B2) :
    α ≤ 1 ∧ 3 ≤ β * B2 := by
  -- `4 A2 (β² B2 - 9/4) = (2 A2 α + 4 - P - A2)² + F` with `F ≥ 4.12` on the box
  have hF : 0 ≤ 4 * A2 * P - (P + A2 - 4) ^ 2 - 9 * A2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hA.1) (sub_nonneg.mpr hA.2),
      mul_nonneg (sub_nonneg.mpr hP.1) (sub_nonneg.mpr hP.2), mul_nonneg (sub_nonneg.mpr hA.1) (sub_nonneg.mpr hP.1)]
  have hk : 4 * A2 * (β ^ 2 * B2 - 9 / 4) =
      (2 * A2 * α + 4 - P - A2) ^ 2 + (4 * A2 * P - (P + A2 - 4) ^ 2 - 9 * A2) := by
    rw [L1]; ring
  have hb : 9 / 4 ≤ β ^ 2 * B2 := by
    have h1 : 0 ≤ 4 * A2 * (β ^ 2 * B2 - 9 / 4) := by rw [hk]; exact add_nonneg (sq_nonneg _) hF
    by_contra hc
    push Not at hc
    have h2 : 0 < 4 * A2 * (9 / 4 - β ^ 2 * B2) := mul_pos (by linarith [hA.1]) (by linarith)
    linarith
  have hbB : 3 ≤ β * B2 := by
    have h1 : 0 < β * B2 := mul_pos hβ (by linarith [hB.1])
    have h2 : 9 ≤ (β * B2) ^ 2 := by
      have e : (β * B2) ^ 2 = (β ^ 2 * B2) * B2 := by ring
      rw [e]; nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hB.1)]
    nlinarith
  refine ⟨?_, hbB⟩
  -- `α > 1` forces `β < 1` (the sum of the relations), then `β² B2 > 4` and `α² A2 < 4`
  by_contra hc
  push Not at hc
  have hlin : α * (P + A2 - 4) + β * (P + B2 - 4) = 2 * P := by linear_combination L1 + L2
  have hβ1 : β < 1 := by
    by_contra hb1
    push Not at hb1
    nlinarith [mul_nonneg (sub_nonneg.mpr hb1) (show 0 ≤ P + B2 - 4 by linarith [hB.1, hP.1]),
      mul_pos (sub_pos.mpr hc) (show 0 < P + A2 - 4 by linarith [hA.1, hP.1])]
  have hb4 : 4 < β ^ 2 * B2 := by
    have e : β ^ 2 * B2 - 4 = (α - 1) * (A2 * α + 4 - P) := by rw [L1]; ring
    have h1 : 0 < A2 * α + 4 - P := by
      nlinarith [mul_pos (sub_pos.mpr hc) (show 0 < A2 by linarith [hA.1])]
    nlinarith [mul_pos (sub_pos.mpr hc) h1]
  have hbB4 : 4 < β * B2 := by
    have h1 : 0 < β * B2 := mul_pos hβ (by linarith [hB.1])
    have h2 : 16 < (β * B2) ^ 2 := by
      have e : (β * B2) ^ 2 = (β ^ 2 * B2) * B2 := by ring
      rw [e]; nlinarith [mul_nonneg (sub_pos.mpr hb4).le (sub_nonneg.mpr hB.1)]
    nlinarith
  have ha4 : α ^ 2 * A2 < 4 := by
    have e : α ^ 2 * A2 - 4 = (β - 1) * (B2 * β + 4 - P) := by rw [L2]; ring
    have h1 : 0 < B2 * β + 4 - P := by nlinarith [hbB4, hP.2]
    nlinarith [mul_pos (sub_pos.mpr hβ1) h1]
  have h1 : 0 < (α - 1) * (α + 1) := mul_pos (sub_pos.mpr hc) (by linarith)
  nlinarith [mul_nonneg h1.le (sub_nonneg.mpr hA.1)]

/-- **The bracket**: `W (P - Q + 5.0601) + (P - Q)(4 + α A2 - P) ≥ 0` for `W ≥ 6`, `P, Q ∈ [4, 6.3504]`,
`α ∈ [0, 1]`, `A2 ∈ [0, 6.3504]` (minimum `1.33` at `P = 4`, `Q = 6.3504`). -/
theorem p5i_br {W P Q A2 α : ℝ} (hW : 6 ≤ W) (hP : 4 ≤ P ∧ P ≤ 6.3504) (hQ : 4 ≤ Q ∧ Q ≤ 6.3504)
    (hA : 0 ≤ A2 ∧ A2 ≤ 6.3504) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    0 ≤ W * (P - Q + 5.0601) + (P - Q) * (4 + α * A2 - P) := by
  have h1 : 0 ≤ α * A2 := mul_nonneg hα hA.1
  have h2 : α * A2 ≤ 6.3504 := by nlinarith [mul_nonneg (sub_nonneg.mpr hα1) hA.1]
  nlinarith [mul_nonneg (sub_nonneg.mpr hW) (show (0 : ℝ) ≤ P - 1.2903 by linarith [hP.1]),
    mul_nonneg (sub_nonneg.mpr hQ.2) (show 0 ≤ W + 4 + α * A2 - P by linarith [hP.2]),
    mul_nonneg (sub_nonneg.mpr hP.2) (show 0 ≤ 6.3504 - α * A2 by linarith),
    mul_nonneg (sub_nonneg.mpr hP.1) (sub_nonneg.mpr hP.2)]

set_option maxHeartbeats 1000000 in
/-- **The scalar core**: from the relations at the two straight vertices (`p5i_side`) and the diagonal bounds
`X ≥ P - Q + 5.0601`, `Y ≥ Q - P + 5.0601`: `(γ - β)(P - Q) + (1 - α) X + (1 - δ) Y ≥ 0`. -/
theorem p5i_core {A2 B2 C2 P Q α β γ δ X Y : ℝ} (hA : 4 ≤ A2 ∧ A2 ≤ 6.3504) (hB : 4 ≤ B2 ∧ B2 ≤ 6.3504)
    (hC : 4 ≤ C2 ∧ C2 ≤ 6.3504) (hP : 4 ≤ P ∧ P ≤ 6.3504) (hQ : 4 ≤ Q ∧ Q ≤ 6.3504)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (L1 : β ^ 2 * B2 = P - α * (P + A2 - 4) + α ^ 2 * A2)
    (L2 : α ^ 2 * A2 = P - β * (P + B2 - 4) + β ^ 2 * B2)
    (R1 : γ ^ 2 * B2 = Q - δ * (Q + C2 - 4) + δ ^ 2 * C2)
    (R2 : δ ^ 2 * C2 = Q - γ * (Q + B2 - 4) + γ ^ 2 * B2)
    (hX : P - Q + 5.0601 ≤ X) (hY : Q - P + 5.0601 ≤ Y) :
    0 ≤ (γ - β) * (P - Q) + (1 - α) * X + (1 - δ) * Y := by
  obtain ⟨hα1, hβB⟩ := p5i_side hA hB hP hβ L1 L2
  obtain ⟨hδ1, hγB⟩ := p5i_side hC hB hQ hγ R1 R2
  have hW : 6 ≤ B2 * (β + γ) := by nlinarith
  have hF4 : B2 * (β + γ) * (γ - β) = (4 + α * A2 - P) * (1 - α) - (4 + δ * C2 - Q) * (1 - δ) := by
    linear_combination R1 - L1
  have bs := p5i_br (A2 := A2) hW hP hQ ⟨by linarith [hA.1], hA.2⟩ hα.le hα1
  have bt := p5i_br (A2 := C2) hW hQ hP ⟨by linarith [hC.1], hC.2⟩ hδ.le hδ1
  have key : B2 * (β + γ) * ((γ - β) * (P - Q) + (1 - α) * X + (1 - δ) * Y) =
      (1 - α) * (B2 * (β + γ) * (P - Q + 5.0601) + (P - Q) * (4 + α * A2 - P)) +
      (1 - δ) * (B2 * (β + γ) * (Q - P + 5.0601) + (Q - P) * (4 + δ * C2 - Q)) +
      B2 * (β + γ) * ((1 - α) * (X - (P - Q + 5.0601)) + (1 - δ) * (Y - (Q - P + 5.0601))) := by
    linear_combination (P - Q) * hF4
  have hs : 0 ≤ 1 - α := by linarith
  have ht : 0 ≤ 1 - δ := by linarith
  have hpos : 0 ≤ B2 * (β + γ) * ((γ - β) * (P - Q) + (1 - α) * X + (1 - δ) * Y) := by
    rw [key]
    have k1 := mul_nonneg hs bs
    have k2 := mul_nonneg ht bt
    have k3 : 0 ≤ B2 * (β + γ) * ((1 - α) * (X - (P - Q + 5.0601)) + (1 - δ) * (Y - (Q - P + 5.0601))) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg hs (by linarith)) (mul_nonneg ht (by linarith)))
    linarith
  by_contra hc
  push Not at hc
  have := mul_neg_of_pos_of_neg (show 0 < B2 * (β + γ) by linarith) hc
  linarith

set_option maxHeartbeats 1000000 in
/-- **`|v 0 - v 2| ≤ |v 3 - v 4|`, point version**: `x0 = α x4 + β x1`, `x2 = γ x1 + δ x3` (coefficients `> 0`),
the five norms in `[2, 2.52]`, `|x0 - x1| = |x4 - x0| = |x1 - x2| = |x2 - x3| = 2`, `|x2 - x4|, |x0 - x3| ≥ 3.01`. -/
theorem p5i_pts {x0 x1 x2 x3 x4 : R3} {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hs0 : x0 = α • x4 + β • x1) (hs2 : x2 = γ • x1 + δ • x3)
    (n0 : 2 ≤ ‖x0‖ ∧ ‖x0‖ ≤ 2.52) (n1 : 2 ≤ ‖x1‖ ∧ ‖x1‖ ≤ 2.52) (n2 : 2 ≤ ‖x2‖ ∧ ‖x2‖ ≤ 2.52)
    (n3 : 2 ≤ ‖x3‖ ∧ ‖x3‖ ≤ 2.52) (n4 : 2 ≤ ‖x4‖ ∧ ‖x4‖ ≤ 2.52)
    (e01 : dist x0 x1 = 2) (e40 : dist x4 x0 = 2) (e12 : dist x1 x2 = 2) (e23 : dist x2 x3 = 2)
    (d24 : 3.01 ≤ dist x2 x4) (d03 : 3.01 ≤ dist x0 x3) : dist x0 x2 ≤ dist x3 x4 := by
  have hsq : ∀ x : R3, 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2.52 → 4 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ 6.3504 := fun x hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.1, hx.2]⟩
  -- the edges and the diagonals as inner products
  have E01 : ‖x0‖ ^ 2 - 2 * ⟪x0, x1⟫ + ‖x1‖ ^ 2 = 4 := by rw [← p5i_dsq x0 x1, e01]; norm_num
  have E04 : ‖x0‖ ^ 2 - 2 * ⟪x0, x4⟫ + ‖x4‖ ^ 2 = 4 := by rw [← p5i_dsq x0 x4, dist_comm, e40]; norm_num
  have E21 : ‖x2‖ ^ 2 - 2 * ⟪x2, x1⟫ + ‖x1‖ ^ 2 = 4 := by rw [← p5i_dsq x2 x1, dist_comm, e12]; norm_num
  have E23 : ‖x2‖ ^ 2 - 2 * ⟪x2, x3⟫ + ‖x3‖ ^ 2 = 4 := by rw [← p5i_dsq x2 x3, e23]; norm_num
  have D24 : 9.0601 ≤ ‖x2‖ ^ 2 - 2 * ⟪x2, x4⟫ + ‖x4‖ ^ 2 := by
    rw [← p5i_dsq x2 x4]; nlinarith [d24]
  have D03 : 9.0601 ≤ ‖x0‖ ^ 2 - 2 * ⟪x0, x3⟫ + ‖x3‖ ^ 2 := by
    rw [← p5i_dsq x0 x3]; nlinarith [d03]
  -- the relations at the straight vertices
  have L1 : β ^ 2 * ‖x1‖ ^ 2 = ‖x0‖ ^ 2 - α * (‖x0‖ ^ 2 + ‖x4‖ ^ 2 - 4) + α ^ 2 * ‖x4‖ ^ 2 := by
    have e : ‖x0 - α • x4‖ ^ 2 = ‖β • x1‖ ^ 2 := by
      rw [show x0 - α • x4 = β • x1 by rw [hs0]; abel]
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_right, Real.norm_of_nonneg hα.le,
      Real.norm_of_nonneg hβ.le] at e
    linear_combination α * E04 - e
  have L2 : α ^ 2 * ‖x4‖ ^ 2 = ‖x0‖ ^ 2 - β * (‖x0‖ ^ 2 + ‖x1‖ ^ 2 - 4) + β ^ 2 * ‖x1‖ ^ 2 := by
    have e : ‖x0 - β • x1‖ ^ 2 = ‖α • x4‖ ^ 2 := by
      rw [show x0 - β • x1 = α • x4 by rw [hs0]; abel]
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_right, Real.norm_of_nonneg hα.le,
      Real.norm_of_nonneg hβ.le] at e
    linear_combination β * E01 - e
  have R1 : γ ^ 2 * ‖x1‖ ^ 2 = ‖x2‖ ^ 2 - δ * (‖x2‖ ^ 2 + ‖x3‖ ^ 2 - 4) + δ ^ 2 * ‖x3‖ ^ 2 := by
    have e : ‖x2 - δ • x3‖ ^ 2 = ‖γ • x1‖ ^ 2 := by
      rw [show x2 - δ • x3 = γ • x1 by rw [hs2]; abel]
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_right, Real.norm_of_nonneg hγ.le,
      Real.norm_of_nonneg hδ.le] at e
    linear_combination δ * E23 - e
  have R2 : δ ^ 2 * ‖x3‖ ^ 2 = ‖x2‖ ^ 2 - γ * (‖x2‖ ^ 2 + ‖x1‖ ^ 2 - 4) + γ ^ 2 * ‖x1‖ ^ 2 := by
    have e : ‖x2 - γ • x1‖ ^ 2 = ‖δ • x3‖ ^ 2 := by
      rw [show x2 - γ • x1 = δ • x3 by rw [hs2]; abel]
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_right, Real.norm_of_nonneg hγ.le,
      Real.norm_of_nonneg hδ.le] at e
    linear_combination γ * E21 - e
  -- the scalar core
  have hX : ‖x0‖ ^ 2 - ‖x2‖ ^ 2 + 5.0601 ≤ 2 * (⟪x0, x4⟫ - ⟪x2, x4⟫) := by linarith
  have hY : ‖x2‖ ^ 2 - ‖x0‖ ^ 2 + 5.0601 ≤ 2 * (⟪x2, x3⟫ - ⟪x0, x3⟫) := by linarith
  have hcore := p5i_core (hsq x4 n4) (hsq x1 n1) (hsq x3 n3) (hsq x0 n0) (hsq x2 n2) hα hβ hγ hδ L1 L2 R1 R2
    hX hY
  have hPQ : ‖x0‖ ^ 2 - ‖x2‖ ^ 2 = 2 * (⟪x0, x1⟫ - ⟪x2, x1⟫) := by linarith
  rw [hPQ] at hcore
  -- `|v 4 - v 3|² = |v 0 - v 2|² + 2 ⟨v 0 - v 2, η⟩ + |η|²`
  have hsplit : x4 - x3 = (x0 - x2) + ((γ - β) • x1 + (1 - α) • x4 - (1 - δ) • x3) := by
    rw [hs0, hs2]; module
  have hD : ‖x4 - x3‖ ^ 2 = ‖x0 - x2‖ ^ 2 + 2 * ⟪x0 - x2, (γ - β) • x1 + (1 - α) • x4 - (1 - δ) • x3⟫ +
      ‖(γ - β) • x1 + (1 - α) • x4 - (1 - δ) • x3‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real]
  have hI : ⟪x0 - x2, (γ - β) • x1 + (1 - α) • x4 - (1 - δ) • x3⟫ =
      (γ - β) * (⟪x0, x1⟫ - ⟪x2, x1⟫) + (1 - α) * (⟪x0, x4⟫ - ⟪x2, x4⟫) -
        (1 - δ) * (⟪x0, x3⟫ - ⟪x2, x3⟫) := by
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, inner_sub_left]
    ring
  have hge : ‖x0 - x2‖ ^ 2 ≤ ‖x4 - x3‖ ^ 2 := by
    rw [hD, hI]
    nlinarith [sq_nonneg ‖(γ - β) • x1 + (1 - α) • x4 - (1 - δ) • x3‖]
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev x3 x4]
  exact p5i_sqle (norm_nonneg _) hge

/-- **`P5NGeoD02`** for the normal form `P5TN`: the four edges at the straight vertices of length `2` give
`|v 0 - v 2| ≤ |v 3 - v 4|` (only the norms, the coefficients `> 0` and the diagonals `v 2 v 4`, `v 0 v 3` are used). -/
theorem p5i_d02 {m : ℕ} {v : ℕ → R3} {α β γ δ : ℝ} (h : P5TN m v α β γ δ)
    (e01 : dist (v 0) (v 1) = 2) (e40 : dist (v 4) (v 0) = 2) (e12 : dist (v 1) (v 2) = 2)
    (e23 : dist (v 2) (v 3) = 2) : dist (v 0) (v 2) ≤ dist (v 3) (v 4) := by
  have hh : (2 : ℝ) * h0 = 2.52 := by rw [show h0 = 1.26 from rfl]; norm_num
  have nrm : ∀ n, 2 ≤ ‖v n‖ ∧ ‖v n‖ ≤ 2.52 := fun n => ⟨(h.nrm n).1, by linarith [(h.nrm n).2]⟩
  exact p5i_pts h.hα h.hβ h.hγ h.hδ h.s0 h.s2 (nrm 0) (nrm 1) (nrm 2) (nrm 3) (nrm 4) e01 e40 e12 e23 h.d24
    h.d03

end Kepler

#print axioms Kepler.p5i_pts
#print axioms Kepler.p5i_d02
