import Kepler.Analytic.Local.P5NGeo
import Kepler.Analytic.Local.P5R1B

/-!
# `P5NGeo23`, `P5NGeo01`: Gram-form lemmas (Section 7, two non-adjacent straight vertices)

In the normal form `P5TN` (`v 0 = α v 4 + β v 1`, `v 2 = γ v 1 + δ v 3`) we write `r i = |v i|` and `g ij = ⟨v i, v j⟩`.
Projecting along `v 1` (`perp_{v 1} v 0 = α perp_{v 1} v 4`, `perp_{v 1} v 2 = δ perp_{v 1} v 3`):

  `r1² g02 = g01 g12 + α δ W`,  `W = r1² g34 - g41 g13 = r1² ⟨perp_{v 1} v 4, perp_{v 1} v 3⟩`.

* `p5g_arc`: at a straight vertex `v 0 = α v 4 + β v 1` with `g40 ≥ κ r4 r0`, `g01 ≥ κ r0 r1` (`0 ≤ κ ≤ 1`):
  `g41 ≥ (2κ² - 1) r4 r1` (the two half-angles are at most `arccos κ`; Gram argument as in `p5r_double`);
* `p5g_csW`: the Cauchy-Schwarz inequality in the plane `perp v 1`: `r4² W² ≥ D41² (r1² g34² - r4² g13²)`, where
  `D41² = r4² r1² - g41²` (`D41 = r4 r1 sin ∠(v 4, v 1)`);
* `p5g_poly23`, `p5g_poly01`: the two final polynomial inequalities (explicit certificates).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

set_option maxHeartbeats 1000000 in
/-- **The angle at a straight vertex is at most twice `arccos κ`** (Gram form): `v 0 = α v 4 + β v 1` with
`g40 ≥ κ r4 r0`, `g01 ≥ κ r0 r1` gives `g41 ≥ (2κ² - 1) r4 r1`. -/
theorem p5g_arc {r4 r0 r1 g40 g01 g41 α β κ : ℝ} (hr4 : 0 < r4) (hr0 : 0 < r0) (hr1 : 0 < r1) (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1)
    (E40 : g40 = α * r4 ^ 2 + β * g41) (E01 : g01 = α * g41 + β * r1 ^ 2) (E00 : r0 ^ 2 = α * g40 + β * g01)
    (C40 : κ * (r4 * r0) ≤ g40) (C01 : κ * (r0 * r1) ≤ g01) (CS : g41 ^ 2 ≤ r4 ^ 2 * r1 ^ 2) :
    (2 * κ ^ 2 - 1) * (r4 * r1) ≤ g41 := by
  have k1 : r4 ^ 2 * r0 ^ 2 - g40 ^ 2 = β ^ 2 * (r4 ^ 2 * r1 ^ 2 - g41 ^ 2) := by
    rw [E00, E40, E01]; ring
  have k2 : r0 ^ 2 * r1 ^ 2 - g01 ^ 2 = α ^ 2 * (r4 ^ 2 * r1 ^ 2 - g41 ^ 2) := by
    rw [E00, E40, E01]; ring
  have k3 : g40 * g01 - r0 ^ 2 * g41 = α * β * (r4 ^ 2 * r1 ^ 2 - g41 ^ 2) := by
    rw [E00, E40, E01]; ring
  have hΔ : 0 ≤ r4 ^ 2 * r1 ^ 2 - g41 ^ 2 := by linarith
  have hk0 : 0 ≤ 1 - κ ^ 2 := by nlinarith
  have a40 : 0 ≤ κ * (r4 * r0) := by positivity
  have a01 : 0 ≤ κ * (r0 * r1) := by positivity
  have s40 : r4 ^ 2 * r0 ^ 2 - g40 ^ 2 ≤ (1 - κ ^ 2) * (r4 ^ 2 * r0 ^ 2) := by
    have := mul_le_mul C40 C40 a40 (le_trans a40 C40)
    nlinarith
  have s01 : r0 ^ 2 * r1 ^ 2 - g01 ^ 2 ≤ (1 - κ ^ 2) * (r0 ^ 2 * r1 ^ 2) := by
    have := mul_le_mul C01 C01 a01 (le_trans a01 C01)
    nlinarith
  have hab : α * β * (r4 ^ 2 * r1 ^ 2 - g41 ^ 2) ≤ (1 - κ ^ 2) * (r4 * r0 ^ 2 * r1) := by
    apply p5r_sqle (mul_nonneg hk0 (by positivity))
    have e1 : (α * β * (r4 ^ 2 * r1 ^ 2 - g41 ^ 2)) ^ 2 =
        (α ^ 2 * (r4 ^ 2 * r1 ^ 2 - g41 ^ 2)) * (β ^ 2 * (r4 ^ 2 * r1 ^ 2 - g41 ^ 2)) := by ring
    have e2 : ((1 - κ ^ 2) * (r4 * r0 ^ 2 * r1)) ^ 2 =
        ((1 - κ ^ 2) * (r0 ^ 2 * r1 ^ 2)) * ((1 - κ ^ 2) * (r4 ^ 2 * r0 ^ 2)) := by ring
    rw [e1, e2, ← k1, ← k2]
    exact mul_le_mul s01 s40 (by rw [k1]; exact mul_nonneg (sq_nonneg β) hΔ)
      (mul_nonneg hk0 (by positivity))
  have hgg : κ * (r4 * r0) * (κ * (r0 * r1)) ≤ g40 * g01 := mul_le_mul C40 C01 a01 (le_trans a40 C40)
  have key : r0 ^ 2 * ((2 * κ ^ 2 - 1) * (r4 * r1)) ≤ r0 ^ 2 * g41 := by linarith
  exact le_of_mul_le_mul_left key (by positivity)

/-- **Cauchy-Schwarz in the plane `perp v 1`**: with `D41² = r4² r1² - g41²` and `W = r1² g34 - g41 g13`,
`r4² W² ≥ D41² (r1² g34² - r4² g13²)` (the identity
`(g41² + D41²)(g13² D41² + W²) - D41² (g41 g13 + W)² = (g41 W - D41² g13)²`). -/
theorem p5g_csW {r1 r4 g41 g13 g34 W D41 : ℝ} (hr1 : 0 < r1) (hD : D41 ^ 2 = r4 ^ 2 * r1 ^ 2 - g41 ^ 2)
    (hW : W = r1 ^ 2 * g34 - g41 * g13) :
    D41 ^ 2 * (r1 ^ 2 * g34 ^ 2 - r4 ^ 2 * g13 ^ 2) ≤ r4 ^ 2 * W ^ 2 := by
  have e : r1 ^ 2 * (r4 ^ 2 * W ^ 2 - D41 ^ 2 * (r1 ^ 2 * g34 ^ 2 - r4 ^ 2 * g13 ^ 2)) =
      (g41 * W - D41 ^ 2 * g13) ^ 2 := by
    have h1 : r4 ^ 2 * r1 ^ 2 = g41 ^ 2 + D41 ^ 2 := by linarith
    have h2 : r1 ^ 2 * g34 = g41 * g13 + W := by linarith
    have e1 : r1 ^ 2 * (r4 ^ 2 * W ^ 2 - D41 ^ 2 * (r1 ^ 2 * g34 ^ 2 - r4 ^ 2 * g13 ^ 2)) =
        (r4 ^ 2 * r1 ^ 2) * (g13 ^ 2 * D41 ^ 2 + W ^ 2) - D41 ^ 2 * (r1 ^ 2 * g34) ^ 2 := by ring
    rw [e1, h1, h2]
    ring
  have h0 : 0 ≤ r1 ^ 2 * (r4 ^ 2 * W ^ 2 - D41 ^ 2 * (r1 ^ 2 * g34 ^ 2 - r4 ^ 2 * g13 ^ 2)) := by
    rw [e]; positivity
  have h3 : 0 ≤ r4 ^ 2 * W ^ 2 - D41 ^ 2 * (r1 ^ 2 * g34 ^ 2 - r4 ^ 2 * g13 ^ 2) := by
    by_contra hc
    push Not at hc
    have := mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < r1 ^ 2) hc
    linarith
  linarith

/-- **The final inequality when `W ≥ 0`** (`x, y, z = r0², r1², r2²`, edges `v 0 v 1`, `v 1 v 2` of length `2`):
`y (x + z) - (x + y - 4)(y + z - 4)/2 < 9.0601 y`. -/
theorem p5g_poly23 {x y z : ℝ} (hx : 4 ≤ x ∧ x ≤ 6.3504) (hy : 4 ≤ y ∧ y ≤ 6.3504) (hz : 4 ≤ z ∧ z ≤ 6.3504) :
    y * (x + z) - (x + y - 4) * (y + z - 4) / 2 < 9.0601 * y := by
  have t1 := mul_nonneg (sub_nonneg.2 hy.1) (sub_nonneg.2 hx.2)
  have t2 := mul_nonneg (sub_nonneg.2 hy.1) (sub_nonneg.2 hz.2)
  have t3 := mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hz.1)
  have t4 := sq_nonneg (y - 4)
  nlinarith

/-- **The final inequality for `|v 0| = 2`** (`r1, r2 ∈ [2, 2.52]`):
`2 r1² (r2² - 5.0601) < (r1² - 5.0601)(r1² + r2² - 4) + 0.8208 r1² r2 (r2² - 4)` (minimum `2.16`). -/
theorem p5g_poly01 {r1 r2 : ℝ} (n1 : 2 ≤ r1 ∧ r1 ≤ 2.52) (n2 : 2 ≤ r2 ∧ r2 ≤ 2.52) :
    2 * r1 ^ 2 * (r2 ^ 2 - 5.0601) <
      (r1 ^ 2 - 5.0601) * (r1 ^ 2 + r2 ^ 2 - 4) + 0.8208 * (r1 ^ 2 * r2 * (r2 ^ 2 - 4)) := by
  have hs : 0 ≤ r1 ^ 2 - 4 := by nlinarith
  have ht : 0 ≤ r2 ^ 2 - 4 := by nlinarith
  have ht' : r2 ^ 2 ≤ 6.3504 := by nlinarith
  have hx : 0 ≤ r2 - 2 := by linarith
  have hb : 0 ≤ r2 * (r2 ^ 2 - 4) := mul_nonneg (by linarith) ht
  have p1 : 0 ≤ (r1 ^ 2 - 4) * (r1 ^ 2 + 5.0601 - r2 ^ 2 + 0.8208 * (r2 * (r2 ^ 2 - 4))) :=
    mul_nonneg hs (by nlinarith)
  have p2 := sq_nonneg (r2 - 2 - 0.4688)
  have p3 : 0 ≤ (r2 - 2) ^ 3 := pow_nonneg hx 3
  -- `P = p1 + 10.6391 (r2 - 2.4688)² + 3.2832 (r2 - 2)³ + 1.9014 + 0.00042 r2`
  have e : (r1 ^ 2 - 5.0601) * (r1 ^ 2 + r2 ^ 2 - 4) + 0.8208 * (r1 ^ 2 * r2 * (r2 ^ 2 - 4)) -
      2 * r1 ^ 2 * (r2 ^ 2 - 5.0601) =
      (r1 ^ 2 - 4) * (r1 ^ 2 + 5.0601 - r2 ^ 2 + 0.8208 * (r2 * (r2 ^ 2 - 4))) +
        10.6391 * (r2 - 2 - 0.4688) ^ 2 + 3.2832 * (r2 - 2) ^ 3 + 7427219041 / 3906250000 + 1313 / 3125000 * r2 := by
    ring
  nlinarith

/-- **The linear relations of the normal form** in Gram form (`v 0 = α v 4 + β v 1`, `v 2 = γ v 1 + δ v 3`). -/
theorem p5g_lin {m : ℕ} {v : ℕ → R3} {α β γ δ : ℝ} (h : P5TN m v α β γ δ) :
    ⟪v 4, v 0⟫ = α * ‖v 4‖ ^ 2 + β * ⟪v 4, v 1⟫ ∧ ⟪v 0, v 1⟫ = α * ⟪v 4, v 1⟫ + β * ‖v 1‖ ^ 2 ∧
    ‖v 0‖ ^ 2 = α * ⟪v 4, v 0⟫ + β * ⟪v 0, v 1⟫ ∧ ⟪v 1, v 2⟫ = γ * ‖v 1‖ ^ 2 + δ * ⟪v 1, v 3⟫ ∧
    ⟪v 2, v 3⟫ = γ * ⟪v 1, v 3⟫ + δ * ‖v 3‖ ^ 2 ∧ ‖v 2‖ ^ 2 = γ * ⟪v 1, v 2⟫ + δ * ⟪v 2, v 3⟫ ∧
    ⟪v 0, v 2⟫ = α * γ * ⟪v 4, v 1⟫ + α * δ * ⟪v 4, v 3⟫ + β * γ * ‖v 1‖ ^ 2 + β * δ * ⟪v 1, v 3⟫ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.s0, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  · rw [h.s0, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  · have e : ⟪v 0, v 0⟫ = ⟪α • v 4 + β • v 1, v 0⟫ := by rw [← h.s0]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (v 0) (v 1),
      real_inner_self_eq_norm_sq] at e
    exact e
  · rw [h.s2, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  · rw [h.s2, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  · have e : ⟪v 2, v 2⟫ = ⟪γ • v 1 + δ • v 3, v 2⟫ := by rw [← h.s2]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (v 2) (v 3),
      real_inner_self_eq_norm_sq] at e
    exact e
  · rw [h.s0, h.s2]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring

/-- `d ≤ dist x y` with `d = 3.01` in Gram form. -/
theorem p5g_dlt {x y : R3} (h : 3.01 < dist x y) : 9.0601 < ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := by
  rw [← p5r_dsq]
  nlinarith

/-- **The final step when `W ≥ 0`**: `r1² g02 = g01 g12 + α δ W` with `W ≥ 0` and the edges `v 0 v 1`, `v 1 v 2` of
length `2` give `|v 0 - v 2| ≤ 3.01`. -/
theorem p5g_fin {r0 r1 r2 g01 g12 g02 α δ W : ℝ} (hα : 0 < α) (hδ : 0 < δ) (n0 : 2 ≤ r0 ∧ r0 ≤ 2.52)
    (n1 : 2 ≤ r1 ∧ r1 ≤ 2.52) (n2 : 2 ≤ r2 ∧ r2 ≤ 2.52) (hW : 0 ≤ W)
    (hid : r1 ^ 2 * g02 = g01 * g12 + α * δ * W) (D01 : 2 ^ 2 = r0 ^ 2 - 2 * g01 + r1 ^ 2)
    (D12 : 2 ^ 2 = r1 ^ 2 - 2 * g12 + r2 ^ 2) (D02 : 9.0601 < r0 ^ 2 - 2 * g02 + r2 ^ 2) : False := by
  have hge : g01 * g12 ≤ r1 ^ 2 * g02 := by
    rw [hid]; nlinarith [mul_nonneg (mul_pos hα hδ).le hW]
  have hg01 : g01 = (r0 ^ 2 + r1 ^ 2 - 4) / 2 := by linarith
  have hg12 : g12 = (r1 ^ 2 + r2 ^ 2 - 4) / 2 := by linarith
  rw [hg01, hg12] at hge
  have P := p5g_poly23 (x := r0 ^ 2) (y := r1 ^ 2) (z := r2 ^ 2) ⟨by nlinarith, by nlinarith⟩
    ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
  have hD := mul_lt_mul_of_pos_left D02 (pow_pos (by linarith [n1.1] : (0 : ℝ) < r1) 2)
  nlinarith

end Kepler
