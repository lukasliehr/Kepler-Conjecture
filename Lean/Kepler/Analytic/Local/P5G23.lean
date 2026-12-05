import Kepler.Analytic.Local.P5GBase

/-!
# `P5NGeo23`: the distinguished edge `v 2 v 3` (Section 7, two non-adjacent straight vertices)

With the edges `v 0 v 1`, `v 1 v 2`, `v 3 v 4`, `v 4 v 0` of length `2` the angle at `v 1` between the planes
`(v 1, v 4)` and `(v 1, v 3)` is at most `90°`, i.e. `W = r1² g34 - g41 g13 ≥ 0`:

* `g34 ≥ r3 r4 / 2` (the edge `v 3 v 4` of length `2`);
* `-r4 r1 / 2 ≤ g41 ≤ 0`: the straight vertex `v 0` has two edges of length `2`, so `∠(v 4, v 1) ∈ [90°, 120°]`
  (`p5r_double`, `p5g_arc` with `κ = 1/2`);
* `g13 ≥ -r1 r3` (Cauchy-Schwarz).

Then `r1² g02 = g01 g12 + α δ W ≥ g01 g12` and `|v 0 - v 2|² ≤ r0² + r2² - (r0² + r1² - 4)(r1² + r2² - 4)/(2 r1²)
≤ 7.7 < 9.0601` (`p5g_fin`); the edge `v 2 v 3` is not used.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

set_option maxHeartbeats 1000000 in
/-- **`P5NGeo23` in Gram form.** -/
theorem p5g_core23 {r0 r1 r2 r3 r4 g40 g01 g41 g12 g13 g34 g02 α β γ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ)
    (n0 : 2 ≤ r0 ∧ r0 ≤ 2.52) (n1 : 2 ≤ r1 ∧ r1 ≤ 2.52) (n2 : 2 ≤ r2 ∧ r2 ≤ 2.52) (n3 : 2 ≤ r3 ∧ r3 ≤ 2.52)
    (n4 : 2 ≤ r4 ∧ r4 ≤ 2.52)
    (E40 : g40 = α * r4 ^ 2 + β * g41) (E01 : g01 = α * g41 + β * r1 ^ 2) (E00 : r0 ^ 2 = α * g40 + β * g01)
    (E12 : g12 = γ * r1 ^ 2 + δ * g13)
    (E02 : g02 = α * γ * g41 + α * δ * g34 + β * γ * r1 ^ 2 + β * δ * g13)
    (D40 : 2 ^ 2 = r4 ^ 2 - 2 * g40 + r0 ^ 2) (D01 : 2 ^ 2 = r0 ^ 2 - 2 * g01 + r1 ^ 2)
    (D12 : 2 ^ 2 = r1 ^ 2 - 2 * g12 + r2 ^ 2) (D34 : 2 ^ 2 = r3 ^ 2 - 2 * g34 + r4 ^ 2)
    (CS41 : g41 ^ 2 ≤ r4 ^ 2 * r1 ^ 2) (CS13 : -(r1 * r3) ≤ g13)
    (D02 : 9.0601 < r0 ^ 2 - 2 * g02 + r2 ^ 2) : False := by
  have hr0 : 0 < r0 := by linarith [n0.1]
  have hr1 : 0 < r1 := by linarith [n1.1]
  have hr3 : 0 < r3 := by linarith [n3.1]
  have hr4 : 0 < r4 := by linarith [n4.1]
  have C40 : |g40| ≤ 0.6851 * (r4 * r0) :=
    abs_le.mpr ⟨p5r_cos_lo n4.1 n0.1 (by linarith), p5r_cos_hi n4 n0 (by linarith)⟩
  have C01 : |g01| ≤ 0.6851 * (r0 * r1) :=
    abs_le.mpr ⟨p5r_cos_lo n0.1 n1.1 (by linarith), p5r_cos_hi n0 n1 (by linarith)⟩
  -- `∠(v 4, v 1) ∈ [90°, 120°]`
  have h41 := (p5r_double hα hβ hr4 hr0 hr1 E40 E01 E00 C40 C01).1
  have q40 : 2 * 2 ≤ r4 * r0 := mul_le_mul n4.1 n0.1 (by norm_num) (by linarith)
  have q01 : 2 * 2 ≤ r0 * r1 := mul_le_mul n0.1 n1.1 (by norm_num) (by linarith)
  have q34 : 2 * 2 ≤ r3 * r4 := mul_le_mul n3.1 n4.1 (by norm_num) (by linarith)
  have K40 : 1 / 2 * (r4 * r0) ≤ g40 := by nlinarith [sq_nonneg (r4 - r0)]
  have K01 : 1 / 2 * (r0 * r1) ≤ g01 := by nlinarith [sq_nonneg (r0 - r1)]
  have A41 := p5g_arc hr4 hr0 hr1 (κ := 1 / 2) (by norm_num) (by norm_num) E40 E01 E00 K40 K01 CS41
  norm_num at A41
  -- `W ≥ 0`
  have hW : 0 ≤ r1 ^ 2 * g34 - g41 * g13 := by
    have g34lo : r3 * r4 / 2 ≤ g34 := by nlinarith [sq_nonneg (r3 - r4)]
    have t1 : (-g41) * (-g13) ≤ (-g41) * (r1 * r3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by nlinarith [mul_pos hr4 hr1])
    have t2 : (-g41) * (r1 * r3) ≤ (r4 * r1 / 2) * (r1 * r3) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have t3 : r1 ^ 2 * (r3 * r4 / 2) ≤ r1 ^ 2 * g34 := mul_le_mul_of_nonneg_left g34lo (by positivity)
    nlinarith
  have hid : r1 ^ 2 * g02 = g01 * g12 + α * δ * (r1 ^ 2 * g34 - g41 * g13) := by
    rw [E02, E01, E12]; ring
  exact p5g_fin hα hδ n0 n1 n2 hW hid D01 D12 D02

set_option maxHeartbeats 1000000 in
/-- **`P5NGeo23`**: with the distinguished edge `v 2 v 3` and the other four edges of length `2`, the diagonal
`v 0 v 2` is shorter than `3.01`. -/
theorem p5g_23 : P5NGeo23 := by
  intro m v α β γ δ h e01 e12 e34 e40 d02 _ _
  obtain ⟨E40, E01, E00, E12, -, -, E02⟩ := p5g_lin h
  have hh : (2 : ℝ) * h0 = 2.52 := by rw [show h0 = 1.26 from rfl]; norm_num
  have n : ∀ i, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2.52 := fun i => ⟨(h.nrm i).1, by linarith [(h.nrm i).2]⟩
  have D40 := p5r_dsq (v 4) (v 0)
  rw [e40] at D40
  have D01 := p5r_dsq (v 0) (v 1)
  rw [e01] at D01
  have D12 := p5r_dsq (v 1) (v 2)
  rw [e12] at D12
  have D34 := p5r_dsq (v 3) (v 4)
  rw [e34, real_inner_comm (v 4) (v 3)] at D34
  have CS41 : ⟪v 4, v 1⟫ ^ 2 ≤ ‖v 4‖ ^ 2 * ‖v 1‖ ^ 2 := by
    have := real_inner_mul_inner_self_le (v 4) (v 1)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    nlinarith
  have CS13 : -(‖v 1‖ * ‖v 3‖) ≤ ⟪v 1, v 3⟫ := by
    have := abs_real_inner_le_norm (v 1) (v 3)
    linarith [neg_abs_le ⟪v 1, v 3⟫]
  exact p5g_core23 h.hα h.hβ h.hδ (n 0) (n 1) (n 2) (n 3) (n 4) E40 E01 E00 E12 E02 D40 D01 D12 D34 CS41 CS13
    (p5g_dlt d02)

end Kepler

#print axioms Kepler.p5g_23
