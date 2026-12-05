import Kepler.Analytic.Local.P5GBase

/-!
# `P5NGeo01'`: the distinguished edge `v 0 v 1`, with `|v 0| = 2` or `|v 0 - v 1| = 2` (Section 7)

The edges `v 1 v 2`, `v 2 v 3`, `v 3 v 4`, `v 4 v 0` have length `2`. The minimizer supplies
`|v 0| = 2 ∨ |v 0 - v 1| = 2`; under this extra hypothesis the diagonal `v 0 v 2` alone is short. (Numerically
`max |v 0 - v 2| = 2.783` even without it, at all norms `2` and `|v 0 - v 1| = 3.01`.)

* `p5g_core01b` (`|v 0 - v 1| = 2`, all edges `2`): as in `P5NGeo23` with the roles of `v 0`, `v 2` exchanged, the
  angle at `v 1` is at most `90°` (`g41 ≤ 0` from `p5r_double` at `v 0`, `g13 ≥ -r1 r3 / 2` from `p5g_arc` at `v 2`),
  and `p5g_fin` applies.
* `p5g_core01a` (`|v 0| = 2`): the angle `φ` at `v 1` satisfies `cos φ ≥ √(1/4 - Q²)` with
  `Q = 1 - r2²/8 ≥ -cos ∠(v 1, v 3)` (`p5g_arc` at `v 2` with `κ = r2/4`), by Cauchy-Schwarz in the plane `perp v 1`
  (`p5g_csW`); `√(1/4 - Q²) ≥ 0.19 (r2² - 4)`. Then
  `r1² g02 ≥ g01 g12 + σb σc · 0.19 (r2² - 4)` with `σb = α D41 = √(r0² r1² - g01²) ≥ 1.5 r1`,
  `σc = δ D13 = √(r1² r2² - g12²) ≥ 0.72 r1 r2`, `g01 ≥ (r1² - 5.0601)/2`, and `p5g_poly01` concludes.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- **The distinguished edge `v 0 v 1`, with `|v 0| = 2` or `|v 0 - v 1| = 2`**: the other four edges of length `2`
and all diagonals `> 3.01` are impossible. -/
def P5NGeo01' : Prop :=
  ∀ (m : ℕ) (v : ℕ → R3) (α β γ δ : ℝ), P5TN m v α β γ δ → (‖v 0‖ = 2 ∨ dist (v 0) (v 1) = 2) →
    dist (v 1) (v 2) = 2 → dist (v 2) (v 3) = 2 → dist (v 3) (v 4) = 2 → dist (v 4) (v 0) = 2 →
    3.01 < dist (v 0) (v 2) → 3.01 < dist (v 0) (v 3) → 3.01 < dist (v 2) (v 4) → False

set_option maxHeartbeats 1000000 in
/-- **All edges of length `2`**, in Gram form. -/
theorem p5g_core01b {r0 r1 r2 r3 r4 g40 g01 g41 g12 g13 g23 g34 g02 α β γ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (_hγ : 0 < γ) (hδ : 0 < δ)
    (n0 : 2 ≤ r0 ∧ r0 ≤ 2.52) (n1 : 2 ≤ r1 ∧ r1 ≤ 2.52) (n2 : 2 ≤ r2 ∧ r2 ≤ 2.52) (n3 : 2 ≤ r3 ∧ r3 ≤ 2.52)
    (n4 : 2 ≤ r4 ∧ r4 ≤ 2.52)
    (E40 : g40 = α * r4 ^ 2 + β * g41) (E01 : g01 = α * g41 + β * r1 ^ 2) (E00 : r0 ^ 2 = α * g40 + β * g01)
    (E12 : g12 = γ * r1 ^ 2 + δ * g13) (E23 : g23 = γ * g13 + δ * r3 ^ 2) (E22 : r2 ^ 2 = γ * g12 + δ * g23)
    (E02 : g02 = α * γ * g41 + α * δ * g34 + β * γ * r1 ^ 2 + β * δ * g13)
    (D40 : 2 ^ 2 = r4 ^ 2 - 2 * g40 + r0 ^ 2) (D01 : 2 ^ 2 = r0 ^ 2 - 2 * g01 + r1 ^ 2)
    (D12 : 2 ^ 2 = r1 ^ 2 - 2 * g12 + r2 ^ 2) (D23 : 2 ^ 2 = r2 ^ 2 - 2 * g23 + r3 ^ 2)
    (D34 : 2 ^ 2 = r3 ^ 2 - 2 * g34 + r4 ^ 2)
    (CS41 : g41 ^ 2 ≤ r4 ^ 2 * r1 ^ 2) (CS13 : g13 ^ 2 ≤ r1 ^ 2 * r3 ^ 2)
    (D02 : 9.0601 < r0 ^ 2 - 2 * g02 + r2 ^ 2) : False := by
  have hr0 : 0 < r0 := by linarith [n0.1]
  have hr1 : 0 < r1 := by linarith [n1.1]
  have hr2 : 0 < r2 := by linarith [n2.1]
  have hr3 : 0 < r3 := by linarith [n3.1]
  have hr4 : 0 < r4 := by linarith [n4.1]
  have C40 : |g40| ≤ 0.6851 * (r4 * r0) :=
    abs_le.mpr ⟨p5r_cos_lo n4.1 n0.1 (by linarith), p5r_cos_hi n4 n0 (by linarith)⟩
  have C01 : |g01| ≤ 0.6851 * (r0 * r1) :=
    abs_le.mpr ⟨p5r_cos_lo n0.1 n1.1 (by linarith), p5r_cos_hi n0 n1 (by linarith)⟩
  have h41 := (p5r_double hα hβ hr4 hr0 hr1 E40 E01 E00 C40 C01).1
  have q12 : 2 * 2 ≤ r1 * r2 := mul_le_mul n1.1 n2.1 (by norm_num) (by linarith)
  have q23 : 2 * 2 ≤ r2 * r3 := mul_le_mul n2.1 n3.1 (by norm_num) (by linarith)
  have q34 : 2 * 2 ≤ r3 * r4 := mul_le_mul n3.1 n4.1 (by norm_num) (by linarith)
  have K12 : 1 / 2 * (r1 * r2) ≤ g12 := by nlinarith [sq_nonneg (r1 - r2)]
  have K23 : 1 / 2 * (r2 * r3) ≤ g23 := by nlinarith [sq_nonneg (r2 - r3)]
  have A13 := p5g_arc hr1 hr2 hr3 (κ := 1 / 2) (by norm_num) (by norm_num) E12 E23 E22 K12 K23 CS13
  norm_num at A13
  have h41b : -g41 ≤ r4 * r1 := by nlinarith [mul_pos hr4 hr1]
  have hW : 0 ≤ r1 ^ 2 * g34 - g41 * g13 := by
    have g34lo : r3 * r4 / 2 ≤ g34 := by nlinarith [sq_nonneg (r3 - r4)]
    have t1 : (-g13) * (-g41) ≤ (r1 * r3 / 2) * (r4 * r1) :=
      mul_le_mul (by linarith) h41b (by nlinarith [mul_pos hr4 hr1]) (by positivity)
    have t2 : r1 ^ 2 * (r3 * r4 / 2) ≤ r1 ^ 2 * g34 := mul_le_mul_of_nonneg_left g34lo (by positivity)
    nlinarith
  have hid : r1 ^ 2 * g02 = g01 * g12 + α * δ * (r1 ^ 2 * g34 - g41 * g13) := by
    rw [E02, E01, E12]; ring
  exact p5g_fin hα hδ n0 n1 n2 hW hid D01 D12 D02

set_option maxHeartbeats 1000000 in
/-- **`|v 0| = 2`**, in Gram form. -/
theorem p5g_core01a {r0 r1 r2 r3 r4 g40 g01 g41 g12 g13 g23 g34 g02 α β γ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (h02 : r0 = 2)
    (n1 : 2 ≤ r1 ∧ r1 ≤ 2.52) (n2 : 2 ≤ r2 ∧ r2 ≤ 2.52) (n3 : 2 ≤ r3 ∧ r3 ≤ 2.52) (n4 : 2 ≤ r4 ∧ r4 ≤ 2.52)
    (E40 : g40 = α * r4 ^ 2 + β * g41) (E01 : g01 = α * g41 + β * r1 ^ 2) (E00 : r0 ^ 2 = α * g40 + β * g01)
    (E12 : g12 = γ * r1 ^ 2 + δ * g13) (E23 : g23 = γ * g13 + δ * r3 ^ 2) (E22 : r2 ^ 2 = γ * g12 + δ * g23)
    (E02 : g02 = α * γ * g41 + α * δ * g34 + β * γ * r1 ^ 2 + β * δ * g13)
    (D40 : 2 ^ 2 = r4 ^ 2 - 2 * g40 + r0 ^ 2) (D01a : 4 ≤ r0 ^ 2 - 2 * g01 + r1 ^ 2)
    (D01b : r0 ^ 2 - 2 * g01 + r1 ^ 2 ≤ 9.0601)
    (D12 : 2 ^ 2 = r1 ^ 2 - 2 * g12 + r2 ^ 2) (D23 : 2 ^ 2 = r2 ^ 2 - 2 * g23 + r3 ^ 2)
    (D34 : 2 ^ 2 = r3 ^ 2 - 2 * g34 + r4 ^ 2)
    (CS41 : g41 ^ 2 ≤ r4 ^ 2 * r1 ^ 2) (CS13 : g13 ^ 2 ≤ r1 ^ 2 * r3 ^ 2)
    (D02 : 9.0601 < r0 ^ 2 - 2 * g02 + r2 ^ 2) : False := by
  have n0 : 2 ≤ r0 ∧ r0 ≤ 2.52 := by rw [h02]; norm_num
  have hr00 : r0 ^ 2 = 4 := by rw [h02]; norm_num
  have n1a := n1.1
  have n1b := n1.2
  have n2a := n2.1
  have n2b := n2.2
  have n3a := n3.1
  have n4a := n4.1
  have hr0 : 0 < r0 := by linarith [n0.1]
  have hr1 : 0 < r1 := by linarith [n1.1]
  have hr2 : 0 < r2 := by linarith [n2.1]
  have hr3 : 0 < r3 := by linarith [n3.1]
  have hr4 : 0 < r4 := by linarith [n4.1]
  have C40 : |g40| ≤ 0.6851 * (r4 * r0) :=
    abs_le.mpr ⟨p5r_cos_lo n4.1 n0.1 (by linarith), p5r_cos_hi n4 n0 (by linarith)⟩
  have C01 : |g01| ≤ 0.6851 * (r0 * r1) :=
    abs_le.mpr ⟨p5r_cos_lo n0.1 n1.1 (by linarith), p5r_cos_hi n0 n1 (by linarith)⟩
  have C12 : |g12| ≤ 0.6851 * (r1 * r2) :=
    abs_le.mpr ⟨p5r_cos_lo n1.1 n2.1 (by linarith), p5r_cos_hi n1 n2 (by linarith)⟩
  have C23 : |g23| ≤ 0.6851 * (r2 * r3) :=
    abs_le.mpr ⟨p5r_cos_lo n2.1 n3.1 (by linarith), p5r_cos_hi n2 n3 (by linarith)⟩
  -- the angles at the straight vertices exceed `90°`
  have h41 := (p5r_double hα hβ hr4 hr0 hr1 E40 E01 E00 C40 C01).1
  have h13 := (p5r_double hγ hδ hr1 hr2 hr3 E12 E23 E22 C12 C23).1
  -- `∠(v 1, v 3) ≤ 2 arccos (r2 / 4)`: `-g13 ≤ (1 - r2²/8) r1 r3`
  have ht4 : 4 ≤ r2 ^ 2 := by nlinarith [n2.1]
  have ht6 : r2 ^ 2 ≤ 6.3504 := by nlinarith [n2.1, n2.2]
  have K12 : r2 / 4 * (r1 * r2) ≤ g12 := by
    linarith [mul_nonneg (sub_nonneg.2 n1a) (show 0 ≤ 2 * r1 + 4 - r2 ^ 2 by linarith)]
  have K23 : r2 / 4 * (r2 * r3) ≤ g23 := by
    linarith [mul_nonneg (sub_nonneg.2 n3a) (show 0 ≤ 2 * r3 + 4 - r2 ^ 2 by linarith)]
  have A13 := p5g_arc hr1 hr2 hr3 (κ := r2 / 4) (by positivity) (by linarith [n2.2]) E12 E23 E22 K12 K23 CS13
  have hQ : -g13 ≤ (1 - r2 ^ 2 / 8) * (r1 * r3) := by linarith [A13]
  have hQ0 : 0 ≤ 1 - r2 ^ 2 / 8 := by linarith
  have hQ2 : 1 - r2 ^ 2 / 8 ≤ 1 / 2 := by linarith
  have q34 : 2 * 2 ≤ r3 * r4 := mul_le_mul n3.1 n4.1 (by norm_num) (by linarith)
  have g34lo : r3 * r4 / 2 ≤ g34 := by linarith [sq_nonneg (r3 - r4)]
  have h41b : -g41 ≤ r4 * r1 := p5r_sqle (by positivity) (by linarith [CS41])
  have hg41 : 0 ≤ -g41 := by linarith [mul_pos hr4 hr1]
  have hg13 : 0 ≤ -g13 := by linarith [mul_pos hr1 hr3]
  -- `W = r1² g34 - g41 g13 ≥ 0`
  have hW0 : 0 ≤ r1 ^ 2 * g34 - g41 * g13 := by
    have t1 : (-g13) * (-g41) ≤ ((1 - r2 ^ 2 / 8) * (r1 * r3)) * (r4 * r1) :=
      mul_le_mul hQ h41b hg41 (mul_nonneg hQ0 (by positivity))
    have t2 : r1 ^ 2 * (r3 * r4 / 2) ≤ r1 ^ 2 * g34 := mul_le_mul_of_nonneg_left g34lo (by positivity)
    have t3 : (1 - r2 ^ 2 / 8) * (r1 * r3) * (r4 * r1) ≤ 1 / 2 * (r1 * r3) * (r4 * r1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ2 (by positivity)) (by positivity)
    linarith
  -- the sines `D41 = r4 r1 sin ∠(v 4, v 1)`, `D13 = r1 r3 sin ∠(v 1, v 3)`
  obtain ⟨D41, hD41, hD41sq⟩ : ∃ D : ℝ, 0 ≤ D ∧ D ^ 2 = r4 ^ 2 * r1 ^ 2 - g41 ^ 2 :=
    ⟨Real.sqrt _, Real.sqrt_nonneg _, Real.sq_sqrt (by linarith)⟩
  obtain ⟨D13, hD13, hD13sq⟩ : ∃ D : ℝ, 0 ≤ D ∧ D ^ 2 = r1 ^ 2 * r3 ^ 2 - g13 ^ 2 :=
    ⟨Real.sqrt _, Real.sqrt_nonneg _, Real.sq_sqrt (by linarith)⟩
  have hD13le : D13 ≤ r1 * r3 := p5r_sqle (by positivity) (by rw [hD13sq]; linarith [sq_nonneg g13])
  -- Cauchy-Schwarz in the plane `perp v 1`: `W ≥ D41 r1 r3 · 0.19 (r2² - 4)`
  have hcs := p5g_csW hr1 hD41sq (rfl : r1 ^ 2 * g34 - g41 * g13 = r1 ^ 2 * g34 - g41 * g13)
  have hmu : (r1 * r3 * r4 * (0.19 * (r2 ^ 2 - 4))) ^ 2 ≤ r1 ^ 2 * g34 ^ 2 - r4 ^ 2 * g13 ^ 2 := by
    have a1 : (r3 * r4 / 2) ^ 2 ≤ g34 ^ 2 := pow_le_pow_left₀ (by positivity) g34lo 2
    have a2 : g13 ^ 2 ≤ ((1 - r2 ^ 2 / 8) * (r1 * r3)) ^ 2 := by
      have := pow_le_pow_left₀ hg13 hQ 2
      rwa [neg_sq] at this
    have a3 : (0.19 * (r2 ^ 2 - 4)) ^ 2 ≤ 1 / 4 - (1 - r2 ^ 2 / 8) ^ 2 := by
      linarith [mul_nonneg (show 0 ≤ r2 ^ 2 - 4 by linarith)
        (show 0 ≤ (12 - r2 ^ 2) / 64 - 0.0361 * (r2 ^ 2 - 4) by linarith)]
    have b1 := mul_le_mul_of_nonneg_left a1 (sq_nonneg r1)
    have b2 := mul_le_mul_of_nonneg_left a2 (sq_nonneg r4)
    have b3 := mul_le_mul_of_nonneg_left a3 (by positivity : (0 : ℝ) ≤ r1 ^ 2 * r3 ^ 2 * r4 ^ 2)
    linarith
  have hWlo : D41 * (r1 * r3 * (0.19 * (r2 ^ 2 - 4))) ≤ r1 ^ 2 * g34 - g41 * g13 := by
    apply p5r_sqle hW0
    have h1 : D41 ^ 2 * (r1 * r3 * r4 * (0.19 * (r2 ^ 2 - 4))) ^ 2 ≤ r4 ^ 2 * (r1 ^ 2 * g34 - g41 * g13) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left hmu (sq_nonneg D41)) hcs
    have h2 : r4 ^ 2 * (D41 * (r1 * r3 * (0.19 * (r2 ^ 2 - 4)))) ^ 2 ≤ r4 ^ 2 * (r1 ^ 2 * g34 - g41 * g13) ^ 2 := by
      have e : r4 ^ 2 * (D41 * (r1 * r3 * (0.19 * (r2 ^ 2 - 4)))) ^ 2 =
          D41 ^ 2 * (r1 * r3 * r4 * (0.19 * (r2 ^ 2 - 4))) ^ 2 := by ring
      rw [e]; exact h1
    exact le_of_mul_le_mul_left h2 (by positivity)
  -- `σb = α D41`, `σc = δ D13`
  have hσb2 : (α * D41) ^ 2 = r0 ^ 2 * r1 ^ 2 - g01 ^ 2 := by
    rw [mul_pow, hD41sq, E00, E40, E01]; ring
  have hσc2 : (δ * D13) ^ 2 = r1 ^ 2 * r2 ^ 2 - g12 ^ 2 := by
    rw [mul_pow, hD13sq, E22, E12, E23]; ring
  have hμ0 : 0 ≤ 0.19 * (r2 ^ 2 - 4) := by linarith
  have hkey : (α * D41) * (δ * D13) * (0.19 * (r2 ^ 2 - 4)) ≤ α * δ * (r1 ^ 2 * g34 - g41 * g13) := by
    have t1 : α * δ * (D41 * (r1 * r3 * (0.19 * (r2 ^ 2 - 4)))) ≤ α * δ * (r1 ^ 2 * g34 - g41 * g13) :=
      mul_le_mul_of_nonneg_left hWlo (by positivity)
    have t2 : α * δ * D41 * (0.19 * (r2 ^ 2 - 4)) * D13 ≤ α * δ * D41 * (0.19 * (r2 ^ 2 - 4)) * (r1 * r3) :=
      mul_le_mul_of_nonneg_left hD13le (mul_nonneg (by positivity) hμ0)
    linarith
  have hid : r1 ^ 2 * g02 = g01 * g12 + α * δ * (r1 ^ 2 * g34 - g41 * g13) := by
    rw [E02, E01, E12]; ring
  -- `σb ≥ 1.5 r1`, `σc ≥ 0.72 r1 r2`, `g01 ≥ (r1² - 5.0601)/2`
  have hg01a : g01 ≤ r1 ^ 2 / 2 := by linarith
  have hg01b : (r1 ^ 2 - 5.0601) / 2 ≤ g01 := by linarith
  have hσb : 1.5 * r1 ≤ α * D41 := by
    apply p5r_sqle (by positivity)
    rw [hσb2, hr00]
    linarith [mul_nonneg (show 0 ≤ 1.26 * r1 - g01 by linarith [mul_nonneg hr1.le (sub_nonneg.2 n1b)])
      (show 0 ≤ g01 + 1.26 * r1 by linarith [sq_nonneg (r1 - 2)]), sq_nonneg r1]
  have g12pos : 0 ≤ g12 := by linarith [sq_nonneg (r1 - 2)]
  have hσc : 0.72 * (r1 * r2) ≤ δ * D13 := by
    apply p5r_sqle (by positivity)
    rw [hσc2]
    have g12hi : g12 ≤ 0.6851 * (r1 * r2) := (abs_le.mp C12).2
    linarith [mul_nonneg (sub_nonneg.2 g12hi) (show 0 ≤ g12 + 0.6851 * (r1 * r2) by positivity),
      sq_nonneg (r1 * r2)]
  -- the final inequality
  have p1 : (1.5 * r1) * (0.72 * (r1 * r2)) ≤ (α * D41) * (δ * D13) :=
    mul_le_mul hσb hσc (by positivity) (by positivity)
  have p2 := mul_le_mul_of_nonneg_right p1 hμ0
  have p3 : (r1 ^ 2 - 5.0601) / 2 * g12 ≤ g01 * g12 := mul_le_mul_of_nonneg_right hg01b g12pos
  have hg12 : g12 = (r1 ^ 2 + r2 ^ 2 - 4) / 2 := by linarith
  have e3 : (r1 ^ 2 - 5.0601) / 2 * g12 = (r1 ^ 2 - 5.0601) / 2 * ((r1 ^ 2 + r2 ^ 2 - 4) / 2) := by rw [hg12]
  have hD := mul_lt_mul_of_pos_left D02 (pow_pos hr1 2)
  rw [hr00] at hD
  have P := p5g_poly01 n1 n2
  linarith

set_option maxHeartbeats 1000000 in
/-- **`P5NGeo01'`**: with the distinguished edge `v 0 v 1`, the other four edges of length `2` and
`|v 0| = 2 ∨ |v 0 - v 1| = 2`, the diagonal `v 0 v 2` is shorter than `3.01`. -/
theorem p5g_01' : P5NGeo01' := by
  intro m v α β γ δ h hor e12 e23 e34 e40 d02 _ _
  obtain ⟨E40, E01, E00, E12, E23, E22, E02⟩ := p5g_lin h
  have hh : (2 : ℝ) * h0 = 2.52 := by rw [show h0 = 1.26 from rfl]; norm_num
  have n : ∀ i, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2.52 := fun i => ⟨(h.nrm i).1, by linarith [(h.nrm i).2]⟩
  have D40 := p5r_dsq (v 4) (v 0)
  rw [e40] at D40
  have D12 := p5r_dsq (v 1) (v 2)
  rw [e12] at D12
  have D23 := p5r_dsq (v 2) (v 3)
  rw [e23] at D23
  have D34 := p5r_dsq (v 3) (v 4)
  rw [e34, real_inner_comm (v 4) (v 3)] at D34
  have CS41 : ⟪v 4, v 1⟫ ^ 2 ≤ ‖v 4‖ ^ 2 * ‖v 1‖ ^ 2 := by
    have := real_inner_mul_inner_self_le (v 4) (v 1)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    nlinarith
  have CS13 : ⟪v 1, v 3⟫ ^ 2 ≤ ‖v 1‖ ^ 2 * ‖v 3‖ ^ 2 := by
    have := real_inner_mul_inner_self_le (v 1) (v 3)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    nlinarith
  rcases hor with h0n | e01
  · have e01 : 2 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 3.01 := h.edge 0
    have D01a := p5r_dge (by norm_num) e01.1 (by norm_num : (2 : ℝ) ^ 2 = 4)
    have D01b := p5r_dle e01.2 (by norm_num : (3.01 : ℝ) ^ 2 = 9.0601)
    exact p5g_core01a h.hα h.hβ h.hγ h.hδ h0n (n 1) (n 2) (n 3) (n 4) E40 E01 E00 E12 E23 E22 E02 D40
      (by linarith) (by linarith) D12 D23 D34 CS41 CS13 (p5g_dlt d02)
  · have D01 := p5r_dsq (v 0) (v 1)
    rw [e01] at D01
    exact p5g_core01b h.hα h.hβ h.hγ h.hδ (n 0) (n 1) (n 2) (n 3) (n 4) E40 E01 E00 E12 E23 E22 E02 D40 D01 D12
      D23 D34 CS41 CS13 (p5g_dlt d02)

end Kepler

#print axioms Kepler.p5g_01'
