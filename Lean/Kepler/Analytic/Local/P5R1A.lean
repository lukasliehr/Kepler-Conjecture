import Kepler.Analytic.Local.P5TwoC

/-!
# `P5TwoR1`: the real inequalities (Section 7, two adjacent straight vertices)

The claim `P5TwoR1` (`Local/P5TwoC.lean`) concerns `v 0 = α v 4 + β v 1`, `v 1 = γ v 0 + δ v 2` with `βγ ≤ 1`:
then `(1 - βγ) v 1 = αγ v 4 + δ v 2`, the points `v 4, v 0, v 1, v 2` lie on an arc of at most a half turn of a plane
through `0`, and `v 3` cannot reach `v 4` and `v 2` while staying `3.01` away from `v 1`. With `t = |v 3|²` and the
unit vectors `v̂ i`: `⟨v 3, v̂ 4⟩ ≥ (t - 5.0601)/4` (`|v 3 - v 4| ≤ 3.01`, the bound at `|v 4| = 2`),
`⟨v 3, v̂ 2⟩ ≥ (t - 2.3504)/4` (`|v 2 - v 3| ≤ 2.52`), `⟨v 3, v̂ 1⟩ ≤ (t - 2.7097)/5.04` (`|v 1 - v 3| ≥ 3.01`, the
bound at `|v 1| = 2.52`), and `v̂ 1 = a v̂ 4 + b v̂ 2` with `a, b > 0`.

* `p5r_trig4`, `p5r_trig`, `p5r_trigS`: the trigonometric inequality
  `sin B (L₄ - U cos A) + sin A (L₂ - U cos B) > 0` (`L₄ = (t - 5.0601)/4`, `L₂ = (t - 2.3504)/4`,
  `U = 25 (t - 2.7097)/126`) for `cos A ≤ -0.06` (`A = ∠(v 4, v 1) ≥ 2θₑ`), `cos B ∈ [0.2, 0.6851]`
  (`B = ∠(v 1, v 2)`), `sin(A + B) > 0`. It increases with `t`. At `t = 4`: write `(cos A, sin A)` in the basis of
  the rational point `P₀ = (-309, 5300)/5309` of the unit circle (angle `93.34° < 2θₑ = 93.52°`) and
  `P₁ = (-cos B, sin B)` (angle `π - B`), with coefficients `Λ, M ≥ 0` and `Λ + M ≥ D = det(P₀, P₁)` (`p5r_lam`);
  the expression is concave along the arc, and at `P₀` it is minimal for `cos B = 0.6851` (margin `0.055` at
  `A = 2θₑ`, `B = θₑ`).
* `p5r_double`: the angle at a straight vertex `v 0 = α v 4 + β v 1` between two edges `≥ 2` is at least `2θₑ`:
  `⟨v 4, v 1⟩ ≤ (2 · 0.6851² - 1) |v 4| |v 1| < -0.06 |v 4| |v 1|` (and `v 4`, `v 1` are independent).
* `p5r_cos_hi`, `p5r_cos_lo`, `p5r_cos_lo2`, `p5r_G4`, `p5r_G2`, `p5r_G1`: the cosine and projection bounds from the
  edge and diagonal lengths (norms in `[2, 2.52]`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- `X ≤ Y` from `X² ≤ Y²` and `Y ≥ 0`. -/
theorem p5r_sqle {X Y : ℝ} (hY : 0 ≤ Y) (h : X ^ 2 ≤ Y ^ 2) : X ≤ Y := by
  nlinarith

/-- **The chord identity**: for unit vectors `(c, s)`, `(cA, sA)`, `(cB, sB)`, with `Λ = sA cB + cA sB`,
`M = c sA - s cA`, `D = c sB + s cB`: `(Λ + M)² - D² = Λ M ((s - sB)² + (c + cB)²)`. -/
theorem p5r_lam {c s cA sA cB sB : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hA : cA ^ 2 + sA ^ 2 = 1)
    (hB : cB ^ 2 + sB ^ 2 = 1) :
    ((sA * cB + cA * sB) + (c * sA - s * cA)) ^ 2 - (c * sB + s * cB) ^ 2 =
      (sA * cB + cA * sB) * (c * sA - s * cA) * ((s - sB) ^ 2 + (c + cB) ^ 2) := by
  linear_combination (c * sB + s * cB) ^ 2 * hA -
    ((sA * cB + cA * sB) ^ 2 + (sA * cB + cA * sB) * (c * sA - s * cA)) * hcs -
    ((sA * cB + cA * sB) * (c * sA - s * cA) + (c * sA - s * cA) ^ 2) * hB

set_option maxHeartbeats 1000000 in
/-- **The trigonometric inequality at `t = 4`** (`L₄ = -0.265025`, `L₂ = 0.4124`, `U = 4301/16800`). -/
theorem p5r_trig4 {cA sA cB sB : ℝ} (hA : cA ^ 2 + sA ^ 2 = 1) (hB : cB ^ 2 + sB ^ 2 = 1) (hsA : 0 < sA)
    (hsB : 0 < sB) (hAB : 0 < sA * cB + cA * sB) (hcA : cA ≤ -0.06) (hcB1 : 0.2 ≤ cB) (hcB2 : cB ≤ 0.6851) :
    0 < sB * (-0.265025 - 4301 / 16800 * cA) + sA * (0.4124 - 4301 / 16800 * cB) := by
  have hsB1 : sB ≤ 1 := by nlinarith [sq_nonneg cB]
  -- `M = c sA - s cA ≥ 0`: the angle `A` is at least the angle of `P₀ = (c, s)`
  have hM : 0 ≤ -309 / 5309 * sA - 5300 / 5309 * cA := by
    have hcA2 : 0.0036 ≤ cA ^ 2 := by nlinarith
    have hE' : 0 < -5300 * cA + 309 * sA := by linarith
    have hprod : (-5300 * cA - 309 * sA) * (-5300 * cA + 309 * sA) = 5309 ^ 2 * cA ^ 2 - 309 ^ 2 := by
      linear_combination (-309 ^ 2 : ℝ) * hA
    have hpos : 0 < (-5300 * cA - 309 * sA) * (-5300 * cA + 309 * sA) := by rw [hprod]; nlinarith
    have h1 : 0 < -5300 * cA - 309 * sA := by
      by_contra h
      push Not at h
      have := mul_nonpos_of_nonpos_of_nonneg h hE'.le
      linarith
    linarith
  -- `D = c sB + s cB > 0`
  have hD : 0 < -309 / 5309 * sB + 5300 / 5309 * cB := by linarith
  -- `D ≤ Λ + M`
  have hL := p5r_lam (c := -309 / 5309) (s := 5300 / 5309) (by norm_num) hA hB
  have hLM : -309 / 5309 * sB + 5300 / 5309 * cB ≤
      (sA * cB + cA * sB) + (-309 / 5309 * sA - 5300 / 5309 * cA) := by
    have h0 : 0 ≤ (sA * cB + cA * sB) * (-309 / 5309 * sA - 5300 / 5309 * cA) *
        ((5300 / 5309 - sB) ^ 2 + (-309 / 5309 + cB) ^ 2) :=
      mul_nonneg (mul_nonneg hAB.le hM) (by positivity)
    apply p5r_sqle (by linarith)
    linarith
  -- `F₂ = sB (L₄ - U c) + s (L₂ - U cB) > 0` (minimal at `cB = 0.6851`)
  have hF2 : 0 < sB * (-0.265025 - 4301 / 16800 * (-309 / 5309)) +
      5300 / 5309 * (0.4124 - 4301 / 16800 * cB) := by
    have hQ : ((0.265025 + 4301 / 16800 * (-309 / 5309)) * sB) ^ 2 <
        (5300 / 5309 * (0.4124 - 4301 / 16800 * cB)) ^ 2 := by
      have e : sB ^ 2 = 1 - cB ^ 2 := by linarith
      have e2 : ((0.265025 + 4301 / 16800 * (-309 / 5309)) * sB) ^ 2 =
          (0.265025 + 4301 / 16800 * (-309 / 5309)) ^ 2 * (1 - cB ^ 2) := by rw [mul_pow, e]
      rw [e2]
      nlinarith [mul_nonneg (sub_nonneg.mpr hcB2) (sub_nonneg.mpr hcB2), sub_nonneg.mpr hcB2]
    have hx : 0 < 5300 / 5309 * (0.4124 - 4301 / 16800 * cB) := by linarith
    have hy : 0 < (0.265025 + 4301 / 16800 * (-309 / 5309)) * sB := by linarith
    have hxy : (0.265025 + 4301 / 16800 * (-309 / 5309)) * sB < 5300 / 5309 * (0.4124 - 4301 / 16800 * cB) := by
      by_contra h
      push Not at h
      have := pow_le_pow_left₀ hx.le h 2
      linarith
    linarith
  -- `D F = D sB L₄ + Λ (s (L₂ - U cB) - U c sB) + M sB L₂ ≥ Λ F₂ + M sB (L₄ + L₂) > 0`
  have hDF : (-309 / 5309 * sB + 5300 / 5309 * cB) *
      (sB * (-0.265025 - 4301 / 16800 * cA) + sA * (0.4124 - 4301 / 16800 * cB)) =
      (-309 / 5309 * sB + 5300 / 5309 * cB) * sB * (-0.265025) +
      (sA * cB + cA * sB) * (5300 / 5309 * (0.4124 - 4301 / 16800 * cB) - 4301 / 16800 * (-309 / 5309) * sB) +
      (-309 / 5309 * sA - 5300 / 5309 * cA) * sB * 0.4124 := by ring
  have h1 : ((sA * cB + cA * sB) + (-309 / 5309 * sA - 5300 / 5309 * cA)) * sB * (-0.265025) ≤
      (-309 / 5309 * sB + 5300 / 5309 * cB) * sB * (-0.265025) := by
    have := mul_nonneg (sub_nonneg.mpr hLM) hsB.le
    nlinarith
  have h2 : 0 < (sA * cB + cA * sB) * (sB * (-0.265025 - 4301 / 16800 * (-309 / 5309)) +
      5300 / 5309 * (0.4124 - 4301 / 16800 * cB)) := mul_pos hAB hF2
  have h3 : 0 ≤ (-309 / 5309 * sA - 5300 / 5309 * cA) * sB * (-0.265025 + 0.4124) :=
    mul_nonneg (mul_nonneg hM hsB.le) (by norm_num)
  have h4 : 0 < (-309 / 5309 * sB + 5300 / 5309 * cB) *
      (sB * (-0.265025 - 4301 / 16800 * cA) + sA * (0.4124 - 4301 / 16800 * cB)) := by
    rw [hDF]
    linarith
  by_contra h
  push Not at h
  have := mul_nonpos_of_nonneg_of_nonpos hD.le h
  linarith

/-- **The trigonometric inequality** for `t ≥ 4` (it increases with `t`). -/
theorem p5r_trig {cA sA cB sB t : ℝ} (hA : cA ^ 2 + sA ^ 2 = 1) (hB : cB ^ 2 + sB ^ 2 = 1) (hsA : 0 < sA)
    (hsB : 0 < sB) (hAB : 0 < sA * cB + cA * sB) (hcA : cA ≤ -0.06) (hcB1 : 0.2 ≤ cB) (hcB2 : cB ≤ 0.6851)
    (ht : 4 ≤ t) :
    0 < sB * ((t - 5.0601) / 4 - 25 / 126 * (t - 2.7097) * cA) +
      sA * ((t - 2.3504) / 4 - 25 / 126 * (t - 2.7097) * cB) := by
  have h4 := p5r_trig4 hA hB hsA hsB hAB hcA hcB1 hcB2
  have e : sB * ((t - 5.0601) / 4 - 25 / 126 * (t - 2.7097) * cA) +
      sA * ((t - 2.3504) / 4 - 25 / 126 * (t - 2.7097) * cB) =
      (sB * (-0.265025 - 4301 / 16800 * cA) + sA * (0.4124 - 4301 / 16800 * cB)) +
        (t - 4) * (sB * (1 / 4 - 25 / 126 * cA) + sA * (1 / 4 - 25 / 126 * cB)) := by ring
  rw [e]
  have h1 : 0 ≤ sB * (1 / 4 - 25 / 126 * cA) + sA * (1 / 4 - 25 / 126 * cB) := by
    have a1 : 0 ≤ 1 / 4 - 25 / 126 * cA := by linarith
    have a2 : 0 ≤ 1 / 4 - 25 / 126 * cB := by linarith
    exact add_nonneg (mul_nonneg hsB.le a1) (mul_nonneg hsA.le a2)
  have h2 := mul_nonneg (sub_nonneg.mpr ht) h1
  linarith

/-- **The trigonometric inequality, scaled**: `cos A = CA/NA`, `sin A = SA/NA`, `cos B = CB/NB`, `sin B = SB/NB`. -/
theorem p5r_trigS {CA SA NA CB SB NB t : ℝ} (hNA : 0 < NA) (hNB : 0 < NB) (hA : CA ^ 2 + SA ^ 2 = NA ^ 2)
    (hB : CB ^ 2 + SB ^ 2 = NB ^ 2) (hSA : 0 < SA) (hSB : 0 < SB) (hAB : 0 < SA * CB + CA * SB)
    (hcA : CA ≤ -0.06 * NA) (hcB1 : 0.2 * NB ≤ CB) (hcB2 : CB ≤ 0.6851 * NB) (ht : 4 ≤ t) :
    0 < SB * ((t - 5.0601) / 4 * NA - 25 / 126 * (t - 2.7097) * CA) +
      SA * ((t - 2.3504) / 4 * NB - 25 / 126 * (t - 2.7097) * CB) := by
  have hNA0 : NA ≠ 0 := hNA.ne'
  have hNB0 : NB ≠ 0 := hNB.ne'
  have hA' : (CA / NA) ^ 2 + (SA / NA) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hA, div_self (pow_ne_zero 2 hNA0)]
  have hB' : (CB / NB) ^ 2 + (SB / NB) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hB, div_self (pow_ne_zero 2 hNB0)]
  have hAB' : 0 < SA / NA * (CB / NB) + CA / NA * (SB / NB) := by
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div]
    exact div_pos hAB (mul_pos hNA hNB)
  have hcA' : CA / NA ≤ -0.06 := by rw [div_le_iff₀ hNA]; linarith
  have hcB1' : 0.2 ≤ CB / NB := by rw [le_div_iff₀ hNB]; linarith
  have hcB2' : CB / NB ≤ 0.6851 := by rw [div_le_iff₀ hNB]; linarith
  have h := p5r_trig hA' hB' (div_pos hSA hNA) (div_pos hSB hNB) hAB' hcA' hcB1' hcB2' ht
  have e : SB * ((t - 5.0601) / 4 * NA - 25 / 126 * (t - 2.7097) * CA) +
      SA * ((t - 2.3504) / 4 * NB - 25 / 126 * (t - 2.7097) * CB) =
      (NA * NB) * (SB / NB * ((t - 5.0601) / 4 - 25 / 126 * (t - 2.7097) * (CA / NA)) +
        SA / NA * ((t - 2.3504) / 4 - 25 / 126 * (t - 2.7097) * (CB / NB))) := by
    field_simp
  rw [e]
  exact mul_pos (mul_pos hNA hNB) h

set_option maxHeartbeats 1000000 in
/-- **The angle at a straight vertex** `v 0 = α v 4 + β v 1` between two edges `≥ 2` (Gram form: `r i = |v i|`,
`g40 = ⟨v 4, v 0⟩`, `g01 = ⟨v 0, v 1⟩`, `g41 = ⟨v 4, v 1⟩`, `|g| ≤ 0.6851 r r'`): `g41 ≤ -0.06 r4 r1`, and `v 4`, `v 1`
are independent. -/
theorem p5r_double {r4 r0 r1 g40 g01 g41 α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hr4 : 0 < r4) (hr0 : 0 < r0)
    (hr1 : 0 < r1) (E40 : g40 = α * r4 ^ 2 + β * g41) (E01 : g01 = α * g41 + β * r1 ^ 2)
    (E00 : r0 ^ 2 = α * g40 + β * g01) (C40 : |g40| ≤ 0.6851 * (r4 * r0)) (C01 : |g01| ≤ 0.6851 * (r0 * r1)) :
    g41 ≤ -0.06 * (r4 * r1) ∧ g41 ^ 2 < r4 ^ 2 * r1 ^ 2 := by
  have k1 : r4 ^ 2 * r0 ^ 2 - g40 ^ 2 = β ^ 2 * (r4 ^ 2 * r1 ^ 2 - g41 ^ 2) := by
    rw [E00, E40, E01]; ring
  have k2 : r0 ^ 2 * r1 ^ 2 - g01 ^ 2 = α ^ 2 * (r4 ^ 2 * r1 ^ 2 - g41 ^ 2) := by
    rw [E00, E40, E01]; ring
  have k3 : g40 * g01 - r0 ^ 2 * g41 = α * β * (r4 ^ 2 * r1 ^ 2 - g41 ^ 2) := by
    rw [E00, E40, E01]; ring
  have s40 : g40 ^ 2 ≤ 0.6851 ^ 2 * (r4 * r0) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg g40) C40 2
    rwa [sq_abs, mul_pow] at h
  have s01 : g01 ^ 2 ≤ 0.6851 ^ 2 * (r0 * r1) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg g01) C01 2
    rwa [sq_abs, mul_pow] at h
  have c0 : (0 : ℝ) < 1 - 0.6851 ^ 2 := by norm_num
  have hb2 : (1 - 0.6851 ^ 2) * (r4 ^ 2 * r0 ^ 2) ≤ β ^ 2 * (r4 ^ 2 * r1 ^ 2 - g41 ^ 2) := by
    rw [← k1]; nlinarith [s40]
  have ha2 : (1 - 0.6851 ^ 2) * (r0 ^ 2 * r1 ^ 2) ≤ α ^ 2 * (r4 ^ 2 * r1 ^ 2 - g41 ^ 2) := by
    rw [← k2]; nlinarith [s01]
  have hΔ : 0 < r4 ^ 2 * r1 ^ 2 - g41 ^ 2 := by
    have h1 : 0 < (1 - 0.6851 ^ 2) * (r4 ^ 2 * r0 ^ 2) := mul_pos c0 (by positivity)
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg β) h
    linarith
  have hab : (1 - 0.6851 ^ 2) * (r4 * r0 ^ 2 * r1) ≤ α * β * (r4 ^ 2 * r1 ^ 2 - g41 ^ 2) := by
    have hpos : 0 ≤ α * β * (r4 ^ 2 * r1 ^ 2 - g41 ^ 2) := mul_nonneg (mul_pos hα hβ).le hΔ.le
    apply p5r_sqle hpos
    have e1 : (α * β * (r4 ^ 2 * r1 ^ 2 - g41 ^ 2)) ^ 2 =
        (α ^ 2 * (r4 ^ 2 * r1 ^ 2 - g41 ^ 2)) * (β ^ 2 * (r4 ^ 2 * r1 ^ 2 - g41 ^ 2)) := by ring
    have e2 : ((1 - 0.6851 ^ 2) * (r4 * r0 ^ 2 * r1)) ^ 2 =
        ((1 - 0.6851 ^ 2) * (r0 ^ 2 * r1 ^ 2)) * ((1 - 0.6851 ^ 2) * (r4 ^ 2 * r0 ^ 2)) := by ring
    rw [e1, e2]
    exact mul_le_mul ha2 hb2 (mul_nonneg c0.le (by positivity)) (mul_nonneg (sq_nonneg α) hΔ.le)
  have hgg : g40 * g01 ≤ 0.6851 ^ 2 * (r4 * r0 ^ 2 * r1) := by
    calc g40 * g01 ≤ |g40 * g01| := le_abs_self _
      _ = |g40| * |g01| := abs_mul _ _
      _ ≤ (0.6851 * (r4 * r0)) * (0.6851 * (r0 * r1)) := mul_le_mul C40 C01 (abs_nonneg _) (by positivity)
      _ = 0.6851 ^ 2 * (r4 * r0 ^ 2 * r1) := by ring
  have hr02 : 0 < r0 ^ 2 := by positivity
  have key : r0 ^ 2 * g41 ≤ r0 ^ 2 * (-0.06 * (r4 * r1)) := by
    have h1 : 0 < r4 * r0 ^ 2 * r1 := by positivity
    nlinarith [k3, hab, hgg]
  exact ⟨le_of_mul_le_mul_left key hr02, by linarith⟩

/-! ## Cosine and projection bounds (norms in `[2, 2.52]`) -/

/-- An edge `≥ 2`: `g ≤ 0.6851 X Y` (`g` the inner product, `X`, `Y` the norms). -/
theorem p5r_cos_hi {X Y g : ℝ} (hX : 2 ≤ X ∧ X ≤ 2.52) (hY : 2 ≤ Y ∧ Y ≤ 2.52) (h : 4 ≤ X ^ 2 + Y ^ 2 - 2 * g) :
    g ≤ 0.6851 * (X * Y) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hX.1) (sub_nonneg.mpr hY.1),
    mul_nonneg (sub_nonneg.mpr hX.2) (sub_nonneg.mpr hY.2), mul_nonneg (sub_nonneg.mpr hX.1) (sub_nonneg.mpr hY.2),
    mul_nonneg (sub_nonneg.mpr hX.2) (sub_nonneg.mpr hY.1), mul_nonneg (sub_nonneg.mpr hX.1) (sub_nonneg.mpr hX.2),
    mul_nonneg (sub_nonneg.mpr hY.1) (sub_nonneg.mpr hY.2)]

/-- An edge `≤ 3.01`: `g ≥ -0.6851 X Y`. -/
theorem p5r_cos_lo {X Y g : ℝ} (hX : 2 ≤ X) (hY : 2 ≤ Y) (h : X ^ 2 + Y ^ 2 - 2 * g ≤ 9.0601) :
    -(0.6851 * (X * Y)) ≤ g := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY), mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hX),
    mul_nonneg (sub_nonneg.mpr hY) (sub_nonneg.mpr hY)]

/-- A standard edge `≤ 2.52`: `g ≥ 0.2 X Y`. -/
theorem p5r_cos_lo2 {X Y g : ℝ} (hX : 2 ≤ X) (hY : 2 ≤ Y) (h : X ^ 2 + Y ^ 2 - 2 * g ≤ 6.3504) :
    0.2 * (X * Y) ≤ g := by
  nlinarith [sq_nonneg (X - Y), mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hX),
    mul_nonneg (sub_nonneg.mpr hY) (sub_nonneg.mpr hY), mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY)]

/-- `|v 3 - v 4| ≤ 3.01`: `⟨v 3, v 4⟩ ≥ |v 4| (t - 5.0601)/4` (`t = |v 3|² ≤ 6.3504`, `|v 4| ≥ 2`). -/
theorem p5r_G4 {r t g : ℝ} (hr : 2 ≤ r) (ht : t ≤ 6.3504) (h : t + r ^ 2 - 2 * g ≤ 9.0601) :
    r * (t - 5.0601) / 4 ≤ g := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 2 * r + 9.0601 - t by linarith)]

/-- `|v 2 - v 3| ≤ 2.52`: `⟨v 2, v 3⟩ ≥ |v 2| (t - 2.3504)/4`. -/
theorem p5r_G2 {r t g : ℝ} (hr : 2 ≤ r) (ht : t ≤ 6.3504) (h : t + r ^ 2 - 2 * g ≤ 6.3504) :
    r * (t - 2.3504) / 4 ≤ g := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 2 * r + 6.3504 - t by linarith)]

/-- `|v 1 - v 3| ≥ 3.01`: `⟨v 1, v 3⟩ ≤ |v 1| (t - 2.7097)/5.04` (`|v 1| ≤ 2.52`). -/
theorem p5r_G1 {r t g : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 2.52) (ht : t ≤ 6.3504) (h : 9.0601 ≤ t + r ^ 2 - 2 * g) :
    g ≤ 25 / 126 * (r * (t - 2.7097)) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 2.52 * r + 9.0601 - t by linarith)]

end Kepler

#print axioms Kepler.p5r_trig
#print axioms Kepler.p5r_trigS
#print axioms Kepler.p5r_double
