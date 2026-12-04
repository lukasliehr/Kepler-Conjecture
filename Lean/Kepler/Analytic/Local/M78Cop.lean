import Kepler.Analytic.Local.M78Base

/-!
# No two opposite straight vertices in `4M7`, `4M8` (Section 7)

**`m78_no_opp`**: in a quadrilateral configuration (norms in `[2, 2h₀]`, edges in `[2, 3.01]`, the edge `v 1 v 2` and
one edge at `v 3` standard, both diagonals `≥ 3.01`), the vertices `v 1` and `v 3` are not both straight
(`det(v 0, v 1, v 2) = det(v 2, v 3, v 0) = 0`). Then all points lie in a plane through `0`:

* `m78_sign`: a point `y = a x + b z` with `|y - z|` standard, `|y - x| ≤ 3.01` and `|x - z| ≥ 3.01` lies in the cone
  of `x`, `z` (`b > 0` from the inner products, `a ≥ 0` by `qs_cone`);
* `m78_two_cone`: `v 1`, `v 3` both in the cone of `v 0`, `v 2` (on the same side of `ℝ v 0`) contradict
  `|v 1 - v 3| ≥ 3.01` (`qs_cone` once more);
* if `v 0`, `v 2` are dependent they are opposite, which the edges at `v 1` do not allow.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- `a (b² + c² - 6.3504) - c (9.0601 - a² - b²) > 0` for `a, b, c ∈ [2, 2.52]` (increasing in each variable; `1.179`
at `(2, 2, 2)`). -/
theorem m78_H {a b c : ℝ} (ha : 2 ≤ a ∧ a ≤ 2.52) (hb : 2 ≤ b ∧ b ≤ 2.52) (hc : 2 ≤ c ∧ c ≤ 2.52) :
    0 < a * (b ^ 2 + c ^ 2 - 6.3504) - c * (9.0601 - a ^ 2 - b ^ 2) := by
  have hp := sub_nonneg.2 ha.1
  have hq := sub_nonneg.2 hb.1
  have hr := sub_nonneg.2 hc.1
  have e : a * (b ^ 2 + c ^ 2 - 6.3504) - c * (9.0601 - a ^ 2 - b ^ 2) =
      1.179 + 9.6496 * (a - 2) + 16 * (b - 2) + 6.9399 * (c - 2) + 2 * (a - 2) ^ 2 + 4 * (b - 2) ^ 2 +
        2 * (c - 2) ^ 2 + 4 * ((a - 2) * (b - 2)) + 8 * ((a - 2) * (c - 2)) + 4 * ((b - 2) * (c - 2)) +
        (a - 2) * (b - 2) ^ 2 + (a - 2) * (c - 2) ^ 2 + (a - 2) ^ 2 * (c - 2) + (b - 2) ^ 2 * (c - 2) := by
    ring
  rw [e]
  have t1 := mul_nonneg hp hq
  have t2 := mul_nonneg hp hr
  have t3 := mul_nonneg hq hr
  have t4 := mul_nonneg hp (sq_nonneg (b - 2))
  have t5 := mul_nonneg hp (sq_nonneg (c - 2))
  have t6 := mul_nonneg (sq_nonneg (a - 2)) hr
  have t7 := mul_nonneg (sq_nonneg (b - 2)) hr
  have t8 := sq_nonneg (a - 2)
  have t9 := sq_nonneg (b - 2)
  have t10 := sq_nonneg (c - 2)
  linarith

set_option maxHeartbeats 1000000 in
/-- The inequality behind `m78_sign` (`X, Y, Z` the norms, `A = ⟨x, y⟩`, `B = ⟨y, z⟩`, `C = ⟨x, z⟩`). -/
theorem m78_signQ {X Y Z A B C : ℝ} (hX : 2 ≤ X ∧ X ≤ 2.52) (hY : 2 ≤ Y ∧ Y ≤ 2.52) (hZ : 2 ≤ Z ∧ Z ≤ 2.52)
    (hB : Y ^ 2 + Z ^ 2 - 6.3504 ≤ 2 * B) (hA1 : X ^ 2 + Y ^ 2 - 9.0601 ≤ 2 * A)
    (hA2 : 2 * A ≤ X ^ 2 + Y ^ 2 - 4) (hC1 : 2 * C ≤ X ^ 2 + Z ^ 2 - 9.0601) (hC2 : -(X * Z) ≤ C) :
    0 < X ^ 2 * B - C * A := by
  have hX0 : 0 < X := by linarith [hX.1]
  have hZ0 : 0 < Z := by linarith [hZ.1]
  have hX4 : 4 ≤ X ^ 2 := by nlinarith [hX.1]
  have hX6 : X ^ 2 ≤ 6.3504 := by nlinarith [hX.1, hX.2]
  have hY4 : 4 ≤ Y ^ 2 := by nlinarith [hY.1]
  have hZ4 : 4 ≤ Z ^ 2 := by nlinarith [hZ.1]
  have hZ6 : Z ^ 2 ≤ 6.3504 := by nlinarith [hZ.1, hZ.2]
  have hBpos : 0 < B := by linarith
  have hX2 : 0 < X ^ 2 := by linarith
  have hXB : 0 < X ^ 2 * B := mul_pos hX2 hBpos
  rcases le_or_gt C 0 with hc | hc <;> rcases le_or_gt A 0 with ha | ha
  · -- `C ≤ 0`, `A ≤ 0`: `C A = (-C)(-A) ≤ X Z (-A)`
    have h1 : (-C) * (-A) ≤ (X * Z) * (-A) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hF := m78_H hX hY hZ
    have h2 : X ^ 2 * (Y ^ 2 + Z ^ 2 - 6.3504) ≤ X ^ 2 * (2 * B) := mul_le_mul_of_nonneg_left hB hX2.le
    have h3 : X * Z * (2 * (-A)) ≤ X * Z * (9.0601 - X ^ 2 - Y ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_pos hX0 hZ0).le
    have h4 : 0 < X * (X * (Y ^ 2 + Z ^ 2 - 6.3504) - Z * (9.0601 - X ^ 2 - Y ^ 2)) := mul_pos hX0 hF
    linarith
  · -- `C ≤ 0 < A`
    have h1 : C * A ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc ha.le
    linarith
  · -- `A ≤ 0 < C`
    have h1 : C * A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le ha
    linarith
  · -- `0 < C`, `0 < A`
    have h1 : C * A ≤ ((X ^ 2 + Z ^ 2 - 9.0601) / 2) * ((X ^ 2 + Y ^ 2 - 4) / 2) :=
      mul_le_mul (by linarith) (by linarith) ha.le (by linarith)
    have h2 : X ^ 2 * (Y ^ 2 + Z ^ 2 - 6.3504) ≤ X ^ 2 * (2 * B) := mul_le_mul_of_nonneg_left hB hX2.le
    -- with `s, t, k = X² - 4, Y² - 4, Z² - 4 ∈ [0, 2.3504]`: `2X²(Y² + Z² - 6.3504) - (X² + Z² - 9.0601)(X² + Y² - 4)
    -- = 17.4372 + 0.3593 s + 9.0601 t + 4k + st + sk - s² - tk > 0`
    have P1 := mul_nonneg (show 0 ≤ X ^ 2 - 4 by linarith) (show 0 ≤ 2.3504 - (X ^ 2 - 4) by linarith)
    have P2 := mul_nonneg (show 0 ≤ Y ^ 2 - 4 by linarith) (show 0 ≤ 2.3504 - (Z ^ 2 - 4) by linarith)
    have P3 := mul_nonneg (show 0 ≤ X ^ 2 - 4 by linarith) (show 0 ≤ Y ^ 2 - 4 by linarith)
    have P4 := mul_nonneg (show 0 ≤ X ^ 2 - 4 by linarith) (show 0 ≤ Z ^ 2 - 4 by linarith)
    linarith

/-- **A point in the plane of two others lies in their cone**: `y = a x + b z` with the norms in `[2, 2h₀]`,
`|y - x| ∈ [2, 3.01]`, `|y - z|` standard and `|x - z| ≥ 3.01` has `a ≥ 0` and `b > 0`. -/
theorem m78_sign {x y z : R3} {a b : ℝ} (hy : y = a • x + b • z)
    (nx : 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * h0) (ny : 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * h0) (nz : 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * h0)
    (hyx : 2 ≤ dist y x ∧ dist y x ≤ 3.01) (hyz : 2 ≤ dist y z ∧ dist y z ≤ 2 * h0) (hxz : 3.01 ≤ dist x z) :
    0 ≤ a ∧ 0 < b := by
  have hh : h0 = 1.26 := rfl
  have nx' : 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2.52 := by rw [hh] at nx; constructor <;> linarith [nx.1, nx.2]
  have ny' : 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2.52 := by rw [hh] at ny; constructor <;> linarith [ny.1, ny.2]
  have nz' : 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2.52 := by rw [hh] at nz; constructor <;> linarith [nz.1, nz.2]
  have hyz2 : dist y z ≤ 2.52 := by rw [hh] at hyz; linarith [hyz.2]
  have dyx : dist y x ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, x⟫ + ‖x‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have dyz : dist y z ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, z⟫ + ‖z‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have dxz : dist x z ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, z⟫ + ‖z‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have cyx : ⟪y, x⟫ = ⟪x, y⟫ := real_inner_comm x y
  have hdyx := dist_nonneg (x := y) (y := x)
  have hdyz := dist_nonneg (x := y) (y := z)
  have Exy : ⟪x, y⟫ = a * ‖x‖ ^ 2 + b * ⟪x, z⟫ := by
    rw [hy, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have Eyz : ⟪y, z⟫ = a * ⟪x, z⟫ + b * ‖z‖ ^ 2 := by
    rw [hy, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hG : ⟪x, z⟫ * ⟪x, z⟫ ≤ ‖x‖ ^ 2 * ‖z‖ ^ 2 := by
    have := real_inner_mul_inner_self_le x z
    rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
  have hCS : -(‖x‖ * ‖z‖) ≤ ⟪x, z⟫ := by
    have := abs_real_inner_le_norm x z
    linarith [neg_abs_le ⟪x, z⟫]
  have key : b * (‖x‖ ^ 2 * ‖z‖ ^ 2 - ⟪x, z⟫ * ⟪x, z⟫) = ‖x‖ ^ 2 * ⟪y, z⟫ - ⟪x, z⟫ * ⟪x, y⟫ := by
    rw [Exy, Eyz]; ring
  have hQ : 0 < ‖x‖ ^ 2 * ⟪y, z⟫ - ⟪x, z⟫ * ⟪x, y⟫ := by
    refine m78_signQ nx' ny' nz' ?_ ?_ ?_ ?_ hCS
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
  have hb : 0 < b := by
    by_contra hb
    push Not at hb
    have : b * (‖x‖ ^ 2 * ‖z‖ ^ 2 - ⟪x, z⟫ * ⟪x, z⟫) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb (by linarith)
    linarith
  refine ⟨?_, hb⟩
  by_contra ha
  push Not at ha
  -- `z` would lie in the cone of `y` and `x`
  have hb0 : b ≠ 0 := hb.ne'
  have hz : z = (1 / b) • y + (-a / b) • x := by
    rw [hy]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hab : 0 ≤ -a / b := div_nonneg (by linarith) hb.le
  exact qs_cone (by positivity) hab hz ny nz nx hyz.1 (by rw [dist_comm]; exact hxz) hyx.2

/-- **Two points in the cone of `v 0`, `v 2`** (with positive `v 2`-coefficients) at distance `≥ 3.01` cannot both be
within `3.01` of `v 0`. -/
theorem m78_two_cone {v0 v1 v2 v3 : R3} {γ δ β α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (h1 : v1 = γ • v0 + δ • v2) (h3 : v3 = β • v0 + α • v2)
    (n0 : 2 ≤ ‖v0‖ ∧ ‖v0‖ ≤ 2 * h0) (n1 : 2 ≤ ‖v1‖ ∧ ‖v1‖ ≤ 2 * h0) (n3 : 2 ≤ ‖v3‖ ∧ ‖v3‖ ≤ 2 * h0)
    (e01 : 2 ≤ dist v0 v1 ∧ dist v0 v1 ≤ 3.01) (e30 : 2 ≤ dist v3 v0 ∧ dist v3 v0 ≤ 3.01)
    (d13 : 3.01 ≤ dist v1 v3) : False := by
  have hδ0 : δ ≠ 0 := hδ.ne'
  have hα0 : α ≠ 0 := hα.ne'
  have hμ : 0 < α / δ := div_pos hα hδ
  have h3' : v3 = (β - α * γ / δ) • v0 + (α / δ) • v1 := by
    rw [h3, h1]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
  rcases le_or_gt 0 (β - α * γ / δ) with hl | hl
  · exact qs_cone hl hμ.le h3' n0 n3 n1 (by rw [dist_comm]; exact e30.1) (by rw [dist_comm]; exact d13) e01.2
  · have h1' : v1 = (-(β - α * γ / δ) / (α / δ)) • v0 + (1 / (α / δ)) • v3 := by
      rw [h3']
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      ring
    exact qs_cone (div_pos (by linarith) hμ).le (by positivity) h1' n0 n1 n3 e01.1 d13
      (by rw [dist_comm]; exact e30.2)

/-- **No two opposite straight vertices**: with norms in `[2, 2h₀]`, edges in `[2, 3.01]`, the edge `v 1 v 2` and one
edge at `v 3` standard and both diagonals `≥ 3.01`, `v 1` and `v 3` are not both straight. -/
theorem m78_no_opp {v0 v1 v2 v3 : R3} (n0 : 2 ≤ ‖v0‖ ∧ ‖v0‖ ≤ 2 * h0) (n1 : 2 ≤ ‖v1‖ ∧ ‖v1‖ ≤ 2 * h0)
    (n2 : 2 ≤ ‖v2‖ ∧ ‖v2‖ ≤ 2 * h0) (n3 : 2 ≤ ‖v3‖ ∧ ‖v3‖ ≤ 2 * h0)
    (e01 : 2 ≤ dist v0 v1 ∧ dist v0 v1 ≤ 3.01) (e12 : 2 ≤ dist v1 v2 ∧ dist v1 v2 ≤ 2 * h0)
    (e23 : 2 ≤ dist v2 v3 ∧ dist v2 v3 ≤ 3.01) (e30 : 2 ≤ dist v3 v0 ∧ dist v3 v0 ≤ 3.01)
    (hstd : dist v3 v0 ≤ 2 * h0 ∨ dist v2 v3 ≤ 2 * h0) (d02 : 3.01 ≤ dist v0 v2) (d13 : 3.01 ≤ dist v1 v3)
    (h1 : det3 v0 v1 v2 = 0) (h3 : det3 v2 v3 v0 = 0) : False := by
  have hh : h0 = 1.26 := rfl
  by_cases hi : Indep2 v0 v2
  · obtain ⟨γ, δ, hv1⟩ := qs_span h1 hi
    obtain ⟨-, hδ⟩ := m78_sign hv1 n0 n1 n2 (by rw [dist_comm]; exact e01) e12 d02
    obtain ⟨α, β, hv3⟩ := qs_span h3 hi.symm
    have hv3' : v3 = β • v0 + α • v2 := by rw [hv3, add_comm]
    have i30 : Indep2 v3 v0 := SCS.indep_of_dist n3.1 n3.2 n0.1 n0.2 e30.1 (by linarith [e30.2])
    have i23 : Indep2 v2 v3 := SCS.indep_of_dist n2.1 n2.2 n3.1 n3.2 e23.1 (by linarith [e23.2])
    rcases hstd with hs | hs
    · -- the edge `v 3 v 0` standard
      obtain ⟨hα, -⟩ := m78_sign hv3 n2 n3 n0 (by rw [dist_comm]; exact e23) ⟨e30.1, hs⟩
        (by rw [dist_comm]; exact d02)
      have hα' : 0 < α := by
        refine lt_of_le_of_ne hα fun h => i30 ?_
        rw [hv3, ← h, zero_smul, zero_add, norm_smul, real_inner_smul_left, real_inner_self_eq_norm_sq,
          Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      exact m78_two_cone hδ hα' hv1 hv3' n0 n1 n3 e01 e30 d13
    · -- the edge `v 2 v 3` standard
      obtain ⟨-, hα⟩ := m78_sign hv3' n0 n3 n2 e30 ⟨by rw [dist_comm]; exact e23.1, by rw [dist_comm]; exact hs⟩
        d02
      exact m78_two_cone hδ hα hv1 hv3' n0 n1 n3 e01 e30 d13
  · -- `v 0`, `v 2` dependent: opposite (the diagonal), impossible with the edges at `v 1`
    unfold Indep2 at hi
    push Not at hi
    have hsq : ⟪v0, v2⟫ ^ 2 = (‖v0‖ * ‖v2‖) ^ 2 := by linear_combination -hi
    have d2 : dist v0 v2 ^ 2 = ‖v0‖ ^ 2 - 2 * ⟪v0, v2⟫ + ‖v2‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with e | e
    · rw [hh] at n0 n2
      nlinarith
    · -- `|v 0| v 2 + |v 2| v 0 = 0`
      have hw : ‖‖v0‖ • v2 + ‖v2‖ • v0‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
          Real.norm_of_nonneg (norm_nonneg v0), Real.norm_of_nonneg (norm_nonneg v2), real_inner_comm v0 v2, e]
        ring
      have hw0 : ‖v0‖ • v2 + ‖v2‖ • v0 = 0 := by
        have : ‖‖v0‖ • v2 + ‖v2‖ • v0‖ = 0 := by nlinarith [norm_nonneg (‖v0‖ • v2 + ‖v2‖ • v0)]
        exact norm_eq_zero.mp this
      have hI : ‖v0‖ * ⟪v1, v2⟫ + ‖v2‖ * ⟪v1, v0⟫ = 0 := by
        have := congrArg (fun w => ⟪v1, w⟫) hw0
        simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at this
        exact this
      have d12 : dist v1 v2 ^ 2 = ‖v1‖ ^ 2 - 2 * ⟪v1, v2⟫ + ‖v2‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
      have d10 : dist v0 v1 ^ 2 = ‖v1‖ ^ 2 - 2 * ⟪v1, v0⟫ + ‖v0‖ ^ 2 := by
        rw [dist_comm, dist_eq_norm, norm_sub_sq_real]
      rw [hh] at n0 n1 n2 e12
      have hB : ‖v1‖ ^ 2 + ‖v2‖ ^ 2 - 6.3504 ≤ 2 * ⟪v1, v2⟫ := by nlinarith [dist_nonneg (x := v1) (y := v2)]
      have hA : ‖v1‖ ^ 2 + ‖v0‖ ^ 2 - 9.0601 ≤ 2 * ⟪v1, v0⟫ := by nlinarith [dist_nonneg (x := v0) (y := v1)]
      have h5 := mul_le_mul_of_nonneg_left hB (norm_nonneg v0)
      have h6 := mul_le_mul_of_nonneg_left hA (norm_nonneg v2)
      have hH := m78_H (a := ‖v0‖) (b := ‖v1‖) (c := ‖v2‖) ⟨n0.1, by linarith [n0.2]⟩
        ⟨n1.1, by linarith [n1.2]⟩ ⟨n2.1, by linarith [n2.2]⟩
      linarith

end Kepler

#print axioms Kepler.m78_sign
#print axioms Kepler.m78_two_cone
#print axioms Kepler.m78_no_opp
