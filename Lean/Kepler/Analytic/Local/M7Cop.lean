import Kepler.Analytic.Local.M7Base

/-!
# Straight vertices of `4M7` between standard edges (Section 7)

The vertex `v 2` of `4M7` has two standard edges, the opposite vertex `v 0` two long ones.

* `m7_indep13`, `m7_cone2`: if `v 2` is straight (`det(v 1, v 2, v 3) = 0`), then `v 2 = a v 1 + b v 3` with
  `a, b > 0` (`m78_sign` both ways; `v 1`, `v 3` are independent since `v 2` has two standard edges).
* `m7_negc`: a vertex `x` with `-x` in the cone of two points `y`, `z` is impossible when `|x - y| ≤ 3.01` and
  `|y - z|` is standard (`cos ∠(x, y) ≥ -0.14`, `cos ∠(y, z) ≥ 0.2`).
* **`m7_no_opp`**: `v 0` and `v 2` are not both straight. Otherwise all points lie in a plane, `v 2 = a v 1 + b v 3`
  (`a, b > 0`) and `v 0 = c v 1 + d v 3`; `d > 0` or `c > 0` contradicts `m78_two_cone`, and `c, d ≤ 0` puts `-v 0` in
  the cone of `v 1, v 2` or of `v 2, v 3` (`m7_negc`).
* `m7_cos`: at a straight vertex `y = a x + b z` (`a, b ≥ 0`) with two standard edges, `⟨x, z⟩ ≥ -0.92 |x| |z|`
  (the angle `∠(x, z)` is at most twice the arc of a standard edge).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- `cos ∠(y, z) ≥ 0.2` for a standard edge `y z` (norms in `[2, 2.52]`). -/
theorem m7_cos_std {y z : R3} (ny : 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * h0) (nz : 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * h0)
    (hyz : dist y z ≤ 2 * h0) : 0.2 * (‖y‖ * ‖z‖) ≤ ⟪y, z⟫ := by
  have hh : h0 = 1.26 := rfl
  rw [hh] at ny nz hyz
  have dyz : dist y z ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, z⟫ + ‖z‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have syz : dist y z ^ 2 ≤ 2.52 * 2.52 := by nlinarith [dist_nonneg (x := y) (y := z)]
  nlinarith [mul_nonneg (sub_nonneg.mpr ny.1) (sub_nonneg.mpr ny.1), mul_nonneg (sub_nonneg.mpr nz.1)
    (sub_nonneg.mpr nz.1), sq_nonneg (‖y‖ - ‖z‖)]

/-- `cos ∠(x, y) ≥ -0.14` for an edge `x y ≤ 3.01` (norms `≥ 2`). -/
theorem m7_cos_long {x y : R3} (nx : 2 ≤ ‖x‖) (ny : 2 ≤ ‖y‖) (hxy : dist x y ≤ 3.01) :
    -0.14 * (‖x‖ * ‖y‖) ≤ ⟪x, y⟫ := by
  have dxy : dist x y ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have sxy : dist x y ^ 2 ≤ 3.01 * 3.01 := by nlinarith [dist_nonneg (x := x) (y := y)]
  nlinarith [mul_nonneg (sub_nonneg.mpr nx) (sub_nonneg.mpr ny), mul_nonneg (sub_nonneg.mpr nx) (sub_nonneg.mpr nx),
    mul_nonneg (sub_nonneg.mpr ny) (sub_nonneg.mpr ny)]

/-- Two points with standard edges to a common point `v 2` and at distance `≥ 3.01` are independent. -/
theorem m7_indep13 {v1 v2 v3 : R3} (n1 : 2 ≤ ‖v1‖ ∧ ‖v1‖ ≤ 2 * h0) (n2 : 2 ≤ ‖v2‖ ∧ ‖v2‖ ≤ 2 * h0)
    (n3 : 2 ≤ ‖v3‖ ∧ ‖v3‖ ≤ 2 * h0) (e12 : dist v1 v2 ≤ 2 * h0) (e23 : dist v2 v3 ≤ 2 * h0)
    (d13 : 3.01 ≤ dist v1 v3) : Indep2 v1 v3 := by
  have hh : h0 = 1.26 := rfl
  intro hi
  have hsq : ⟪v1, v3⟫ ^ 2 = (‖v1‖ * ‖v3‖) ^ 2 := by linear_combination -hi
  have d2 : dist v1 v3 ^ 2 = ‖v1‖ ^ 2 - 2 * ⟪v1, v3⟫ + ‖v3‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have hB := m7_cos_std n2 n3 e23
  have hA := m7_cos_std n2 n1 (by rw [dist_comm]; exact e12)
  rw [hh] at n1 n2 n3 e12 e23
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with e | e
  · -- parallel: `|v 1 - v 3| ≤ 0.52`
    have h1 : dist v1 v3 ^ 2 = (‖v1‖ - ‖v3‖) ^ 2 := by rw [d2, e]; ring
    have h2 : (‖v1‖ - ‖v3‖) ^ 2 ≤ 0.52 * 0.52 := by nlinarith
    have h3 : 3.01 * 3.01 ≤ dist v1 v3 ^ 2 := by nlinarith
    linarith
  · -- antiparallel: `|v 1| v 3 + |v 3| v 1 = 0`, but `⟨v 2, v 1⟩ > 0`, `⟨v 2, v 3⟩ > 0`
    have hw : ‖‖v1‖ • v3 + ‖v3‖ • v1‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        Real.norm_of_nonneg (norm_nonneg v1), Real.norm_of_nonneg (norm_nonneg v3), real_inner_comm v1 v3, e]
      ring
    have hw0 : ‖v1‖ • v3 + ‖v3‖ • v1 = 0 := by
      have : ‖‖v1‖ • v3 + ‖v3‖ • v1‖ = 0 := by nlinarith [norm_nonneg (‖v1‖ • v3 + ‖v3‖ • v1)]
      exact norm_eq_zero.mp this
    have hI : ‖v1‖ * ⟪v2, v3⟫ + ‖v3‖ * ⟪v2, v1⟫ = 0 := by
      have := congrArg (fun w => ⟪v2, w⟫) hw0
      simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at this
      exact this
    have t1 : 0 < ‖v1‖ * (0.2 * (‖v2‖ * ‖v3‖)) := by
      have : 0 < ‖v2‖ * ‖v3‖ := mul_pos (by linarith [n2.1]) (by linarith [n3.1])
      have : 0 < ‖v1‖ := by linarith [n1.1]
      positivity
    have t2 : 0 < ‖v3‖ * (0.2 * (‖v2‖ * ‖v1‖)) := by
      have : 0 < ‖v2‖ * ‖v1‖ := mul_pos (by linarith [n2.1]) (by linarith [n1.1])
      have : 0 < ‖v3‖ := by linarith [n3.1]
      positivity
    have t3 := mul_le_mul_of_nonneg_left hB (norm_nonneg v1)
    have t4 := mul_le_mul_of_nonneg_left hA (norm_nonneg v3)
    linarith

/-- **A straight vertex with two standard edges lies in the cone of its neighbours.** -/
theorem m7_cone2 {v1 v2 v3 : R3} (n1 : 2 ≤ ‖v1‖ ∧ ‖v1‖ ≤ 2 * h0) (n2 : 2 ≤ ‖v2‖ ∧ ‖v2‖ ≤ 2 * h0)
    (n3 : 2 ≤ ‖v3‖ ∧ ‖v3‖ ≤ 2 * h0) (e12 : 2 ≤ dist v1 v2 ∧ dist v1 v2 ≤ 2 * h0)
    (e23 : 2 ≤ dist v2 v3 ∧ dist v2 v3 ≤ 2 * h0) (d13 : 3.01 ≤ dist v1 v3) (h2 : det3 v1 v2 v3 = 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ v2 = a • v1 + b • v3 := by
  have hh : h0 = 1.26 := rfl
  have hi := m7_indep13 n1 n2 n3 e12.2 e23.2 d13
  obtain ⟨a, b, hab⟩ := qs_span h2 hi
  have e12' : 2 ≤ dist v2 v1 ∧ dist v2 v1 ≤ 3.01 :=
    ⟨by rw [dist_comm]; exact e12.1, by rw [dist_comm]; rw [hh] at e12; linarith [e12.2]⟩
  have e23' : 2 ≤ dist v2 v3 ∧ dist v2 v3 ≤ 3.01 := ⟨e23.1, by rw [hh] at e23; linarith [e23.2]⟩
  obtain ⟨-, hb⟩ := m78_sign hab n1 n2 n3 e12' e23 d13
  have hab' : v2 = b • v3 + a • v1 := by rw [hab, add_comm]
  obtain ⟨-, ha⟩ := m78_sign hab' n3 n2 n1 e23' ⟨by rw [dist_comm]; exact e12.1, by rw [dist_comm]; exact e12.2⟩
    (by rw [dist_comm]; exact d13)
  exact ⟨a, b, ha, hb, hab⟩

/-- **No vertex opposite to a cone**: `-x = g y + h z` (`g, h ≥ 0`) with `|x - y| ≤ 3.01`, `|y - z|` standard and the
norms in `[2, 2h₀]` is impossible. -/
theorem m7_negc {x y z : R3} {g h : ℝ} (hg : 0 ≤ g) (hh' : 0 ≤ h) (hx : -x = g • y + h • z)
    (nx : 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * h0) (ny : 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * h0) (nz : 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * h0)
    (hxy : dist x y ≤ 3.01) (hyz : dist y z ≤ 2 * h0) : False := by
  have I1 := m7_cos_long nx.1 ny.1 hxy
  have I2 := m7_cos_std ny nz hyz
  have E : -⟪x, y⟫ = g * ‖y‖ ^ 2 + h * ⟪y, z⟫ := by
    have e := congrArg (fun w => ⟪w, y⟫) hx
    simp only [inner_neg_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at e
    rw [e, real_inner_comm y z]
  have T : ‖x‖ ≤ g * ‖y‖ + h * ‖z‖ := by
    calc ‖x‖ = ‖-x‖ := (norm_neg x).symm
      _ = ‖g • y + h • z‖ := by rw [hx]
      _ ≤ ‖g • y‖ + ‖h • z‖ := norm_add_le _ _
      _ = g * ‖y‖ + h * ‖z‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg hg, Real.norm_of_nonneg hh']
  have t1 : h * (0.2 * (‖y‖ * ‖z‖)) ≤ h * ⟪y, z⟫ := mul_le_mul_of_nonneg_left I2 hh'
  have t2 : ‖x‖ * ‖y‖ ≤ (g * ‖y‖ + h * ‖z‖) * ‖y‖ := mul_le_mul_of_nonneg_right T (norm_nonneg y)
  have t3 : 0 ≤ g * ‖y‖ ^ 2 := by positivity
  have t4 : 2 * ‖y‖ ≤ (g * ‖y‖ + h * ‖z‖) * ‖y‖ :=
    mul_le_mul_of_nonneg_right (by linarith [T, nx.1]) (norm_nonneg y)
  have e5 : (g * ‖y‖ + h * ‖z‖) * ‖y‖ = g * ‖y‖ ^ 2 + h * (‖y‖ * ‖z‖) := by ring
  linarith [ny.1]

/-- **`v 0` and `v 2` are not both straight**: with norms in `[2, 2h₀]`, the edges at `v 0` in `[2, 3.01]`, the edges
at `v 2` standard and both diagonals `≥ 3.01`, `det(v 3, v 0, v 1)` and `det(v 1, v 2, v 3)` do not both vanish. -/
theorem m7_no_opp {v0 v1 v2 v3 : R3} (n0 : 2 ≤ ‖v0‖ ∧ ‖v0‖ ≤ 2 * h0) (n1 : 2 ≤ ‖v1‖ ∧ ‖v1‖ ≤ 2 * h0)
    (n2 : 2 ≤ ‖v2‖ ∧ ‖v2‖ ≤ 2 * h0) (n3 : 2 ≤ ‖v3‖ ∧ ‖v3‖ ≤ 2 * h0)
    (e01 : 2 ≤ dist v0 v1 ∧ dist v0 v1 ≤ 3.01) (e12 : 2 ≤ dist v1 v2 ∧ dist v1 v2 ≤ 2 * h0)
    (e23 : 2 ≤ dist v2 v3 ∧ dist v2 v3 ≤ 2 * h0) (e30 : 2 ≤ dist v3 v0 ∧ dist v3 v0 ≤ 3.01)
    (d02 : 3.01 ≤ dist v0 v2) (d13 : 3.01 ≤ dist v1 v3) (hs0 : det3 v3 v0 v1 = 0) (hs2 : det3 v1 v2 v3 = 0) :
    False := by
  have hh : h0 = 1.26 := rfl
  obtain ⟨a, b, ha, hb, hv2⟩ := m7_cone2 n1 n2 n3 e12 e23 d13 hs2
  have hi := m7_indep13 n1 n2 n3 e12.2 e23.2 d13
  have e0 : det3 v1 v0 v3 = 0 := by
    have : det3 v1 v0 v3 = -det3 v3 v0 v1 := by simp only [det3]; ring
    rw [this, hs0, neg_zero]
  obtain ⟨c, d, hv0⟩ := qs_span e0 hi
  have e21 : 2 ≤ dist v2 v1 ∧ dist v2 v1 ≤ 3.01 :=
    ⟨by rw [dist_comm]; exact e12.1, by rw [dist_comm]; rw [hh] at e12; linarith [e12.2]⟩
  have e23' : 2 ≤ dist v2 v3 ∧ dist v2 v3 ≤ 3.01 := ⟨e23.1, by rw [hh] at e23; linarith [e23.2]⟩
  rcases lt_or_ge 0 d with hd | hd
  · -- `v 0`, `v 2` on the same side of `ℝ v 1`
    exact m78_two_cone hd hb hv0 hv2 n1 n0 n2 ⟨by rw [dist_comm]; exact e01.1, by rw [dist_comm]; exact e01.2⟩
      e21 d02
  rcases lt_or_ge 0 c with hc | hc
  · -- `v 0`, `v 2` on the same side of `ℝ v 3`
    have hv0' : v0 = d • v3 + c • v1 := by rw [hv0, add_comm]
    have hv2' : v2 = b • v3 + a • v1 := by rw [hv2, add_comm]
    exact m78_two_cone hc ha hv0' hv2' n3 n0 n2 e30 e23' d02
  -- `-v 0` in the cone of `v 1`, `v 3`
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  rcases le_or_gt (a * (-d)) (b * (-c)) with hl | hl
  · refine m7_negc (x := v0) (y := v1) (z := v2) (g := -c + a * d / b) (h := -d / b) ?_ ?_ ?_ n0 n1 n2 e01.2
      e12.2
    · have : -c + a * d / b = (b * (-c) - a * (-d)) / b := by field_simp; ring
      rw [this]
      exact div_nonneg (by linarith) hb.le
    · exact div_nonneg (by linarith) hb.le
    · rw [hv0, hv2]
      ext i
      simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      ring
  · refine m7_negc (x := v0) (y := v3) (z := v2) (g := -d + b * c / a) (h := -c / a) ?_ ?_ ?_ n0 n3 n2
      (by rw [dist_comm]; exact e30.2) (by rw [dist_comm]; exact e23.2)
    · have : -d + b * c / a = (a * (-d) - b * (-c)) / a := by field_simp; ring
      rw [this]
      exact div_nonneg (by linarith) ha.le
    · exact div_nonneg (by linarith) ha.le
    · rw [hv0, hv2]
      ext i
      simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      ring

set_option maxHeartbeats 1000000 in
/-- **The angle at a straight vertex** `y = a x + b z` (`a, b ≥ 0`) with the standard edges `x y`, `y z` (norms in
`[2, 2h₀]`): `⟨x, z⟩ ≥ -0.92 |x| |z|`. -/
theorem m7_cos {x y z : R3} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : y = a • x + b • z)
    (nx : 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * h0) (ny : 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * h0) (nz : 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * h0)
    (hxy : dist x y ≤ 2 * h0) (hyz : dist y z ≤ 2 * h0) : -0.92 * (‖x‖ * ‖z‖) ≤ ⟪x, z⟫ := by
  have hh : h0 = 1.26 := rfl
  have I1 : 0.2 * (‖x‖ * ‖y‖) ≤ ⟪x, y⟫ := m7_cos_std nx ny hxy
  have I2 : 0.2 * (‖y‖ * ‖z‖) ≤ ⟪y, z⟫ := m7_cos_std ny nz hyz
  rw [hh] at nx ny nz hxy hyz
  have E1 : ⟪x, y⟫ = a * ‖x‖ ^ 2 + b * ⟪x, z⟫ := by
    rw [hy, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have E2 : ⟪y, z⟫ = a * ⟪x, z⟫ + b * ‖z‖ ^ 2 := by
    rw [hy, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have E3 : ‖y‖ ^ 2 = a * ⟪x, y⟫ + b * ⟪y, z⟫ := by
    have e : ⟪y, y⟫ = ⟪a • x + b • z, y⟫ := by rw [← hy]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm y z,
      real_inner_self_eq_norm_sq] at e
    exact e
  have CS : ⟪x, z⟫ ≤ ‖x‖ * ‖z‖ := real_inner_le_norm x z
  set X := ‖x‖ with hX
  set Y := ‖y‖ with hY
  set Z := ‖z‖ with hZ
  set C := ⟪x, z⟫ with hC
  have hX0 : 0 < X := by linarith [nx.1]
  have hY0 : 0 < Y := by linarith [ny.1]
  have hZ0 : 0 < Z := by linarith [nz.1]
  -- `D = XZ + C`, `s = aX + bZ`
  have hA : 0.4 * (X * Y * Z) ≤ (X * Z + C) * (a * X + b * Z) := by
    have k : (X * Z + C) * (a * X + b * Z) = Z * ⟪x, y⟫ + X * ⟪y, z⟫ := by rw [E1, E2]; ring
    have t1 := mul_le_mul_of_nonneg_left I1 hZ0.le
    have t2 := mul_le_mul_of_nonneg_left I2 hX0.le
    rw [k]
    linarith
  have hB : (X * Z + C) * (a * X + b * Z) ^ 2 ≤ 2 * (Y ^ 2 * (X * Z)) := by
    have k : 2 * (Y ^ 2 * (X * Z)) - (X * Z + C) * (a * X + b * Z) ^ 2 = (X * Z - C) * (a * X - b * Z) ^ 2 := by
      rw [E3, E1, E2]; ring
    have := mul_nonneg (sub_nonneg.mpr CS) (sq_nonneg (a * X - b * Z))
    linarith
  have hXYZ : 0 < X * Y * Z := by positivity
  have hs : 0 ≤ a * X + b * Z := by positivity
  have hDs : 0 < (X * Z + C) * (a * X + b * Z) := by linarith
  have hspos : 0 < a * X + b * Z := by
    rcases eq_or_lt_of_le hs with h | h
    · rw [← h, mul_zero] at hDs; exact absurd hDs (lt_irrefl 0)
    · exact h
  have hD : 0 < X * Z + C := by
    by_contra hneg
    push Not at hneg
    have := mul_nonpos_of_nonpos_of_nonneg hneg hspos.le
    linarith
  -- `(D s)² ≥ (0.4 XYZ)² = 0.08 XZ (2 Y² XZ) ≥ 0.08 XZ D s²`
  have h1 : (0.4 * (X * Y * Z)) ^ 2 ≤ ((X * Z + C) * (a * X + b * Z)) ^ 2 := pow_le_pow_left₀ (by positivity) hA 2
  have h2 : 0.08 * (X * Z) * ((X * Z + C) * (a * X + b * Z) ^ 2) ≤ 0.08 * (X * Z) * (2 * (Y ^ 2 * (X * Z))) :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have h3 : 0 ≤ (X * Z + C) * (a * X + b * Z) ^ 2 * ((X * Z + C) - 0.08 * (X * Z)) := by linarith
  have h4 : 0 < (X * Z + C) * (a * X + b * Z) ^ 2 := by positivity
  have h5 : 0 ≤ (X * Z + C) - 0.08 * (X * Z) := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg h4 hneg
    linarith
  linarith

end Kepler

#print axioms Kepler.m7_cone2
#print axioms Kepler.m7_no_opp
#print axioms Kepler.m7_cos
