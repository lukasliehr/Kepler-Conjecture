import Kepler.Analytic.Cells.Basic

/-!
# Section 5: the functions of the edge lengths, Lemma `2cell`, and the claims

* `tfun y = t(y)`, the value of `γ / α` for a 2-cell (Section 5.3), and **Lemma `2cell`** (`tfun_gt`,
  `tfun_nonneg`), proved here with bounds for `m₁`, `m₂` (`c1_bounds`, `c2_bounds`).
* The functions of the edge lengths `y = (y₁, …, y₆)` of a simplex (numbered as in Section 2), written with the
  functions of the list (`Kepler.Ineq`, variables `xᵢ = yᵢ²`): `dih1` (the dihedral angle along edge 1), `delta`,
  `rad2` (the squared circumradius), `eta` (the circumradius of a triangle), `gamma4` (`γ₄(y; L)`, the functional
  `γ` of a simplex, Lemma `gamma-formulas` (5)), `gamma3` (`γ₃(a, b, c; L)`, the simplex with squared edges
  `(2, 2, 2, a², b², c²)`, counted at the triangle only, Lemma `gamma-formulas` (4)).
* The quantities of a cluster (Section 5.7): `kcount` (the number of critical edges), `betaY`, `g4 = γ₄/k + β`,
  `g3 = γ₃/k₃`, `dl` (the dihedral angle of a 3-cell along the spine) and `g23` (equation `g23`).
* **Computation `TSKAJXY`** (`ClaimTSK3`, `ClaimTSK4`) and **Computation `cluster`** (Q1)-(Q13) (`ClaimQ1`, …,
  `ClaimQ13`) as statements about these real functions. They are derived from entries of (C1) in Section 5.7.
-/

namespace Kepler

open scoped Real

namespace Cells

open Ineq

/-! ## Bounds for the constants -/

theorem sqrt8_sq : Ineq.sqrt8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)

theorem sqrt8_pos : 0 < Ineq.sqrt8 := Real.sqrt_pos.mpr (by norm_num)

theorem w_bounds : 0.35355 < Ineq.sqrt8⁻¹ ∧ Ineq.sqrt8⁻¹ < 0.35356 := by
  have hpos : 0 < Ineq.sqrt8⁻¹ := inv_pos.mpr sqrt8_pos
  have hw2 : Ineq.sqrt8⁻¹ * Ineq.sqrt8⁻¹ = 1 / 8 := by
    rw [← mul_inv, ← sq, sqrt8_sq]
    norm_num
  constructor <;> nlinarith

/-- `0.55126 < σ₀ < 0.55136` (`σ₀ = π/2 - 3 arctan (1/√8)`, the series of `arctan` to `w⁷`). -/
theorem sol0_fine : 0.55126 < Ineq.sol0 ∧ Ineq.sol0 < 0.55136 := by
  set w := Ineq.sqrt8⁻¹ with hw
  obtain ⟨hw1, hw2⟩ := w_bounds
  have hwpos : 0 < w := by linarith
  have hw2' : w * w = 1 / 8 := by
    rw [hw, ← mul_inv, ← sq, sqrt8_sq]
    norm_num
  have h := Kepler.Nonlinear.arctan_sub_atanPoly_le 3 hwpos.le
  have hp : Kepler.Nonlinear.atanPoly 3 w = w - w ^ 3 / 3 + w ^ 5 / 5 - w ^ 7 / 7 := by
    simp [Kepler.Nonlinear.atanPoly, Finset.sum_range_succ]
    ring
  have h3 : w ^ 3 = w * (1 / 8) := by rw [pow_succ, sq, hw2']; ring
  have h5 : w ^ 5 = w * (1 / 64) := by
    rw [show 5 = 2 + 2 + 1 by norm_num, pow_add, pow_add, sq, hw2']
    ring
  have h7 : w ^ 7 = w * (1 / 512) := by
    rw [show 7 = 2 + 2 + 2 + 1 by norm_num, pow_add, pow_add, pow_add, sq, hw2']
    ring
  have h9 : w ^ (2 * 3 + 3) = w * (1 / 4096) := by
    rw [show 2 * 3 + 3 = 2 + 2 + 2 + 2 + 1 by norm_num, pow_add, pow_add, pow_add, pow_add, sq, hw2']
    ring
  rw [hp, h3, h5, h7, h9] at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  rw [sol0_eq]
  push_cast at hl hu
  constructor <;> nlinarith

theorem tau0_bounds : 1.5383 < Ineq.tau0 ∧ Ineq.tau0 < 1.5425 := by
  obtain ⟨h1, h2⟩ := sol0_fine
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  unfold Ineq.tau0
  constructor <;> linarith

theorem sqrt8_bounds : 2.8284 < Ineq.sqrt8 ∧ Ineq.sqrt8 < 2.8285 := by
  have h := sqrt8_sq
  have hp := sqrt8_pos
  constructor <;> nlinarith

theorem sqrt2_bounds : 1.4142 < Ineq.sqrt2 ∧ Ineq.sqrt2 < 1.4143 := by
  have h : Ineq.sqrt2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Ineq.sqrt2 := Real.sqrt_pos.mpr (by norm_num)
  constructor <;> nlinarith

theorem mm1_bounds : 1.0108 < Ineq.mm1 ∧ Ineq.mm1 < 1.0139 := by
  obtain ⟨s1, s2⟩ := sol0_fine
  obtain ⟨t1, t2⟩ := tau0_bounds
  obtain ⟨r1, r2⟩ := sqrt8_bounds
  unfold Ineq.mm1
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    nlinarith
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith

theorem mm2_bounds : 0.0253 < Ineq.mm2 ∧ Ineq.mm2 < 0.0256 := by
  obtain ⟨s1, s2⟩ := sol0_fine
  obtain ⟨t1, t2⟩ := tau0_bounds
  obtain ⟨r1, r2⟩ := sqrt2_bounds
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  unfold Ineq.mm2
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    nlinarith
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith

/-- `c₁ = 4 m₁ / π ∈ (1.28, 1.30)`. -/
theorem c1_bounds : 1.28 < 4 * Ineq.mm1 / π ∧ 4 * Ineq.mm1 / π < 1.30 := by
  obtain ⟨m1, m2⟩ := mm1_bounds
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]
    nlinarith
  · rw [div_lt_iff₀ Real.pi_pos]
    nlinarith

/-- `c₂ = 8 m₂ / π ∈ (0.06, 0.07)`. -/
theorem c2_bounds : 0.06 < 8 * Ineq.mm2 / π ∧ 8 * Ineq.mm2 / π < 0.07 := by
  obtain ⟨m1, m2⟩ := mm2_bounds
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]
    nlinarith
  · rw [div_lt_iff₀ Real.pi_pos]
    nlinarith

/-- `2 m₁ / π < 2√2/3`: the 1-cells have `γ ≥ 0` (Lemma `gamma-formulas` (2)). -/
theorem two_mm1_div_pi_lt : 2 * Ineq.mm1 / π < 2 * Real.sqrt 2 / 3 := by
  obtain ⟨c1, c2⟩ := c1_bounds
  have h : 2 * Ineq.mm1 / π = (4 * Ineq.mm1 / π) / 2 := by ring
  have hs : 1.4142 < Real.sqrt 2 := sqrt2_bounds.1
  rw [h]
  linarith

/-! ## Lemma `2cell` -/

/-- `t(y) = (8 - y²) y / 24 - (4 m₁/π)(1 - y/√8) + (8 m₂/π) L(y/2)`: a 2-cell with edge `y` and angle `α` has
`γ = α t(y)` (Lemma `gamma-formulas` (3)). -/
noncomputable def tfun (y : ℝ) : ℝ :=
  (8 - y ^ 2) * y / 24 - 4 * Ineq.mm1 / π * (1 - y / Ineq.sqrt8) + 8 * Ineq.mm2 / π * Lfun (y / 2)

/-- The chord inequality for `f(y) = (8y - y³)/24 + p + q y` (concave for `y > 0`). -/
theorem chord_identity (p q a b y : ℝ) :
    (b - a) * ((8 * y - y ^ 3) / 24 + p + q * y) - (b - y) * ((8 * a - a ^ 3) / 24 + p + q * a) -
      (y - a) * ((8 * b - b ^ 3) / 24 + p + q * b) = (b - a) * (y - a) * (b - y) * (y + a + b) / 24 := by
  ring

theorem chord_ge {p q a b y m : ℝ} (ha : 0 < a) (hab : a < b) (hy1 : a ≤ y) (hy2 : y ≤ b)
    (hfa : m ≤ (8 * a - a ^ 3) / 24 + p + q * a) (hfb : m ≤ (8 * b - b ^ 3) / 24 + p + q * b) :
    m ≤ (8 * y - y ^ 3) / 24 + p + q * y := by
  have hid := chord_identity p q a b y
  have hnn : 0 ≤ (b - a) * (y - a) * (b - y) * (y + a + b) / 24 := by
    apply div_nonneg _ (by norm_num)
    apply mul_nonneg (mul_nonneg (mul_nonneg _ _) _) _ <;> linarith
  have h1 : (b - y) * m ≤ (b - y) * ((8 * a - a ^ 3) / 24 + p + q * a) :=
    mul_le_mul_of_nonneg_left hfa (by linarith)
  have h2 : (y - a) * m ≤ (y - a) * ((8 * b - b ^ 3) / 24 + p + q * b) :=
    mul_le_mul_of_nonneg_left hfb (by linarith)
  have h3 : (b - a) * m ≤ (b - a) * ((8 * y - y ^ 3) / 24 + p + q * y) := by nlinarith
  exact le_of_mul_le_mul_left h3 (by linarith)

theorem tfun_eq_low {y : ℝ} (hy : y ≤ 2 * 1.26) :
    tfun y = (8 * y - y ^ 3) / 24 + (-(4 * Ineq.mm1 / π) + 8 * Ineq.mm2 / π * (1.26 / 0.26)) +
      (4 * Ineq.mm1 / π * Ineq.sqrt8⁻¹ - 8 * Ineq.mm2 / π * (1 / 2 / 0.26)) * y := by
  unfold tfun
  rw [Lfun_of_le (by unfold h0; linarith)]
  unfold h0
  rw [div_eq_mul_inv y Ineq.sqrt8]
  ring

theorem tfun_eq_high {y : ℝ} (hy : 2 * 1.26 ≤ y) :
    tfun y = (8 * y - y ^ 3) / 24 + (-(4 * Ineq.mm1 / π)) + (4 * Ineq.mm1 / π * Ineq.sqrt8⁻¹) * y := by
  unfold tfun
  rw [Lfun_of_ge (by unfold h0; linarith)]
  rw [div_eq_mul_inv y Ineq.sqrt8]
  ring

/-- **Lemma `2cell`**, first part: `t(y) > 0.008` for `2 ≤ y ≤ 2 h₊`. -/
theorem tfun_gt {y : ℝ} (h1 : 2 ≤ y) (h2 : y ≤ 2 * hp) : 0.008 < tfun y := by
  obtain ⟨c1l, c1u⟩ := c1_bounds
  obtain ⟨c2l, c2u⟩ := c2_bounds
  obtain ⟨wl, wu⟩ := w_bounds
  set c1 := 4 * Ineq.mm1 / π
  set c2 := 8 * Ineq.mm2 / π
  set w := Ineq.sqrt8⁻¹
  have hc1w : c1 * w < 1.30 * 0.35356 := by nlinarith
  have hc1w' : 1.28 * 0.35355 < c1 * w := by nlinarith
  rw [hp_eq] at h2
  rcases le_or_gt y (2 * 1.26) with hy | hy
  · rw [tfun_eq_low hy]
    -- the chord between `2` and `2.52`
    refine lt_of_lt_of_le ?_ (chord_ge (m := 0.0081) (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 2 * 1.26)
      h1 hy ?_ ?_)
    · norm_num
    · nlinarith
    · nlinarith
  · rw [tfun_eq_high hy.le]
    refine lt_of_lt_of_le ?_ (chord_ge (m := 0.0081) (by norm_num : (0 : ℝ) < 2 * 1.26)
      (by norm_num : (2 * 1.26 : ℝ) < 2 * 1.3254) hy.le h2 ?_ ?_)
    · norm_num
    · nlinarith
    · nlinarith

/-- **Lemma `2cell`**, second part: `t(y) ≥ 0` for `2 h₊ ≤ y ≤ √8`. -/
theorem tfun_nonneg {y : ℝ} (h1 : 2 * hp ≤ y) (h2 : y ≤ Ineq.sqrt8) : 0 ≤ tfun y := by
  obtain ⟨c1l, c1u⟩ := c1_bounds
  obtain ⟨wl, wu⟩ := w_bounds
  obtain ⟨sl, su⟩ := sqrt8_bounds
  set c1 := 4 * Ineq.mm1 / π
  set w := Ineq.sqrt8⁻¹
  have hc1w : c1 * w < 1.30 * 0.35356 := by nlinarith
  have hc1w' : 1.28 * 0.35355 < c1 * w := by nlinarith
  rw [hp_eq] at h1
  rw [tfun_eq_high (by linarith)]
  have hs3 : Ineq.sqrt8 ^ 3 = 8 * Ineq.sqrt8 := by
    rw [pow_succ, sqrt8_sq]
  have hsw : Ineq.sqrt8 * w = 1 := mul_inv_cancel₀ sqrt8_pos.ne'
  refine chord_ge (by norm_num : (0 : ℝ) < 2 * 1.3254) (by linarith) h1 h2 ?_ ?_
  · nlinarith
  · rw [hs3]
    nlinarith

/-- `t(y) ≥ 0` on `[2, √8]`. -/
theorem tfun_nonneg' {y : ℝ} (h1 : 2 ≤ y) (h2 : y ≤ Ineq.sqrt8) : 0 ≤ tfun y := by
  rcases le_or_gt y (2 * hp) with h | h
  · exact (tfun_gt h1 h).le.trans' (by norm_num)
  · exact tfun_nonneg h.le h2

/-! ## Functions of the edge lengths -/

/-- The dihedral angle along edge 1 of a simplex with edge lengths `y` (Lemma `CM` (3); it is the geometric
dihedral angle when `Δ > 0`, `dihV_eq_dihatn`). -/
noncomputable def dih1 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)

/-- `Δ(y)`. -/
noncomputable def delta (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)

/-- The squared circumradius `R(y)² = ρ / (4 Δ)` (Lemma `CM` (6)). -/
noncomputable def rad2 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  rad2_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)

/-- The circumradius `η(a, b, c)` of a triangle with sides `a, b, c`. -/
noncomputable def eta (a b c : ℝ) : ℝ := eta_x (a ^ 2) (b ^ 2) (c ^ 2)

/-- **`γ₄(y; L)`**: the value of `γ` for the simplex with edge lengths `y`: volume, the four solid angles (each the
sum of the three dihedral angles at the vertex minus `π`, Lemma `CM` (5)) and the six dihedral angles. -/
noncomputable def gamma4 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  vol_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) -
    2 * Ineq.mm1 / π *
      ((dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
          dih2atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
          dih3atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) - π) +
        (dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
          dih5atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
          dih6atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) - π) +
        (dih2atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
          dih4atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
          dih6atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) - π) +
        (dih3atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
          dih4atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
          dih5atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) - π)) +
    8 * Ineq.mm2 / π *
      (dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * Lfun (y1 / 2) +
        dih2atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * Lfun (y2 / 2) +
        dih3atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * Lfun (y3 / 2) +
        dih4atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * Lfun (y4 / 2) +
        dih5atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * Lfun (y5 / 2) +
        dih6atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * Lfun (y6 / 2))

/-- **`γ₃(a, b, c; L)`**: the value of `γ` for the simplex `ξ v₁ v₂ v₃` with `|ξ - vᵢ| = √2` and the triangle
`v₁ v₂ v₃` with sides `|v₂ v₃| = a`, `|v₁ v₃| = b`, `|v₁ v₂| = c` (squared edges `(2, 2, 2, a², b², c²)`), counting
the solid angles at `v₁, v₂, v₃` and the dihedral angles along the edges of the triangle. -/
noncomputable def gamma3 (a b c : ℝ) : ℝ :=
  vol_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) -
    2 * Ineq.mm1 / π *
      ((dihatn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) + dih5atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) +
          dih6atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) - π) +
        (dih2atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) + dih4atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) +
          dih6atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) - π) +
        (dih3atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) + dih4atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) +
          dih5atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) - π)) +
    8 * Ineq.mm2 / π *
      (dih4atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) * Lfun (a / 2) +
        dih5atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) * Lfun (b / 2) +
        dih6atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) * Lfun (c / 2))

/-- A critical length: `y ∈ [2h₋, 2h₊]`. -/
abbrev CritY (y : ℝ) : Prop := 2 * hm ≤ y ∧ y ≤ 2 * hp

/-- The number of critical edges of a simplex. -/
noncomputable def kcount (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  (if CritY y1 then 1 else 0) + (if CritY y2 then 1 else 0) + (if CritY y3 then 1 else 0) +
    (if CritY y4 then 1 else 0) + (if CritY y5 then 1 else 0) + (if CritY y6 then 1 else 0)

/-- The number of critical edges of a triangle. -/
noncomputable def k3 (a b c : ℝ) : ℝ :=
  (if CritY a then 1 else 0) + (if CritY b then 1 else 0) + (if CritY c then 1 else 0)

/-- `β(e, X)` for the 4-cell with edge lengths `y` and `e` the edge 1: a `β`-cell has `y₄` critical and
`y₂, y₃, y₅, y₆` subcritical. -/
noncomputable def betaY (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  if CritY y4 ∧ y2 < 2 * hm ∧ y3 < 2 * hm ∧ y5 < 2 * hm ∧ y6 < 2 * hm then
    bump (y1 / 2) - bump (y4 / 2) else 0

/-- The contribution `g = γ₄/k + β` of a 4-cell to a cluster. -/
noncomputable def g4 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  gamma4 y1 y2 y3 y4 y5 y6 / kcount y1 y2 y3 y4 y5 y6 + betaY y1 y2 y3 y4 y5 y6

/-- The contribution `g₃(ℓ) = γ₃/k₃` of the 3-cell at a leaf `ℓ` with sides `y₁, a, b`. -/
noncomputable def g3 (y1 a b : ℝ) : ℝ := gamma3 y1 a b / k3 y1 a b

/-- The dihedral angle `d(ℓ) = dih₁(y₁, a, √2, √2, √2, b)` of the 3-cell at the leaf `(y₁, a, b)` along the spine. -/
noncomputable def dl (y1 a b : ℝ) : ℝ := dihatn_x (y1 ^ 2) (a ^ 2) 2 2 2 (b ^ 2)

/-- The contribution of a 23-cell with leaves `(y₁, a, b)`, `(y₁, a', b')` and azimuth `α` (equation `g23`). -/
noncomputable def g23 (y1 a b a' b' α : ℝ) : ℝ :=
  g3 y1 a b + g3 y1 a' b' + (α - dl y1 a b - dl y1 a' b') * tfun y1

theorem dihatn_nonneg (x1 x2 x3 x4 x5 x6 : ℝ) : 0 ≤ dihatn_x x1 x2 x3 x4 x5 x6 := by
  unfold dihatn_x
  linarith [Real.neg_pi_div_two_lt_arctan
    ((-(delta_x4 x1 x2 x3 x4 x5 x6)) / Real.sqrt ((4 : ℝ) * x1 * delta_x x1 x2 x3 x4 x5 x6))]

theorem dl_nonneg (y1 a b : ℝ) : 0 ≤ dl y1 a b := dihatn_nonneg _ _ _ _ _ _

/-! ## The claims (Computations `TSKAJXY` and `cluster`) -/

/-- The constants `ε`, `a₅`, `b₅` of Section 5. -/
noncomputable def eps : ℝ := 0.0057
noncomputable def a5 : ℝ := 0.0560305
noncomputable def b5 : ℝ := -0.0445813

/-- The edge lengths of a 4-cell of a cluster (Section 5.7): the spine `y₁` critical, the other edges in `[2, √8)`,
`Δ > 0`, circumradius `< √2`, and the two faces through the spine (the leaves `(y₁, y₂, y₆)`, `(y₁, y₃, y₅)`) have
circumradius `< √2`. -/
structure Cell4 (y1 y2 y3 y4 y5 y6 : ℝ) : Prop where
  crit : CritY y1
  lo2 : 2 ≤ y2
  hi2 : y2 < Ineq.sqrt8
  lo3 : 2 ≤ y3
  hi3 : y3 < Ineq.sqrt8
  lo4 : 2 ≤ y4
  hi4 : y4 < Ineq.sqrt8
  lo5 : 2 ≤ y5
  hi5 : y5 < Ineq.sqrt8
  lo6 : 2 ≤ y6
  hi6 : y6 < Ineq.sqrt8
  delta_pos : 0 < delta y1 y2 y3 y4 y5 y6
  rad_lt : rad2 y1 y2 y3 y4 y5 y6 < 2
  eta_l : eta y1 y2 y6 < Real.sqrt 2
  eta_r : eta y1 y3 y5 < Real.sqrt 2

/-- A quarter: all edges other than the spine are subcritical. -/
def Quarter (y2 y3 y4 y5 y6 : ℝ) : Prop :=
  y2 < 2 * hm ∧ y3 < 2 * hm ∧ y4 < 2 * hm ∧ y5 < 2 * hm ∧ y6 < 2 * hm

/-- A leaf `(y₁, a, b)` of a critical edge: the triangle with the spine `y₁`, sides in `[2, √8)` and circumradius
`< √2`. -/
def Leaf (y1 a b : ℝ) : Prop :=
  CritY y1 ∧ 2 ≤ a ∧ a < Ineq.sqrt8 ∧ 2 ≤ b ∧ b < Ineq.sqrt8 ∧ eta y1 a b < Real.sqrt 2

/-- A small leaf: both edges other than the spine are subcritical. -/
def Small (a b : ℝ) : Prop := a < 2 * hm ∧ b < 2 * hm

/-- A leaf of type `η⁺`. -/
def EtaP (y1 a b : ℝ) : Prop := 1.34 < eta y1 a b

/-- A 23-cell with leaves `(y₁, a, b)` (at the start of the wedge) and `(y₁, a', b')` (at its end), azimuth `α`, and
`c` the distance of the two leaves: Lemma `wedges` (2) and Lemma `23cell`: if `α < π`, the simplex
`y = (y₁, a, a', c, b', b)` is not flat, its dihedral angle along the spine is `α`, its circumradius is `≥ √2`; and if
moreover `c > √8`, the simplex `y' = (y₁, a, a', √8, b', b)` (the end leaf turned towards the start leaf) is not flat,
has circumradius `≥ √2` and dihedral angle `< α`; and `c ≤ b + b'` (the face `u₁ vᵢ vᵢ₊₁` is a triangle). -/
def Wedge23 (y1 a b a' b' c α : ℝ) : Prop :=
  Leaf y1 a b ∧ Leaf y1 a' b' ∧ dl y1 a b + dl y1 a' b' ≤ α ∧
    (α < π → 2 ≤ c ∧ 0 < delta y1 a a' c b' b ∧ dih1 y1 a a' c b' b = α ∧ 2 ≤ rad2 y1 a a' c b' b ∧
      (Ineq.sqrt8 < c → 0 < delta y1 a a' Ineq.sqrt8 b' b ∧ 2 ≤ rad2 y1 a a' Ineq.sqrt8 b' b ∧
        dih1 y1 a a' Ineq.sqrt8 b' b < α) ∧ c ≤ b + b')

/-- **Computation `TSKAJXY`**, 3-cells: `γ₃ ≥ 0` for a triangle with sides in `[2, √8)`, none critical, and
circumradius `< √2`. -/
def ClaimTSK3 : Prop :=
  ∀ a b c : ℝ, 2 ≤ a → a < Ineq.sqrt8 → 2 ≤ b → b < Ineq.sqrt8 → 2 ≤ c → c < Ineq.sqrt8 →
    eta a b c < Real.sqrt 2 → ¬ CritY a → ¬ CritY b → ¬ CritY c → 0 ≤ gamma3 a b c

/-- **Computation `TSKAJXY`**, 4-cells: `γ₄ ≥ 0` for edge lengths in `[2, √8]`, none critical, `Δ > 0` and
circumradius `< √2`. -/
def ClaimTSK4 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 ≤ y1 → y1 ≤ Ineq.sqrt8 → 2 ≤ y2 → y2 ≤ Ineq.sqrt8 → 2 ≤ y3 → y3 ≤ Ineq.sqrt8 →
    2 ≤ y4 → y4 ≤ Ineq.sqrt8 → 2 ≤ y5 → y5 ≤ Ineq.sqrt8 → 2 ≤ y6 → y6 ≤ Ineq.sqrt8 →
    ¬ CritY y1 → ¬ CritY y2 → ¬ CritY y3 → ¬ CritY y4 → ¬ CritY y5 → ¬ CritY y6 →
    0 < delta y1 y2 y3 y4 y5 y6 → rad2 y1 y2 y3 y4 y5 y6 < 2 → 0 ≤ gamma4 y1 y2 y3 y4 y5 y6

/-- (Q1) A quarter has `g > -0.00569`. -/
def ClaimQ1 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, Cell4 y1 y2 y3 y4 y5 y6 → Quarter y2 y3 y4 y5 y6 → -0.00569 < g4 y1 y2 y3 y4 y5 y6

/-- (Q2) A quarter has `g > 0.042 α - 0.0659`, `g > 0.00609451 α - 0.0142852`, `g > 0.161517 - 0.119482 α`. -/
def ClaimQ2 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, Cell4 y1 y2 y3 y4 y5 y6 → Quarter y2 y3 y4 y5 y6 →
    0.042 * dih1 y1 y2 y3 y4 y5 y6 - 0.0659 < g4 y1 y2 y3 y4 y5 y6 ∧
    0.00609451 * dih1 y1 y2 y3 y4 y5 y6 - 0.0142852 < g4 y1 y2 y3 y4 y5 y6 ∧
    0.161517 - 0.119482 * dih1 y1 y2 y3 y4 y5 y6 < g4 y1 y2 y3 y4 y5 y6

/-- (Q3) A quarter with a leaf of type `η⁺` has `g > ε`. -/
def ClaimQ3 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, Cell4 y1 y2 y3 y4 y5 y6 → Quarter y2 y3 y4 y5 y6 →
    (EtaP y1 y2 y6 ∨ EtaP y1 y3 y5) → eps < g4 y1 y2 y3 y4 y5 y6

/-- (Q4), 4-cells: `α < 2.8`. -/
def ClaimQ4a : Prop := ∀ y1 y2 y3 y4 y5 y6 : ℝ, Cell4 y1 y2 y3 y4 y5 y6 → dih1 y1 y2 y3 y4 y5 y6 < 2.8

/-- (Q4), wedges of 23-cells: `α > 0.606`. -/
def ClaimQ4b : Prop := ∀ y1 a b a' b' c α : ℝ, Wedge23 y1 a b a' b' c α → 0.606 < α

/-- (Q5) A non-quarter has `g ≥ 0`; `g > ε` if `α ≥ 2.3`, and `g > ε` if exactly one leaf is small. -/
def ClaimQ5 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, Cell4 y1 y2 y3 y4 y5 y6 → ¬ Quarter y2 y3 y4 y5 y6 →
    0 ≤ g4 y1 y2 y3 y4 y5 y6 ∧ (2.3 ≤ dih1 y1 y2 y3 y4 y5 y6 → eps < g4 y1 y2 y3 y4 y5 y6) ∧
    (¬ (Small y2 y6 ↔ Small y3 y5) → eps < g4 y1 y2 y3 y4 y5 y6)

/-- (Q6) A non-quarter with two small leaves has `g > 0.213849 - 0.119482 α`, and if `y₄ > 2h₊`,
`g > 0.00457511 + 0.00609451 α`. -/
def ClaimQ6 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, Cell4 y1 y2 y3 y4 y5 y6 → ¬ Quarter y2 y3 y4 y5 y6 → Small y2 y6 → Small y3 y5 →
    0.213849 - 0.119482 * dih1 y1 y2 y3 y4 y5 y6 < g4 y1 y2 y3 y4 y5 y6 ∧
    (2 * hp < y4 → 0.00457511 + 0.00609451 * dih1 y1 y2 y3 y4 y5 y6 < g4 y1 y2 y3 y4 y5 y6)

/-- (Q7) Every 4-cell has `g > a₅ + b₅ α`. -/
def ClaimQ7 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, Cell4 y1 y2 y3 y4 y5 y6 → a5 + b5 * dih1 y1 y2 y3 y4 y5 y6 < g4 y1 y2 y3 y4 y5 y6

/-- (Q8) The 3-cell at a leaf `ℓ` has `γ wt ≥ 0.008 dih(X, e)`. -/
def ClaimQ8 : Prop := ∀ y1 a b : ℝ, Leaf y1 a b → 0.008 * dl y1 a b ≤ g3 y1 a b

/-- (Q9) A 4-cell sharing the leaf `ℓ` with a 23-cell: `g₄ + g₃(ℓ) > 0` for a quarter, `> ε` for a non-quarter
with two small leaves (both leaves of the 4-cell). -/
def ClaimQ9 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, Cell4 y1 y2 y3 y4 y5 y6 →
    (Quarter y2 y3 y4 y5 y6 →
      0 < g4 y1 y2 y3 y4 y5 y6 + g3 y1 y2 y6 ∧ 0 < g4 y1 y2 y3 y4 y5 y6 + g3 y1 y3 y5) ∧
    (¬ Quarter y2 y3 y4 y5 y6 → Small y2 y6 → Small y3 y5 →
      eps < g4 y1 y2 y3 y4 y5 y6 + g3 y1 y2 y6 ∧ eps < g4 y1 y2 y3 y4 y5 y6 + g3 y1 y3 y5)

/-- (Q10) A 23-cell with `α ≤ 1.074` and a small leaf of type `η⁻` has `g > a₅ + b₅ α`. -/
def ClaimQ10 : Prop :=
  ∀ y1 a b a' b' c α : ℝ, Wedge23 y1 a b a' b' c α → α ≤ 1.074 →
    ((Small a b ∧ ¬ EtaP y1 a b) ∨ (Small a' b' ∧ ¬ EtaP y1 a' b')) → a5 + b5 * α < g23 y1 a b a' b' α

/-- (Q11) A 23-cell with two small leaves of type `η⁻` and `1.946 ≤ α ≤ 2.089` has `g > 3ε`. -/
def ClaimQ11 : Prop :=
  ∀ y1 a b a' b' c α : ℝ, Wedge23 y1 a b a' b' c α → Small a b → ¬ EtaP y1 a b → Small a' b' →
    ¬ EtaP y1 a' b' → 1.946 ≤ α → α ≤ 2.089 → 3 * eps < g23 y1 a b a' b' α

/-- (Q12) A leaf that is not small has type `η⁺`. -/
def ClaimQ12 : Prop := ∀ y1 a b : ℝ, Leaf y1 a b → ¬ Small a b → EtaP y1 a b

/-- (Q13) Four 4-cells around the spine, three quarters and a `β`-cell (the cell `0`: `y₄ ∈ [2h₋, 2h₊]`, the other
edges subcritical): `Σ g > 0`. The cell `i` has the leaves `(y₁, aᵢ, bᵢ)` and `(y₁, aᵢ₊₁, bᵢ₊₁)` and `y₄ = cᵢ`. -/
def ClaimQ13 : Prop :=
  ∀ y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ,
    Cell4 y1 a0 a1 c0 b1 b0 → Cell4 y1 a1 a2 c1 b2 b1 → Cell4 y1 a2 a3 c2 b3 b2 → Cell4 y1 a3 a0 c3 b0 b3 →
    dih1 y1 a0 a1 c0 b1 b0 + dih1 y1 a1 a2 c1 b2 b1 + dih1 y1 a2 a3 c2 b3 b2 + dih1 y1 a3 a0 c3 b0 b3 = 2 * π →
    Small a0 b0 → Small a1 b1 → c0 ≤ 2 * hp → ¬ Quarter a0 a1 c0 b1 b0 →
    Quarter a1 a2 c1 b2 b1 → Quarter a2 a3 c2 b3 b2 → Quarter a3 a0 c3 b0 b3 →
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3

/-- **Computation `cluster`**: the items (Q1) to (Q13). -/
structure ClusterClaims : Prop where
  q1 : ClaimQ1
  q2 : ClaimQ2
  q3 : ClaimQ3
  q4a : ClaimQ4a
  q4b : ClaimQ4b
  q5 : ClaimQ5
  q6 : ClaimQ6
  q7 : ClaimQ7
  q8 : ClaimQ8
  q9 : ClaimQ9
  q10 : ClaimQ10
  q11 : ClaimQ11
  q12 : ClaimQ12
  q13 : ClaimQ13

end Cells

end Kepler
