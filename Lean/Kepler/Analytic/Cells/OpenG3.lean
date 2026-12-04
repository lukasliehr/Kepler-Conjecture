import Kepler.Analytic.Cells.OpenSol
import Kepler.Analytic.Cells.ClaimsQ9

/-!
# Computation `TSKAJXY` for 3-cells and (Q8), from the rescaled form of `γ₃`

* `gamma3_rescaled`: for a triangle with sides `a, b, c ∈ [2, √8)` and `Δ(2, 2, 2, a², b², c²) > 0`,
  `γ₃(a, b, c) = √Δ · G₃`, `G₃ = gamma3f_x_div_sqrtdelta w₁ w₂ w₃ …` with the weights `wᵢ` of the list
  (`L(y/2) = lfun(y/2) · w`). The triangle is acute (`c² < 8 ≤ a² + b²`), so at each of its vertices `a > 0`
  (`eulerA_tri`) and Eriksson's formula applies (`sol_eriksson`), and along each of its edges `Δ₄ = a² (b² + c² - a²)
  > 0`, so the dihedral angles are rescaled (`dihatn_rescaled`).
* `gamma3_swap12`, `gamma3_swap23`: `γ₃` is symmetric.
* **`claimTSK3_of`** from `QZECFIC wt0 corner` (`Corner4`), `QZECFIC wt0` (620), `QZECFIC wt0 sqrt8` (621),
  `QZECFIC wt2 A split(3/4)` (627) and `CIHTIUM` (238), as in Section 5.7 (the third case there, two sides
  `> 2h₊`, uses `G₃/2 > 0.008 D ≥ 0`).
* **`claimQ8_of`** from `QZECFIC wt1` (622, 623), `QZECFIC wt2 A` (624 to 627) and `CIHTIUM`: the rescaled dihedral
  angle along the spine is `D`, `d(ℓ) = √Δ · D`. If the leaf is small, `k₃ = 1` and `G₃ > 0.008 D`; otherwise one
  side is `≥ 2h₋` (not both, `CIHTIUM`), `G₃/2 > 0.008 D`, and `g₃ = γ₃/k₃ ≥ γ₃/2` with `k₃ ∈ {1, 2}` (so `(g3pos)`
  is not needed here).
-/

namespace Kepler

open scoped Real

namespace Cells

open Ineq Kepler.Nonlinear

/-! ## Elementary facts -/

theorem sqrt8_eq_two_sqrt2 : Ineq.sqrt8 = 2 * Real.sqrt 2 := by
  unfold Ineq.sqrt8
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num) 2, Real.sqrt_sq (by norm_num)]

/-- `2 - (p - √2)² > 0` for `0 < p < √8`. -/
theorem two_sub_sq_pos {p : ℝ} (hp : 0 < p) (hp' : p < Ineq.sqrt8) : 0 < 2 - (p - Real.sqrt 2) ^ 2 := by
  rw [sqrt8_eq_two_sqrt2] at hp'
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have : (p - Real.sqrt 2) ^ 2 < Real.sqrt 2 ^ 2 := sq_lt_sq' (by linarith) (by linarith)
  linarith

/-- `r² - (p - q)² > 0` for `p, q ∈ [2, √8]`, `r ≥ 2`. -/
theorem tri_sq_pos {p q r : ℝ} (hp : 2 ≤ p) (hp' : p ≤ Ineq.sqrt8) (hq : 2 ≤ q) (hq' : q ≤ Ineq.sqrt8)
    (hr : 2 ≤ r) : 0 < r ^ 2 - (p - q) ^ 2 := by
  have hs := sqrt8_bounds
  have : (p - q) ^ 2 < r ^ 2 := sq_lt_sq' (by linarith) (by linarith)
  linarith

/-- The hypothesis `λ > 0` of `sol_eriksson` at a vertex of the triangle of a 3-cell. -/
theorem lam_tri {p q r : ℝ} (hp : 2 ≤ p) (hp' : p < Ineq.sqrt8) (hq : 2 ≤ q) (hq' : q < Ineq.sqrt8)
    (hr : 2 ≤ r) :
    0 < (2 - (Real.sqrt (p ^ 2) - Real.sqrt 2) ^ 2) * (r ^ 2 - (Real.sqrt (p ^ 2) - Real.sqrt (q ^ 2)) ^ 2) *
      (2 - (Real.sqrt 2 - Real.sqrt (q ^ 2)) ^ 2) := by
  rw [Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith)]
  have h1 := two_sub_sq_pos (by linarith) hp'
  have h2 := tri_sq_pos hp hp'.le hq hq'.le hr
  have h3 : 0 < 2 - (Real.sqrt 2 - q) ^ 2 := by
    rw [show (Real.sqrt 2 - q) ^ 2 = (q - Real.sqrt 2) ^ 2 by ring]
    exact two_sub_sq_pos (by linarith) hq'
  exact mul_pos (mul_pos h1 h2) h3

/-- `a > 0` at a vertex of the triangle of a 3-cell, where the sides `p, q` meet (`r² < p² + q²`). -/
theorem eulerA_tri {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hpqr : r ^ 2 < p ^ 2 + q ^ 2) :
    0 < eulerA_x (p ^ 2) 2 (q ^ 2) 2 (r ^ 2) 2 := by
  unfold eulerA_x
  rw [Real.sqrt_sq hp.le, Real.sqrt_sq hq.le]
  have s2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have t1 : 0 < p * Real.sqrt 2 * q := by positivity
  have t2 : 0 < p * q ^ 2 / 2 := by positivity
  have t3 : 0 < Real.sqrt 2 * (p ^ 2 + q ^ 2 - r ^ 2) / 2 := div_pos (mul_pos s2 (by linarith)) two_pos
  have t4 : 0 < q * p ^ 2 / 2 := by positivity
  linarith

/-- `Δ₄` along an edge of the triangle of a 3-cell. -/
theorem delta_x4_tri (p q r : ℝ) :
    delta_x4 (p ^ 2) 2 (r ^ 2) 2 (q ^ 2) 2 = p ^ 2 * (q ^ 2 + r ^ 2 - p ^ 2) := by
  unfold delta_x4
  ring

theorem delta3_perm (a b c : ℝ) :
    delta_x (b ^ 2) 2 (a ^ 2) 2 (c ^ 2) 2 = delta_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) ∧
      delta_x (c ^ 2) 2 (b ^ 2) 2 (a ^ 2) 2 = delta_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) ∧
      delta_x (a ^ 2) 2 (c ^ 2) 2 (b ^ 2) 2 = delta_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold delta_x; ring)

theorem delta3_rel (a b c : ℝ) :
    delta_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) = delta_x (a ^ 2) (b ^ 2) 2 2 2 (c ^ 2) := by
  unfold delta_x
  ring

/-- The data of a triangle of a 3-cell: sides in `[2, √8)`, circumradius `< √2`. -/
structure Tri (a b c : ℝ) : Prop where
  la : 2 ≤ a
  ua : a < Ineq.sqrt8
  lb : 2 ≤ b
  ub : b < Ineq.sqrt8
  lc : 2 ≤ c
  uc : c < Ineq.sqrt8
  het : eta a b c < Real.sqrt 2

theorem Tri.swap12 {a b c : ℝ} (h : Tri a b c) : Tri b a c :=
  ⟨h.lb, h.ub, h.la, h.ua, h.lc, h.uc, by rw [eta_swap12]; exact h.het⟩

theorem Tri.swap23 {a b c : ℝ} (h : Tri a b c) : Tri a c b :=
  ⟨h.la, h.ua, h.lc, h.uc, h.lb, h.ub, by rw [eta_swap23]; exact h.het⟩

theorem Tri.delta_pos {a b c : ℝ} (h : Tri a b c) : 0 < delta_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) := by
  rw [delta3_rel]
  exact delta3_pos h.la h.ua h.lb h.ub h.lc h.uc h.het

theorem Tri.eta_sq {a b c : ℝ} (h : Tri a b c) : eta_x (a ^ 2) (b ^ 2) (c ^ 2) ^ 2 < 2 := by
  have h1 := h.het
  have h0 := eta_nonneg a b c
  unfold Cells.eta at h1 h0
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  nlinarith

theorem Tri.acute {a b c : ℝ} (h : Tri a b c) :
    c ^ 2 < a ^ 2 + b ^ 2 ∧ b ^ 2 < a ^ 2 + c ^ 2 ∧ a ^ 2 < b ^ 2 + c ^ 2 := by
  have s8 := sqrt8_sq
  have := h.la
  have := h.lb
  have := h.lc
  have ha8 : a ^ 2 < 8 := by nlinarith [h.ua]
  have hb8 : b ^ 2 < 8 := by nlinarith [h.ub]
  have hc8 : c ^ 2 < 8 := by nlinarith [h.uc]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-! ## The rescaled form of `γ₃` -/

/-- **`γ₃ = √Δ · G₃`.** -/
theorem gamma3_rescaled {a b c w1 w2 w3 u4 u5 u6 : ℝ} (h : Tri a b c)
    (hw1 : Lfun (a / 2) = lfun (a * 0.5) * w1) (hw2 : Lfun (b / 2) = lfun (b * 0.5) * w2)
    (hw3 : Lfun (c / 2) = lfun (c * 0.5) * w3) :
    gamma3 a b c = Real.sqrt (delta_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2)) *
      gamma3f_x_div_sqrtdelta w1 w2 w3 u4 u5 u6 (a ^ 2) (b ^ 2) (c ^ 2) := by
  have hΔ := h.delta_pos
  obtain ⟨ac1, ac2, ac3⟩ := h.acute
  have ha0 : 0 < a := by linarith [h.la]
  have hb0 : 0 < b := by linarith [h.lb]
  have hc0 : 0 < c := by linarith [h.lc]
  have hA : 0 < a ^ 2 := by positivity
  have hB : 0 < b ^ 2 := by positivity
  have hC : 0 < c ^ 2 := by positivity
  obtain ⟨d3, d1, d2⟩ := delta3_perm a b c
  -- the solid angles at the three vertices of the triangle
  have S3 := sol_eriksson (x1 := b ^ 2) (x2 := 2) (x3 := a ^ 2) (x4 := 2) (x5 := c ^ 2) (x6 := 2) hB two_pos hA
    (by rw [d3]; exact hΔ) (eulerA_tri hb0 ha0 (by linarith)) (lam_tri h.lb h.ub h.la h.ua h.lc)
  have S1 := sol_eriksson (x1 := c ^ 2) (x2 := 2) (x3 := b ^ 2) (x4 := 2) (x5 := a ^ 2) (x6 := 2) hC two_pos hB
    (by rw [d1]; exact hΔ) (eulerA_tri hc0 hb0 (by linarith)) (lam_tri h.lc h.uc h.lb h.ub h.la)
  have S2 := sol_eriksson (x1 := a ^ 2) (x2 := 2) (x3 := c ^ 2) (x4 := 2) (x5 := b ^ 2) (x6 := 2) hA two_pos hC
    (by rw [d2]; exact hΔ) (eulerA_tri ha0 hc0 (by linarith)) (lam_tri h.la h.ua h.lc h.uc h.lb)
  rw [d3] at S3
  rw [d1] at S1
  rw [d2] at S2
  have R1 : solA (c ^ 2) 2 (b ^ 2) 2 (a ^ 2) 2 = dihatn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) +
      dih5atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) + dih6atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) - π := by
    unfold solA dih2atn_x dih3atn_x dih5atn_x dih6atn_x
    rw [rel4 (a ^ 2) (b ^ 2) (c ^ 2), rel1 (b ^ 2) (c ^ 2) (a ^ 2)]
    ring
  have R2 : solA (a ^ 2) 2 (c ^ 2) 2 (b ^ 2) 2 = dih2atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) +
      dih4atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) + dih6atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) - π := by
    unfold solA dih2atn_x dih3atn_x dih4atn_x dih6atn_x
    rw [rel3 (c ^ 2) (a ^ 2) (b ^ 2), rel1 (c ^ 2) (a ^ 2) (b ^ 2)]
    ring
  have R3 : solA (b ^ 2) 2 (a ^ 2) 2 (c ^ 2) 2 = dih3atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) +
      dih4atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) + dih5atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) - π := by
    unfold solA dih2atn_x dih3atn_x dih4atn_x dih5atn_x
    rw [rel3 (a ^ 2) (b ^ 2) (c ^ 2), rel1 (a ^ 2) (b ^ 2) (c ^ 2)]
    ring
  -- the dihedral angles along the edges of the triangle
  have D4 : dih4atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) = Real.sqrt (delta_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2)) *
      dih_x_div_sqrtdelta_posbranch (a ^ 2) 2 (c ^ 2) 2 (b ^ 2) 2 := by
    unfold dih4atn_x
    rw [dihatn_rescaled (x2 := 2) (x3 := c ^ 2) (x4 := 2) (x5 := b ^ 2) (x6 := 2) hA (by rw [d2]; exact hΔ)
      (by rw [delta_x4_tri]; nlinarith), d2]
  have D5 : dih5atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) = Real.sqrt (delta_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2)) *
      dih_x_div_sqrtdelta_posbranch (b ^ 2) 2 (a ^ 2) 2 (c ^ 2) 2 := by
    unfold dih5atn_x
    rw [dihatn_rescaled (x2 := 2) (x3 := a ^ 2) (x4 := 2) (x5 := c ^ 2) (x6 := 2) hB (by rw [d3]; exact hΔ)
      (by rw [delta_x4_tri]; nlinarith), d3]
  have D6 : dih6atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) = Real.sqrt (delta_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2)) *
      dih_x_div_sqrtdelta_posbranch (c ^ 2) 2 (b ^ 2) 2 (a ^ 2) 2 := by
    unfold dih6atn_x
    rw [dihatn_rescaled (x2 := 2) (x3 := b ^ 2) (x4 := 2) (x5 := a ^ 2) (x6 := 2) hC (by rw [d1]; exact hΔ)
      (by rw [delta_x4_tri]; nlinarith), d1]
  have hg : gamma3 a b c = vol_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) -
      2 * Ineq.mm1 / π * (solA (c ^ 2) 2 (b ^ 2) 2 (a ^ 2) 2 + solA (a ^ 2) 2 (c ^ 2) 2 (b ^ 2) 2 +
        solA (b ^ 2) 2 (a ^ 2) 2 (c ^ 2) 2) +
      8 * Ineq.mm2 / π * (dih4atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) * Lfun (a / 2) +
        dih5atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) * Lfun (b / 2) +
        dih6atn_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) * Lfun (c / 2)) := by
    unfold gamma3
    rw [R1, R2, R3]
  rw [hg, S1, S2, S3, D4, D5, D6, hw1, hw2, hw3]
  unfold gamma3f_x_div_sqrtdelta vol_x
  rw [Real.sqrt_sq ha0.le, Real.sqrt_sq hb0.le, Real.sqrt_sq hc0.le]
  ring

theorem lfun_w1 {t : ℝ} (h : t ≤ 2 * 1.26) : Lfun (t / 2) = lfun (t * 0.5) * 1 := by
  rw [Lfun_of_le (by unfold h0; linarith)]
  unfold h0 lfun
  ring

theorem lfun_w0 {t : ℝ} (h : 2 * 1.26 ≤ t) : Lfun (t / 2) = lfun (t * 0.5) * 0 := by
  rw [Lfun_of_ge (by unfold h0; linarith)]
  ring

/-! ## Symmetries of `γ₃` -/

theorem vol3_swap12 (a b c : ℝ) : vol_x 2 2 2 (b ^ 2) (a ^ 2) (c ^ 2) = vol_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) := by
  unfold vol_x delta_x
  congr 2
  ring

theorem vol3_swap23 (a b c : ℝ) : vol_x 2 2 2 (a ^ 2) (c ^ 2) (b ^ 2) = vol_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) := by
  unfold vol_x delta_x
  congr 2
  ring

theorem gamma3_swap12 (a b c : ℝ) : gamma3 b a c = gamma3 a b c := by
  unfold gamma3
  rw [vol3_swap12]
  simp only [dih2atn_x, dih3atn_x, dih4atn_x, dih5atn_x, dih6atn_x]
  rw [dihatn_swapA 2 2 2 (b ^ 2) (c ^ 2) (a ^ 2), dihatn_swapA 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2),
    dihatn_swapA 2 2 2 (c ^ 2) (a ^ 2) (b ^ 2), dihatn_swapB (b ^ 2) 2 (a ^ 2) 2 (c ^ 2) 2,
    dihatn_swapB (a ^ 2) 2 (c ^ 2) 2 (b ^ 2) 2, dihatn_swapB (c ^ 2) 2 (b ^ 2) 2 (a ^ 2) 2]
  ring

theorem gamma3_swap23 (a b c : ℝ) : gamma3 a c b = gamma3 a b c := by
  unfold gamma3
  rw [vol3_swap23]
  simp only [dih2atn_x, dih3atn_x, dih4atn_x, dih5atn_x, dih6atn_x]
  rw [dihatn_swapA 2 2 2 (b ^ 2) (c ^ 2) (a ^ 2), dihatn_swapA 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2),
    dihatn_swapA 2 2 2 (c ^ 2) (a ^ 2) (b ^ 2), dihatn_swapB (b ^ 2) 2 (a ^ 2) 2 (c ^ 2) 2,
    dihatn_swapB (a ^ 2) 2 (c ^ 2) 2 (b ^ 2) 2, dihatn_swapB (c ^ 2) 2 (b ^ 2) 2 (a ^ 2) 2]
  ring

theorem gamma3_rot (a b c : ℝ) : gamma3 c a b = gamma3 a b c := by
  rw [gamma3_swap12 a c b, gamma3_swap23]

/-! ## Boxes -/

theorem bx_lo201 {y : ℝ} (h : 2.01 ≤ y) : (2.01 : ℝ) * 2.01 ≤ y ^ 2 := by nlinarith

theorem bx_hi201 {y : ℝ} (h0 : 0 ≤ y) (h : y ≤ 2.01) : y ^ 2 ≤ (2.01 : ℝ) * 2.01 := by nlinarith

/-! ## Computation `TSKAJXY` for 3-cells -/

theorem gamma3_nonneg_of {a b c w1 w2 w3 u4 u5 u6 : ℝ} (h : Tri a b c)
    (hw1 : Lfun (a / 2) = lfun (a * 0.5) * w1) (hw2 : Lfun (b / 2) = lfun (b * 0.5) * w2)
    (hw3 : Lfun (c / 2) = lfun (c * 0.5) * w3)
    (hG : 0 ≤ gamma3f_x_div_sqrtdelta w1 w2 w3 u4 u5 u6 (a ^ 2) (b ^ 2) (c ^ 2)) : 0 ≤ gamma3 a b c := by
  rw [gamma3_rescaled (u4 := u4) (u5 := u5) (u6 := u6) h hw1 hw2 hw3]
  exact mul_nonneg (Real.sqrt_nonneg _) hG

/-- Three sides `< 2.01`: `QZECFIC wt0 corner`. -/
theorem tsk3_tiny (hc4 : Corner4) {a b c : ℝ} (h : Tri a b c) (ha : a ≤ 2.01) (hb : b ≤ 2.01) (hc : c ≤ 2.01) :
    0 ≤ gamma3 a b c := by
  have := hm_bounds
  have H := hc4 1 1 1 (a ^ 2) (b ^ 2) (c ^ 2) (by norm_num) (by norm_num) (by norm_num)
    ⟨bx_lo4 h.la, bx_hi201 (by linarith [h.la]) ha⟩ ⟨bx_lo4 h.lb, bx_hi201 (by linarith [h.lb]) hb⟩
    ⟨bx_lo4 h.lc, bx_hi201 (by linarith [h.lc]) hc⟩
  exact gamma3_nonneg_of (u4 := 1) (u5 := 1) (u6 := 1) h (lfun_w1 (by linarith)) (lfun_w1 (by linarith))
    (lfun_w1 (by linarith)) (by linarith)

/-- Three sides `< 2h₋`, the first `≥ 2.01`: `QZECFIC wt0`. -/
theorem tsk3_small (h620 : Entry0620) {a b c : ℝ} (h : Tri a b c) (ha1 : 2.01 ≤ a) (ha : a < 2 * hm)
    (hb : b < 2 * hm) (hc : c < 2 * hm) : 0 ≤ gamma3 a b c := by
  have := hm_bounds
  have H := h620 1 1 1 (a ^ 2) (b ^ 2) (c ^ 2) (by norm_num) (by norm_num) (by norm_num)
    ⟨bx_lo201 ha1, bx_hihm (by linarith [h.la]) ha⟩ ⟨bx_lo4 h.lb, bx_hihm (by linarith [h.lb]) hb⟩
    ⟨bx_lo4 h.lc, bx_hihm (by linarith [h.lc]) hc⟩
  exact gamma3_nonneg_of (u4 := 1) (u5 := 1) (u6 := 1) h (lfun_w1 (by linarith)) (lfun_w1 (by linarith))
    (lfun_w1 (by linarith)) (by linarith)

/-- One side `> 2h₊`, the others `< 2h₋`: `QZECFIC wt0 sqrt8`. -/
theorem tsk3_one (h621 : Entry0621) {a b c : ℝ} (h : Tri a b c) (ha : 2 * hp < a) (hb : b < 2 * hm)
    (hc : c < 2 * hm) : 0 ≤ gamma3 a b c := by
  have := hm_bounds
  have hpe := hp_eq
  rcases h621 1 1 1 (a ^ 2) (b ^ 2) (c ^ 2) (by norm_num) (by norm_num) (by norm_num)
    ⟨bx_lohp ha.le, bx_hi8 (by linarith [h.la]) h.ua⟩ ⟨bx_lo4 h.lb, bx_hihm (by linarith [h.lb]) hb⟩
    ⟨bx_lo4 h.lc, bx_hihm (by linarith [h.lc]) hc⟩ with H | H
  · exact gamma3_nonneg_of (u4 := 1) (u5 := 1) (u6 := 1) h (lfun_w0 (by rw [hp_eq] at ha; linarith))
      (lfun_w1 (by linarith)) (lfun_w1 (by linarith)) (by linarith)
  · simp only [unit6] at H
    linarith [h.eta_sq]

/-- `D ≥ 0`: the rescaled dihedral angle along the side `a` of the triangle. -/
theorem dih4_div_nonneg {a b c : ℝ} (h : Tri a b c) :
    0 ≤ dih4_x_div_sqrtdelta_posbranch 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) := by
  have hΔ := h.delta_pos
  obtain ⟨-, -, d2⟩ := delta3_perm a b c
  obtain ⟨ac1, ac2, ac3⟩ := h.acute
  have ha0 : 0 < a := by linarith [h.la]
  have hA : 0 < a ^ 2 := by positivity
  have e := dihatn_rescaled (x2 := 2) (x3 := c ^ 2) (x4 := 2) (x5 := b ^ 2) (x6 := 2) hA (by rw [d2]; exact hΔ)
    (by rw [delta_x4_tri]; nlinarith)
  rw [d2] at e
  have hn := dihatn_nonneg (a ^ 2) 2 (c ^ 2) 2 (b ^ 2) 2
  have hs := Real.sqrt_pos.mpr hΔ
  unfold dih4_x_div_sqrtdelta_posbranch
  rw [e] at hn
  by_contra hneg
  push Not at hneg
  have : Real.sqrt (delta_x 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2)) *
      dih_x_div_sqrtdelta_posbranch (a ^ 2) 2 (c ^ 2) 2 (b ^ 2) 2 < 0 := mul_neg_of_pos_of_neg hs hneg
  linarith

/-- Two sides `> 2h₊`, the third `< 2h₋`: `QZECFIC wt2 A split(3/4)`, `G₃/2 > 0.008 D ≥ 0`. -/
theorem tsk3_two (h627 : Entry0627) {a b c : ℝ} (h : Tri a b c) (ha : 2 * hp < a) (hb : 2 * hp < b)
    (hc : c < 2 * hm) : 0 ≤ gamma3 a b c := by
  have := hm_bounds
  have hpe := hp_eq
  have hD := dih4_div_nonneg h
  rcases h627 2 2 2 (a ^ 2) (b ^ 2) (c ^ 2) (by norm_num) (by norm_num) (by norm_num)
    ⟨bx_lo252 (by rw [hp_eq] at ha; linarith), bx_hi8 (by linarith [h.la]) h.ua⟩
    ⟨bx_lo252 (by rw [hp_eq] at hb; linarith), bx_hi8 (by linarith [h.lb]) h.ub⟩
    ⟨bx_lo4 h.lc, bx_hihm (by linarith [h.lc]) hc⟩ with H | H
  · exact gamma3_nonneg_of (u4 := 2) (u5 := 2) (u6 := 2) h (lfun_w0 (by rw [hp_eq] at ha; linarith))
      (lfun_w0 (by rw [hp_eq] at hb; linarith)) (lfun_w1 (by linarith)) (by linarith)
  · simp only [unit6] at H
    linarith [h.eta_sq]

/-- **Computation `TSKAJXY` for 3-cells.** -/
theorem claimTSK3_of (h238 : Entry0238) (h620 : Entry0620) (h621 : Entry0621) (h627 : Entry0627)
    (hc4 : Corner4) : ClaimTSK3 := by
  intro a b c ha ha' hb hb' hc hc' heta hna hnb hnc
  have h : Tri a b c := ⟨ha, ha', hb, hb', hc, hc', heta⟩
  have hmb := hm_bounds
  -- not all three sides `≥ 2h₋` (`CIHTIUM`)
  have hnot : ¬ (2 * hm ≤ a ∧ 2 * hm ≤ b ∧ 2 * hm ≤ c) := by
    rintro ⟨h1, h2, h3⟩
    have H := h238 1 1 1 (a ^ 2) (b ^ 2) (c ^ 2) (by norm_num) (by norm_num) (by norm_num)
      ⟨bx_lohm h1, bx_hi8 (by linarith) ha'⟩ ⟨bx_lohm h2, bx_hi8 (by linarith) hb'⟩
      ⟨bx_lohm h3, bx_hi8 (by linarith) hc'⟩
    simp only [unit6] at H
    linarith [h.eta_sq]
  -- a side that is not critical is `< 2h₋` or `> 2h₊`
  have nc : ∀ y : ℝ, ¬ CritY y → y < 2 * hm ∨ 2 * hp < y := by
    intro y hy
    by_contra hh
    push Not at hh
    exact hy ⟨hh.1, hh.2⟩
  rcases nc a hna with A | A <;> rcases nc b hnb with B | B <;> rcases nc c hnc with C | C
  · -- all three small
    by_cases a1 : 2.01 ≤ a
    · exact tsk3_small h620 h a1 A B C
    by_cases b1 : 2.01 ≤ b
    · rw [← gamma3_swap12 a b c]
      exact tsk3_small h620 h.swap12 b1 B A C
    by_cases c1 : 2.01 ≤ c
    · rw [← gamma3_rot a b c]
      exact tsk3_small h620 h.swap23.swap12 c1 C A B
    push Not at a1 b1 c1
    exact tsk3_tiny hc4 h a1.le b1.le c1.le
  · rw [← gamma3_rot a b c]
    exact tsk3_one h621 h.swap23.swap12 C A B
  · rw [← gamma3_swap12 a b c]
    exact tsk3_one h621 h.swap12 B A C
  · rw [gamma3_rot b c a]
    exact tsk3_two h627 h.swap12.swap23 B C A
  · exact tsk3_one h621 h A B C
  · rw [← gamma3_swap23 a b c]
    exact tsk3_two h627 h.swap23 A C B
  · exact tsk3_two h627 h A B C
  · rw [hp_eq] at A B C
    exact absurd ⟨by linarith, by linarith, by linarith⟩ hnot

/-! ## (Q8) -/

/-- `d(ℓ) = √Δ · D` for the leaf `(y₁, a, b)`. -/
theorem dl_rescaled {y1 a b : ℝ} (h : Tri y1 a b) :
    dl y1 a b = Real.sqrt (delta_x 2 2 2 (y1 ^ 2) (a ^ 2) (b ^ 2)) *
      dih4_x_div_sqrtdelta_posbranch 2 2 2 (y1 ^ 2) (a ^ 2) (b ^ 2) := by
  have hΔ := h.delta_pos
  obtain ⟨-, -, d2⟩ := delta3_perm y1 a b
  obtain ⟨ac1, ac2, ac3⟩ := h.acute
  have hy0 : 0 < y1 := by linarith [h.la]
  have hY : 0 < y1 ^ 2 := by positivity
  unfold dl dih4_x_div_sqrtdelta_posbranch
  rw [rel1, dihatn_rescaled (x2 := 2) (x3 := b ^ 2) (x4 := 2) (x5 := a ^ 2) (x6 := 2) hY (by rw [d2]; exact hΔ)
    (by rw [delta_x4_tri]; nlinarith), d2]

/-- A small leaf: `γ₃ > 0.008 d(ℓ)` (`QZECFIC wt1`). -/
theorem q8_small (h622 : Entry0622) (h623 : Entry0623) {y1 a b : ℝ} (hc : CritY y1) (h : Tri y1 a b)
    (ha : a < 2 * hm) (hb : b < 2 * hm) : 0.008 * dl y1 a b < gamma3 y1 a b := by
  have := hm_bounds
  have hpe := hp_eq
  have hs := Real.sqrt_pos.mpr h.delta_pos
  have hy0 : 0 ≤ y1 := by linarith [h.la]
  rw [dl_rescaled h]
  rcases le_total y1 (2 * 1.26) with L | H1
  · rw [gamma3_rescaled (u4 := 2) (u5 := 2) (u6 := 2) h (lfun_w1 L) (lfun_w1 (by linarith))
      (lfun_w1 (by linarith))]
    rcases h622 2 2 2 (y1 ^ 2) (a ^ 2) (b ^ 2) (by norm_num) (by norm_num) (by norm_num)
      ⟨bx_lohm hc.1, bx_hi252 hy0 L⟩ ⟨bx_lo4 h.lb, bx_hihm (by linarith [h.lb]) ha⟩
      ⟨bx_lo4 h.lc, bx_hihm (by linarith [h.lc]) hb⟩ with H | H
    · have : 0.008 * dih4_x_div_sqrtdelta_posbranch 2 2 2 (y1 ^ 2) (a ^ 2) (b ^ 2) <
          gamma3f_x_div_sqrtdelta 1 1 1 2 2 2 (y1 ^ 2) (a ^ 2) (b ^ 2) := by linarith
      nlinarith
    · simp only [unit6] at H
      linarith [h.eta_sq]
  · rw [gamma3_rescaled (u4 := 2) (u5 := 2) (u6 := 2) h (lfun_w0 H1) (lfun_w1 (by linarith))
      (lfun_w1 (by linarith))]
    rcases h623 2 2 2 (y1 ^ 2) (a ^ 2) (b ^ 2) (by norm_num) (by norm_num) (by norm_num)
      ⟨bx_lo252 H1, bx_hihp hy0 hc.2⟩ ⟨bx_lo4 h.lb, bx_hihm (by linarith [h.lb]) ha⟩
      ⟨bx_lo4 h.lc, bx_hihm (by linarith [h.lc]) hb⟩ with H | H
    · have : 0.008 * dih4_x_div_sqrtdelta_posbranch 2 2 2 (y1 ^ 2) (a ^ 2) (b ^ 2) <
          gamma3f_x_div_sqrtdelta 0 1 1 2 2 2 (y1 ^ 2) (a ^ 2) (b ^ 2) := by linarith
      nlinarith
    · simp only [unit6] at H
      linarith [h.eta_sq]

/-- A leaf with `a ≥ 2h₋ > b`: `γ₃/2 > 0.008 d(ℓ)` (`QZECFIC wt2 A`). -/
theorem q8_one (h624 : Entry0624) (h625 : Entry0625) (h626 : Entry0626) (h627 : Entry0627) {y1 a b : ℝ}
    (hc : CritY y1) (h : Tri y1 a b) (ha : 2 * hm ≤ a) (hb : b < 2 * hm) :
    0.008 * dl y1 a b < gamma3 y1 a b / 2 := by
  have := hm_bounds
  have hpe := hp_eq
  have hs := Real.sqrt_pos.mpr h.delta_pos
  have hy0 : 0 ≤ y1 := by linarith [h.la]
  have ha0 : 0 ≤ a := by linarith [h.lb]
  have bb : (4 : ℝ) ≤ b ^ 2 ∧ b ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 h.lc, bx_hihm (by linarith [h.lc]) hb⟩
  rw [dl_rescaled h]
  rcases le_total y1 (2 * 1.26) with L1 | H1 <;> rcases le_total a (2 * 1.26) with L2 | H2
  · rw [gamma3_rescaled (u4 := 2) (u5 := 2) (u6 := 2) h (lfun_w1 L1) (lfun_w1 L2) (lfun_w1 (by linarith))]
    rcases h624 2 2 2 (y1 ^ 2) (a ^ 2) (b ^ 2) (by norm_num) (by norm_num) (by norm_num)
      ⟨bx_lohm hc.1, bx_hi252 hy0 L1⟩ ⟨bx_lohm ha, bx_hi252 ha0 L2⟩ bb with H | H
    · have : 0.008 * dih4_x_div_sqrtdelta_posbranch 2 2 2 (y1 ^ 2) (a ^ 2) (b ^ 2) <
          gamma3f_x_div_sqrtdelta 1 1 1 2 2 2 (y1 ^ 2) (a ^ 2) (b ^ 2) / 2 := by linarith
      nlinarith
    · simp only [unit6] at H
      linarith [h.eta_sq]
  · rw [gamma3_rescaled (u4 := 2) (u5 := 2) (u6 := 2) h (lfun_w1 L1) (lfun_w0 H2) (lfun_w1 (by linarith))]
    rcases h625 2 2 2 (y1 ^ 2) (a ^ 2) (b ^ 2) (by norm_num) (by norm_num) (by norm_num)
      ⟨bx_lohm hc.1, bx_hi252 hy0 L1⟩ ⟨bx_lo252 H2, bx_hi8 ha0 h.ub⟩ bb with H | H
    · have : 0.008 * dih4_x_div_sqrtdelta_posbranch 2 2 2 (y1 ^ 2) (a ^ 2) (b ^ 2) <
          gamma3f_x_div_sqrtdelta 1 0 1 2 2 2 (y1 ^ 2) (a ^ 2) (b ^ 2) / 2 := by linarith
      nlinarith
    · simp only [unit6] at H
      linarith [h.eta_sq]
  · rw [gamma3_rescaled (u4 := 2) (u5 := 2) (u6 := 2) h (lfun_w0 H1) (lfun_w1 L2) (lfun_w1 (by linarith))]
    rcases h626 2 2 2 (y1 ^ 2) (a ^ 2) (b ^ 2) (by norm_num) (by norm_num) (by norm_num)
      ⟨bx_lo252 H1, bx_hi8 hy0 h.ua⟩ ⟨bx_lohm ha, bx_hi252 ha0 L2⟩ bb with H | H
    · have : 0.008 * dih4_x_div_sqrtdelta_posbranch 2 2 2 (y1 ^ 2) (a ^ 2) (b ^ 2) <
          gamma3f_x_div_sqrtdelta 0 1 1 2 2 2 (y1 ^ 2) (a ^ 2) (b ^ 2) / 2 := by linarith
      nlinarith
    · simp only [unit6] at H
      linarith [h.eta_sq]
  · rw [gamma3_rescaled (u4 := 2) (u5 := 2) (u6 := 2) h (lfun_w0 H1) (lfun_w0 H2) (lfun_w1 (by linarith))]
    rcases h627 2 2 2 (y1 ^ 2) (a ^ 2) (b ^ 2) (by norm_num) (by norm_num) (by norm_num)
      ⟨bx_lo252 H1, bx_hi8 hy0 h.ua⟩ ⟨bx_lo252 H2, bx_hi8 ha0 h.ub⟩ bb with H | H
    · have : 0.008 * dih4_x_div_sqrtdelta_posbranch 2 2 2 (y1 ^ 2) (a ^ 2) (b ^ 2) <
          gamma3f_x_div_sqrtdelta 0 0 1 2 2 2 (y1 ^ 2) (a ^ 2) (b ^ 2) / 2 := by linarith
      nlinarith
    · simp only [unit6] at H
      linarith [h.eta_sq]

theorem k3_swap23 (y1 a b : ℝ) : k3 y1 b a = k3 y1 a b := by
  unfold k3
  ring

theorem dl_swap23 (y1 a b : ℝ) : dl y1 b a = dl y1 a b := by
  unfold dl
  exact dihatn_swapB _ _ _ _ _ _

theorem g3_swap23' (y1 a b : ℝ) : g3 y1 b a = g3 y1 a b := by
  unfold g3
  rw [gamma3_swap23 y1 a b, k3_swap23]

/-- (Q8) for a leaf with `a ≥ 2h₋ > b`. -/
theorem q8_one' (h624 : Entry0624) (h625 : Entry0625) (h626 : Entry0626) (h627 : Entry0627) {y1 a b : ℝ}
    (hc : CritY y1) (h : Tri y1 a b) (ha : 2 * hm ≤ a) (hb : b < 2 * hm) :
    0.008 * dl y1 a b ≤ g3 y1 a b := by
  have key := q8_one h624 h625 h626 h627 hc h ha hb
  have hd := dl_nonneg y1 a b
  unfold g3 k3
  rw [if_pos hc, if_neg (not_critY_of_lt hb)]
  by_cases hca : CritY a
  · rw [if_pos hca]
    norm_num
    linarith
  · rw [if_neg hca]
    norm_num
    linarith

/-- **(Q8)** from `QZECFIC wt1`, `QZECFIC wt2 A` and `CIHTIUM`. -/
theorem claimQ8_of (h238 : Entry0238) (h622 : Entry0622) (h623 : Entry0623) (h624 : Entry0624)
    (h625 : Entry0625) (h626 : Entry0626) (h627 : Entry0627) : ClaimQ8 := by
  intro y1 a b hl
  obtain ⟨hc, ha, ha', hb, hb', heta⟩ := hl
  obtain ⟨hy, hy'⟩ := critY_bounds hc
  have h : Tri y1 a b := ⟨hy, hy', ha, ha', hb, hb', heta⟩
  have hmb := hm_bounds
  have hnot : ¬ (2 * hm ≤ a ∧ 2 * hm ≤ b) := by
    rintro ⟨h1, h2⟩
    have H := h238 1 1 1 (y1 ^ 2) (a ^ 2) (b ^ 2) (by norm_num) (by norm_num) (by norm_num)
      ⟨bx_lohm hc.1, bx_hi8 (by linarith) hy'⟩ ⟨bx_lohm h1, bx_hi8 (by linarith) ha'⟩
      ⟨bx_lohm h2, bx_hi8 (by linarith) hb'⟩
    simp only [unit6] at H
    linarith [h.eta_sq]
  by_cases A : a < 2 * hm
  · by_cases B : b < 2 * hm
    · rw [g3_small hc A B]
      exact (q8_small h622 h623 hc h A B).le
    · push Not at B
      rw [← dl_swap23 y1 a b, ← g3_swap23' y1 a b]
      exact q8_one' h624 h625 h626 h627 hc h.swap23 B A
  · push Not at A
    have B : b < 2 * hm := by
      by_contra B
      push Not at B
      exact hnot ⟨A, B⟩
    exact q8_one' h624 h625 h626 h627 hc h A B

end Cells

end Kepler
