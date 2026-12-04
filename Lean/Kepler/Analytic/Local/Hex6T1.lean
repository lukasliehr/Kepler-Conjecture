import Kepler.Analytic.Local.Hex6T1Sym
import Kepler.Analytic.Local.Hex6T1Euler

/-!
# Lemma `6T1` (Section 7)

**`p6T1`** (`P6T1`, `Local/Hex6T1Stmt.lean`): a convex hexagon `x 0, …, x 5` (`LFan x 6`) with all edges of length `2`
and all diagonals `≥ 3.01` has `τ ≥ 0.712`. Suppose `τ < 0.712`.

* (a) The short diagonals are `< 3.915` (entry `6459846571` and `Δ ≥ 0`, `h6_short`).
* (b) Slicing along `x 0 x 2`, `x 2 x 4`, `x 4 x 0` (`h6_split`): `τ = τ(T₁) + τ(T₃) + τ(T₅) + τ(C)` with
  `C = {0, x 0, x 2, x 4}` and the outer simplices `Tᵢ` with apex `x i` and base `x (i-1) x (i+1)`; and `𝒜(C) > 0`
  since `σ(C) < σ(hexagon) < π` (`h6_eulerA_C`, `Local/Hex6T1Euler.lean`).
* (c) Each `Tᵢ` has `τ(Tᵢ) ≥ β` for a regime whose condition holds (`h6_outer_hex`, from `h6_outer`,
  `Local/Hex6T1Reg.lean`, with `Δ(Tᵢ) > 0` from the convexity).
* (d) The entries `7550003505 a b c` give `τ(C) + β + β + β > 0.712` (`h6_sym`, `Local/Hex6T1Sym.lean`), a
  contradiction.

The entries used: `6459846571` (`Entry0125`), `2314572187` (`Entry0030`), `7796879304` (`Entry0185`),
`outer signs` (`Entry0820`, `Entry0821`, `Entry0822`), `9692636487` (`Entry0224`), `6877738680` (`Entry0135`) and the
`35` entries `7550003505 a b c` (`Entry0146` to `Entry0180`).
-/

namespace Kepler

open Set
open scoped Real RealInnerProductSpace

theorem h6_e2 {x : ℕ → R3} (he : ∀ i, dist (x i) (x (i + 1)) = 2) (n : ℕ) :
    ‖x (n + 2) - x (n + 1)‖ ^ 2 = 4 ∧ ‖x n - x (n + 1)‖ ^ 2 = 4 := by
  have h1 := he (n + 1)
  rw [show n + 1 + 1 = n + 2 by ring] at h1
  constructor
  · rw [← dist_eq_norm, dist_comm, h1]
    norm_num
  · rw [← dist_eq_norm, he n]
    norm_num

/-- **The short diagonals are `< 3.915`** (entry `6459846571`). -/
theorem h6_short (h125 : Ineq.Entry0125) {x : ℕ → R3} (hL : LFan x 6) (he : ∀ i, dist (x i) (x (i + 1)) = 2)
    (hD : DiagGe x 6 3.01) (n : ℕ) : dist (x n) (x (n + 2)) < 3.915 := by
  obtain ⟨q1, q2⟩ := h6_e2 he n
  have b1 := norm_sq_box (hL.norm_ge (n + 1)) (hL.norm_le (n + 1))
  have b0 := norm_sq_box (hL.norm_ge n) (hL.norm_le n)
  have b2 := norm_sq_box (hL.norm_ge (n + 2)) (hL.norm_le (n + 2))
  have et : ‖x (n + 2) - x n‖ = dist (x n) (x (n + 2)) := by rw [dist_comm, dist_eq_norm]
  have hd1 : 3.01 ≤ dist (x n) (x (n + 2)) := lfan_diag6a hL hD n
  have hd2 : dist (x n) (x (n + 2)) ≤ 4 := by
    have h := dist_triangle (x n) (x (n + 1)) (x (n + 2))
    have e2 := he (n + 1)
    rw [show n + 1 + 1 = n + 2 by ring] at e2
    rw [he n, e2] at h
    linarith
  have E := h125 (‖x (n + 1)‖ ^ 2) (‖x n‖ ^ 2) (‖x (n + 2)‖ ^ 2) (‖x (n + 2) - x n‖ ^ 2) 4 4 b1 b0 b2
    ⟨by rw [et]; nlinarith, by rw [et]; nlinarith⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have hΔ := delta_nonneg (x (n + 1)) (x n) (x (n + 2))
  have hs : sx (x (n + 1)) (x n) (x (n + 2)) =
      ⟨‖x (n + 1)‖ ^ 2, ‖x n‖ ^ 2, ‖x (n + 2)‖ ^ 2, ‖x (n + 2) - x n‖ ^ 2, 4, 4⟩ := by
    simp only [sx, q1, q2]
  rw [hs] at hΔ
  simp only [SX.delta] at hΔ
  simp only [Ineq.sqrt_x4, Ineq.unit6] at E
  rcases E with E | E
  · rw [sqrt_norm_sq, et] at E
    linarith
  · linarith

/-- **The outer simplex** with apex `x (n+1)` is in a regime (step (c)). -/
theorem h6_outer_hex (h030 : Ineq.Entry0030) (h185 : Ineq.Entry0185) (h820 : Ineq.Entry0820)
    (h821 : Ineq.Entry0821) (h822 : Ineq.Entry0822) (h224 : Ineq.Entry0224) (h135 : Ineq.Entry0135)
    (h125 : Ineq.Entry0125) {x : ℕ → R3} (hL : LFan x 6) (he : ∀ i, dist (x i) (x (i + 1)) = 2)
    (hD : DiagGe x 6 3.01) (n : ℕ) :
    ∃ r, r ≤ 4 ∧ h6RegC r (‖x n‖ ^ 2) (‖x (n + 2)‖ ^ 2) (‖x (n + 2) - x n‖ ^ 2) ∧
      h6RegB r (‖x n‖ ^ 2) (‖x (n + 2)‖ ^ 2) (‖x (n + 2) - x n‖ ^ 2) ≤
        tauTri (sx (x (n + 1)) (x n) (x (n + 2))) := by
  obtain ⟨q1, q2⟩ := h6_e2 he n
  have hs : sx (x (n + 1)) (x n) (x (n + 2)) =
      ⟨‖x (n + 1)‖ ^ 2, ‖x n‖ ^ 2, ‖x (n + 2)‖ ^ 2, ‖x (n + 2) - x n‖ ^ 2, 4, 4⟩ := by
    simp only [sx, q1, q2]
  have ha := norm_sq_box (hL.norm_ge n) (hL.norm_le n)
  have hb := norm_sq_box (hL.norm_ge (n + 2)) (hL.norm_le (n + 2))
  have hh : h0 = 1.26 := rfl
  have hz : 2 ≤ ‖x (n + 1)‖ ∧ ‖x (n + 1)‖ ≤ 2.52 := by
    have := hL.norm_le (n + 1)
    rw [hh] at this
    exact ⟨hL.norm_ge _, by linarith⟩
  have et : ‖x (n + 2) - x n‖ = dist (x n) (x (n + 2)) := by rw [dist_comm, dist_eq_norm]
  have hd1 : 3.01 ≤ dist (x n) (x (n + 2)) := lfan_diag6a hL hD n
  have hd2 := h6_short h125 hL he hD n
  have ht : 3.01 * 3.01 ≤ ‖x (n + 2) - x n‖ ^ 2 ∧ ‖x (n + 2) - x n‖ ^ 2 ≤ 3.915 * 3.915 := by
    rw [et]
    constructor <;> nlinarith
  have hΔ : 0 < Ineq.delta_x (‖x (n + 1)‖ ^ 2) (‖x n‖ ^ 2) (‖x (n + 2)‖ ^ 2) (‖x (n + 2) - x n‖ ^ 2) 4 4 := by
    have h1 := delta_eq (x (n + 1)) (x n) (x (n + 2))
    rw [hs] at h1
    simp only [SX.delta] at h1
    rw [h1, det3_swap23 (x (n + 1)) (x (n + 2)) (x n), neg_sq]
    exact mul_pos (by norm_num) (pow_pos (hL.conv.corner_det n) 2)
  rw [hs]
  exact h6_outer h030 h185 h820 h821 h822 h224 h135 ha hb ht hz hΔ

/-- **Slicing the hexagon** along `x 0 x 2`, `x 2 x 4` and `x 4 x 0` (step (b)). -/
theorem h6_split {x : ℕ → R3} (hL : LFan x 6) :
    tauP x 6 = tauTri (sx (x 1) (x 0) (x 2)) + tauTri (sx (x 3) (x 2) (x 4)) + tauTri (sx (x 5) (x 4) (x 6)) +
      tauTri (sx (x 0) (x 2) (x 4)) := by
  have hP := lfan_hp hL
  have hP1 := lfan_shift hP 1
  have hQ := lfan_pq hP1
  have s1 := hex_split2 hL
  have s2 : tauP (fun n => hexP x (n + 1)) 5 = tauP (hexP x) 5 := tauP_shift hP.conv 1
  have s3 : tauP (fun n => hexP x (n + 1)) 5 =
      tauTri (sx (x 3) (x 2) (x 4)) + tauP (pentQ (fun n => hexP x (n + 1))) 4 := pent_split hP1
  have s4 : tauP (pentQ (fun n => hexP x (n + 1))) 4 =
      tauTri (sx (x 5) (x 4) (x 6)) + tauTri (sx (x 2) (x 4) (x 6)) := q4_split13 hQ.conv
  have x6 : x 6 = x 0 := hL.conv.x_k
  have s5 : tauTri (sx (x 2) (x 4) (x 6)) = tauTri (sx (x 0) (x 2) (x 4)) := by
    rw [x6]
    exact (q4_tauTri_cyc (x 0) (x 2) (x 4)).symm
  rw [s1, ← s2, s3, s4, s5]
  ring

/-- **Lemma `6T1`**: a convex hexagon with edges `2` and diagonals `≥ 3.01` has `τ ≥ 0.712`. -/
theorem p6T1 (h125 : Ineq.Entry0125) (h030 : Ineq.Entry0030) (h185 : Ineq.Entry0185) (h820 : Ineq.Entry0820)
    (h821 : Ineq.Entry0821) (h822 : Ineq.Entry0822) (h224 : Ineq.Entry0224) (h135 : Ineq.Entry0135)
    (e000 : Ineq.Entry0146) (e001 : Ineq.Entry0147) (e002 : Ineq.Entry0148) (e003 : Ineq.Entry0149)
    (e004 : Ineq.Entry0150) (e011 : Ineq.Entry0151) (e012 : Ineq.Entry0152) (e013 : Ineq.Entry0153)
    (e014 : Ineq.Entry0154) (e022 : Ineq.Entry0155) (e023 : Ineq.Entry0156) (e024 : Ineq.Entry0157)
    (e033 : Ineq.Entry0158) (e034 : Ineq.Entry0159) (e044 : Ineq.Entry0160) (e111 : Ineq.Entry0161)
    (e112 : Ineq.Entry0162) (e113 : Ineq.Entry0163) (e114 : Ineq.Entry0164) (e122 : Ineq.Entry0165)
    (e123 : Ineq.Entry0166) (e124 : Ineq.Entry0167) (e133 : Ineq.Entry0168) (e134 : Ineq.Entry0169)
    (e144 : Ineq.Entry0170) (e222 : Ineq.Entry0171) (e223 : Ineq.Entry0172) (e224 : Ineq.Entry0173)
    (e233 : Ineq.Entry0174) (e234 : Ineq.Entry0175) (e244 : Ineq.Entry0176) (e333 : Ineq.Entry0177)
    (e334 : Ineq.Entry0178) (e344 : Ineq.Entry0179) (e444 : Ineq.Entry0180) : P6T1 := by
  have H : H6Ents := ⟨e000, e001, e002, e003, e004, e011, e012, e013, e014, e022, e023, e024, e033, e034, e044,
    e111, e112, e113, e114, e122, e123, e124, e133, e134, e144, e222, e223, e224, e233, e234, e244, e333, e334,
    e344, e444⟩
  intro x hL he hD
  by_contra hτ
  push Not at hτ
  -- (b) `𝒜(C) > 0`
  have hA : 0 ≤ Ineq.eulerA_x (‖x 0‖ ^ 2) (‖x 2‖ ^ 2) (‖x 4‖ ^ 2) (‖x 4 - x 2‖ ^ 2) (‖x 4 - x 0‖ ^ 2)
      (‖x 2 - x 0‖ ^ 2) := (h6_eulerA_C hL hD hτ).le
  have x6 : x 6 = x 0 := hL.conv.x_k
  -- (c) the three outer simplices
  obtain ⟨r1, h1, c1, t1⟩ := h6_outer_hex h030 h185 h820 h821 h822 h224 h135 h125 hL he hD 0
  obtain ⟨r3, h3, c3, t3⟩ := h6_outer_hex h030 h185 h820 h821 h822 h224 h135 h125 hL he hD 2
  obtain ⟨r5, h5, c5, t5⟩ := h6_outer_hex h030 h185 h820 h821 h822 h224 h135 h125 hL he hD 4
  have c1' : h6RegC r1 (‖x 0‖ ^ 2) (‖x 2‖ ^ 2) (‖x 2 - x 0‖ ^ 2) := c1
  have t1' : h6RegB r1 (‖x 0‖ ^ 2) (‖x 2‖ ^ 2) (‖x 2 - x 0‖ ^ 2) ≤ tauTri (sx (x 1) (x 0) (x 2)) := t1
  have c3' : h6RegC r3 (‖x 2‖ ^ 2) (‖x 4‖ ^ 2) (‖x 4 - x 2‖ ^ 2) := c3
  have t3' : h6RegB r3 (‖x 2‖ ^ 2) (‖x 4‖ ^ 2) (‖x 4 - x 2‖ ^ 2) ≤ tauTri (sx (x 3) (x 2) (x 4)) := t3
  have c5' : h6RegC r5 (‖x 4‖ ^ 2) (‖x 6‖ ^ 2) (‖x 6 - x 4‖ ^ 2) := c5
  have t5' : h6RegB r5 (‖x 4‖ ^ 2) (‖x 6‖ ^ 2) (‖x 6 - x 4‖ ^ 2) ≤ tauTri (sx (x 5) (x 4) (x 6)) := t5
  rw [x6, norm_sub_rev (x 0) (x 4), h6RegC_comm] at c5'
  have e5 : h6RegB r5 (‖x 4‖ ^ 2) (‖x 6‖ ^ 2) (‖x 6 - x 4‖ ^ 2) =
      h6RegB r5 (‖x 0‖ ^ 2) (‖x 4‖ ^ 2) (‖x 4 - x 0‖ ^ 2) := by
    rw [x6, norm_sub_rev (x 0) (x 4), h6RegB_comm r5 (‖x 4‖ ^ 2)]
  -- the box of `C`
  have hdg : ∀ {p q : R3}, 3.01 ≤ dist p q → dist p q < 3.915 →
      3.01 * 3.01 ≤ ‖q - p‖ ^ 2 ∧ ‖q - p‖ ^ 2 ≤ 3.915 * 3.915 := by
    intro p q h1 h2
    rw [← dist_eq_norm, dist_comm]
    constructor <;> nlinarith
  have d02 : 3.01 * 3.01 ≤ ‖x 2 - x 0‖ ^ 2 ∧ ‖x 2 - x 0‖ ^ 2 ≤ 3.915 * 3.915 :=
    hdg (lfan_diag6a hL hD 0) (h6_short h125 hL he hD 0)
  have d24 : 3.01 * 3.01 ≤ ‖x 4 - x 2‖ ^ 2 ∧ ‖x 4 - x 2‖ ^ 2 ≤ 3.915 * 3.915 :=
    hdg (lfan_diag6a hL hD 2) (h6_short h125 hL he hD 2)
  have d04 : 3.01 * 3.01 ≤ ‖x 4 - x 0‖ ^ 2 ∧ ‖x 4 - x 0‖ ^ 2 ≤ 3.915 * 3.915 := by
    have h := hdg (lfan_diag6a hL hD 4) (h6_short h125 hL he hD 4)
    rw [show 4 + 2 = 6 by rfl, x6, norm_sub_rev] at h
    exact h
  -- (d) the entries `7550003505 a b c`
  have hS := h6_sym H (norm_sq_box (hL.norm_ge 0) (hL.norm_le 0)) (norm_sq_box (hL.norm_ge 2) (hL.norm_le 2))
    (norm_sq_box (hL.norm_ge 4) (hL.norm_le 4)) d24 d04 d02 hA h3 h1 h5 c3' c1' c5'
  have eC : tauTri (sx (x 0) (x 2) (x 4)) = tauTri ⟨‖x 0‖ ^ 2, ‖x 2‖ ^ 2, ‖x 4‖ ^ 2, ‖x 4 - x 2‖ ^ 2,
      ‖x 4 - x 0‖ ^ 2, ‖x 2 - x 0‖ ^ 2⟩ := rfl
  have hsplit := h6_split hL
  linarith

end Kepler

#print axioms Kepler.p6T1
