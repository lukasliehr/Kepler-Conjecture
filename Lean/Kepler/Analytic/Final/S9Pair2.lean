import Kepler.Analytic.Final.S9Pair1
import Kepler.Analytic.Tame.CrossDiag

set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

/-!
# Section 9: the rows `yapexSupFlat` and `crossdiag`

For the two super-flat triangles `P₁ = (A, B, C)`, `P₂ = (A', C, B)` of a pair row (the halves of a quadrilateral of
(Qb), `pair_geo`):

* `yapexSupFlat` ((L4), `8673686234`): `|AB| + |BA'| + |A'C| + |CA| - 7.99 ≥ 2.75 (|BC| - √8)`. The four points
  give a simplex `{B, C, A, A'}` with `x₁ = |BC|² ∈ [8, 9]`, `x₄ = |AA'|² ≥ x₁` and `Δ ≥ 0` (`yapex_core`): if all
  four edges are at most `2.07`, the entry `8673686234 a` applies (`x₄ ≤ (2·2.52)²` by the triangle inequality);
  otherwise a symmetry of the simplex moves an edge `≥ 2.07` to `x₂`, and `8673686234 c` applies for `x₄ ≤ 9`,
  `8673686234 b` (at `x₄ = 9`) for `x₄ > 9`, since `Δ` is concave in `x₄` with its vertex below `9`.
* `crossdiag` ((L4)): at the end `B` of the diagonal, the angles of `P₁`, `P₂` at `B` add up to the dihedral angle of
  the simplex `{0, B, A', A}` whose edge opposite to `0B` is the other diagonal `AA'` (`pair_geo`), and
  `crossdiag_core` (entries `1085358243`, `crossdiag delta`) gives the bound.
-/

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

theorem isSF_eq {q : FKind} (h : q.isSF = true) : q = .sf := by
  cases q <;> first | rfl | exact absurd h (by decide)

theorem fnode_congr3 {l : List ℕ} (hl : l.length = 3) {i j : ℕ} (h : i % 3 = j % 3) : fnode l i = fnode l j := by
  rw [← fnode_mod l i, ← fnode_mod l j, hl, h]

theorem two_le_sqrt8 : (2 : ℝ) ≤ √8 := by
  rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by norm_num)

/-! ## The bound of `8673686234` -/

/-- The vertex of `Δ` in `x₄` is below `9` when `x₁ ≥ 8` and the edges are at most `2.52`. -/
theorem B_le8 {x1 x2 x3 x5 x6 : ℝ} (h1 : 8 ≤ x1) (h2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (h3 : 4 ≤ x3 ∧ x3 ≤ 6.3504)
    (h5 : 4 ≤ x5 ∧ x5 ≤ 6.3504) (h6 : 4 ≤ x6 ∧ x6 ≤ 6.3504) :
    x1 * (-x1 + x2 + x3 + x5 + x6) + (x2 - x6) * (x5 - x3) ≤ 18 * x1 := by
  have k1 : 0 ≤ 18 + x1 - (x2 + x3 + x5 + x6) := by linarith
  have k2 := mul_nonneg (sub_nonneg.mpr h1) k1
  have k3 := mul_nonneg (show (0 : ℝ) ≤ 12.7008 - 2 * x2 by linarith) (show (0 : ℝ) ≤ 12.7008 - 2 * x3 by linarith)
  have k4 := mul_nonneg (show (0 : ℝ) ≤ 12.7008 - 2 * x6 by linarith) (show (0 : ℝ) ≤ 12.7008 - 2 * x5 by linarith)
  have k5 := mul_nonneg (show (0 : ℝ) ≤ 8 - (12.7008 - x2 - x6) by linarith)
    (show (0 : ℝ) ≤ 12.7008 - x3 - x5 by linarith)
  nlinarith [k2, k3, k4, k5]

theorem delta_sym1 (x1 x2 x3 x4 x5 x6 : ℝ) :
    Ineq.delta_x x1 x3 x2 x4 x6 x5 = Ineq.delta_x x1 x2 x3 x4 x5 x6 := by unfold Ineq.delta_x; ring

theorem delta_sym2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    Ineq.delta_x x1 x6 x5 x4 x3 x2 = Ineq.delta_x x1 x2 x3 x4 x5 x6 := by unfold Ineq.delta_x; ring

theorem delta_sym3 (x1 x2 x3 x4 x5 x6 : ℝ) :
    Ineq.delta_x x1 x5 x6 x4 x2 x3 = Ineq.delta_x x1 x2 x3 x4 x5 x6 := by unfold Ineq.delta_x; ring

/-- **`8673686234`** for a simplex: `x₁ = d₁₃² ∈ [8, 9]`, `x₄ = d₂₄² ≥ x₁`, the edges `x₂, x₃, x₅, x₆` in
`[4, 2h0²]`. -/
theorem yapex_core (h208 : Ineq.Entry0208) (h209 : Ineq.Entry0209) (h210 : Ineq.Entry0210)
    {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 8 ≤ x1 ∧ x1 ≤ 9) (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504)
    (b5 : 4 ≤ x5 ∧ x5 ≤ 6.3504) (b6 : 4 ≤ x6 ∧ x6 ≤ 6.3504) (h14 : x1 ≤ x4) (h4u : x4 ≤ 25.4016)
    (hΔ : 0 ≤ Ineq.delta_x x1 x2 x3 x4 x5 x6) :
    2.75 * (√x1 - √8) ≤ √x2 + √x3 + √x5 + √x6 - 7.99 := by
  have hs : √x1 ≤ √x4 := Real.sqrt_le_sqrt h14
  -- an edge `≥ 2.07` at `x₂`
  have big : ∀ y2 y3 y5 y6 : ℝ, 4 ≤ y2 ∧ y2 ≤ 6.3504 → 4 ≤ y3 ∧ y3 ≤ 6.3504 → 4 ≤ y5 ∧ y5 ≤ 6.3504 →
      4 ≤ y6 ∧ y6 ≤ 6.3504 → 2.07 * 2.07 ≤ y2 → 0 ≤ Ineq.delta_x x1 y2 y3 x4 y5 y6 →
      2.75 * (√x1 - √8) ≤ √y2 + √y3 + √y5 + √y6 - 7.99 := by
    intro y2 y3 y5 y6 c2 c3 c5 c6 hy hD
    rcases le_or_gt x4 9 with h9 | h9
    · have e := h210 x1 y2 y3 x4 y5 y6 ⟨b1.1, by norm_num <;> linarith⟩ ⟨hy, by norm_num <;> linarith⟩
        ⟨c3.1, by norm_num <;> linarith⟩ ⟨by linarith, by norm_num <;> linarith⟩ ⟨c5.1, by norm_num <;> linarith⟩
        ⟨c6.1, by norm_num <;> linarith⟩
      simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6,
        Ineq.sqrt8] at e
      rcases e with e | e | e <;> linarith
    · have hB := B_le8 b1.1 c2 c3 c5 c6
      have hD9 : 0 ≤ Ineq.delta_x x1 y2 y3 9 y5 y6 :=
        le_trans hD (delta_dec4 h9.le (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x1) (sub_nonneg.mpr h9.le)]))
      have e := h209 x1 y2 y3 9 y5 y6 ⟨b1.1, by norm_num <;> linarith⟩ ⟨hy, by norm_num <;> linarith⟩
        ⟨c3.1, by norm_num <;> linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨c5.1, by norm_num <;> linarith⟩
        ⟨c6.1, by norm_num <;> linarith⟩
      simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6,
        Ineq.sqrt8] at e
      rcases e with e | e <;> linarith
  by_cases c2 : 2.07 * 2.07 ≤ x2
  · exact big x2 x3 x5 x6 b2 b3 b5 b6 c2 hΔ
  by_cases c3 : 2.07 * 2.07 ≤ x3
  · have := big x3 x2 x6 x5 b3 b2 b6 b5 c3 (by rw [delta_sym1]; exact hΔ)
    linarith
  by_cases c6 : 2.07 * 2.07 ≤ x6
  · have := big x6 x5 x3 x2 b6 b5 b3 b2 c6 (by rw [delta_sym2]; exact hΔ)
    linarith
  by_cases c5 : 2.07 * 2.07 ≤ x5
  · have := big x5 x6 x2 x3 b5 b6 b2 b3 c5 (by rw [delta_sym3]; exact hΔ)
    linarith
  -- all four edges are at most `2.07`
  have e := h208 x1 x2 x3 x4 x5 x6 ⟨b1.1, by norm_num <;> linarith⟩ ⟨b2.1, (not_le.mp c2).le⟩
    ⟨b3.1, (not_le.mp c3).le⟩ ⟨by linarith, by norm_num <;> linarith⟩ ⟨b5.1, (not_le.mp c5).le⟩
    ⟨b6.1, (not_le.mp c6).le⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6,
    Ineq.sqrt8] at e
  linarith

/-- **`8673686234`** for the four points `A, B, C, A'` of two super-flat triangles `(A, B, C)`, `(A', C, B)`. -/
theorem yapex_pts (h208 : Ineq.Entry0208) (h209 : Ineq.Entry0209) (h210 : Ineq.Entry0210) {A B C A' : R3}
    (eAB : 2 ≤ dist A B ∧ dist A B ≤ 2.52) (eBC : √8 ≤ dist B C ∧ dist B C ≤ 3)
    (eCA : 2 ≤ dist C A ∧ dist C A ≤ 2.52) (eA'C : 2 ≤ dist A' C ∧ dist A' C ≤ 2.52)
    (eBA' : 2 ≤ dist B A' ∧ dist B A' ≤ 2.52) (hd : dist B C ≤ dist A A') :
    7.99 + 2.75 * (dist B C - √8) ≤ dist C A + dist A B + dist B A' + dist A' C := by
  have hD := delta_pts B C A A'
  simp only [← dist_eq_norm] at hD
  have s8 := sqrt8_sq
  have h8 := two_le_sqrt8
  have b1 : 8 ≤ dist C B ^ 2 ∧ dist C B ^ 2 ≤ 9 := by
    rw [dist_comm]; constructor <;> nlinarith
  have h14 : dist C B ^ 2 ≤ dist A' A ^ 2 := by
    rw [dist_comm C B, dist_comm A' A]
    exact pow_le_pow_left₀ dist_nonneg hd 2
  have h4u : dist A' A ^ 2 ≤ 25.4016 := by
    have := dist_triangle A' B A
    rw [dist_comm A' B, dist_comm B A] at this
    have h0 := dist_nonneg (x := A') (y := A)
    nlinarith
  have e := yapex_core h208 h209 h210 b1 (sq_box' eAB.1 eAB.2)
    (sq_box' (by rw [dist_comm]; exact eBA'.1) (by rw [dist_comm]; exact eBA'.2)) (sq_box' eA'C.1 eA'C.2)
    (sq_box' (by rw [dist_comm]; exact eCA.1) (by rw [dist_comm]; exact eCA.2)) h14 h4u hD
  rw [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg,
    Real.sqrt_sq dist_nonneg, dist_comm C B, dist_comm A' B, dist_comm A C] at e
  linarith

/-- **`crossdiag`** for the four points `A, B, C, A'`: the dihedral angle of `{0, B, A', A}` along `0B`. -/
theorem cross_pts (h001 : Ineq.Entry0001) (h813 : Ineq.Entry0813) {A B C A' : R3}
    (nA : 2 ≤ ‖A‖ ∧ ‖A‖ ≤ 2.52) (nB : 2 ≤ ‖B‖ ∧ ‖B‖ ≤ 2.52) (nA' : 2 ≤ ‖A'‖ ∧ ‖A'‖ ≤ 2.52)
    (eAB : 2 ≤ dist A B ∧ dist A B ≤ 2.52) (eBA' : 2 ≤ dist B A' ∧ dist B A' ≤ 2.52)
    (eBC : √8 ≤ dist B C ∧ dist B C ≤ 3) (hd : dist B C ≤ dist A A') (hdet : 0 < det3 B A' A) :
    1.903 + 0.4 * (‖B‖ - 2) - 0.49688 * (‖A'‖ + ‖A‖ + dist A B + dist B A' - 8) + (dist B C - √8) ≤
      dihSX (sx B A' A) := by
  have hΔ : 0 < (sx B A' A).delta := by
    rw [delta_eq]; have := pow_pos hdet 2; linarith
  have hdx : dist B C ^ 2 ≤ ‖A - A'‖ ^ 2 := by
    rw [← dist_eq_norm]; exact pow_le_pow_left₀ dist_nonneg hd 2
  have e := crossdiag_core h001 h813 (sq_box' nB.1 nB.2) (sq_box' nA'.1 nA'.2) (sq_box' nA.1 nA.2)
    (x4 := ‖A - A'‖ ^ 2)
    (sq_box' (by rw [← dist_eq_norm]; exact eAB.1) (by rw [← dist_eq_norm]; exact eAB.2))
    (sq_box' (by rw [← dist_eq_norm, dist_comm]; exact eBA'.1) (by rw [← dist_eq_norm, dist_comm]; exact eBA'.2))
    eBC.1 eBC.2 hdx hΔ
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), ← dist_eq_norm, ← dist_eq_norm,
    dist_comm A' B] at e
  rw [show dihSX (sx B A' A) = Ineq.dihatn_x (‖B‖ ^ 2) (‖A'‖ ^ 2) (‖A‖ ^ 2) (‖A - A'‖ ^ 2) (dist A B ^ 2)
      (dist B A' ^ 2) by rw [dist_eq_norm, dist_eq_norm, norm_sub_rev B A']; rfl]
  exact e

/-! ## The rows -/

/-- The rows on two super-flat triangles `j1`, `j2` with a common cut edge. -/
theorem pairRow_some {br : Branch} {j1 j2 : ℕ} {r : Dart → Dart → Option Row} {row : Row}
    (h : pairRow br j1 j2 r = some row) :
    ∃ P1 P2, br.faces[j1]? = some P1 ∧ br.faces[j2]? = some P2 ∧ 0 < P1.nodes.length ∧ 0 < P2.nodes.length ∧
      P1.kind = .sf ∧ P2.kind = .sf ∧ fnode P2.nodes 1 = fnode P1.nodes 2 ∧ fnode P2.nodes 2 = fnode P1.nodes 1 ∧
      r (dartOf j1 0 P1 P1.nodes.length) (dartOf j2 0 P2 P2.nodes.length) = some row := by
  unfold pairRow at h
  rw [sel_eq] at h
  split_ifs at h with hj
  rw [withDart_eq] at h
  cases hP1 : br.faces[j1]? with
  | none => rw [hP1] at h; simp at h
  | some P1 =>
    rw [hP1] at h
    simp only [Option.elim] at h
    split_ifs at h with ht1
    rw [withDart_eq] at h
    cases hP2 : br.faces[j2]? with
    | none => rw [hP2] at h; simp at h
    | some P2 =>
      rw [hP2] at h
      simp only [Option.elim] at h
      split_ifs at h with ht2
      rw [sel_eq] at h
      split_ifs at h with hc
      simp only [band_eq, Bool.and_eq_true, nbeq_eq, decide_eq_true_eq] at hc
      obtain ⟨k1, k2, e1, e2⟩ := hc
      rw [dartOf_i2, dartOf_i4] at e1 e2
      exact ⟨P1, P2, rfl, rfl, ht1, ht2, isSF_eq k1, isSF_eq k2, e1, e2, h⟩

/-- The edges of a super-flat triangle. -/
theorem sf_edges {P : Face} (hp : PF W n σ P) (hk : P.kind = .sf) :
    (2 ≤ dist (σ (fnode P.nodes 0)) (σ (fnode P.nodes 1)) ∧
      dist (σ (fnode P.nodes 0)) (σ (fnode P.nodes 1)) ≤ 2.52) ∧
    (√8 ≤ dist (σ (fnode P.nodes 1)) (σ (fnode P.nodes 2)) ∧ dist (σ (fnode P.nodes 1)) (σ (fnode P.nodes 2)) ≤ 3) ∧
    (2 ≤ dist (σ (fnode P.nodes 2)) (σ (fnode P.nodes 0)) ∧
      dist (σ (fnode P.nodes 2)) (σ (fnode P.nodes 0)) ≤ 2.52) := by
  obtain ⟨hl, s1, s2, s3, s4⟩ := hp.sf hk
  have e0 := hp.edge 0
  have e2 := hp.edge 2
  have f3 : fnode P.nodes (2 + 1) = fnode P.nodes 0 := fnode_congr3 hl (by norm_num)
  unfold D at s1 s2 s3 s4 e0 e2
  rw [f3] at e2
  rw [h0_val] at s3 s4
  exact ⟨⟨e0.1, by linarith⟩, ⟨s1, s2⟩, ⟨e2.1, by linarith⟩⟩

section Rows

variable (hML : MainLocal) (h138 : Ineq.Entry0138) (h088 : Ineq.Entry0088) (h194 : Ineq.Entry0194)
  (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br)
include hML h138 h088 h194 hR hC h

/-- **The row `yapexSupFlat`** ((L4), `8673686234`). -/
theorem row_yapex (h208 : Ineq.Entry0208) (h209 : Ineq.Entry0209) (h210 : Ineq.Entry0210) {x b : ℕ} {r : Row}
    (hr : headRow .yapexSupFlat br x b = some r) : r.holds (zz σ br.faces) := by
  have hc := cD_pos
  obtain ⟨P1, P2, hP1, hP2, ht1, ht2, hk1, hk2, hc1, hc2, hrow⟩ := pairRow_some hr
  have hp1 := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP1)
  have hp2 := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP2)
  have hl1 := (hp1.sf hk1).1
  have hl2 := (hp2.sf hk2).1
  obtain ⟨f1, f2, f3⟩ := sf_edges hp1 hk1
  obtain ⟨g1, -, g3⟩ := sf_edges hp2 hk2
  rw [hc1] at g1
  rw [hc2] at g3
  obtain ⟨q1, -, -⟩ := pair_geo hR hC h (getElem_mem' hP1) (getElem_mem' hP2) hk1 hk2 hc1 hc2
  simp only [Option.some.injEq] at hrow
  subst hrow
  unfold Row.holds
  simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, sub_zero]
  simp only [dartOf_i x 0 P1 ht1, dartOf_i b 0 P2 ht2, dartOf_i2, dartOf_i3, dartOf_i4]
  simp only [hl1, hl2]
  rw [hc1, hc2]
  rw [zz_yE f3.1 (by linarith [f3.2]), zz_yE f1.1 (by linarith [f1.2]), zz_yE g3.1 (by linarith [g3.2]),
    zz_yE g1.1 (by linarith [g1.2]), zz_yE (le_trans two_le_sqrt8 f2.1) f2.2]
  have hy := yapex_pts h208 h209 h210 f1 f2 f3 g1 g3 q1
  have h8 := sqrt8_hi
  norm_num [cYapex, cD, c275]
  linarith

/-- **The row `crossdiag`** ((L4)). -/
theorem row_crossdiag (h001 : Ineq.Entry0001) (h813 : Ineq.Entry0813) {x b : ℕ} {r : Row}
    (hr : headRow .crossdiag br x b = some r) : r.holds (zz σ br.faces) := by
  have hc := cD_pos
  obtain ⟨P1, P2, hP1, hP2, ht1, ht2, hk1, hk2, hc1, hc2, hrow⟩ := pairRow_some hr
  rw [withDart_eq, hP1] at hrow
  simp only [Option.elim] at hrow
  split_ifs at hrow with hq1
  rw [withDart_eq, hP2] at hrow
  simp only [Option.elim] at hrow
  split_ifs at hrow with hq2
  simp only [Option.some.injEq] at hrow
  subst hrow
  have hp1 := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP1)
  have hp2 := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP2)
  have hl1 := (hp1.sf hk1).1
  have hl2 := (hp2.sf hk2).1
  obtain ⟨f1, f2, -⟩ := sf_edges hp1 hk1
  obtain ⟨-, -, g3⟩ := sf_edges hp2 hk2
  rw [hc2] at g3
  obtain ⟨q1, q2, q3⟩ := pair_geo hR hC h (getElem_mem' hP1) (getElem_mem' hP2) hk1 hk2 hc1 hc2
  have k1 : corner (pp σ P1.nodes) 3 1 = azim (σ (fnode P1.nodes 1)) (σ (fnode P1.nodes 2)) (σ (fnode P1.nodes 0)) := by
    simp only [corner, pp]
    rw [fnode_congr3 hl1 (show 3 % 3 = 0 % 3 by norm_num)]
  have k2 : corner (pp σ P2.nodes) 3 2 = azim (σ (fnode P1.nodes 1)) (σ (fnode P2.nodes 0)) (σ (fnode P1.nodes 2)) := by
    simp only [corner, pp]
    rw [fnode_congr3 hl2 (show 3 % 3 = 0 % 3 by norm_num), fnode_congr3 hl2 (show 4 % 3 = 1 % 3 by norm_num), hc1, hc2]
  unfold Row.holds
  simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, sub_zero]
  rw [zz_az hP1 hq1 hp1, zz_az hP2 hq2 hp2]
  simp only [dartOf_i x 1 P1 hq1, dartOf_i b 2 P2 hq2, dartOf_i2, dartOf_i3, dartOf_i4]
  simp only [hl1, hl2]
  rw [k1, k2, fnode_congr3 hl1 (show 3 % 3 = 0 % 3 by norm_num), fnode_congr3 hl2 (show 3 % 3 = 0 % 3 by norm_num),
    hc2]
  rw [zz_yn (hp1.norm hR hC 0).1 (hp1.norm hR hC 0).2, zz_yn (hp1.norm hR hC 1).1 (hp1.norm hR hC 1).2,
    zz_yn (hp2.norm hR hC 0).1 (hp2.norm hR hC 0).2, zz_yE f1.1 (by linarith [f1.2]),
    zz_yE g3.1 (by linarith [g3.2]), zz_yE (le_trans two_le_sqrt8 f2.1) f2.2]
  have hx := cross_pts h001 h813 (hp1.norm hR hC 0) (hp1.norm hR hC 1) (hp2.norm hR hC 0) f1 g3 f2 q1 q2
  have h8 := sqrt8_hi
  norm_num [cCross, cD, c49688, c04]
  linarith

end Rows

end Kepler.S9

#print axioms Kepler.S9.row_yapex
#print axioms Kepler.S9.row_crossdiag
