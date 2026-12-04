import Kepler.Analytic.Local.QuadBasic

/-!
# Terminal quadrilaterals and triangles (Section 7, Lemma `terminal quadrilaterals`, Computation `term3`)

* **`4T1`** (`q4_T1`): four points with consecutive distances `2` have a diagonal `≤ √8 < 3`, by the identity
  `Σ |v_i - v_{i+1}|² = |v₀ - v₂|² + |v₁ - v₃|² + |v₀ + v₂ - v₁ - v₃|²` (`q4_parallelogram`).
* **`4T2`** (`q4_T2`): a quadrilateral with both diagonals `3` and standard edges has `τ > 0.467`. Its perimeter
  exceeds `8.472` (entry `5691615370`, `q4_perim`; the entry is stated with the longest edge in a fixed position,
  arranged by a symmetry of the quadrilateral). If all edges are `≤ 2.472`, the entry `9563139965 d` for both
  triangles of the slicing along `v 0 v 2` gives `τ > 0.467 + (perimeter - 8.472)/2`; otherwise an edge in
  `[2.467, 2h₀]` gives `τ_tri > 0.352` for its triangle (`9563139965 e`) and `τ_tri > 0.115` for the other
  (`9563139965 f`).
* **`3T1`, `3T5`** (`q4_tri_cut`): a triangle with two standard edges and the third edge in `[2h₀, 3.01]` has
  `τ_tri > 0.103` (entries `3603097872` if the third edge is `≥ √8`, `5541487347` otherwise); hence a convex
  quadrilateral with standard edges and a diagonal in `[2h₀, 3.01]` has `τ > 0.206` (`q4_slice`).
-/

namespace Kepler

open Set
open scoped Real RealInnerProductSpace

/-! ## `4T1` -/

theorem q4_parallelogram (a b c d : R3) :
    dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 =
      dist a c ^ 2 + dist b d ^ 2 + ‖a + c - b - d‖ ^ 2 := by
  simp only [dist_sq_eq, norm_sq_eq, PiLp.add_apply, PiLp.sub_apply]
  ring

/-- **`4T1`**: four points with consecutive distances `2` cannot have both diagonals `≥ 3`. -/
theorem q4_T1 {a b c d : R3} (hab : dist a b = 2) (hbc : dist b c = 2) (hcd : dist c d = 2) (hda : dist d a = 2)
    (hac : 3 ≤ dist a c) (hbd : 3 ≤ dist b d) : False := by
  have e := q4_parallelogram a b c d
  rw [hab, hbc, hcd, hda] at e
  nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 3) hac,
    mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 3) hbd, sq_nonneg ‖a + c - b - d‖]

/-! ## `4T2` -/

/-- Entry `5691615370` for the quadrilateral `o, q, p, r` (diagonals `op`, `qr` of length `3`) whose longest edge is
`oq`, with `|o - r| ≥ |p - q|`. -/
theorem q4_perim_core (h107 : Ineq.Entry0107) {o p q r : R3}
    (eoq : 2 ≤ dist o q ∧ dist o q ≤ 2 * h0) (eor : 2 ≤ dist o r ∧ dist o r ≤ 2 * h0)
    (epr : 2 ≤ dist p r ∧ dist p r ≤ 2 * h0) (epq : 2 ≤ dist p q ∧ dist p q ≤ 2 * h0)
    (hop : dist o p = 3) (hqr : dist q r = 3)
    (l1 : dist o r ≤ dist o q) (l2 : dist p r ≤ dist o q) (l3 : dist p q ≤ dist o q) (l4 : dist p q ≤ dist o r) :
    8.472 < dist o q + dist p q + dist p r + dist o r := by
  have n1 : ‖p - o‖ = 3 := by rw [← dist_eq_norm, dist_comm, hop]
  have n4 : ‖r - q‖ = 3 := by rw [← dist_eq_norm, dist_comm, hqr]
  have nq : ‖q - o‖ = dist o q := by rw [dist_comm, dist_eq_norm]
  have nr : ‖r - o‖ = dist o r := by rw [dist_comm, dist_eq_norm]
  have npr : ‖r - p‖ = dist p r := by rw [dist_comm, dist_eq_norm]
  have npq : ‖q - p‖ = dist p q := by rw [dist_comm, dist_eq_norm]
  have h := h107 (‖p - o‖ ^ 2) (‖q - o‖ ^ 2) (‖r - o‖ ^ 2) (‖r - q‖ ^ 2) (‖r - p‖ ^ 2) (‖q - p‖ ^ 2)
    (by rw [n1]; norm_num) (sq_box eoq.1 eoq.2) (sq_box eor.1 eor.2) (by rw [n4]; norm_num)
    (sq_box epr.1 epr.2) (sq_box epq.1 epq.2)
  have hΔ : 0 ≤ Ineq.delta_x (‖p - o‖ ^ 2) (‖q - o‖ ^ 2) (‖r - o‖ ^ 2) (‖r - q‖ ^ 2) (‖r - p‖ ^ 2)
      (‖q - p‖ ^ 2) := by
    have := delta_nonneg (p - o) (q - o) (r - o)
    simp only [SX.delta, sx, sub_sub_sub_cancel_right] at this
    exact this
  rcases h with h | h | h | h | h | h
  · linarith
  all_goals
    simp only [Ineq.unit6, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x5, Ineq.sqrt_x6, sqrt_norm_sq] at h
    linarith

/-- The perimeter of a quadrilateral `a, b, c, d` with both diagonals `3` whose longest edge is `ab`. -/
theorem q4_perim_long (h107 : Ineq.Entry0107) {a b c d : R3}
    (eab : 2 ≤ dist a b ∧ dist a b ≤ 2 * h0) (ebc : 2 ≤ dist b c ∧ dist b c ≤ 2 * h0)
    (ecd : 2 ≤ dist c d ∧ dist c d ≤ 2 * h0) (eda : 2 ≤ dist d a ∧ dist d a ≤ 2 * h0)
    (hac : dist a c = 3) (hbd : dist b d = 3)
    (l1 : dist b c ≤ dist a b) (l2 : dist c d ≤ dist a b) (l3 : dist d a ≤ dist a b) :
    8.472 < dist a b + dist b c + dist c d + dist d a := by
  have sw : ∀ {p q : R3}, 2 ≤ dist p q ∧ dist p q ≤ 2 * h0 → 2 ≤ dist q p ∧ dist q p ≤ 2 * h0 := by
    intro p q h
    rw [dist_comm]
    exact h
  have cba := dist_comm b a
  have ccb := dist_comm c b
  have cdc := dist_comm d c
  have cad := dist_comm a d
  rcases le_total (dist b c) (dist d a) with h | h
  · have := q4_perim_core h107 (o := a) (p := c) (q := b) (r := d) eab (sw eda) ecd (sw ebc) hac hbd
      (by linarith) l2 (by linarith) (by linarith)
    linarith
  · have := q4_perim_core h107 (o := b) (p := d) (q := a) (r := c) (sw eab) ebc (sw ecd) eda hbd hac
      (by linarith) (by linarith) (by linarith) h
    linarith

/-- **The perimeter of a quadrilateral with both diagonals `3`** exceeds `8.472` (entry `5691615370`). -/
theorem q4_perim (h107 : Ineq.Entry0107) {a b c d : R3}
    (eab : 2 ≤ dist a b ∧ dist a b ≤ 2 * h0) (ebc : 2 ≤ dist b c ∧ dist b c ≤ 2 * h0)
    (ecd : 2 ≤ dist c d ∧ dist c d ≤ 2 * h0) (eda : 2 ≤ dist d a ∧ dist d a ≤ 2 * h0)
    (hac : dist a c = 3) (hbd : dist b d = 3) :
    8.472 < dist a b + dist b c + dist c d + dist d a := by
  have hca : dist c a = 3 := by rw [dist_comm]; exact hac
  have hdb : dist d b = 3 := by rw [dist_comm]; exact hbd
  by_cases H1 : dist b c ≤ dist a b ∧ dist c d ≤ dist a b ∧ dist d a ≤ dist a b
  · exact q4_perim_long h107 eab ebc ecd eda hac hbd H1.1 H1.2.1 H1.2.2
  by_cases H2 : dist c d ≤ dist b c ∧ dist d a ≤ dist b c ∧ dist a b ≤ dist b c
  · have := q4_perim_long h107 ebc ecd eda eab hbd hca H2.1 H2.2.1 H2.2.2
    linarith
  by_cases H3 : dist d a ≤ dist c d ∧ dist a b ≤ dist c d ∧ dist b c ≤ dist c d
  · have := q4_perim_long h107 ecd eda eab ebc hca hdb H3.1 H3.2.1 H3.2.2
    linarith
  have H4 : dist a b ≤ dist d a ∧ dist b c ≤ dist d a ∧ dist c d ≤ dist d a := by
    simp only [not_and_or, not_le] at H1 H2 H3
    refine ⟨?_, ?_, ?_⟩ <;> by_contra hc <;> push Not at hc <;>
      rcases H1 with h1 | h1 | h1 <;> rcases H2 with h2 | h2 | h2 <;> rcases H3 with h3 | h3 | h3 <;> linarith
  have := q4_perim_long h107 eda eab ebc ecd hdb hac H4.1 H4.2.1 H4.2.2
  linarith

/-- The three bounds for a triangle `p, a, c` with the cut `|a - c| = 3` (entries `9563139965 d, e, f`). -/
theorem q4_T2tri (h220 : Ineq.Entry0220) (h221 : Ineq.Entry0221) (h222 : Ineq.Entry0222) {p a c : R3}
    (np : 2 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * h0) (na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 2 * h0) (nc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 2 * h0)
    (epa : 2 ≤ dist p a ∧ dist p a ≤ 2 * h0) (epc : 2 ≤ dist p c ∧ dist p c ≤ 2 * h0) (hac : dist a c = 3) :
    (dist p c ≤ 2.472 → dist p a ≤ 2.472 →
      0.2335 - 2.118 + 0.5 * dist p c + 0.5 * dist p a < tauTri (sx p a c)) ∧
    (2.467 ≤ dist p c → 0.352 < tauTri (sx p a c)) ∧ 0.115 < tauTri (sx p a c) := by
  have hh0 : h0 = 1.26 := rfl
  have b : ∀ {y : R3}, 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * h0 → 4 ≤ ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 ≤ 2 * 1.26 * 2 * 1.26 := by
    intro y hy
    have := norm_sq_box hy.1 hy.2
    exact ⟨this.1, by linarith [this.2]⟩
  have n4 : ‖c - a‖ = 3 := by rw [← dist_eq_norm, dist_comm, hac]
  have b4 : 3 * 3 ≤ ‖c - a‖ ^ 2 ∧ ‖c - a‖ ^ 2 ≤ 3 * 3 := by rw [n4]; norm_num
  have n5 : ‖c - p‖ = dist p c := by rw [dist_comm, dist_eq_norm]
  have n6 : ‖a - p‖ = dist p a := by rw [dist_comm, dist_eq_norm]
  have b5 := sq_box epc.1 epc.2
  have b6 := sq_box epa.1 epa.2
  have d5 := dist_nonneg (x := p) (y := c)
  have d6 := dist_nonneg (x := p) (y := a)
  have hT : tauTri (sx p a c) =
      Ineq.rhazimatn_x (‖p‖ ^ 2) (‖a‖ ^ 2) (‖c‖ ^ 2) (‖c - a‖ ^ 2) (‖c - p‖ ^ 2) (‖a - p‖ ^ 2) +
      Ineq.rhazim2atn_x (‖p‖ ^ 2) (‖a‖ ^ 2) (‖c‖ ^ 2) (‖c - a‖ ^ 2) (‖c - p‖ ^ 2) (‖a - p‖ ^ 2) +
      Ineq.rhazim3atn_x (‖p‖ ^ 2) (‖a‖ ^ 2) (‖c‖ ^ 2) (‖c - a‖ ^ 2) (‖c - p‖ ^ 2) (‖a - p‖ ^ 2) -
      (π + Ineq.const1 * π) := rfl
  refine ⟨fun h1 h2 => ?_, fun h1 => ?_, ?_⟩
  · have e := h220 (‖p‖ ^ 2) (‖a‖ ^ 2) (‖c‖ ^ 2) (‖c - a‖ ^ 2) (‖c - p‖ ^ 2) (‖a - p‖ ^ 2) (b np) (b na) (b nc) b4
      ⟨b5.1, by rw [n5]; nlinarith⟩ ⟨b6.1, by rw [n6]; nlinarith⟩
    simp only [Ineq.unit6, Ineq.sqrt_x5, Ineq.sqrt_x6, sqrt_norm_sq] at e
    rw [hT]
    linarith
  · have e := h221 (‖p‖ ^ 2) (‖a‖ ^ 2) (‖c‖ ^ 2) (‖c - a‖ ^ 2) (‖c - p‖ ^ 2) (‖a - p‖ ^ 2) (b np) (b na) (b nc) b4
      ⟨by rw [n5]; nlinarith, by linarith [b5.2]⟩ ⟨b6.1, by linarith [b6.2]⟩
    simp only [Ineq.unit6] at e
    rw [hT]
    linarith
  · have e := h222 (‖p‖ ^ 2) (‖a‖ ^ 2) (‖c‖ ^ 2) (‖c - a‖ ^ 2) (‖c - p‖ ^ 2) (‖a - p‖ ^ 2) (b np) (b na) (b nc) b4
      ⟨b5.1, by linarith [b5.2]⟩ ⟨b6.1, by linarith [b6.2]⟩
    simp only [Ineq.unit6] at e
    rw [hT]
    linarith

/-- **`4T2`**: a convex quadrilateral of `QK` with both diagonals `3` has `τ > 0.467`. -/
theorem q4_T2 (h107 : Ineq.Entry0107) (h220 : Ineq.Entry0220) (h221 : Ineq.Entry0221) (h222 : Ineq.Entry0222)
    {v : ℕ → R3} (hv : v ∈ QK) (hc : ConvPoly v 4) (d02 : dist (v 0) (v 2) = 3) (d13 : dist (v 1) (v 3) = 3) :
    0.467 < tauP v 4 := by
  have hn := hv.2.1
  have v4 : v 4 = v 0 := hv.1 0
  have e01 : 2 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 2 * h0 := hv.2.2.1 0
  have e12 : 2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 2 * h0 := hv.2.2.1 1
  have e23 : 2 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤ 2 * h0 := hv.2.2.1 2
  have e30 : 2 ≤ dist (v 3) (v 0) ∧ dist (v 3) (v 0) ≤ 2 * h0 := by
    have h : 2 ≤ dist (v 3) (v 4) ∧ dist (v 3) (v 4) ≤ 2 * h0 := hv.2.2.1 3
    rwa [v4] at h
  have sw : ∀ {p q : R3}, 2 ≤ dist p q ∧ dist p q ≤ 2 * h0 → 2 ≤ dist q p ∧ dist q p ≤ 2 * h0 := by
    intro p q h
    rw [dist_comm]
    exact h
  have hP := q4_perim h107 e01 e12 e23 e30 d02 d13
  have d20 : dist (v 2) (v 0) = 3 := by rw [dist_comm]; exact d02
  have F1 := q4_T2tri h220 h221 h222 (hn 1) (hn 0) (hn 2) (sw e01) e12 d02
  have F1' := q4_T2tri h220 h221 h222 (hn 1) (hn 2) (hn 0) e12 (sw e01) d20
  have F2 := q4_T2tri h220 h221 h222 (hn 3) (hn 0) (hn 2) e30 (sw e23) d02
  have F2' := q4_T2tri h220 h221 h222 (hn 3) (hn 2) (hn 0) (sw e23) e30 d20
  rw [tauTri_swap] at F1' F2'
  rw [q4_split hc]
  have c10 : dist (v 1) (v 0) = dist (v 0) (v 1) := dist_comm _ _
  have c32 : dist (v 3) (v 2) = dist (v 2) (v 3) := dist_comm _ _
  by_cases g12 : 2.467 ≤ dist (v 1) (v 2)
  · linarith [F1.2.1 g12, F2.2.2]
  by_cases g01 : 2.467 ≤ dist (v 0) (v 1)
  · linarith [F1'.2.1 (by rw [c10]; exact g01), F2.2.2]
  by_cases g23 : 2.467 ≤ dist (v 2) (v 3)
  · linarith [F2.2.1 (by rw [c32]; exact g23), F1.2.2]
  by_cases g30 : 2.467 ≤ dist (v 3) (v 0)
  · linarith [F2'.2.1 g30, F1.2.2]
  push Not at g12 g01 g23 g30
  have t1 := F1.1 (by linarith) (by rw [c10]; linarith)
  have t2 := F2.1 (by rw [c32]; linarith) (by linarith)
  linarith

/-! ## `3T1`, `3T5`: slicing along a short diagonal -/

/-- **A triangle with two standard edges and the third edge in `[2h₀, 3.01]` has `τ_tri > 0.103`** (entries
`3603097872` and `5541487347`). -/
theorem q4_tri_cut (h057 : Ineq.Entry0057) (h100 : Ineq.Entry0100) {p a c : R3}
    (np : 2 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * h0) (na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 2 * h0) (nc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 2 * h0)
    (epa : 2 ≤ dist p a ∧ dist p a ≤ 2 * h0) (epc : 2 ≤ dist p c ∧ dist p c ≤ 2 * h0)
    (hac1 : 2 * h0 ≤ dist a c) (hac2 : dist a c ≤ 3.01) : 0.103 < tauTri (sx p a c) := by
  have hh0 : h0 = 1.26 := rfl
  have n4 : ‖c - a‖ = dist a c := by rw [dist_comm, dist_eq_norm]
  have hd0 := dist_nonneg (x := a) (y := c)
  rcases le_total 8 (‖c - a‖ ^ 2) with h8 | h8
  · -- `3T1`: the cut in `[√8, 3.01]`
    have e := h057 (‖p‖ ^ 2) (‖a‖ ^ 2) (‖c‖ ^ 2) (‖c - a‖ ^ 2) (‖c - p‖ ^ 2) (‖a - p‖ ^ 2)
      (norm_sq_box np.1 np.2) (norm_sq_box na.1 na.2) (norm_sq_box nc.1 nc.2)
      ⟨h8, by rw [n4]; nlinarith⟩ (sq_box epc.1 epc.2) (sq_box epa.1 epa.2)
    have hΔ := delta_nonneg p a c
    simp only [SX.delta, sx] at hΔ
    rcases e with e | e
    · simp only [Ineq.unit6, Ineq.sqrt_x4, sqrt_norm_sq] at e
      simp only [tauTri, sx]
      linarith
    · linarith
  · -- `3T5`: the cut in `[2h₀, √8]`
    have e := h100 (‖a‖ ^ 2) (‖c‖ ^ 2) (‖p‖ ^ 2) (‖p - c‖ ^ 2) (‖p - a‖ ^ 2) (‖c - a‖ ^ 2)
      (norm_sq_box na.1 na.2) (norm_sq_box nc.1 nc.2) (norm_sq_box np.1 np.2)
      (sq_box (a := c) (b := p) (by rw [dist_comm]; exact epc.1) (by rw [dist_comm]; exact epc.2))
      (sq_box (a := a) (b := p) (by rw [dist_comm]; exact epa.1) (by rw [dist_comm]; exact epa.2))
      ⟨by rw [n4]; nlinarith, h8⟩
    rw [q4_tauTri_cyc p a c]
    simp only [Ineq.unit6] at e
    simp only [tauTri, sx]
    linarith

/-- **Slicing along a diagonal in `[2h₀, 3.01]`**: a convex quadrilateral with norms and edges in `[2, 2h₀]` and
such a diagonal `v 0 v 2` has `τ > 0.206`. -/
theorem q4_slice (h057 : Ineq.Entry0057) (h100 : Ineq.Entry0100) {v : ℕ → R3} (hc : ConvPoly v 4)
    (hn : ∀ n, 2 ≤ ‖v n‖ ∧ ‖v n‖ ≤ 2 * h0)
    (he : ∀ n, 2 ≤ dist (v n) (v (n + 1)) ∧ dist (v n) (v (n + 1)) ≤ 2 * h0)
    (hd1 : 2 * h0 ≤ dist (v 0) (v 2)) (hd2 : dist (v 0) (v 2) ≤ 3.01) : 0.206 < tauP v 4 := by
  rw [q4_split hc]
  have v4 : v 4 = v 0 := hc.x_k
  have e01 : 2 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 2 * h0 := he 0
  have e12 : 2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 2 * h0 := he 1
  have e23 : 2 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤ 2 * h0 := he 2
  have e30 : 2 ≤ dist (v 3) (v 0) ∧ dist (v 3) (v 0) ≤ 2 * h0 := by
    have h : 2 ≤ dist (v 3) (v 4) ∧ dist (v 3) (v 4) ≤ 2 * h0 := he 3
    rwa [v4] at h
  have t1 := q4_tri_cut h057 h100 (hn 1) (hn 0) (hn 2)
    ⟨by rw [dist_comm]; exact e01.1, by rw [dist_comm]; exact e01.2⟩ e12 hd1 hd2
  have t2 := q4_tri_cut h057 h100 (hn 3) (hn 0) (hn 2) e30
    ⟨by rw [dist_comm]; exact e23.1, by rw [dist_comm]; exact e23.2⟩ hd1 hd2
  linarith

end Kepler

#print axioms Kepler.q4_T1
#print axioms Kepler.q4_perim
#print axioms Kepler.q4_T2
#print axioms Kepler.q4_slice
