import Kepler.Analytic.Final.S9Main

/-!
# Section 9: the row `perimZ` ((L4): the perimeter of a quadrilateral of (Qc) is at least `8.472`)

The entry `5691615370` states the bound for the four points of a quadrilateral whose two diagonals have length
exactly `3` (with `Δ ≥ 0` and an order of the edges). For a quadrilateral with diagonals `≥ 3`: `Δ` of its six
squared distances is `≥ 0`; `Δ` is a concave quadratic in each diagonal with its vertex below `9`, so `Δ` stays
`≥ 0` when first one, then the other diagonal is replaced by `3`; and a symmetry of the quadrilateral brings the
edges into the order of the entry.
-/

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

/-- `Δ` decreases in `x₄` beyond its vertex. -/
theorem delta_dec4 {x1 x2 x3 x4 x5 x6 c : ℝ} (hc : c ≤ x4)
    (hB : x1 * (-x1 + x2 + x3 + x5 + x6) + (x2 - x6) * (x5 - x3) ≤ x1 * (x4 + c)) :
    Ineq.delta_x x1 x2 x3 x4 x5 x6 ≤ Ineq.delta_x x1 x2 x3 c x5 x6 := by
  have e : Ineq.delta_x x1 x2 x3 x4 x5 x6 - Ineq.delta_x x1 x2 x3 c x5 x6 =
      (x4 - c) * (x1 * (-x1 + x2 + x3 + x5 + x6) + (x2 - x6) * (x5 - x3) - x1 * (x4 + c)) := by
    unfold Ineq.delta_x; ring
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hB)]

/-- The vertex of `Δ` in `x₄` is below `9` when `x₁ ≥ 9` and the edges are at most `2.52`. -/
theorem B_le {x1 x2 x3 x5 x6 : ℝ} (h1 : 9 ≤ x1) (h2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (h3 : 4 ≤ x3 ∧ x3 ≤ 6.3504)
    (h5 : 4 ≤ x5 ∧ x5 ≤ 6.3504) (h6 : 4 ≤ x6 ∧ x6 ≤ 6.3504) :
    x1 * (-x1 + x2 + x3 + x5 + x6) + (x2 - x6) * (x5 - x3) ≤ 18 * x1 := by
  have a1 : (x2 - x6) ^ 2 ≤ 2.3504 ^ 2 := by nlinarith
  have a2 : (x5 - x3) ^ 2 ≤ 2.3504 ^ 2 := by nlinarith
  have a3 : 2 * ((x2 - x6) * (x5 - x3)) ≤ (x2 - x6) ^ 2 + (x5 - x3) ^ 2 := by nlinarith [sq_nonneg (x2 - x6 - (x5 - x3))]
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show (0 : ℝ) ≤ 27 - (x2 + x3 + x5 + x6) by linarith)]

/-- `Δ ≥ 0` for the squared distances of four points. -/
theorem delta_pts (p0 p1 p2 p3 : R3) :
    0 ≤ Ineq.delta_x (‖p1 - p0‖ ^ 2) (‖p2 - p0‖ ^ 2) (‖p3 - p0‖ ^ 2) (‖p3 - p2‖ ^ 2) (‖p3 - p1‖ ^ 2) (‖p2 - p1‖ ^ 2) := by
  have e := delta_eq (p1 - p0) (p2 - p0) (p3 - p0)
  have h1 : (p3 - p0) - (p2 - p0) = p3 - p2 := sub_sub_sub_cancel_right _ _ _
  have h2 : (p3 - p0) - (p1 - p0) = p3 - p1 := sub_sub_sub_cancel_right _ _ _
  have h3 : (p2 - p0) - (p1 - p0) = p2 - p1 := sub_sub_sub_cancel_right _ _ _
  have hx : (sx (p1 - p0) (p2 - p0) (p3 - p0)).delta = Ineq.delta_x (‖p1 - p0‖ ^ 2) (‖p2 - p0‖ ^ 2)
      (‖p3 - p0‖ ^ 2) (‖p3 - p2‖ ^ 2) (‖p3 - p1‖ ^ 2) (‖p2 - p1‖ ^ 2) := by
    show Ineq.delta_x _ _ _ (‖(p3 - p0) - (p2 - p0)‖ ^ 2) (‖(p3 - p0) - (p1 - p0)‖ ^ 2)
      (‖(p2 - p0) - (p1 - p0)‖ ^ 2) = _
    rw [h1, h2, h3]; rfl
  rw [← hx, e]; positivity

theorem sq_box' {d : ℝ} (h1 : 2 ≤ d) (h2 : d ≤ 2.52) : (4 : ℝ) ≤ d ^ 2 ∧ d ^ 2 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩

set_option maxHeartbeats 1000000 in
/-- **The perimeter of a quadrilateral with edges in `[2, 2.52]` and diagonals `≥ 3` is at least `8.472`.** -/
theorem perim_quad (h107 : Ineq.Entry0107) (q0 q1 q2 q3 : R3)
    (e01 : 2 ≤ dist q0 q1 ∧ dist q0 q1 ≤ 2.52) (e12 : 2 ≤ dist q1 q2 ∧ dist q1 q2 ≤ 2.52)
    (e23 : 2 ≤ dist q2 q3 ∧ dist q2 q3 ≤ 2.52) (e30 : 2 ≤ dist q3 q0 ∧ dist q3 q0 ≤ 2.52)
    (d02 : 3 ≤ dist q0 q2) (d13 : 3 ≤ dist q1 q3) :
    8.472 ≤ dist q0 q1 + dist q1 q2 + dist q2 q3 + dist q3 q0 := by
  set A := dist q0 q1 with hA
  set B := dist q1 q2 with hB
  set C := dist q2 q3 with hCC
  set E := dist q3 q0 with hE
  -- the squared distances of the points `q0, q2, q1, q3`
  have hd := delta_pts q0 q2 q1 q3
  have n1 : ‖q2 - q0‖ = dist q0 q2 := by rw [dist_comm, dist_eq_norm]
  have n2 : ‖q1 - q0‖ = A := by rw [hA, dist_comm, dist_eq_norm]
  have n3 : ‖q3 - q0‖ = E := by rw [hE, dist_eq_norm]
  have n4 : ‖q3 - q1‖ = dist q1 q3 := by rw [dist_comm, dist_eq_norm]
  have n5 : ‖q3 - q2‖ = C := by rw [hCC, dist_comm, dist_eq_norm]
  have n6 : ‖q1 - q2‖ = B := by rw [hB, dist_eq_norm]
  rw [n1, n2, n3, n4, n5, n6] at hd
  have bA := sq_box' e01.1 e01.2
  have bB := sq_box' e12.1 e12.2
  have bC := sq_box' e23.1 e23.2
  have bE := sq_box' e30.1 e30.2
  have x1 : (9 : ℝ) ≤ dist q0 q2 ^ 2 := by nlinarith
  have x4 : (9 : ℝ) ≤ dist q1 q3 ^ 2 := by nlinarith
  -- replace the diagonal `q1 q3`, then `q0 q2`, by `3`
  have s1 := delta_dec4 (x1 := dist q0 q2 ^ 2) (x2 := A ^ 2) (x3 := E ^ 2) (x5 := C ^ 2) (x6 := B ^ 2) x4
    (by have := B_le x1 bA bE bC bB
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ dist q0 q2 ^ 2) (sub_nonneg.mpr x4)])
  have hsw : ∀ y1 y2 y3 y4 y5 y6 : ℝ, Ineq.delta_x y1 y2 y3 y4 y5 y6 = Ineq.delta_x y4 y2 y6 y1 y5 y3 := by
    intro y1 y2 y3 y4 y5 y6; unfold Ineq.delta_x; ring
  have s2 := delta_dec4 (x1 := 9) (x2 := A ^ 2) (x3 := B ^ 2) (x4 := dist q0 q2 ^ 2) (x5 := C ^ 2) (x6 := E ^ 2) x1
    (by have := B_le (le_refl 9) bA bB bC bE; nlinarith)
  have s2' : Ineq.delta_x (dist q0 q2 ^ 2) (A ^ 2) (E ^ 2) 9 (C ^ 2) (B ^ 2) ≤
      Ineq.delta_x 9 (A ^ 2) (E ^ 2) 9 (C ^ 2) (B ^ 2) := by
    rw [hsw (dist q0 q2 ^ 2), hsw 9 (A ^ 2) (E ^ 2) 9]; exact s2
  have h0 : 0 ≤ Ineq.delta_x 9 (A ^ 2) (E ^ 2) 9 (C ^ 2) (B ^ 2) := by linarith
  -- the entry in the order of its edges
  have key : ∀ a b c d : ℝ, 2 ≤ a → a ≤ 2.52 → 2 ≤ b → b ≤ 2.52 → 2 ≤ c → c ≤ 2.52 → 2 ≤ d → d ≤ 2.52 →
      0 ≤ Ineq.delta_x 9 (a ^ 2) (b ^ 2) 9 (c ^ 2) (d ^ 2) → b ≤ a → c ≤ a → d ≤ a → d ≤ b →
      8.472 ≤ a + b + c + d := by
    intro a b c d a1 a2 b1 b2 c1 c2 d1 d2 hΔ hba hca hda hdb
    have e := h107 9 (a ^ 2) (b ^ 2) 9 (c ^ 2) (d ^ 2) ⟨by norm_num, by norm_num⟩ (sq_box' a1 a2) (sq_box' b1 b2)
      ⟨by norm_num, by norm_num⟩ (sq_box' c1 c2) (sq_box' d1 d2)
    simp only [Ineq.unit6, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x5, Ineq.sqrt_x6, Real.sqrt_sq (by linarith : (0 : ℝ) ≤ a),
      Real.sqrt_sq (by linarith : (0 : ℝ) ≤ b), Real.sqrt_sq (by linarith : (0 : ℝ) ≤ c),
      Real.sqrt_sq (by linarith : (0 : ℝ) ≤ d)] at e
    rcases e with e | e | e | e | e | e <;> linarith
  have sym : ∀ a b c d : ℝ, Ineq.delta_x 9 (a ^ 2) (d ^ 2) 9 (c ^ 2) (b ^ 2) = Ineq.delta_x 9 (b ^ 2) (a ^ 2) 9 (d ^ 2) (c ^ 2) ∧
      Ineq.delta_x 9 (a ^ 2) (d ^ 2) 9 (c ^ 2) (b ^ 2) = Ineq.delta_x 9 (a ^ 2) (b ^ 2) 9 (c ^ 2) (d ^ 2) := by
    intro a b c d; constructor <;> unfold Ineq.delta_x <;> ring
  -- the cases: the longest edge, and the longer of its two neighbours
  obtain ⟨s12, s13⟩ := sym A B C E
  obtain ⟨s22, s23⟩ := sym B C E A
  obtain ⟨s32, s33⟩ := sym C E A B
  obtain ⟨s42, s43⟩ := sym E A B C
  have hB0 : 0 ≤ Ineq.delta_x 9 (B ^ 2) (A ^ 2) 9 (E ^ 2) (C ^ 2) := by rw [← s12]; exact h0
  have hC0 : 0 ≤ Ineq.delta_x 9 (C ^ 2) (B ^ 2) 9 (A ^ 2) (E ^ 2) := by rw [← s22]; exact hB0
  have hE0 : 0 ≤ Ineq.delta_x 9 (E ^ 2) (C ^ 2) 9 (B ^ 2) (A ^ 2) := by rw [← s32]; exact hC0
  have hmc : (B ≤ A ∧ C ≤ A ∧ E ≤ A) ∨ (A ≤ B ∧ C ≤ B ∧ E ≤ B) ∨ (A ≤ C ∧ B ≤ C ∧ E ≤ C) ∨
      (A ≤ E ∧ B ≤ E ∧ C ≤ E) := by
    rcases le_total B A with h1 | h1 <;> rcases le_total E C with h2 | h2
    · rcases le_total C A with h3 | h3
      · exact Or.inl ⟨h1, h3, le_trans h2 h3⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h3, le_trans h1 h3, h2⟩))
    · rcases le_total E A with h3 | h3
      · exact Or.inl ⟨h1, le_trans h2 h3, h3⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h3, le_trans h1 h3, h2⟩))
    · rcases le_total C B with h3 | h3
      · exact Or.inr (Or.inl ⟨h1, h3, le_trans h2 h3⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨le_trans h1 h3, h3, h2⟩))
    · rcases le_total E B with h3 | h3
      · exact Or.inr (Or.inl ⟨h1, le_trans h2 h3, h3⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨le_trans h1 h3, h3, h2⟩))
  rcases hmc with ⟨mB, mC, mE⟩ | ⟨mA, mC, mE⟩ | ⟨mA, mB, mE⟩ | ⟨mA, mB, mC⟩
  · rcases le_total B E with h1 | h1
    · have := key A E C B e01.1 e01.2 e30.1 e30.2 e23.1 e23.2 e12.1 e12.2 h0 mE mC mB h1; linarith
    · have := key A B C E e01.1 e01.2 e12.1 e12.2 e23.1 e23.2 e30.1 e30.2 (by rw [← s13]; exact h0) mB mC mE h1
      linarith
  · rcases le_total C A with h1 | h1
    · have := key B A E C e12.1 e12.2 e01.1 e01.2 e30.1 e30.2 e23.1 e23.2 hB0 mA mE mC h1; linarith
    · have := key B C E A e12.1 e12.2 e23.1 e23.2 e30.1 e30.2 e01.1 e01.2 (by rw [← s23]; exact hB0) mC mE mA h1
      linarith
  · rcases le_total E B with h1 | h1
    · have := key C B A E e23.1 e23.2 e12.1 e12.2 e01.1 e01.2 e30.1 e30.2 hC0 mB mA mE h1; linarith
    · have := key C E A B e23.1 e23.2 e30.1 e30.2 e01.1 e01.2 e12.1 e12.2 (by rw [← s33]; exact hC0) mE mA mB h1
      linarith
  · rcases le_total A C with h1 | h1
    · have := key E C B A e30.1 e30.2 e23.1 e23.2 e12.1 e12.2 e01.1 e01.2 hE0 mC mB mA h1; linarith
    · have := key E A B C e30.1 e30.2 e01.1 e01.2 e12.1 e12.2 e23.1 e23.2 (by rw [← s43]; exact hE0) mA mB mC h1
      linarith

end Kepler.S9

#print axioms Kepler.S9.perim_quad
