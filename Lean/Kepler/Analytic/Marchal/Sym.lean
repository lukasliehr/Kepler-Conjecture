import Kepler.Analytic.Marchal.TwoCell

/-!
# Symmetries of the definitions

`IsSmall4` is invariant under permutations of the four points, `IsApex` under permutations of the triangle;
`wedge u w p q`, `Forb V u w`, `dcone u w` and `C2 V u w` are symmetric in `u, w`.
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

theorem r4_swap12 {a b c d : R3} (hD : det3 (b - a) (c - a) (d - a) ≠ 0)
    (hD' : det3 (a - b) (c - b) (d - b) ≠ 0) : r4 b a c d = r4 a b c d := by
  have e : cc4 b a c d = cc4 a b c d := by
    apply cc4_unique hD
    · rw [dist_cc4 hD' (Or.inl rfl)]; rfl
    · rw [dist_cc4 hD' (Or.inr (Or.inl rfl))]; exact (dist_cc4 hD' (Or.inl rfl)).symm
    · rw [dist_cc4 hD' (Or.inr (Or.inr rfl))]; exact (dist_cc4 hD' (Or.inl rfl)).symm
  rw [r4, r4, e, dist_cc4 hD (Or.inl rfl)]; rfl

theorem IsSmall4.swap12 {V : Set R3} {a b c d : R3} (h : IsSmall4 V a b c d) : IsSmall4 V b a c d := by
  obtain ⟨ha, hb, hc, hd, hD, hr⟩ := h
  have hD' : det3 (a - b) (c - b) (d - b) ≠ 0 := by
    intro h0; apply hD; simp only [det3, PiLp.sub_apply] at h0 ⊢; linarith
  exact ⟨hb, ha, hc, hd, hD', by rw [r4_swap12 hD hD']; exact hr⟩

theorem IsSmall4.swap23 {V : Set R3} {a b c d : R3} (h : IsSmall4 V a b c d) : IsSmall4 V a c b d := by
  obtain ⟨ha, hb, hc, hd, hD, hr⟩ := h
  have hD' : det3 (c - a) (b - a) (d - a) ≠ 0 := by
    intro h0; apply hD; simp only [det3, PiLp.sub_apply] at h0 ⊢; linarith
  refine ⟨ha, hc, hb, hd, hD', ?_⟩
  have e : cc4 a c b d = cc4 a b c d := by
    apply cc4_unique hD
    · exact dist_cc4 hD' (Or.inr (Or.inl rfl))
    · exact dist_cc4 hD' (Or.inl rfl)
    · exact dist_cc4 hD' (Or.inr (Or.inr rfl))
  rw [r4, e]; exact hr

theorem IsSmall4.swap34 {V : Set R3} {a b c d : R3} (h : IsSmall4 V a b c d) : IsSmall4 V a b d c := by
  obtain ⟨ha, hb, hc, hd, hD, hr⟩ := h
  have hD' : det3 (b - a) (d - a) (c - a) ≠ 0 := by
    intro h0; apply hD; simp only [det3, PiLp.sub_apply] at h0 ⊢; linarith
  refine ⟨ha, hb, hd, hc, hD', ?_⟩
  have e : cc4 a b d c = cc4 a b c d := by
    apply cc4_unique hD
    · exact dist_cc4 hD' (Or.inl rfl)
    · exact dist_cc4 hD' (Or.inr (Or.inr rfl))
    · exact dist_cc4 hD' (Or.inr (Or.inl rfl))
  rw [r4, e]; exact hr

theorem IsApex.swap12 {V : Set R3} {u v w ξ : R3} (h : IsApex V u v w ξ) : IsApex V v u w ξ := by
  obtain ⟨hu, hv, hw, du, dv, dw, hD, hξ⟩ := h
  refine ⟨hv, hu, hw, dv, du, dw, ?_, hξ⟩
  intro h0; apply hD; simp only [det3, PiLp.sub_apply] at h0 ⊢; linarith

theorem IsApex.swap23 {V : Set R3} {u v w ξ : R3} (h : IsApex V u v w ξ) : IsApex V u w v ξ := by
  obtain ⟨hu, hv, hw, du, dv, dw, hD, hξ⟩ := h
  refine ⟨hu, hw, hv, du, dw, dv, ?_, hξ⟩
  intro h0; apply hD; simp only [det3, PiLp.sub_apply] at h0 ⊢; linarith

theorem wedge_swap (u w p q : R3) : wedge w u p q = wedge u w p q := by
  ext x
  simp only [wedge, Set.mem_setOf_eq]
  have e1 : det3 (u - w) (p - w) (q - w) = -det3 (w - u) (p - u) (q - u) := by
    simp only [det3, PiLp.sub_apply]; ring
  have e2 : det3 (u - w) (x - w) (q - w) = -det3 (w - u) (x - u) (q - u) := by
    simp only [det3, PiLp.sub_apply]; ring
  have e3 : det3 (u - w) (p - w) (x - w) = -det3 (w - u) (p - u) (x - u) := by
    simp only [det3, PiLp.sub_apply]; ring
  rw [e1, e2, e3, neg_mul_neg, neg_mul_neg]

theorem Forb_swap (V : Set R3) (u w : R3) : Forb V w u = Forb V u w := by
  ext x
  simp only [Forb, Set.mem_setOf_eq, wedge_swap]
  constructor
  · rintro ⟨p, q, h | h, hx⟩
    · exact ⟨p, q, Or.inl h.swap12, hx⟩
    · exact ⟨p, q, Or.inr h.swap12, hx⟩
  · rintro ⟨p, q, h | h, hx⟩
    · exact ⟨p, q, Or.inl h.swap12, hx⟩
    · exact ⟨p, q, Or.inr h.swap12, hx⟩

theorem dcone_swap (u w : R3) : dcone w u = dcone u w := by
  ext x
  simp only [dcone, Set.mem_setOf_eq, dist_comm w u]
  exact And.comm

theorem C2_swap (V : Set R3) (u w : R3) : C2 V w u = C2 V u w := by
  rw [C2, C2, dcone_swap, Forb_swap, Set.pair_comm]

/-- A tetrahedron lies in the wedge of each of its edges; in the form used for `Forb`. -/
theorem tetra_sub_Forb {V : Set R3} {u w p q : R3} (h : IsApex V u w p q ∨ IsSmall4 V u w p q) :
    tetra u w p q ⊆ Forb V u w := fun x hx => ⟨p, q, h, tetra_sub_wedge u w p q hx⟩

end Kepler.Marchal
