import Kepler.Analytic.Marchal.Measurable

/-!
# Finiteness: the cells at a vertex, and the cells in a ball

`cells_at_sub`: the cells containing `v ∈ V` are among an explicit finite family built from the points of
`V ∩ B̄(v, 3)` (at most 64 of them) and the at most two apexes over each triangle of such points.
`card_cells_at_le`: at most `N₀ = 64 + 64² + 2·64⁶ + 64⁴` cells contain a given point of `V`.
`finite_cells_ball`: finitely many cells lie in a ball.
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

noncomputable def fA (t : R3 × R3 × R3) : R3 := cc3 t.1 t.2.1 t.2.2 +
  (Real.sqrt (2 - r3 t.1 t.2.1 t.2.2 ^ 2) / ‖cross (t.2.1 - t.1) (t.2.2 - t.1)‖) • cross (t.2.1 - t.1) (t.2.2 - t.1)

noncomputable def gA (t : R3 × R3 × R3) : R3 := cc3 t.1 t.2.1 t.2.2 +
  (-(Real.sqrt (2 - r3 t.1 t.2.1 t.2.2 ^ 2) / ‖cross (t.2.1 - t.1) (t.2.2 - t.1)‖)) •
    cross (t.2.1 - t.1) (t.2.2 - t.1)

/-- The family of candidate cells built from a set of points. -/
def candSet (V S : Set R3) : Set (Set R3) :=
  C1 V '' S ∪ (fun t : R3 × R3 => C2 V t.1 t.2) '' (S ×ˢ S) ∪
    (fun t : R3 × R3 × R3 × R3 => tetra t.1 t.2.1 t.2.2.1 t.2.2.2) ''
      (S ×ˢ S ×ˢ S ×ˢ (fA '' (S ×ˢ S ×ˢ S) ∪ gA '' (S ×ˢ S ×ˢ S))) ∪
    (fun t : R3 × R3 × R3 × R3 => tetra t.1 t.2.1 t.2.2.1 t.2.2.2) '' (S ×ˢ S ×ˢ S ×ˢ S)

theorem candSet_finite (V : Set R3) {S : Set R3} (hS : S.Finite) : (candSet V S).Finite := by
  unfold candSet
  have h3 := hS.prod (hS.prod hS)
  exact (((hS.image _).union ((hS.prod hS).image _)).union
    ((hS.prod (hS.prod (hS.prod ((h3.image _).union (h3.image _))))).image _)).union
    ((hS.prod (hS.prod (hS.prod hS))).image _)

theorem ncard_candSet_le (V : Set R3) {S : Set R3} (hS : S.Finite) :
    (candSet V S).ncard ≤ S.ncard + S.ncard ^ 2 + S.ncard ^ 3 * (2 * S.ncard ^ 3) + S.ncard ^ 4 := by
  unfold candSet
  have h3 := hS.prod (hS.prod hS)
  have hA : (fA '' (S ×ˢ S ×ˢ S) ∪ gA '' (S ×ˢ S ×ˢ S)).ncard ≤ 2 * S.ncard ^ 3 := by
    have a0 := Set.ncard_union_le (fA '' (S ×ˢ S ×ˢ S)) (gA '' (S ×ˢ S ×ˢ S))
    have a1 := Set.ncard_image_le (f := fA) h3
    have a2 := Set.ncard_image_le (f := gA) h3
    rw [Set.ncard_prod, Set.ncard_prod] at a1 a2
    have : S.ncard * (S.ncard * S.ncard) = S.ncard ^ 3 := by ring
    omega
  set A := fA '' (S ×ˢ S ×ˢ S) ∪ gA '' (S ×ˢ S ×ˢ S)
  have hAf : A.Finite := (h3.image _).union (h3.image _)
  have e1 := Set.ncard_union_le (C1 V '' S ∪ (fun t : R3 × R3 => C2 V t.1 t.2) '' (S ×ˢ S) ∪
    (fun t : R3 × R3 × R3 × R3 => tetra t.1 t.2.1 t.2.2.1 t.2.2.2) '' (S ×ˢ S ×ˢ S ×ˢ A))
    ((fun t : R3 × R3 × R3 × R3 => tetra t.1 t.2.1 t.2.2.1 t.2.2.2) '' (S ×ˢ S ×ˢ S ×ˢ S))
  have e2 := Set.ncard_union_le (C1 V '' S ∪ (fun t : R3 × R3 => C2 V t.1 t.2) '' (S ×ˢ S))
    ((fun t : R3 × R3 × R3 × R3 => tetra t.1 t.2.1 t.2.2.1 t.2.2.2) '' (S ×ˢ S ×ˢ S ×ˢ A))
  have e3 := Set.ncard_union_le (C1 V '' S) ((fun t : R3 × R3 => C2 V t.1 t.2) '' (S ×ˢ S))
  have h1 := Set.ncard_image_le (f := C1 V) hS
  have h2 := Set.ncard_image_le (f := fun t : R3 × R3 => C2 V t.1 t.2) (hS.prod hS)
  have h3' := Set.ncard_image_le (f := fun t : R3 × R3 × R3 × R3 => tetra t.1 t.2.1 t.2.2.1 t.2.2.2)
    (hS.prod (hS.prod (hS.prod hAf)))
  have h4 := Set.ncard_image_le (f := fun t : R3 × R3 × R3 × R3 => tetra t.1 t.2.1 t.2.2.1 t.2.2.2)
    (hS.prod (hS.prod (hS.prod hS)))
  rw [Set.ncard_prod] at h2
  rw [Set.ncard_prod, Set.ncard_prod, Set.ncard_prod] at h3' h4
  have k3 : S.ncard * (S.ncard * (S.ncard * A.ncard)) ≤ S.ncard ^ 3 * (2 * S.ncard ^ 3) := by
    have := Nat.mul_le_mul_left (S.ncard * (S.ncard * S.ncard)) hA
    calc S.ncard * (S.ncard * (S.ncard * A.ncard)) = S.ncard * (S.ncard * S.ncard) * A.ncard := by ring
      _ ≤ S.ncard * (S.ncard * S.ncard) * (2 * S.ncard ^ 3) := this
      _ = S.ncard ^ 3 * (2 * S.ncard ^ 3) := by ring
  have k2 : S.ncard * S.ncard = S.ncard ^ 2 := by ring
  have k4 : S.ncard * (S.ncard * (S.ncard * S.ncard)) = S.ncard ^ 4 := by ring
  omega

/-- **The cells containing a point `v ∈ V` are among the candidates of `V ∩ B̄(v, 3)`.** -/
theorem cells_at_sub {V : Set R3} (hV : IsPacking V) {v : R3} (hv : v ∈ V) {X : Set R3} (hX : X ∈ cells V)
    (hvX : v ∈ X) : X ∈ candSet V (V ∩ closedBall v 3) := by
  have hsub := cells_sub_closedBall hV hX ⟨hv, hvX⟩
  have memS : ∀ x, x ∈ V ∩ X → x ∈ V ∩ closedBall v 3 := fun x hx =>
    ⟨hx.1, hsub hx.2⟩
  rcases hX with ⟨u, hu, rfl⟩ | ⟨u, hu, w, hw, huw, hd, rfl⟩ | ⟨a, b, c, ξ, h, rfl⟩ | ⟨a, b, c, d, h, rfl⟩
  · have hu' : u ∈ V ∩ closedBall v 3 := memS u ⟨hu, Or.inr rfl⟩
    refine Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ ?_))
    exact ⟨u, hu', rfl⟩
  · have hu' : u ∈ V ∩ closedBall v 3 := memS u ⟨hu, Or.inr (Or.inl rfl)⟩
    have hw' : w ∈ V ∩ closedBall v 3 := memS w ⟨hw, Or.inr (Or.inr rfl)⟩
    refine Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ ?_))
    exact ⟨(u, w), Set.mk_mem_prod hu' hw', rfl⟩
  · have ha : a ∈ V ∩ closedBall v 3 := memS a ⟨h.1, mem_tetra_a _ _ _ _⟩
    have hb : b ∈ V ∩ closedBall v 3 := memS b ⟨h.2.1, mem_tetra_b _ _ _ _⟩
    have hc : c ∈ V ∩ closedBall v 3 := memS c ⟨h.2.2.1, mem_tetra_c _ _ _ _⟩
    have h3 : (a, b, c) ∈ (V ∩ closedBall v 3) ×ˢ (V ∩ closedBall v 3) ×ˢ (V ∩ closedBall v 3) :=
      Set.mk_mem_prod ha (Set.mk_mem_prod hb hc)
    have hξ : ξ ∈ fA '' ((V ∩ closedBall v 3) ×ˢ (V ∩ closedBall v 3) ×ˢ (V ∩ closedBall v 3)) ∪
        gA '' ((V ∩ closedBall v 3) ×ˢ (V ∩ closedBall v 3) ×ˢ (V ∩ closedBall v 3)) := by
      rcases apex_two h with e | e
      · exact Set.mem_union_left _ ⟨(a, b, c), h3, e.symm⟩
      · exact Set.mem_union_right _ ⟨(a, b, c), h3, e.symm⟩
    refine Set.mem_union_left _ (Set.mem_union_right _ ?_)
    exact ⟨(a, b, c, ξ), Set.mk_mem_prod ha (Set.mk_mem_prod hb (Set.mk_mem_prod hc hξ)), rfl⟩
  · have ha : a ∈ V ∩ closedBall v 3 := memS a ⟨h.1, mem_tetra_a _ _ _ _⟩
    have hb : b ∈ V ∩ closedBall v 3 := memS b ⟨h.2.1, mem_tetra_b _ _ _ _⟩
    have hc : c ∈ V ∩ closedBall v 3 := memS c ⟨h.2.2.1, mem_tetra_c _ _ _ _⟩
    have hd : d ∈ V ∩ closedBall v 3 := memS d ⟨h.2.2.2.1, mem_tetra_d _ _ _ _⟩
    refine Set.mem_union_right _ ?_
    exact ⟨(a, b, c, d), Set.mk_mem_prod ha (Set.mk_mem_prod hb (Set.mk_mem_prod hc hd)), rfl⟩

/-- **At most `N₀` cells contain a point of `V`.** -/
theorem card_cells_at_le {V : Set R3} (hV : IsPacking V) {v : R3} (hv : v ∈ V) (F : Finset (Set R3))
    (hF : ∀ X ∈ F, X ∈ cells V ∧ v ∈ X) : F.card ≤ 64 + 64 ^ 2 + 64 ^ 3 * (2 * 64 ^ 3) + 64 ^ 4 := by
  have hfin := finite_inter_closedBall hV v 3
  have hS : (V ∩ closedBall v 3).ncard ≤ 64 := by
    have := card_le_of_packing hV v (by norm_num : (0 : ℝ) ≤ 3) hfin.toFinset (by rw [Set.Finite.coe_toFinset])
    rw [Set.ncard_eq_toFinset_card _ hfin]
    norm_num at this
    exact_mod_cast this
  have hsub : (F : Set (Set R3)) ⊆ candSet V (V ∩ closedBall v 3) := fun X hX =>
    cells_at_sub hV hv (hF X hX).1 (hF X hX).2
  rw [← Set.ncard_coe_finset]
  refine (Set.ncard_le_ncard hsub (candSet_finite V hfin)).trans ((ncard_candSet_le V hfin).trans ?_)
  gcongr

/-- **Finitely many cells lie in a ball.** -/
theorem finite_cells_ball {V : Set R3} (hV : IsPacking V) (r : ℝ) :
    {X ∈ cells V | X ⊆ ball (0 : R3) r}.Finite := by
  have hfin := finite_inter_closedBall hV 0 r
  refine (hfin.biUnion (t := fun v => candSet V (V ∩ closedBall v 3))
    (fun v _ => candSet_finite V (finite_inter_closedBall hV v 3))).subset ?_
  rintro X ⟨hX, hXr⟩
  obtain ⟨v, hv, hvX⟩ : ∃ v ∈ V, v ∈ X := by
    rcases hX with ⟨u, hu, rfl⟩ | ⟨u, hu, w, hw, huw, hd, rfl⟩ | ⟨a, b, c, ξ, h, rfl⟩ | ⟨a, b, c, d, h, rfl⟩
    · exact ⟨u, hu, Or.inr rfl⟩
    · exact ⟨u, hu, Or.inr (Or.inl rfl)⟩
    · exact ⟨a, h.1, mem_tetra_a _ _ _ _⟩
    · exact ⟨a, h.1, mem_tetra_a _ _ _ _⟩
  simp only [Set.mem_iUnion]
  refine ⟨v, ⟨hv, ?_⟩, cells_at_sub hV hv hX hvX⟩
  have := hXr hvX
  rw [mem_ball] at this
  rw [mem_closedBall]
  exact this.le

end Kepler.Marchal
