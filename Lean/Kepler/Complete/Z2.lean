import Kepler.Complete.Map

/-!
# Completeness of the generation: the cycle space mod 2

The incidence of the faces and the edges (`incA`) and of the edges and the vertices (`incS`), over `ZMod 2`.

* `incA * incS = 0`: the star of a vertex meets every face in an even number of edges.
* `rank incS = |V| - 1` (connectivity), `rank incA = rank incAᵀ = |F| - 1` (dual connectivity).
* With Euler's formula, `ker incA = range incS` (`ker_A_eq`): every dual cycle mod 2 is a sum of stars.
-/

set_option linter.unusedSectionVars false

namespace Kepler.Complete

open Equiv Function Module Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The edge of a dart, in the type of the edges. -/
def edgeOf (d : G.Dart) : G.edgeSet := ⟨d.edge, d.edge_mem⟩

theorem edgeOf_symm (d : G.Dart) : edgeOf d.symm = edgeOf d := Subtype.ext d.edge_symm

theorem edgeOf_eq_iff (d d' : G.Dart) : edgeOf d = edgeOf d' ↔ d = d' ∨ d = d'.symm := by
  rw [← SimpleGraph.dart_edge_eq_iff]
  exact Subtype.ext_iff

theorem edgeOf_surj (e : G.edgeSet) : ∃ d : G.Dart, edgeOf d = e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b => exact ⟨⟨(a, b), he⟩, rfl⟩

/-- A sum over the darts with a given edge. -/
theorem sum_edge {M : Type*} [AddCommMonoid M] (f : G.Dart → M) (d₀ : G.Dart) :
    (∑ d : G.Dart, if edgeOf d = edgeOf d₀ then f d else 0) = f d₀ + f d₀.symm := by
  rw [← Finset.sum_filter]
  have e : (Finset.univ.filter fun d : G.Dart => edgeOf d = edgeOf d₀) = {d₀, d₀.symm} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    rw [edgeOf_eq_iff]
  rw [e, Finset.sum_pair (SimpleGraph.Dart.symm_ne d₀).symm]

/-- A sum over the vertices of an edge. -/
theorem sum_mem_edge {M : Type*} [AddCommMonoid M] (f : V → M) (d : G.Dart) :
    (∑ v : V, if v ∈ (edgeOf d : Sym2 V) then f v else 0) = f d.fst + f d.snd := by
  rw [← Finset.sum_filter]
  have e : (Finset.univ.filter fun v : V => v ∈ (edgeOf d : Sym2 V)) = {d.fst, d.snd} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    show v ∈ s(d.fst, d.snd) ↔ _
    rw [Sym2.mem_iff]
  rw [e, Finset.sum_pair d.fst_ne_snd]

variable (G) in
/-- The incidence of the edges and the vertices, mod 2. -/
noncomputable def incS : Matrix G.edgeSet V (ZMod 2) :=
  fun e v => if v ∈ (e : Sym2 V) then 1 else 0

theorem mulVec_S (w : V → ZMod 2) (d : G.Dart) : (incS G *ᵥ w) (edgeOf d) = w d.fst + w d.snd := by
  simp only [mulVec, dotProduct, incS]
  rw [← sum_mem_edge w d]
  congr 1
  ext v
  split_ifs <;> simp

theorem zmod2_eq_of_add {a b : ZMod 2} (h : a + b = 0) : a = b := by
  have h' : a - b = 0 := by rw [CharTwo.sub_eq_add]; exact h
  exact sub_eq_zero.mp h'

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

theorem one_ne_zero_fun {ι : Type*} [Nonempty ι] : (fun _ : ι => (1 : ZMod 2)) ≠ 0 := by
  intro h
  have := congrFun h (Classical.arbitrary ι)
  simp at this

namespace PMap

variable (H : PMap G)

noncomputable instance : Fintype H.Fc := Fintype.ofFinite _

noncomputable instance : DecidableEq H.Fc := Classical.decEq _

/-- The incidence of the faces and the edges, mod 2. -/
noncomputable def incA : Matrix H.Fc G.edgeSet (ZMod 2) :=
  fun F e => ((Finset.univ.filter fun d : G.Dart => H.face d = F ∧ edgeOf d = e).card : ZMod 2)

theorem incA_apply (F : H.Fc) (e : G.edgeSet) :
    H.incA F e = ∑ d : G.Dart, if H.face d = F ∧ edgeOf d = e then (1 : ZMod 2) else 0 := by
  unfold incA
  rw [Finset.card_filter, Nat.cast_sum]
  congr 1
  ext d
  split_ifs <;> simp

theorem mulVec_A (x : G.edgeSet → ZMod 2) (F : H.Fc) :
    (H.incA *ᵥ x) F = ∑ d : G.Dart, if H.face d = F then x (edgeOf d) else 0 := by
  simp only [mulVec, dotProduct, incA_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  ext d
  by_cases h : H.face d = F
  · simp only [h, true_and, if_true]
    rw [Finset.sum_eq_single (edgeOf d)]
    · simp
    · intro e _ he
      rw [if_neg (fun h' => he h'.symm), zero_mul]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · simp [h]

theorem mulVec_At (y : H.Fc → ZMod 2) (e : G.edgeSet) :
    (H.incAᵀ *ᵥ y) e = ∑ d : G.Dart, if edgeOf d = e then y (H.face d) else 0 := by
  simp only [mulVec, dotProduct, transpose_apply, incA_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  ext d
  by_cases h : edgeOf d = e
  · simp only [h, and_true, if_true]
    rw [Finset.sum_eq_single (H.face d)]
    · simp
    · intro F _ hF
      rw [if_neg (fun h' => hF h'.symm), zero_mul]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · simp [h]

theorem mulVec_At_edge (y : H.Fc → ZMod 2) (d : G.Dart) :
    (H.incAᵀ *ᵥ y) (edgeOf d) = y (H.face d) + y (H.face d.symm) := by
  rw [mulVec_At]
  exact sum_edge (fun d => y (H.face d)) d

/-! ## The ranks -/

include H in
theorem nonempty_dart : Nonempty G.Dart := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hE : Nat.card G.edgeSet = 0 := by
    rw [Nat.card_eq_zero]
    left
    constructor
    intro e
    obtain ⟨d, _⟩ := edgeOf_surj e
    exact h.elim d
  have hF : Nat.card H.Fc = 0 := by
    rw [Nat.card_eq_zero]
    left
    constructor
    intro F
    obtain ⟨d, _⟩ := H.face_surj F
    exact h.elim d
  have he := H.euler
  rw [hE, hF] at he
  have hV : Fintype.card V = 2 := by omega
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card V by omega)
  obtain ⟨w⟩ := H.conn.preconnected a b
  cases w with
  | nil => exact hab rfl
  | cons hadj _ => exact h.elim ⟨(a, _), hadj⟩

theorem card_Fc_pos : 0 < Fintype.card H.Fc := by
  obtain ⟨d⟩ := H.nonempty_dart
  exact Fintype.card_pos_iff.mpr ⟨H.face d⟩

include H in
theorem card_V_pos : 0 < Fintype.card V := by
  obtain ⟨d⟩ := H.nonempty_dart
  exact Fintype.card_pos_iff.mpr ⟨d.fst⟩

theorem euler' : (Fintype.card V : ℤ) - Fintype.card G.edgeSet + Fintype.card H.Fc = 2 := by
  have := H.euler
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
  exact this

theorem ker_At : LinearMap.ker (H.incAᵀ.mulVecLin) = Submodule.span (ZMod 2) {fun _ => 1} := by
  apply le_antisymm
  · intro y hy
    rw [LinearMap.mem_ker, mulVecLin_apply] at hy
    have hc : ∀ F F', y F = y F' := by
      apply H.dual_const y
      intro d
      have := congrFun hy (edgeOf d)
      rw [mulVec_At_edge] at this
      exact zmod2_eq_of_add this
    obtain ⟨d⟩ := H.nonempty_dart
    rw [Submodule.mem_span_singleton]
    refine ⟨y (H.face d), ?_⟩
    ext F
    simp [hc F (H.face d)]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    show (fun _ => (1 : ZMod 2)) ∈ LinearMap.ker (H.incAᵀ.mulVecLin)
    rw [LinearMap.mem_ker, mulVecLin_apply]
    ext e
    obtain ⟨d, rfl⟩ := edgeOf_surj e
    rw [mulVec_At_edge]
    exact zmod2_add_self 1

include H in
theorem ker_S : LinearMap.ker ((incS G).mulVecLin) = Submodule.span (ZMod 2) {fun _ => 1} := by
  apply le_antisymm
  · intro w hw
    rw [LinearMap.mem_ker, mulVecLin_apply] at hw
    have hadj : ∀ a b : V, G.Adj a b → w a = w b := by
      intro a b hab
      have := congrFun hw (edgeOf ⟨(a, b), hab⟩)
      rw [mulVec_S] at this
      exact zmod2_eq_of_add this
    have hc : ∀ a b : V, G.Walk a b → w a = w b := by
      intro a b p
      induction p with
      | nil => rfl
      | cons h _ ih => exact (hadj _ _ h).trans ih
    obtain ⟨d⟩ := H.nonempty_dart
    rw [Submodule.mem_span_singleton]
    refine ⟨w d.fst, ?_⟩
    ext v
    obtain ⟨p⟩ := H.conn.preconnected v d.fst
    simp [hc v d.fst p]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    show (fun _ => (1 : ZMod 2)) ∈ LinearMap.ker ((incS G).mulVecLin)
    rw [LinearMap.mem_ker, mulVecLin_apply]
    ext e
    obtain ⟨d, rfl⟩ := edgeOf_surj e
    rw [mulVec_S]
    exact zmod2_add_self 1

theorem rank_At : H.incAᵀ.rank = Fintype.card H.Fc - 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker H.incAᵀ.mulVecLin
  have hne : Nonempty H.Fc := Fintype.card_pos_iff.mp H.card_Fc_pos
  rw [ker_At, finrank_span_singleton one_ne_zero_fun, Module.finrank_fintype_fun_eq_card] at h1
  unfold Matrix.rank
  omega

include H in
theorem rank_S : (incS G).rank = Fintype.card V - 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (incS G).mulVecLin
  have hne : Nonempty V := Fintype.card_pos_iff.mp H.card_V_pos
  rw [H.ker_S, finrank_span_singleton one_ne_zero_fun, Module.finrank_fintype_fun_eq_card] at h1
  unfold Matrix.rank
  omega

theorem A_mul_S (w : V → ZMod 2) : H.incA *ᵥ ((incS G) *ᵥ w) = 0 := by
  ext F
  rw [mulVec_A]
  have e1 : ∀ d : G.Dart, (if H.face d = F then ((incS G) *ᵥ w) (edgeOf d) else 0) =
      (if H.face d = F then w d.fst else 0) + (if H.face d = F then w d.snd else 0) := by
    intro d
    rw [mulVec_S]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun d _ => e1 d, Finset.sum_add_distrib]
  have e2 : (∑ d : G.Dart, if H.face d = F then w d.snd else 0) =
      ∑ d : G.Dart, if H.face d = F then w d.fst else 0 := by
    rw [← Equiv.sum_comp H.φ (fun d => if H.face d = F then w d.fst else 0)]
    congr 1
    ext d
    rw [H.face_φ, H.fst_φ]
  rw [e2]
  exact zmod2_add_self _

/-- **Every dual cycle mod 2 is a sum of stars** (Euler's formula). -/
theorem ker_A_eq : LinearMap.ker H.incA.mulVecLin = LinearMap.range (incS G).mulVecLin := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro x ⟨w, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply]
    exact H.A_mul_S w
  · have h1 := LinearMap.finrank_range_add_finrank_ker H.incA.mulVecLin
    have h2 : finrank (ZMod 2) (LinearMap.range H.incA.mulVecLin) = Fintype.card H.Fc - 1 := by
      have := H.rank_At
      rw [Matrix.rank_transpose] at this
      exact this
    have h3 : finrank (ZMod 2) (LinearMap.range (incS G).mulVecLin) = Fintype.card V - 1 := H.rank_S
    rw [Module.finrank_fintype_fun_eq_card] at h1
    have he := H.euler'
    have hF := H.card_Fc_pos
    have hV := H.card_V_pos
    omega

theorem ker_A_sub (x : G.edgeSet → ZMod 2) (hx : H.incA *ᵥ x = 0) : ∃ w : V → ZMod 2, (incS G) *ᵥ w = x := by
  have : x ∈ LinearMap.ker H.incA.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]
    exact hx
  rw [ker_A_eq] at this
  obtain ⟨w, hw⟩ := this
  exact ⟨w, by rw [← hw, mulVecLin_apply]⟩

end PMap

end Kepler.Complete
