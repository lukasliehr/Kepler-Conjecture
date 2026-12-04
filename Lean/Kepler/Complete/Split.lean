import Kepler.Complete.Jordan

/-!
# Completeness of the generation: interior vertices and the splitting of a region by a path

* `pathPairs l`: the consecutive pairs of a list (an open walk).
* `chain_eq'`: `chain_eq` with the antisymmetrized boundaries (a path and its reverse cancel).
* `interior`: if `v` is not on the boundary cycle of `R` and one dart into `v` has its face in `R`, then all darts
  into `v` have their faces in `R`.
* `path_split`: a region bounded by the simple cycle `A ++ cp :: (B ++ cq :: D)`, cut by a path
  `cp :: (mid ++ [cq])` through its inside, is the disjoint union of the regions of
  `mid.reverse ++ cp :: (B ++ [cq])` and `A ++ cp :: (mid ++ cq :: D)`.
-/

set_option linter.unusedSectionVars false

namespace Kepler.Complete

open PMap Function

variable {V : Type}

/-! ## Open walks -/

/-- The consecutive pairs of a list. -/
def pathPairs (l : List V) : List (V × V) := l.zip l.tail

@[simp] theorem pathPairs_nil : pathPairs ([] : List V) = [] := rfl

@[simp] theorem pathPairs_single (a : V) : pathPairs [a] = [] := rfl

@[simp] theorem pathPairs_cons_cons (a b : V) (l : List V) :
    pathPairs (a :: b :: l) = (a, b) :: pathPairs (b :: l) := rfl

theorem pathPairs_append_cons (l m : List V) (x : V) :
    pathPairs (l ++ x :: m) = pathPairs (l ++ [x]) ++ pathPairs (x :: m) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simp only [List.cons_append, pathPairs_cons_cons] at ih ⊢
      rw [ih]

theorem pathPairs_reverse (l : List V) : pathPairs l.reverse = (pathPairs l).reverse.map Prod.swap := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      have e : (a :: b :: l).reverse = l.reverse ++ b :: [a] := by simp
      rw [e, pathPairs_append_cons, show l.reverse ++ [b] = (b :: l).reverse by simp, ih]
      simp

theorem map_fst_pathPairs (l : List V) : (pathPairs l).map Prod.fst = l.dropLast := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [pathPairs_cons_cons, List.map_cons, ih]
      rfl

theorem map_snd_pathPairs (l : List V) : (pathPairs l).map Prod.snd = l.tail := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [pathPairs_cons_cons, List.map_cons, ih]
      rfl

theorem fst_mem_pathPairs {l : List V} {e : V × V} (h : e ∈ pathPairs l) : e.1 ∈ l.dropLast := by
  rw [← map_fst_pathPairs]
  exact List.mem_map_of_mem h

theorem snd_mem_pathPairs {l : List V} {e : V × V} (h : e ∈ pathPairs l) : e.2 ∈ l.tail := by
  rw [← map_snd_pathPairs]
  exact List.mem_map_of_mem h

theorem cycPairs_cons (x : V) (l : List V) : cycPairs (x :: l) = pathPairs (x :: (l ++ [x])) := by
  unfold cycPairs pathPairs
  rw [List.rotate_cons_succ, List.rotate_zero, List.tail_cons]
  have : x :: (l ++ [x]) = (x :: l) ++ [x] := by simp
  rw [this, ← List.append_nil (l ++ [x]), List.zip_append (by simp)]
  simp

theorem cycPairs_nodup {l : List V} (h : l.Nodup) : (cycPairs l).Nodup := by
  apply List.Nodup.of_map Prod.fst
  rw [map_fst_cycPairs]
  exact h

/-- The darts of the cycle `A ++ cp :: (B ++ cq :: D)`, from `cp` on: the path from `cp` to `cq`, then the path
from `cq` back to `cp`. -/
theorem cycPairs_split (A B D : List V) (cp cq : V) :
    cycPairs ((A ++ cp :: (B ++ cq :: D)).rotate A.length) =
      pathPairs (cp :: (B ++ [cq])) ++ pathPairs (cq :: (D ++ A ++ [cp])) := by
  rw [List.rotate_append_length_eq, List.cons_append, cycPairs_cons]
  have e : cp :: ((B ++ cq :: D) ++ A ++ [cp]) = (cp :: B) ++ cq :: (D ++ A ++ [cp]) := by simp
  rw [e, pathPairs_append_cons]
  simp

theorem mem_cycPairs_split {A B D : List V} {cp cq : V} {e : V × V} :
    e ∈ cycPairs (A ++ cp :: (B ++ cq :: D)) ↔
      e ∈ pathPairs (cp :: (B ++ [cq])) ∨ e ∈ pathPairs (cq :: (D ++ A ++ [cp])) := by
  rw [← mem_cycPairs_rotate _ A.length, cycPairs_split, List.mem_append]

theorem nodup_split {A B D : List V} {cp cq : V} (h : (A ++ cp :: (B ++ cq :: D)).Nodup) :
    (pathPairs (cp :: (B ++ [cq])) ++ pathPairs (cq :: (D ++ A ++ [cp]))).Nodup := by
  rw [← cycPairs_split]
  exact cycPairs_nodup (List.nodup_rotate.mpr h)

/-! ## The chain lemma with antisymmetrized boundaries -/

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace PMap

variable (H : PMap G)

theorem chain_eq' (X : Set H.Fc) (Xs : List (Set H.Fc))
    (hb : ∀ d, ind (H.bd X d) - ind (H.bd X d.symm) =
      (Xs.map fun Y => ind (H.bd Y d) - ind (H.bd Y d.symm)).sum)
    (F₀ : H.Fc) (h0 : ind (F₀ ∈ X) = (Xs.map fun Y => ind (F₀ ∈ Y)).sum) (F : H.Fc) :
    ind (F ∈ X) = (Xs.map fun Y => ind (F ∈ Y)).sum := by
  let u : H.Fc → ℤ := fun F => ind (F ∈ X) - (Xs.map fun Y => ind (F ∈ Y)).sum
  have key : ∀ (L : List (Set H.Fc)) (d : G.Dart),
      (L.map fun Y => ind (H.face d ∈ Y)).sum - (L.map fun Y => ind (H.face d.symm ∈ Y)).sum =
        (L.map fun Y => ind (H.bd Y d) - ind (H.bd Y d.symm)).sum := by
    intro L d
    induction L with
    | nil => simp
    | cons Y L ih =>
      simp only [List.map_cons, List.sum_cons]
      have := H.ind_bd Y d
      linarith
  have hu : ∀ d, u (H.face d) = u (H.face d.symm) := by
    intro d
    have e1 := H.ind_bd X d
    have e2 := key Xs d
    have e3 := hb d
    show ind (H.face d ∈ X) - (Xs.map fun Y => ind (H.face d ∈ Y)).sum =
      ind (H.face d.symm ∈ X) - (Xs.map fun Y => ind (H.face d.symm ∈ Y)).sum
    linarith
  have hc := H.dual_const u hu F F₀
  have hz : u F₀ = 0 := by
    show ind (F₀ ∈ X) - (Xs.map fun Y => ind (F₀ ∈ Y)).sum = 0
    rw [h0, sub_self]
  have : u F = 0 := hc.trans hz
  have h' : ind (F ∈ X) - (Xs.map fun Y => ind (F ∈ Y)).sum = 0 := this
  linarith

/-! ## Interior vertices -/

/-- **Interior vertices**: a vertex off the boundary cycle with one dart into it whose face is in `R` has all the
faces of its darts in `R`. -/
theorem interior {R : Set H.Fc} {C : List V} (hR : ∀ d, H.bd R d ↔ cycD C d) {v : V} (hv : v ∉ C)
    {d₀ : G.Dart} (hd₀ : d₀.snd = v) (h₀ : H.face d₀ ∈ R) (d : G.Dart) (hd : d.snd = v) : H.face d ∈ R := by
  obtain ⟨k, rfl⟩ := H.rot d₀ d (hd₀.trans hd.symm)
  induction k with
  | zero => exact h₀
  | succ k ih =>
    rw [iterate_succ_apply']
    set e := (rho H.φ)^[k] d₀ with he
    have hes : e.snd = v := by rw [he, H.rho_iter_snd]; exact hd₀
    have hin : H.face e ∈ R := ih hes
    by_contra hout
    have hb : H.bd R (H.φ e) := ⟨by rw [H.face_φ]; exact hin, hout⟩
    have hc := (hR _).mp hb
    have := fst_mem_of_cycPairs hc
    rw [show (H.φ e).toProd.1 = (H.φ e).fst from rfl, H.fst_φ, hes] at this
    exact hv this

/-- `interior` for the darts out of `v`. -/
theorem interior_out {R : Set H.Fc} {C : List V} (hR : ∀ d, H.bd R d ↔ cycD C d) {v : V} (hv : v ∉ C)
    {d₀ : G.Dart} (hd₀ : d₀.snd = v) (h₀ : H.face d₀ ∈ R) (d : G.Dart) (hd : d.fst = v) : H.face d ∈ R := by
  have e : H.φ (H.φ.symm d) = d := H.φ.apply_symm_apply d
  have hs : (H.φ.symm d).snd = v := by rw [← H.fst_φ, e, hd]
  rw [← e, H.face_φ]
  exact H.interior hR hv hd₀ h₀ _ hs

/-! ## Splitting a region by a path -/

theorem ind_or_disj {p q : Prop} (h : ¬ (p ∧ q)) : ind (p ∨ q) = ind p + ind q := by
  by_cases hp : p <;> by_cases hq : q
  · exact absurd ⟨hp, hq⟩ h
  · rw [ind_pos (Or.inl hp), ind_pos hp, ind_neg hq]; rfl
  · rw [ind_pos (Or.inr hq), ind_neg hp, ind_pos hq]; rfl
  · rw [ind_neg (by tauto), ind_neg hp, ind_neg hq]; rfl

/-- **A region cut by a path.** The region `R` bounded by the simple cycle `A ++ cp :: (B ++ cq :: D)` is cut by
a path `cp :: (mid ++ [cq])` whose inner vertices are off the cycle and whose darts have their faces in `R`
(not an edge of the cycle). Then `R` is the disjoint union of the regions of the simple cycles
`mid.reverse ++ cp :: (B ++ [cq])` and `A ++ cp :: (mid ++ cq :: D)`, and the faces of the darts of the path lie
in the second one. -/
theorem path_split {R : Set H.Fc} {A B D mid : List V} {cp cq : V}
    (hC : SCyc G (A ++ cp :: (B ++ cq :: D)))
    (hR : ∀ d, H.bd R d ↔ cycD (A ++ cp :: (B ++ cq :: D)) d)
    (hmidC : ∀ x ∈ mid, x ∉ A ++ cp :: (B ++ cq :: D)) (hmid : mid.Nodup)
    (hadj : ∀ e ∈ pathPairs (cp :: (mid ++ [cq])), G.Adj e.1 e.2)
    (hnd : mid ≠ [] ∨ B ≠ [])
    (hin : ∀ d : G.Dart, d.toProd ∈ pathPairs (cp :: (mid ++ [cq])) → H.face d ∈ R) :
    SCyc G (mid.reverse ++ cp :: (B ++ [cq])) ∧ SCyc G (A ++ cp :: (mid ++ cq :: D)) ∧
    (∀ F, ind (F ∈ R) = ind (F ∈ H.reg (mid.reverse ++ cp :: (B ++ [cq]))) +
        ind (F ∈ H.reg (A ++ cp :: (mid ++ cq :: D)))) ∧
    (∀ d : G.Dart, d.toProd ∈ pathPairs (cp :: (mid ++ [cq])) →
        H.face d ∈ H.reg (A ++ cp :: (mid ++ cq :: D))) := by
  set C := A ++ cp :: (B ++ cq :: D) with hCdef
  set P := pathPairs (cp :: (mid ++ [cq])) with hP
  set Q1 := pathPairs (cp :: (B ++ [cq])) with hQ1
  set Q2 := pathPairs (cq :: (D ++ A ++ [cp])) with hQ2
  set C1 := mid.reverse ++ cp :: (B ++ [cq]) with hC1
  set C2 := A ++ cp :: (mid ++ cq :: D) with hC2
  -- membership in the three cycles
  have m0 : ∀ e, e ∈ cycPairs C ↔ e ∈ Q1 ∨ e ∈ Q2 := fun e => mem_cycPairs_split
  have m2 : ∀ e, e ∈ cycPairs C2 ↔ e ∈ P ∨ e ∈ Q2 := fun e => mem_cycPairs_split
  have m1 : ∀ e, e ∈ cycPairs C1 ↔ e ∈ Q1 ∨ e.swap ∈ P := by
    intro e
    have hrot : C1.rotate mid.reverse.length = [] ++ cp :: (B ++ cq :: mid.reverse) := by
      rw [hC1, List.rotate_append_length_eq]
      simp
    rw [← mem_cycPairs_rotate C1 mid.reverse.length, hrot, mem_cycPairs_split, List.append_nil]
    have hrev : pathPairs (cq :: (mid.reverse ++ [cp])) = P.reverse.map Prod.swap := by
      rw [hP, ← pathPairs_reverse]
      congr 1
      simp
    rw [hrev, List.mem_map]
    constructor
    · rintro (h | ⟨x, hx, rfl⟩)
      · exact Or.inl h
      · right
        rw [Prod.swap_swap]
        exact List.mem_reverse.mp hx
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨e.swap, List.mem_reverse.mpr h, Prod.swap_swap e⟩
  -- the darts of the cycle are distinct
  have n0 : ∀ e, ¬ (e ∈ Q1 ∧ e ∈ Q2) := by
    intro e ⟨h1, h2⟩
    have := nodup_split hC.1
    rw [List.nodup_append] at this
    exact this.2.2 e h1 e h2 rfl
  -- the darts of the path are not darts of the cycle
  have hb : ∀ e ∈ P, e ∉ cycPairs C := by
    intro e he hc
    cases mid with
    | nil =>
      rcases hnd with h | h
      · exact h rfl
      obtain ⟨b0, B', rfl⟩ := List.exists_cons_of_ne_nil h
      have he' : e = (cp, cq) := by simpa [hP] using he
      have hq1 : (cp, b0) ∈ Q1 := by simp [hQ1]
      have hnodup := nodup_split hC.1
      have hfst : ((Q1 ++ Q2).map Prod.fst).Nodup := by
        rw [← cycPairs_split, map_fst_cycPairs]
        exact List.nodup_rotate.mpr hC.1
      have hc' : (cp, cq) ∈ Q1 ++ Q2 := by
        rw [List.mem_append, ← m0, ← he']
        exact hc
      have := List.inj_on_of_nodup_map hfst (List.mem_append_left _ hq1) hc' rfl
      have hb0 : b0 = cq := (Prod.mk.inj this).2
      have hnd2 := hC.1
      rw [hCdef, List.nodup_append, List.nodup_cons, List.nodup_append] at hnd2
      have := hnd2.2.1.2.2.2 b0 List.mem_cons_self cq List.mem_cons_self
      exact this hb0
    | cons m0' mid' =>
      have hP' : P = (cp, m0') :: pathPairs (m0' :: (mid' ++ [cq])) := by
        rw [hP]
        rfl
      rw [hP', List.mem_cons] at he
      rcases he with rfl | he
      · exact hmidC m0' List.mem_cons_self (snd_mem_of_cycPairs hc)
      · have h1 := fst_mem_pathPairs he
        rw [show m0' :: (mid' ++ [cq]) = (m0' :: mid') ++ [cq] by simp, List.dropLast_concat] at h1
        exact hmidC e.1 h1 (fst_mem_of_cycPairs hc)
  have hc : ∀ e ∈ P, e.swap ∉ cycPairs C := by
    intro e he hc
    set d : G.Dart := ⟨e, hadj e he⟩
    have hbd : H.bd R d.symm := (hR d.symm).mpr hc
    have := hbd.2
    rw [SimpleGraph.Dart.symm_symm] at this
    exact this (hin d he)
  -- the two cycles are simple
  have hsub1 : (cp :: (B ++ [cq])).Sublist C := by
    rw [hCdef]
    apply List.Sublist.trans _ (List.sublist_append_right A _)
    apply List.Sublist.cons₂
    apply List.Sublist.append_left
    simp
  have hsub2 : (A ++ cp :: cq :: D).Sublist C := by
    rw [hCdef]
    apply List.Sublist.append_left
    apply List.Sublist.cons₂
    exact List.sublist_append_right B _
  have hS1 : SCyc G C1 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hC1, List.nodup_append]
      refine ⟨List.nodup_reverse.mpr hmid, hsub1.nodup hC.1, ?_⟩
      intro x hx y hy hxy
      subst hxy
      exact hmidC x (List.mem_reverse.mp hx) (hsub1.subset hy)
    · rw [hC1]
      simp only [List.length_append, List.length_reverse, List.length_cons]
      rcases hnd with h | h
      · have := List.length_pos_of_ne_nil h; omega
      · have := List.length_pos_of_ne_nil h; omega
    · intro e he
      rcases (m1 e).mp he with h | h
      · exact hC.2.2 e ((m0 e).mpr (Or.inl h))
      · exact (hadj _ h).symm
  have hS2 : SCyc G C2 := by
    refine ⟨?_, ?_, ?_⟩
    · have hperm : C2.Perm (mid ++ (A ++ cp :: cq :: D)) := by
        rw [hC2]
        have e1 : A ++ cp :: (mid ++ cq :: D) = (A ++ [cp] ++ mid) ++ cq :: D := by simp
        have e2 : mid ++ (A ++ cp :: cq :: D) = (mid ++ (A ++ [cp])) ++ cq :: D := by simp
        rw [e1, e2]
        exact List.perm_append_comm.append_right _
      rw [hperm.nodup_iff, List.nodup_append]
      refine ⟨hmid, hsub2.nodup hC.1, ?_⟩
      intro x hx y hy hxy
      subst hxy
      exact hmidC x hx (hsub2.subset hy)
    · rw [hC2]
      simp only [List.length_append, List.length_cons]
      by_contra hlt
      have hA : A = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hM : mid = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hD : D = [] := List.eq_nil_of_length_eq_zero (by omega)
      apply hc (cp, cq) (by rw [hP, hM]; simp)
      rw [m0]
      right
      rw [hQ2, hA, hD]
      simp
    · intro e he
      rcases (m2 e).mp he with h | h
      · exact hadj e h
      · exact hC.2.2 e ((m0 e).mpr (Or.inr h))
  -- the indicators of the three cycles
  have i0 : ∀ e, ind (e ∈ cycPairs C) = ind (e ∈ Q1) + ind (e ∈ Q2) := by
    intro e
    rw [ind_congr (m0 e), ind_or_disj (n0 e)]
  have i1 : ∀ e, ind (e ∈ cycPairs C1) = ind (e ∈ Q1) + ind (e.swap ∈ P) := by
    intro e
    rw [ind_congr (m1 e), ind_or_disj]
    rintro ⟨h1, h2⟩
    apply hc _ h2
    rw [Prod.swap_swap, m0]
    exact Or.inl h1
  have i2 : ∀ e, ind (e ∈ cycPairs C2) = ind (e ∈ P) + ind (e ∈ Q2) := by
    intro e
    rw [ind_congr (m2 e), ind_or_disj]
    rintro ⟨h1, h2⟩
    exact hb e h1 ((m0 e).mpr (Or.inr h2))
  have hX1 := H.bd_reg hS1
  have hX2 := H.bd_reg hS2
  -- the faces of the path
  have hP2 : ∀ d : G.Dart, d.toProd ∈ P → H.face d ∈ H.reg C2 := by
    intro d hd
    exact ((hX2 d).mpr ((m2 _).mpr (Or.inl hd))).1
  refine ⟨hS1, hS2, ?_, hP2⟩
  -- an anchor face: the face of the first dart of the path
  obtain ⟨x, rest, hxr⟩ : ∃ x rest, mid ++ [cq] = x :: rest := List.exists_cons_of_ne_nil (by simp)
  have he0 : (cp, x) ∈ P := by rw [hP, hxr]; simp
  set d0 : G.Dart := ⟨(cp, x), hadj _ he0⟩
  have hF0R : H.face d0 ∈ R := hin d0 he0
  have hF0X2 : H.face d0 ∈ H.reg C2 := hP2 d0 he0
  have hF0X1 : H.face d0 ∉ H.reg C1 := by
    have h1 : cycD C1 d0.symm := by
      show (cp, x).swap ∈ cycPairs C1
      rw [m1]
      right
      rw [Prod.swap_swap]
      exact he0
    have := ((hX1 d0.symm).mpr h1).2
    rwa [SimpleGraph.Dart.symm_symm] at this
  have key := H.chain_eq' R [H.reg C1, H.reg C2] ?_ (H.face d0) ?_
  · intro F
    have := key F
    simpa using this
  · intro d
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ind_congr (hR d), ind_congr (hR d.symm), ind_congr (hX1 d), ind_congr (hX1 d.symm),
      ind_congr (hX2 d), ind_congr (hX2 d.symm)]
    unfold cycD
    have es : d.symm.toProd = d.toProd.swap := rfl
    rw [es, i0, i0, i1, i1, i2, i2, Prod.swap_swap]
    ring
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ind_pos hF0R, ind_neg hF0X1, ind_pos hF0X2]
    rfl

end PMap

end Kepler.Complete
