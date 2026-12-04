import Kepler.Complete.Face

/-!
# Completeness of the generation: the step of the generation, at the level of the plane map

The walk of a candidate (`Kepler.Tame.cand`), for vertices of any type (`PW`, `pwStep`): an item `0` is a new
vertex, an item `o > 0` is the vertex `ys[o]` of the face that is filled; between two old vertices `y_o`,
`y_{o'}` with the new vertices `w₁, …, w_k` the face `w_k, …, w₁, y_o, …, y_{o'}` is cut off, unless `k = 0` and
`o' = o + 1`.

`hwalk`: let `Y` be a simple cycle bounding the region `R`, `F` the face of the dart `(Y_{L-1}, Y₀)` with vertex
cycle `Z = [Y₀, z₁, …, z_{n-2}, Y_{L-1}]`. The walk along `z₁, …, z_{n-1}` with the items `itm Y z` (the position
of `z` on `Y`, or `0`): the items are increasing (`ItemsOK`), the cut faces are simple cycles, and `R` is the
disjoint union of `{F}` and their regions.
-/

set_option linter.unusedSectionVars false

namespace Kepler.Complete

open PMap Function

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ## The walk -/

/-- The state of the walk of a candidate, for vertices of any type: the offset of the last old vertex, the new
vertices since then (the last first), the number of new vertices, the face so far (the last first), the cut faces
(the last first). -/
structure PW (α : Type) where
  o : ℕ
  run : List α
  k : ℕ
  face : List α
  cuts : List (List α)

/-- One step of the walk: the item `it` (`0`: a new vertex) with its vertex `z`. -/
def pwStep {α : Type} (ys : List α) (w : PW α) (it : ℕ) (z : α) : PW α :=
  if it = 0 then ⟨w.o, z :: w.run, w.k + 1, z :: w.face, w.cuts⟩
  else if w.run = [] ∧ it = w.o + 1 then ⟨it, [], w.k, z :: w.face, w.cuts⟩
  else ⟨it, [], w.k, z :: w.face, (w.run ++ (ys.drop w.o).take (it - w.o + 1)) :: w.cuts⟩

/-- The walk along a list of items with their vertices. -/
def pwRun {α : Type} (ys : List α) (w : PW α) (ps : List (ℕ × α)) : PW α :=
  ps.foldl (fun w p => pwStep ys w p.1 p.2) w

@[simp] theorem pwRun_nil {α : Type} (ys : List α) (w : PW α) : pwRun ys w [] = w := rfl

@[simp] theorem pwRun_cons {α : Type} (ys : List α) (w : PW α) (p : ℕ × α) (ps : List (ℕ × α)) :
    pwRun ys w (p :: ps) = pwRun ys (pwStep ys w p.1 p.2) ps := rfl

/-- The items of a candidate are well formed: an old vertex has an offset above the last one and below `L - 1`;
at the end the last offset is below `L - 1` (`Kepler.Tame.descOK` for a list of items). -/
def ItemsOK (L : ℕ) : ℕ → List ℕ → Prop
  | o, [] => o + 1 < L
  | o, it :: rest => if it = 0 then ItemsOK L o rest else o < it ∧ it + 1 < L ∧ ItemsOK L it rest

/-- The item of a vertex: its position on `Y`, or `0`. -/
noncomputable def itm (Y : List V) (z : V) : ℕ := if z ∈ Y then Y.idxOf z else 0

/-! ## List lemmas -/

theorem take_succ_eq {l : List V} {j : ℕ} (h : j < l.length) : l.take (j + 1) = l.take j ++ [l[j]] := by
  rw [List.take_succ, List.getElem?_eq_getElem h]
  rfl

theorem drop_take_succ {l : List V} {i j : ℕ} (hij : i ≤ j) (h : j + 1 < l.length) :
    (l.drop (i + 1)).take (j + 1 - i) = (l.drop (i + 1)).take (j - i) ++ [l[j + 1]] := by
  rw [show j + 1 - i = (j - i) + 1 by omega, take_succ_eq (by simp; omega)]
  congr 2
  rw [List.getElem_drop]
  congr 1
  omega

theorem mem_take_drop {l : List V} {i j : ℕ} {x : V} (h : x ∈ (l.drop (i + 1)).take (j - i)) :
    ∃ m, ∃ hm : m < l.length, i < m ∧ m ≤ j ∧ l[m] = x := by
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp h
  simp only [List.length_take, List.length_drop] at hm
  refine ⟨i + 1 + m, by omega, by omega, by omega, ?_⟩
  rw [List.getElem_take, List.getElem_drop]

theorem not_mem_take_of_nodup {l : List V} (hl : l.Nodup) {i j : ℕ} (hj : j < l.length) (hij : i ≤ j) :
    l[j] ∉ l.take i := by
  intro h
  obtain ⟨m, hm, he⟩ := List.mem_iff_getElem.mp h
  rw [List.length_take] at hm
  rw [List.getElem_take] at he
  have := (hl.getElem_inj_iff).mp he
  omega

theorem getElem_idxOf_eq {Y : List V} {z : V} (h : z ∈ Y) :
    Y[Y.idxOf z]'(List.idxOf_lt_length_of_mem h) = z := List.getElem_idxOf _

theorem idxOf_eq_of_getElem {Y : List V} (hY : Y.Nodup) {o : ℕ} (ho : o < Y.length) : Y.idxOf Y[o] = o :=
  hY.idxOf_getElem o ho

/-- The pairs of the path `l_i, …, l_{j+1}` are pairs of the cycle `l`. -/
theorem mem_cycPairs_of_path {l : List V} {i j : ℕ} (hj : j + 1 < l.length) (hij : i ≤ j) {e : V × V}
    (he : e ∈ pathPairs (l[i]'(by omega) :: ((l.drop (i + 1)).take (j - i) ++ [l[j + 1]]))) :
    e ∈ cycPairs l := by
  have hP : l[i]'(by omega) :: ((l.drop (i + 1)).take (j - i) ++ [l[j + 1]]) = (l.drop i).take (j + 2 - i) := by
    rw [← drop_take_succ hij hj]
    conv_rhs => rw [List.drop_eq_getElem_cons (show i < l.length by omega)]
    rw [show j + 2 - i = (j + 1 - i) + 1 by omega, List.take_succ_cons]
  rw [hP] at he
  unfold pathPairs at he
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp he
  simp only [List.length_zip, List.length_tail, List.length_take, List.length_drop] at hm
  rw [mem_cycPairs]
  refine ⟨i + m, by omega, ?_⟩
  rw [List.getElem_zip]
  apply Prod.ext
  · simp only [List.getElem_take, List.getElem_drop]
  · simp only [List.getElem_tail, List.getElem_take, List.getElem_drop]
    congr 1
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## The walk at the level of the plane map -/

namespace PMap

variable (H : PMap G)

/-- The hypotheses of the step: `Y` is a simple cycle bounding `R`, and `Z` is the vertex cycle of the face `F`
of the dart `(Y_{L-1}, Y₀)`, from `Y₀` on. -/
structure HSet (Y Z : List V) (R : Set H.Fc) (F : H.Fc) : Prop where
  hY : SCyc G Y
  hR : ∀ d, H.bd R d ↔ cycD Y d
  hZ : SCyc G Z
  hZF : ∀ d, cycD Z d ↔ H.face d = F
  hFR : F ∈ R
  h0 : Z[0]? = Y[0]?
  hl : Z[Z.length - 1]? = Y[Y.length - 1]?

/-- The invariant of the walk after the vertex `z_j` of `Z`; `z_i` is the last old vertex, `Rc` the region that
is still to be filled, bounded by `z₀, …, z_i, y_{o+1}, …, y_{L-1}`. -/
structure HInv (Y Z : List V) (R : Set H.Fc) (F : H.Fc) (j i : ℕ) (w : PW V) (Rc : Set H.Fc) : Prop where
  hij : i ≤ j
  hjn : j < Z.length
  face : w.face = (Z.take (j + 1)).reverse
  run : w.run = ((Z.drop (i + 1)).take (j - i)).reverse
  olt : w.o < Y.length
  zo : Z[i]? = Y[w.o]?
  new : ∀ x ∈ w.run, x ∉ Y
  cyc : SCyc G (Z.take (i + 1) ++ Y.drop (w.o + 1))
  bdc : ∀ d, H.bd Rc d ↔ cycD (Z.take (i + 1) ++ Y.drop (w.o + 1)) d
  fin : F ∈ Rc
  cuts : ∀ c ∈ w.cuts, SCyc G c
  part : ∀ F', ind (F' ∈ R) = ind (F' ∈ Rc) + (w.cuts.map fun c => ind (F' ∈ H.reg c)).sum

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by
  by_cases h : p
  · rw [ind_pos h]; norm_num
  · rw [ind_neg h]

theorem sum_ind_nonneg {α : Type*} (L : List α) (f : α → Prop) : 0 ≤ (L.map fun c => ind (f c)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    have := ind_nonneg (f a)
    linarith

theorem HInv.sub {Y Z : List V} {R : Set H.Fc} {F : H.Fc} {j i : ℕ} {w : PW V} {Rc : Set H.Fc}
    (hI : H.HInv Y Z R F j i w Rc) {F' : H.Fc} (h : F' ∈ Rc) : F' ∈ R := by
  have e := hI.part F'
  rw [ind_pos h] at e
  have := sum_ind_nonneg w.cuts fun c => F' ∈ H.reg c
  by_contra hR
  rw [ind_neg hR] at e
  linarith

theorem getElem_of_getElem?_eq {l l' : List V} {a b : ℕ} (ha : a < l.length) (hb : b < l'.length)
    (h : l[a]? = l'[b]?) : l[a] = l'[b] := by
  rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] at h
  exact Option.some.inj h

/-- **The step of the walk** at the vertex `z_{j+1}` of `Z`. -/
theorem hstep {Y Z : List V} {R : Set H.Fc} {F : H.Fc} (hs : H.HSet Y Z R F) {j i : ℕ} {w : PW V}
    {Rc : Set H.Fc} (hI : H.HInv Y Z R F j i w Rc) (hj : j + 1 < Z.length) :
    (Z[j + 1] ∈ Y → w.o < itm Y Z[j + 1] ∧ (j + 2 < Z.length → itm Y Z[j + 1] + 1 < Y.length)) ∧
    (Z[j + 1] ∉ Y → itm Y Z[j + 1] = 0) ∧
    ∃ i' Rc', H.HInv Y Z R F (j + 1) i' (pwStep Y w (itm Y Z[j + 1]) Z[j + 1]) Rc' ∧
      (Z[j + 1] ∈ Y → i' = j + 1) := by
  have hZnd := hs.hZ.1
  have hYnd := hs.hY.1
  have hZ3 := hs.hZ.2.1
  have hY3 := hs.hY.2.1
  have hface' : (Z.take (j + 1 + 1)).reverse = Z[j + 1] :: (Z.take (j + 1)).reverse := by
    rw [take_succ_eq hj, List.reverse_append]
    rfl
  by_cases hz : Z[j + 1] ∈ Y
  · set o' := Y.idxOf Z[j + 1] with ho'def
    have ho' : o' < Y.length := List.idxOf_lt_length_of_mem hz
    have hYo : Y[o'] = Z[j + 1] := getElem_idxOf_eq hz
    have hitm : itm Y Z[j + 1] = o' := if_pos hz
    have hcp : Z[i]'(by have := hI.hij; omega) = Y[w.o]'hI.olt :=
      getElem_of_getElem?_eq _ hI.olt hI.zo
    -- `o' ≠ 0`
    have ho0 : o' ≠ 0 := by
      intro h0
      have e1 : Z[0]'(by omega) = Y[0]'(by omega) := getElem_of_getElem?_eq _ _ hs.h0
      have e2 : Z[j + 1] = Z[0]'(by omega) := by rw [← hYo, e1]; congr 1
      have := (hZnd.getElem_inj_iff).mp e2
      omega
    -- the vertex lies on the current boundary
    have hC : Z[j + 1] ∈ Z.take (i + 1) ++ Y.drop (w.o + 1) := by
      by_contra hC
      have hadjF : G.Adj (Z[j]'(by omega)) Z[j + 1] := by
        have := hs.hZ.2.2 _ (mem_cycPairs.mpr ⟨j, by omega, rfl⟩)
        simpa [Nat.mod_eq_of_lt hj] using this
      set dF : G.Dart := ⟨(Z[j]'(by omega), Z[j + 1]), hadjF⟩
      have hdF : H.face dF = F := by
        apply (hs.hZF dF).mp
        show (Z[j]'(by omega), Z[j + 1]) ∈ cycPairs Z
        rw [mem_cycPairs]
        exact ⟨j, by omega, by simp [Nat.mod_eq_of_lt hj]⟩
      have hall := H.interior hI.bdc hC (d₀ := dF) rfl (by rw [hdF]; exact hI.fin)
      set dy := cdart hs.hY o' ho'
      have hby := (hs.hR dy).mpr (cycD_cdart hs.hY o' ho')
      have h1 : H.face dy.symm ∈ Rc := hall dy.symm (by show Y[o'] = Z[j + 1]; exact hYo)
      exact hby.2 (hI.sub H h1)
    have hlt : w.o < o' := by
      rcases List.mem_append.mp hC with h | h
      · exact absurd h (not_mem_take_of_nodup hZnd hj (by have := hI.hij; omega))
      · obtain ⟨m, hm, hYm⟩ := List.mem_iff_getElem.mp h
        rw [List.getElem_drop] at hYm
        have : o' = w.o + 1 + m := by
          rw [ho'def, ← hYm, idxOf_eq_of_getElem hYnd]
        omega
    have hlast : j + 2 < Z.length → o' + 1 < Y.length := by
      intro hj2
      by_contra hc
      have hoL : o' = Y.length - 1 := by omega
      have e1 : Z[Z.length - 1]'(by omega) = Y[Y.length - 1]'(by omega) := getElem_of_getElem?_eq _ _ hs.hl
      have e2 : Z[j + 1] = Z[Z.length - 1]'(by omega) := by rw [← hYo, e1]; congr 1
      have := (hZnd.getElem_inj_iff).mp e2
      omega
    refine ⟨fun _ => ⟨by rw [hitm]; exact hlt, fun h => by rw [hitm]; exact hlast h⟩, fun h => absurd hz h, ?_⟩
    rw [hitm]
    have hstep_def : pwStep Y w o' Z[j + 1] =
        if w.run = [] ∧ o' = w.o + 1 then ⟨o', [], w.k, Z[j + 1] :: w.face, w.cuts⟩
        else ⟨o', [], w.k, Z[j + 1] :: w.face, (w.run ++ (Y.drop w.o).take (o' - w.o + 1)) :: w.cuts⟩ := by
      unfold pwStep
      rw [if_neg ho0]
    rw [hstep_def]
    by_cases hdeg : w.run = [] ∧ o' = w.o + 1
    · rw [if_pos hdeg]
      have hji : j = i := by
        have h1 := hI.run
        rw [hdeg.1] at h1
        have h2 : (Z.drop (i + 1)).take (j - i) = [] := List.reverse_eq_nil_iff.mp h1.symm
        rw [List.take_eq_nil_iff] at h2
        rcases h2 with h2 | h2
        · have := hI.hij; omega
        · have hlen0 := congrArg List.length h2
          have hij := hI.hij
          simp at hlen0
          omega
      subst hji
      refine ⟨j + 1, Rc, ⟨by omega, hj, ?_, ?_, ho', ?_, ?_, ?_, ?_, hI.fin, hI.cuts, hI.part⟩, fun _ => rfl⟩
      · show Z[j + 1] :: w.face = _
        rw [hI.face, hface']
      · show ([] : List V) = _
        simp
      · show Z[j + 1]? = Y[o']?
        rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem ho', hYo]
      · intro x hx
        exact absurd hx (List.not_mem_nil)
      · have e : Z.take (j + 1 + 1) ++ Y.drop (o' + 1) = Z.take (j + 1) ++ Y.drop (w.o + 1) := by
          rw [take_succ_eq hj, List.append_assoc]
          congr 1
          rw [List.drop_eq_getElem_cons (show w.o + 1 < Y.length by omega)]
          simp only [List.singleton_append]
          congr 1
          · rw [← hYo]; congr 1; omega
          · congr 1; omega
        show SCyc G (Z.take (j + 1 + 1) ++ Y.drop (o' + 1))
        rw [e]
        exact hI.cyc
      · have e : Z.take (j + 1 + 1) ++ Y.drop (o' + 1) = Z.take (j + 1) ++ Y.drop (w.o + 1) := by
          rw [take_succ_eq hj, List.append_assoc]
          congr 1
          rw [List.drop_eq_getElem_cons (show w.o + 1 < Y.length by omega)]
          simp only [List.singleton_append]
          congr 1
          · rw [← hYo]; congr 1; omega
          · congr 1; omega
        intro d
        show H.bd Rc d ↔ cycD (Z.take (j + 1 + 1) ++ Y.drop (o' + 1)) d
        rw [e]
        exact hI.bdc d
    · rw [if_neg hdeg]
      have hij := hI.hij
      set A := Z.take i with hA
      set cp := Z[i]'(by omega) with hcpdef
      set B := (Y.drop (w.o + 1)).take (o' - w.o - 1) with hB
      set cq := Z[j + 1] with hcq
      set D := Y.drop (o' + 1) with hD
      set mid := (Z.drop (i + 1)).take (j - i) with hmid
      have e1 : Y.drop (w.o + 1) = B ++ Y.drop o' := by
        rw [hB]
        conv_lhs => rw [← List.take_append_drop (o' - w.o - 1) (Y.drop (w.o + 1))]
        rw [List.drop_drop]
        congr 2
        omega
      have hCeq : Z.take (i + 1) ++ Y.drop (w.o + 1) = A ++ cp :: (B ++ cq :: D) := by
        rw [take_succ_eq (show i < Z.length by omega), List.append_assoc, List.singleton_append, e1,
          List.drop_eq_getElem_cons ho', hYo]
      have hmidC : ∀ x ∈ mid, x ∉ A ++ cp :: (B ++ cq :: D) := by
        intro x hx
        rw [← hCeq]
        obtain ⟨m, hm, him, hmj, rfl⟩ := mem_take_drop hx
        intro hmem
        rcases List.mem_append.mp hmem with h | h
        · exact not_mem_take_of_nodup hZnd hm (by omega) h
        · apply hI.new (Z[m])
          · rw [hI.run, List.mem_reverse]; exact hx
          · exact List.mem_of_mem_drop h
      have hmidnd : mid.Nodup := ((List.take_sublist _ _).trans (List.drop_sublist _ _)).nodup hZnd
      have hpathZ : ∀ e ∈ pathPairs (cp :: (mid ++ [cq])), e ∈ cycPairs Z :=
        fun e he => mem_cycPairs_of_path hj hij he
      have hadj : ∀ e ∈ pathPairs (cp :: (mid ++ [cq])), G.Adj e.1 e.2 :=
        fun e he => hs.hZ.2.2 e (hpathZ e he)
      have hnd : mid ≠ [] ∨ B ≠ [] := by
        by_cases hr : w.run = []
        · right
          have ho2 : o' ≠ w.o + 1 := fun h => hdeg ⟨hr, h⟩
          rw [hB]
          intro hnil
          rw [List.take_eq_nil_iff] at hnil
          rcases hnil with h | h
          · omega
          · have hl0 := congrArg List.length h
            simp at hl0
            omega
        · left
          intro hnil
          apply hr
          rw [hI.run, ← hmid, hnil]
          rfl
      have hin : ∀ d : G.Dart, d.toProd ∈ pathPairs (cp :: (mid ++ [cq])) → H.face d ∈ Rc := by
        intro d hd
        rw [(hs.hZF d).mp (hpathZ _ hd)]
        exact hI.fin
      obtain ⟨hS1, hS2, hpart, hP2⟩ := H.path_split (R := Rc) (by rw [← hCeq]; exact hI.cyc)
        (fun d => by rw [← hCeq]; exact hI.bdc d) hmidC hmidnd hadj hnd hin
      have hcut : w.run ++ (Y.drop w.o).take (o' - w.o + 1) = mid.reverse ++ cp :: (B ++ [cq]) := by
        rw [hI.run]
        congr 1
        rw [List.drop_eq_getElem_cons hI.olt, show o' - w.o + 1 = (o' - w.o) + 1 by omega, List.take_succ_cons,
          ← hcp]
        congr 1
        rw [hB, show o' - w.o = (o' - w.o - 1) + 1 by omega, take_succ_eq (by simp; omega)]
        congr 2
        rw [List.getElem_drop, ← hYo]
        congr 1
        omega
      have e2 : Z.take (j + 1) = Z.take (i + 1) ++ mid := by
        rw [hmid, ← List.take_add]
        congr 1
        omega
      have hC2eq : Z.take (j + 1 + 1) ++ Y.drop (o' + 1) = A ++ cp :: (mid ++ cq :: D) := by
        rw [take_succ_eq hj, e2, take_succ_eq (show i < Z.length by omega)]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        rfl
      refine ⟨j + 1, H.reg (A ++ cp :: (mid ++ cq :: D)), ⟨le_refl _, hj, ?_, ?_, ho', ?_, ?_, ?_, ?_, ?_, ?_,
        ?_⟩, fun _ => rfl⟩
      · show Z[j + 1] :: w.face = _
        rw [hI.face, hface']
      · show ([] : List V) = _
        simp
      · show Z[j + 1]? = Y[o']?
        rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem ho', hYo]
      · intro x hx
        exact absurd hx (List.not_mem_nil)
      · show SCyc G (Z.take (j + 1 + 1) ++ Y.drop (o' + 1))
        rw [hC2eq]
        exact hS2
      · show ∀ d, H.bd (H.reg (A ++ cp :: (mid ++ cq :: D))) d ↔ cycD (Z.take (j + 1 + 1) ++ Y.drop (o' + 1)) d
        rw [hC2eq]
        exact H.bd_reg hS2
      · obtain ⟨x, rest, hxr⟩ : ∃ x rest, mid ++ [cq] = x :: rest :=
          List.exists_cons_of_ne_nil (by simp)
        have hpe : (cp, x) ∈ pathPairs (cp :: (mid ++ [cq])) := by
          rw [hxr]
          simp
        set d : G.Dart := ⟨(cp, x), hadj _ hpe⟩
        have h1 := hP2 d hpe
        rwa [(hs.hZF d).mp (hpathZ _ hpe)] at h1
      · intro c hc
        rcases List.mem_cons.mp hc with h | h
        · rw [h, hcut]
          exact hS1
        · exact hI.cuts c h
      · intro F'
        have e3 := hI.part F'
        have e4 := hpart F'
        show ind (F' ∈ R) = ind (F' ∈ H.reg (A ++ cp :: (mid ++ cq :: D))) +
          (((w.run ++ (Y.drop w.o).take (o' - w.o + 1)) :: w.cuts).map fun c => ind (F' ∈ H.reg c)).sum
        rw [List.map_cons, List.sum_cons, hcut]
        linarith
  · have hitm : itm Y Z[j + 1] = 0 := if_neg hz
    refine ⟨fun h => absurd h hz, fun _ => hitm, ?_⟩
    rw [hitm]
    refine ⟨i, Rc, ⟨by have := hI.hij; omega, hj, ?_, ?_, hI.olt, hI.zo, ?_, hI.cyc, hI.bdc, hI.fin, hI.cuts,
      hI.part⟩, fun h => absurd h hz⟩
    · show Z[j + 1] :: w.face = _
      rw [hI.face, hface']
    · show Z[j + 1] :: w.run = _
      rw [hI.run, drop_take_succ hI.hij hj, List.reverse_append]
      rfl
    · intro x hx
      rcases List.mem_cons.mp hx with h | h
      · rw [h]; exact hz
      · exact hI.new x h

theorem pwStep_o {α : Type} (ys : List α) (w : PW α) (it : ℕ) (z : α) :
    (pwStep ys w it z).o = if it = 0 then w.o else it := by
  unfold pwStep
  split_ifs <;> rfl

theorem pwStep_face {α : Type} (ys : List α) (w : PW α) (it : ℕ) (z : α) :
    (pwStep ys w it z).face = z :: w.face := by
  unfold pwStep
  split_ifs <;> rfl

/-- The end of the walk: the region that is left is the face `F`. -/
theorem hfinal {Y Z : List V} {R : Set H.Fc} {F : H.Fc} (hs : H.HSet Y Z R F) {j : ℕ} {w : PW V} {Rc : Set H.Fc}
    (hjn : j + 1 = Z.length) (hI : H.HInv Y Z R F j j w Rc) :
    w.face = Z.reverse ∧ (∀ c ∈ w.cuts, SCyc G c) ∧
      ∀ F', ind (F' ∈ R) = ind (F' = F) + (w.cuts.map fun c => ind (F' ∈ H.reg c)).sum := by
  have hZ3 := hs.hZ.2.1
  have hY3 := hs.hY.2.1
  have ho : w.o = Y.length - 1 := by
    have e1 := hI.zo
    rw [show j = Z.length - 1 by omega, hs.hl] at e1
    have := hI.olt
    rw [List.getElem?_eq_getElem (show Y.length - 1 < Y.length by omega),
      List.getElem?_eq_getElem hI.olt] at e1
    exact ((hs.hY.1.getElem_inj_iff).mp (Option.some.inj e1)).symm
  have hcyc : Z.take (j + 1) ++ Y.drop (w.o + 1) = Z := by
    rw [hjn, ho, show Y.length - 1 + 1 = Y.length by omega, List.drop_length, List.take_length, List.append_nil]
  have hb := hI.bdc
  rw [hcyc] at hb
  -- the region of `Z` is `{F}`
  have hF : ∀ d, H.bd {F} d ↔ cycD Z d := by
    intro d
    rw [hs.hZF d]
    constructor
    · rintro ⟨h1, _⟩
      exact h1
    · intro h
      refine ⟨h, ?_⟩
      intro h'
      have h1 := (hs.hZF d).mpr h
      have h2 := (hs.hZF d.symm).mpr h'
      have := cyc_edge_unique hs.hZ h1 h2 (by
        show s(d.fst, d.snd) = s(d.snd, d.fst)
        exact Sym2.eq_swap)
      exact d.fst_ne_snd (congrArg Prod.fst this)
  have hRc : Rc = {F} := by
    have h0 : 0 < Z.length := by omega
    have hd0 := cycD_cdart hs.hZ 0 h0
    exact H.bd_unique (fun d => (hb d).trans (hF d).symm) ((hb _).mpr hd0)
  refine ⟨?_, hI.cuts, ?_⟩
  · rw [hI.face, hjn, List.take_length]
  · intro F'
    have e := hI.part F'
    rw [hRc] at e
    rw [e]
    rfl

/-- **The walk along the face**: by induction on the number of vertices that are left. -/
theorem hwalk {Y Z : List V} {R : Set H.Fc} {F : H.Fc} (hs : H.HSet Y Z R F) :
    ∀ m, 1 ≤ m → ∀ j i (w : PW V) (Rc : Set H.Fc), j + 1 + m = Z.length → H.HInv Y Z R F j i w Rc →
      ItemsOK Y.length w.o (((Z.drop (j + 1)).dropLast).map (itm Y)) ∧
      (pwRun Y w ((Z.drop (j + 1)).map fun z => (itm Y z, z))).face = Z.reverse ∧
      (∀ c ∈ (pwRun Y w ((Z.drop (j + 1)).map fun z => (itm Y z, z))).cuts, SCyc G c) ∧
      ∀ F', ind (F' ∈ R) = ind (F' = F) +
        ((pwRun Y w ((Z.drop (j + 1)).map fun z => (itm Y z, z))).cuts.map fun c => ind (F' ∈ H.reg c)).sum := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro j i w Rc hjm hI
    have hj : j + 1 < Z.length := by omega
    obtain ⟨hold, _, i', Rc', hI', hi'⟩ := H.hstep hs hI hj
    have hzY : Z[j + 1] ∈ Y := by
      have e1 := hs.hl
      have hY3 := hs.hY.2.1
      rw [show Z.length - 1 = j + 1 by omega, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem (show Y.length - 1 < Y.length by omega)] at e1
      rw [Option.some.inj e1]
      exact List.getElem_mem _
    have hdrop : Z.drop (j + 1) = [Z[j + 1]] := by
      rw [List.drop_eq_getElem_cons hj, List.drop_eq_nil_of_le (by omega)]
    rw [hdrop]
    refine ⟨?_, ?_⟩
    · show w.o + 1 < Y.length
      have h1 := (hold hzY).1
      have h2 : itm Y Z[j + 1] < Y.length := by
        unfold itm
        rw [if_pos hzY]
        exact List.idxOf_lt_length_of_mem hzY
      omega
    · rw [hi' hzY] at hI'
      simp only [List.map_cons, List.map_nil, pwRun_cons, pwRun_nil]
      exact H.hfinal hs (by omega) hI'
  | succ m hm ih =>
    intro j i w Rc hjm hI
    have hj : j + 1 < Z.length := by omega
    obtain ⟨hold, hnew, i', Rc', hI', hi'⟩ := H.hstep hs hI hj
    have ih' := ih (j + 1) i' _ Rc' (by omega) hI'
    have hdrop : Z.drop (j + 1) = Z[j + 1] :: Z.drop (j + 1 + 1) := List.drop_eq_getElem_cons hj
    have hne : Z.drop (j + 1 + 1) ≠ [] := by
      intro h
      have := congrArg List.length h
      simp at this
      omega
    rw [hdrop]
    simp only [List.map_cons, pwRun_cons]
    refine ⟨?_, ih'.2⟩
    rw [List.dropLast_cons_of_ne_nil hne, List.map_cons]
    have ho' := pwStep_o Y w (itm Y Z[j + 1]) Z[j + 1]
    have ih1 := ih'.1
    rw [ho'] at ih1
    unfold ItemsOK
    by_cases h0 : itm Y Z[j + 1] = 0
    · rw [if_pos h0]
      rw [if_pos h0] at ih1
      exact ih1
    · rw [if_neg h0]
      rw [if_neg h0] at ih1
      have hzY : Z[j + 1] ∈ Y := by
        by_contra hz
        exact h0 (hnew hz)
      exact ⟨(hold hzY).1, (hold hzY).2 (by omega), ih1⟩

/-- **The step of the generation at the level of the plane map.** -/
theorem hwalk_all {Y Z : List V} {R : Set H.Fc} {F : H.Fc} (hs : H.HSet Y Z R F) {y₀ : V}
    (hy₀ : Y[0]? = some y₀) :
    ItemsOK Y.length 0 ((Z.tail.dropLast).map (itm Y)) ∧
    (pwRun Y ⟨0, [], 0, [y₀], []⟩ (Z.tail.map fun z => (itm Y z, z))).face = Z.reverse ∧
    (∀ c ∈ (pwRun Y ⟨0, [], 0, [y₀], []⟩ (Z.tail.map fun z => (itm Y z, z))).cuts, SCyc G c) ∧
    ∀ F', ind (F' ∈ R) = ind (F' = F) +
      ((pwRun Y ⟨0, [], 0, [y₀], []⟩ (Z.tail.map fun z => (itm Y z, z))).cuts.map
        fun c => ind (F' ∈ H.reg c)).sum := by
  have hZ3 := hs.hZ.2.1
  have hY3 := hs.hY.2.1
  have hZ0 : Z[0]'(by omega) = y₀ := by
    have e := hs.h0
    rw [hy₀, List.getElem?_eq_getElem (show 0 < Z.length by omega)] at e
    exact Option.some.inj e
  have hY0 : Y[0]'(by omega) = y₀ := by
    rw [List.getElem?_eq_getElem (show 0 < Y.length by omega)] at hy₀
    exact Option.some.inj hy₀
  have htake : Z.take 1 = [y₀] := by
    rw [List.take_succ, List.take_zero, List.getElem?_eq_getElem (show 0 < Z.length by omega), hZ0]
    rfl
  have hcyc : Z.take (0 + 1) ++ Y.drop (0 + 1) = Y := by
    show Z.take 1 ++ Y.drop 1 = Y
    rw [htake, ← hY0, List.singleton_append, ← List.drop_eq_getElem_cons, List.drop_zero]
  have hI0 : H.HInv Y Z R F 0 0 ⟨0, [], 0, [y₀], []⟩ R := by
    refine ⟨le_refl _, by omega, ?_, ?_, by show 0 < Y.length; omega, ?_, ?_, ?_, ?_, hs.hFR, ?_, ?_⟩
    · show [y₀] = (Z.take 1).reverse
      rw [htake]
      rfl
    · show ([] : List V) = _
      simp
    · show Z[0]? = Y[0]?
      exact hs.h0
    · intro x hx
      exact absurd hx (List.not_mem_nil)
    · show SCyc G (Z.take (0 + 1) ++ Y.drop (0 + 1))
      rw [hcyc]
      exact hs.hY
    · intro d
      show H.bd R d ↔ cycD (Z.take (0 + 1) ++ Y.drop (0 + 1)) d
      rw [hcyc]
      exact hs.hR d
    · intro c hc
      exact absurd hc (List.not_mem_nil)
    · intro F'
      simp
  have := H.hwalk hs (Z.length - 1) (by omega) 0 0 _ R (by omega) hI0
  rw [← List.drop_one]
  exact this

end PMap

end Kepler.Complete
