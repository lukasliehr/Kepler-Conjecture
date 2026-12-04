import Kepler.Complete.Z2
import Kepler.Complete.Cycle

/-!
# Completeness of the generation: the Jordan curve theorem for plane maps

`sjct`: for a simple cycle `l` of a plane map there is a set `X` of faces whose boundary is exactly the set of
the darts of `l` (in the direction of `l`).

`X` is the set of the faces that can be reached from the face on the left of the first dart of `l` without
crossing an edge of `l`. The faces on the left of the darts of `l` are reached (rotation at each vertex of `l`,
`left_step`). A face on the right is not: a dual walk from the left to the right, closed by one edge of `l`,
would be a cycle mod 2 with an odd number of edges of `l`; but every cycle mod 2 is a sum of stars
(`ker_A_eq`), and every star has an even number of edges of `l`.

`reg l = regionOf (cycD l)`: the region bounded by `l`; `bd_reg`: its boundary is `l`.
-/

set_option linter.unusedSectionVars false

namespace Kepler.Complete

open Equiv Function Matrix PMap

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The value of an edge function at a pair of vertices (`0` if they are not adjacent). -/
noncomputable def xe (x : G.edgeSet → ZMod 2) (p : V × V) : ZMod 2 :=
  if h : G.Adj p.1 p.2 then x (edgeOf ⟨p, h⟩) else 0

/-- The sum of an edge function over the edges of a cyclic list. -/
noncomputable def pZ (l : List V) (x : G.edgeSet → ZMod 2) : ZMod 2 := ((cycPairs l).map (xe x)).sum

theorem pZ_add (l : List V) (x y : G.edgeSet → ZMod 2) : pZ l (x + y) = pZ l x + pZ l y := by
  unfold pZ
  rw [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro p _
  unfold xe
  split_ifs <;> simp

theorem pZ_S {l : List V} (hl : SCyc G l) (w : V → ZMod 2) : pZ l (incS G *ᵥ w) = 0 := by
  unfold pZ
  have e : (cycPairs l).map (xe (incS G *ᵥ w)) = (cycPairs l).map fun p => w p.1 + w p.2 := by
    apply List.map_congr_left
    intro p hp
    unfold xe
    rw [dif_pos (hl.2.2 p hp)]
    exact mulVec_S w ⟨p, hl.2.2 p hp⟩
  rw [e, sum_cycPairs]
  exact zmod2_add_self _

/-- Two pairs of a simple cycle with the same edge are equal. -/
theorem cyc_edge_unique {l : List V} (hl : SCyc G l) {p q : V × V} (hp : p ∈ cycPairs l) (hq : q ∈ cycPairs l)
    (h : s(p.1, p.2) = s(q.1, q.2)) : p = q := by
  obtain ⟨i, hi, rfl⟩ := mem_cycPairs.mp hp
  obtain ⟨j, hj, rfl⟩ := mem_cycPairs.mp hq
  have := edge_inj hl.1 hl.2.1 hi hj h
  subst this
  rfl

theorem sum_ite_eq_one {α : Type*} [DecidableEq α] {L : List α} {a : α} (hnd : L.Nodup) (ha : a ∈ L) :
    (L.map fun p => if p = a then (1 : ZMod 2) else 0).sum = 1 := by
  induction L with
  | nil => exact absurd ha List.not_mem_nil
  | cons b L ih =>
    rw [List.map_cons, List.sum_cons]
    rw [List.nodup_cons] at hnd
    by_cases h : b = a
    · subst h
      rw [if_pos rfl]
      have : (L.map fun p => if p = b then (1 : ZMod 2) else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
        rw [if_neg]
        rintro rfl
        exact hnd.1 hp
      rw [this, add_zero]
    · rw [if_neg h, zero_add]
      exact ih hnd.2 ((List.mem_cons.mp ha).resolve_left (Ne.symm h))

theorem pZ_single_mem {l : List V} (hl : SCyc G l) (d : G.Dart) (hd : d.toProd ∈ cycPairs l) :
    pZ l (Pi.single (edgeOf d) 1) = 1 := by
  unfold pZ
  have hnd : (cycPairs l).Nodup := by
    apply List.Nodup.of_map Prod.fst
    rw [map_fst_cycPairs]
    exact hl.1
  have e : (cycPairs l).map (xe (Pi.single (edgeOf d) 1)) =
      (cycPairs l).map fun p => if p = d.toProd then (1 : ZMod 2) else 0 := by
    apply List.map_congr_left
    intro p hp
    unfold xe
    rw [dif_pos (hl.2.2 p hp), Pi.single_apply]
    by_cases h : p = d.toProd
    · rw [if_pos h, if_pos]
      apply Subtype.ext
      show s(p.1, p.2) = s(d.fst, d.snd)
      rw [h]
    · rw [if_neg h, if_neg]
      intro h'
      apply h
      exact cyc_edge_unique hl hp hd (congrArg Subtype.val h')
  rw [e]
  exact sum_ite_eq_one hnd hd

theorem pZ_single_of_not {l : List V} (e : G.edgeSet) (he : ∀ p ∈ cycPairs l, s(p.1, p.2) ≠ (e : Sym2 V)) :
    pZ l (Pi.single e 1) = 0 := by
  unfold pZ
  apply List.sum_eq_zero
  intro z hz
  rw [List.mem_map] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  unfold xe
  split_ifs with h
  · rw [Pi.single_apply, if_neg]
    intro h'
    exact he p hp (congrArg Subtype.val h')
  · rfl

theorem zmod2_cancel (a b c : ZMod 2) : a + b + (b + c) = a + c := by
  have := zmod2_add_self b
  linear_combination this

/-- The edges of a cyclic list. -/
def Zedge (l : List V) (e : Sym2 V) : Prop := ∃ p ∈ cycPairs l, s(p.1, p.2) = e

theorem SCyc.adj_i {l : List V} (hl : SCyc G l) (i : ℕ) (hi : i < l.length) :
    G.Adj (l[i]) (l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) :=
  hl.2.2 _ (mem_cycPairs.mpr ⟨i, hi, rfl⟩)

/-- The `i`-th dart of a simple cycle. -/
def cdart {l : List V} (hl : SCyc G l) (i : ℕ) (hi : i < l.length) : G.Dart :=
  ⟨(l[i], l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))), hl.adj_i i hi⟩

theorem cycD_cdart {l : List V} (hl : SCyc G l) (i : ℕ) (hi : i < l.length) : cycD l (cdart hl i hi) :=
  mem_cycPairs.mpr ⟨i, hi, rfl⟩

theorem eq_cdart {l : List V} (hl : SCyc G l) {d : G.Dart} (hd : cycD l d) :
    ∃ i, ∃ hi : i < l.length, d = cdart hl i hi := by
  obtain ⟨i, hi, hdi⟩ := mem_cycPairs.mp hd
  exact ⟨i, hi, SimpleGraph.Dart.ext _ _ hdi⟩

namespace PMap

variable (H : PMap G)

theorem incA_single (d : G.Dart) :
    H.incA *ᵥ Pi.single (edgeOf d) 1 = Pi.single (H.face d) 1 + Pi.single (H.face d.symm) 1 := by
  ext F
  rw [mulVec_A]
  have e : ∀ d' : G.Dart, (if H.face d' = F then (Pi.single (edgeOf d) (1 : ZMod 2) : G.edgeSet → ZMod 2) (edgeOf d')
      else 0) = if edgeOf d' = edgeOf d then (if H.face d' = F then 1 else 0) else 0 := by
    intro d'
    rw [Pi.single_apply]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun d' _ => e d', sum_edge (fun d' => if H.face d' = F then (1 : ZMod 2) else 0) d]
  simp only [Pi.add_apply, Pi.single_apply, eq_comm]

/-- Two faces on the two sides of an edge that is not in `Z`. -/
def crossZ (Z : Sym2 V → Prop) (F F' : H.Fc) : Prop :=
  ∃ d : G.Dart, H.face d = F ∧ H.face d.symm = F' ∧ ¬ Z d.edge

theorem crossZ_symm (Z : Sym2 V → Prop) {F F' : H.Fc} (h : H.crossZ Z F F') : H.crossZ Z F' F := by
  obtain ⟨d, h1, h2, h3⟩ := h
  exact ⟨d.symm, h2, by rw [SimpleGraph.Dart.symm_symm]; exact h1, by rw [SimpleGraph.Dart.edge_symm]; exact h3⟩

theorem reach_symm (Z : Sym2 V → Prop) {F F' : H.Fc} (h : Relation.ReflTransGen (H.crossZ Z) F F') :
    Relation.ReflTransGen (H.crossZ Z) F' F := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih => exact Relation.ReflTransGen.head (H.crossZ_symm Z h2) ih

/-- **Around a vertex**: the faces on the left of two consecutive darts `(a, b)`, `(b, c)` can be joined without
crossing an edge of `Z`, if the only edges of `Z` at `b` are `ab` and `bc`. -/
theorem left_step (Z : Sym2 V → Prop) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : a ≠ c)
    (hZ : ∀ x, G.Adj x b → Z s(x, b) → x = a ∨ x = c) :
    Relation.ReflTransGen (H.crossZ Z) (H.face ⟨(a, b), hab⟩) (H.face ⟨(b, c), hbc⟩) := by
  set d0 : G.Dart := ⟨(a, b), hab⟩ with hd0
  set d1 : G.Dart := ⟨(b, c), hbc⟩ with hd1
  have hex : ∃ k, (rho H.φ)^[k] d0 = d1.symm := H.rot d0 d1.symm rfl
  classical
  set m := Nat.find hex with hm
  have hmspec : (rho H.φ)^[m] d0 = d1.symm := Nat.find_spec hex
  have hmin : ∀ j, j < m → (rho H.φ)^[j] d0 ≠ d1.symm := fun j hj => Nat.find_min hex hj
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      rw [h] at hmspec
      have := congrArg (fun e : G.Dart => e.toProd.1) hmspec
      exact hac this
    · exact h
  have hper : ∀ j, 0 < j → j < m → (rho H.φ)^[j] d0 ≠ d0 := by
    intro j hj0 hjm h
    apply hmin (m - j) (by omega)
    have : (rho H.φ)^[m] d0 = (rho H.φ)^[m - j] ((rho H.φ)^[j] d0) := by
      rw [← iterate_add_apply, show m - j + j = m by omega]
    rw [← hmspec, this, h]
  have hC : ∀ j, j < m → Relation.ReflTransGen (H.crossZ Z) (H.face d0) (H.face ((rho H.φ)^[j] d0)) := by
    intro j
    induction j with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ j ih =>
      intro hj
      refine Relation.ReflTransGen.tail (ih (by omega)) ?_
      set x := (rho H.φ)^[j] d0 with hx
      refine ⟨H.φ x, H.face_φ x, ?_, ?_⟩
      · show H.face (H.φ x).symm = H.face ((rho H.φ)^[j + 1] d0)
        rw [iterate_succ_apply']
        rfl
      · intro hz
        have hsnd : ((rho H.φ)^[j + 1] d0).snd = b := H.rho_iter_snd d0 (j + 1)
        have he : (H.φ x).edge = s(((rho H.φ)^[j + 1] d0).fst, b) := by
          rw [← hsnd, iterate_succ_apply']
          show (H.φ x).edge = (rho H.φ x).edge
          show (H.φ x).edge = (H.φ x).symm.edge
          rw [SimpleGraph.Dart.edge_symm]
        rw [he] at hz
        have hadj : G.Adj ((rho H.φ)^[j + 1] d0).fst b := by
          have := ((rho H.φ)^[j + 1] d0).adj
          rw [hsnd] at this
          exact this
        rcases hZ _ hadj hz with h1 | h1
        · apply hper (j + 1) (by omega) hj
          apply SimpleGraph.Dart.ext
          exact Prod.ext h1 hsnd
        · apply hmin (j + 1) hj
          apply SimpleGraph.Dart.ext
          exact Prod.ext h1 hsnd
  have hlast := hC (m - 1) (by omega)
  have e : H.φ ((rho H.φ)^[m - 1] d0) = d1 := by
    have h1 : rho H.φ ((rho H.φ)^[m - 1] d0) = d1.symm := by
      rw [← iterate_succ_apply' (rho H.φ) (m - 1) d0, Nat.succ_eq_add_one, show m - 1 + 1 = m by omega]
      exact hmspec
    rw [H.φ_rho, h1, SimpleGraph.Dart.symm_symm]
  rw [← e, H.face_φ]
  exact hlast

/-- `left_step` for two darts. -/
theorem left_step' (Z : Sym2 V → Prop) (d0 d1 : G.Dart) (h : d0.snd = d1.fst) (hac : d0.fst ≠ d1.snd)
    (hZ : ∀ x, G.Adj x d0.snd → Z s(x, d0.snd) → x = d0.fst ∨ x = d1.snd) :
    Relation.ReflTransGen (H.crossZ Z) (H.face d0) (H.face d1) := by
  obtain ⟨⟨a, b⟩, hab⟩ := d0
  obtain ⟨⟨b', c⟩, hbc⟩ := d1
  simp only at h hac hZ
  subst h
  exact H.left_step Z hab hbc hac hZ

theorem chain_of_reach {l : List V} {F F' : H.Fc}
    (h : Relation.ReflTransGen (H.crossZ (Zedge l)) F F') :
    ∃ x : G.edgeSet → ZMod 2, H.incA *ᵥ x = Pi.single F 1 + Pi.single F' 1 ∧ pZ l x = 0 := by
  induction h with
  | refl =>
    refine ⟨0, ?_, ?_⟩
    · rw [mulVec_zero]
      ext F''
      simp only [Pi.zero_apply, Pi.add_apply]
      exact (zmod2_add_self _).symm
    · have : xe (0 : G.edgeSet → ZMod 2) = fun _ => 0 := by
        funext p
        unfold xe
        split_ifs <;> rfl
      simp [pZ, this]
  | tail _ h2 ih =>
    obtain ⟨x, hx1, hx2⟩ := ih
    obtain ⟨d, hd1, hd2, hd3⟩ := h2
    refine ⟨x + Pi.single (edgeOf d) 1, ?_, ?_⟩
    · rw [mulVec_add, hx1, incA_single, hd1, hd2]
      ext F''
      simp only [Pi.add_apply]
      exact zmod2_cancel _ _ _
    · rw [pZ_add, hx2, pZ_single_of_not, add_zero]
      intro p hp hpe
      exact hd3 ⟨p, hp, hpe⟩

/-- The faces on the left of the darts of a simple cycle are joined without crossing the cycle. -/
theorem left_all {l : List V} (hl : SCyc G l) (h0 : 0 < l.length) :
    ∀ i (hi : i < l.length),
      Relation.ReflTransGen (H.crossZ (Zedge l)) (H.face (cdart hl 0 h0)) (H.face (cdart hl i hi)) := by
  have h3 := hl.2.1
  intro i
  induction i with
  | zero => intro _; exact Relation.ReflTransGen.refl
  | succ i ih =>
    intro hi
    refine (ih (by omega)).trans ?_
    have e1 : (i + 1) % l.length = i + 1 := Nat.mod_eq_of_lt hi
    apply H.left_step'
    · show l[(i + 1) % l.length] = l[i + 1]
      simp only [e1]
    · show l[i] ≠ l[(i + 1 + 1) % l.length]'(Nat.mod_lt _ (by omega))
      intro h
      have := (hl.1.getElem_inj_iff).mp h
      rw [mod_succ_eq hi] at this
      split_ifs at this <;> omega
    · intro x hx hz
      obtain ⟨p, hp, hpe⟩ := hz
      have hb : (cdart hl i (by omega)).snd = l[i + 1] := by
        show l[(i + 1) % l.length] = l[i + 1]
        simp only [e1]
      rw [hb] at hpe
      show x = l[i] ∨ x = l[(i + 1 + 1) % l.length]'(Nat.mod_lt _ (by omega))
      rcases zedge_at hl.1 hi hp hpe with h | h
      · right
        exact h
      · left
        rw [h]
        have : (i + 1 + l.length - 1) % l.length = i := by
          rw [show i + 1 + l.length - 1 = i + l.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [this]

/-- **The Jordan curve theorem for plane maps**: a simple cycle bounds a set of faces. -/
theorem sjct {l : List V} (hl : SCyc G l) : ∃ X : Set H.Fc, ∀ d, H.bd X d ↔ cycD l d := by
  have h0 : 0 < l.length := by have := hl.2.1; omega
  set d0 := cdart hl 0 h0 with hd0
  refine ⟨{F | Relation.ReflTransGen (H.crossZ (Zedge l)) (H.face d0) F}, ?_⟩
  have hL : ∀ d : G.Dart, cycD l d →
      Relation.ReflTransGen (H.crossZ (Zedge l)) (H.face d0) (H.face d) := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := eq_cdart hl hd
    exact H.left_all hl h0 i hi
  have hR : ∀ d : G.Dart, cycD l d →
      ¬ Relation.ReflTransGen (H.crossZ (Zedge l)) (H.face d0) (H.face d.symm) := by
    intro d hd hr
    have h1 := (H.reach_symm _ (hL d hd)).trans hr
    obtain ⟨x, hx1, hx2⟩ := H.chain_of_reach h1
    have hker : H.incA *ᵥ (x + Pi.single (edgeOf d) 1) = 0 := by
      rw [mulVec_add, hx1, incA_single]
      ext F''
      simp only [Pi.add_apply, Pi.zero_apply]
      exact zmod2_add_self _
    obtain ⟨w, hw⟩ := H.ker_A_sub _ hker
    have := pZ_S hl w
    rw [hw, pZ_add, hx2, pZ_single_mem hl d hd, zero_add] at this
    exact one_ne_zero this
  intro d
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hnd
    by_cases hz : Zedge l d.edge
    · obtain ⟨p, hp, hpe⟩ := hz
      have hpe' : s(p.1, p.2) = s(d.fst, d.snd) := hpe
      rw [Sym2.eq_iff] at hpe'
      rcases hpe' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact hnd (show d.toProd ∈ cycPairs l by rw [show d.toProd = p from Prod.ext e1.symm e2.symm]; exact hp)
      · have hds : cycD l d.symm := by
          show d.toProd.swap ∈ cycPairs l
          rw [show d.toProd.swap = p from Prod.ext e1.symm e2.symm]
          exact hp
        exact hR d.symm hds (by rw [SimpleGraph.Dart.symm_symm]; exact h1)
    · exact h2 (Relation.ReflTransGen.tail h1 ⟨d, rfl, rfl, hz⟩)
  · intro hd
    exact ⟨hL d hd, hR d hd⟩

/-- The region bounded by a cyclic list. -/
def reg (l : List V) : Set H.Fc := H.regionOf (cycD l)

theorem reg_eq {l : List V} (hl : SCyc G l) {X : Set H.Fc} (hX : ∀ d, H.bd X d ↔ cycD l d) : H.reg l = X :=
  H.regionOf_eq hX ⟨cdart hl 0 (by have := hl.2.1; omega), cycD_cdart hl 0 _⟩

/-- **The boundary of the region of a simple cycle is the cycle.** -/
theorem bd_reg {l : List V} (hl : SCyc G l) (d : G.Dart) : H.bd (H.reg l) d ↔ cycD l d := by
  obtain ⟨X, hX⟩ := H.sjct hl
  rw [H.reg_eq hl hX]
  exact hX d

end PMap

end Kepler.Complete
