import Kepler.LP.Sound
import Kepler.Analytic.Final.Realize

/-!
# Section 9: the semantics of the kernel code of the linear programs

The functions of `Kepler/LP/` are written with recursors, `sel`, `band`, bit sets. This file states what they
compute, in terms of lists, `testBit` and sums:

* bits: `nb`, `setBit`, `diffM`, `Nat.lor`, `Nat.land`, `ecode` (injective on nodes `< 16`);
* lists: `nth`, `len`, `fnode`, `rotl`;
* the sets of a branch: `nodeBits`, `nodeMask`, `edgeMask`, `allEdges`, `smallEdges`, `popc`;
* faces and darts: `withFace`, `withDart`, `dartOf`;
* the lists of terms: `posTerms`, `nodeTerms`, `faceTerms`, `maskTerms`.
-/

namespace Kepler.S9

open Kepler.LP

/-! ## Booleans and bits -/

theorem bor_eq (a b : Bool) : bor a b = (a || b) := by cases a <;> rfl

theorem nb_eq (m i : ℕ) : nb m i = m.testBit i := by
  apply Bool.eq_iff_iff.mpr
  unfold nb
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, nbeq, nland, Nat.and_one_is_mod, nshr,
    Nat.shiftRight_eq_div_pow]

theorem nb_zero (i : ℕ) : nb 0 i = false := by rw [nb_eq, Nat.zero_testBit]

theorem nb_lor (x y i : ℕ) : nb (Nat.lor x y) i = (nb x i || nb y i) := by
  simp only [nb_eq]; exact Nat.testBit_or x y i

theorem nb_land (x y i : ℕ) : nb (Nat.land x y) i = (nb x i && nb y i) := by
  simp only [nb_eq]; exact Nat.testBit_and x y i

theorem nb_shl1 (a i : ℕ) : nb (Nat.shiftLeft 1 a) i = decide (a = i) := by
  rw [nb_eq, nshl, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem nb_setBit (m a i : ℕ) : nb (setBit m a) i = (nb m i || decide (a = i)) := by
  unfold setBit; rw [nb_lor, nb_shl1]

theorem nb_diffM (x y i : ℕ) : nb (diffM x y) i = (nb x i && !nb y i) := by
  unfold diffM
  simp only [nb_eq]
  rw [show Nat.xor x (Nat.land x y) = x ^^^ (x &&& y) from rfl, Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> rfl

theorem land_eq_zero {x y : ℕ} (h : ∀ i, ¬ (nb x i = true ∧ nb y i = true)) : Nat.land x y = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit, ← nb_eq, nb_land]
  have := h i
  cases hx : nb x i <;> cases hy : nb y i <;> simp_all

theorem land_pos_iff {x y : ℕ} : (Nat.blt 0 (Nat.land x y) = true) ↔ ∃ i, nb x i = true ∧ nb y i = true := by
  rw [Nat.blt_eq]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have := land_eq_zero (x := x) (y := y) (fun i hi => by have := hc i hi.1; rw [hi.2] at this; exact absurd this (by simp))
    omega
  · rintro ⟨i, hx, hy⟩
    rcases Nat.eq_zero_or_pos (Nat.land x y) with h | h
    · have : nb (Nat.land x y) i = true := by rw [nb_land, hx, hy]; rfl
      rw [h, nb_zero] at this
      exact absurd this (by simp)
    · exact h

theorem nbeq_eq (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  rw [nbeq, decide_eq_true_iff]

theorem nble_eq (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr
  rw [Nat.ble_eq, decide_eq_true_iff]

theorem nblt_eq (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  apply Bool.eq_iff_iff.mpr
  rw [Nat.blt_eq, decide_eq_true_iff]

/-! ## The code of an edge -/

theorem ecode_eq (a b : ℕ) : ecode a b = if a ≤ b then 16 * a + b else 16 * b + a := by
  unfold ecode
  rw [sel_eq, nble_eq]
  simp only [decide_eq_true_eq, nadd, nmul]

theorem ecode_comm (a b : ℕ) : ecode a b = ecode b a := by
  rw [ecode_eq, ecode_eq]
  split_ifs <;> omega

/-- The code of an edge determines the edge (nodes below `16`). -/
theorem ecode_inj {a b c d : ℕ} (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16)
    (h : ecode a b = ecode c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [ecode_eq, ecode_eq] at h
  split_ifs at h <;> omega

/-! ## Lists -/

theorem getD_lt {l : List ℕ} {i : ℕ} (h : i < l.length) (d : ℕ) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem nth_eq (l : List ℕ) (t : ℕ) : nth l t = l.getD t 0 := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    cases t with
    | zero => rfl
    | succ t => exact ih t

theorem len_eq (l : List ℕ) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => show Nat.add (len l) 1 = _; rw [ih]; rfl

theorem fnode_lt {l : List ℕ} {t : ℕ} (h : t < l.length) : fnode l t = l.getD t 0 := by
  unfold fnode; rw [Nat.mod_eq_of_lt h]

theorem fnode_mod (l : List ℕ) (t : ℕ) : fnode l (t % l.length) = fnode l t := by
  unfold fnode; rw [Nat.mod_mod]

theorem fnode_add_len (l : List ℕ) (t : ℕ) : fnode l (t + l.length) = fnode l t := by
  unfold fnode; rw [Nat.add_mod_right]

theorem fnode_mem {l : List ℕ} (hl : l ≠ []) (t : ℕ) : fnode l t ∈ l := by
  unfold fnode
  have hpos : 0 < l.length := List.length_pos_of_ne_nil hl
  rw [getD_lt (Nat.mod_lt _ hpos)]
  exact List.getElem_mem _

theorem mem_fnode {l : List ℕ} {v : ℕ} (hv : v ∈ l) : ∃ t, t < l.length ∧ fnode l t = v := by
  obtain ⟨t, ht, e⟩ := List.getElem_of_mem hv
  exact ⟨t, ht, by rw [fnode_lt ht, getD_lt ht, e]⟩

/-- The node at the position `t` of a rotated list. -/
theorem fnode_rotl {l : List ℕ} {r : ℕ} (hr : r < l.length) (t : ℕ) :
    fnode (rotl l r) t = fnode l (t + r) := by
  have hlen : (rotl l r).length = l.length := by
    unfold rotl; simp only [List.length_append, List.length_drop, List.length_take]; omega
  have hpos : 0 < l.length := by omega
  unfold fnode
  rw [hlen]
  set s := t % l.length with hs
  have hs' : s < l.length := Nat.mod_lt _ hpos
  have e : (t + r) % l.length = (s + r) % l.length := by rw [hs, Nat.mod_add_mod]
  rw [e]
  unfold rotl
  rw [getD_lt (by simp only [List.length_append, List.length_drop, List.length_take]; omega)]
  rw [getD_lt (Nat.mod_lt _ hpos)]
  by_cases h1 : s < l.length - r
  · rw [List.getElem_append_left (by simp only [List.length_drop]; omega), List.getElem_drop]
    congr 1
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [List.getElem_append_right (by simp only [List.length_drop]; omega), List.getElem_take]
    congr 1
    simp only [List.length_drop]
    rw [show s + r = (s + r - l.length) + l.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

theorem rotl_length (l : List ℕ) {r : ℕ} (hr : r ≤ l.length) : (rotl l r).length = l.length := by
  unfold rotl; simp only [List.length_append, List.length_drop, List.length_take]; omega

theorem mem_rotl {l : List ℕ} {r : ℕ} {v : ℕ} : v ∈ rotl l r ↔ v ∈ l := by
  unfold rotl
  rw [List.mem_append]
  constructor
  · rintro (h | h)
    · exact List.mem_of_mem_drop h
    · exact List.mem_of_mem_take h
  · intro h
    have := List.take_append_drop r l
    rw [← this, List.mem_append] at h
    tauto

/-! ## Sets of nodes and edges -/

theorem nb_nodeBits (l : List ℕ) (i : ℕ) : nb (nodeBits l) i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [nodeBits, nb_zero]
  | cons a l ih =>
    show nb (Nat.lor (Nat.shiftLeft 1 a) (nodeBits l)) i = true ↔ _
    rw [nb_lor, nb_shl1, Bool.or_eq_true, ih, List.mem_cons, decide_eq_true_iff]
    constructor <;> rintro (h | h) <;> first | (left; exact h.symm) | (right; exact h)

theorem nb_nodeMask (fs : List Face) (i : ℕ) : nb (nodeMask fs) i = true ↔ ∃ P ∈ fs, i ∈ P.nodes := by
  induction fs with
  | nil => simp [nodeMask, nb_zero]
  | cons f fs ih =>
    show nb (Nat.lor (nodeBits f.nodes) (nodeMask fs)) i = true ↔ _
    rw [nb_lor, Bool.or_eq_true, nb_nodeBits, ih]
    simp only [List.mem_cons, exists_eq_or_imp]

/-- The edges of a face from a node on. -/
theorem nb_edgeMaskAux (first : ℕ) (l : List ℕ) (c : ℕ) :
    nb (edgeMaskAux first l) c = true ↔
      ∃ t, t < l.length ∧ c = ecode (l.getD t 0) (if t + 1 < l.length then l.getD (t + 1) 0 else first) := by
  induction l with
  | nil => simp [edgeMaskAux, nb_zero]
  | cons a l ih =>
    cases l with
    | nil =>
      simp only [edgeMaskAux, nb_setBit, nb_zero, Bool.false_or, decide_eq_true_iff, List.length_singleton]
      constructor
      · intro h; exact ⟨0, by omega, by simp [h]⟩
      · rintro ⟨t, ht, e⟩
        have : t = 0 := by omega
        subst this
        simpa using e.symm
    | cons b l =>
      show nb (Nat.lor (setBit 0 (ecode a b)) (edgeMaskAux first (b :: l))) c = true ↔ _
      rw [nb_lor, nb_setBit, nb_zero, Bool.false_or, Bool.or_eq_true, decide_eq_true_iff, ih]
      constructor
      · rintro (h | ⟨t, ht, e⟩)
        · exact ⟨0, by simp, by simp [h]⟩
        · refine ⟨t + 1, by simp only [List.length_cons] at ht ⊢; omega, ?_⟩
          rw [e]
          simp only [List.length_cons, List.getD_cons_succ]
          congr 1
          split_ifs <;> first | rfl | omega
      · rintro ⟨t, ht, e⟩
        cases t with
        | zero => left; simp at e; exact e.symm
        | succ t =>
          right
          refine ⟨t, by simp only [List.length_cons] at ht ⊢; omega, ?_⟩
          rw [e]
          simp only [List.length_cons, List.getD_cons_succ]
          congr 1
          split_ifs <;> first | rfl | omega

theorem nb_edgeMask (l : List ℕ) (c : ℕ) :
    nb (edgeMask l) c = true ↔ ∃ t, t < l.length ∧ c = ecode (fnode l t) (fnode l (t + 1)) := by
  cases l with
  | nil => simp [edgeMask, nb_zero]
  | cons a l =>
    show nb (edgeMaskAux a (a :: l)) c = true ↔ _
    rw [nb_edgeMaskAux]
    apply exists_congr
    intro t
    apply and_congr_right
    intro ht
    rw [fnode_lt ht]
    congr 2
    unfold fnode
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h]
    · rw [show t + 1 = (a :: l).length by omega, Nat.mod_self]
      rfl

theorem nb_allEdges (fs : List Face) (c : ℕ) :
    nb (allEdges fs) c = true ↔ ∃ P ∈ fs, nb (edgeMask P.nodes) c = true := by
  induction fs with
  | nil => simp [allEdges, nb_zero]
  | cons f fs ih =>
    show nb (Nat.lor (edgeMask f.nodes) (allEdges fs)) c = true ↔ _
    rw [nb_lor, Bool.or_eq_true, ih]
    simp only [List.mem_cons, exists_eq_or_imp]

theorem isStd3_eq (f : Face) : isStd3 f = (f.kind.isStd && decide (f.nodes.length = 3)) := by
  unfold isStd3
  rw [band_eq, nbeq_eq, len_eq]

theorem nb_smallEdges (fs : List Face) (c : ℕ) :
    nb (smallEdges fs) c = true ↔ ∃ P ∈ fs, isStd3 P = true ∧ P.small = true ∧ nb (edgeMask P.nodes) c = true := by
  induction fs with
  | nil => simp [smallEdges, nb_zero]
  | cons f fs ih =>
    show nb (Nat.lor (sel (band (isStd3 f) f.small) (edgeMask f.nodes) 0) (smallEdges fs)) c = true ↔ _
    rw [nb_lor, Bool.or_eq_true, ih, sel_eq, band_eq]
    simp only [List.mem_cons, exists_eq_or_imp, Bool.and_eq_true]
    by_cases h : isStd3 f = true ∧ f.small = true
    · rw [if_pos h]
      simp [h.1, h.2]
    · rw [if_neg h, nb_zero]
      simp only [Bool.false_eq_true, false_or]
      constructor
      · intro h1; exact Or.inr h1
      · rintro (⟨h1, h2, h3⟩ | h1)
        · exact absurd ⟨h1, h2⟩ h
        · exact h1

theorem popc_eq (m N : ℕ) : popc m N = ∑ i ∈ Finset.range N, if nb m i = true then 1 else 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    show Nat.add (popc m N) (sel (nb m N) 1 0) = _
    rw [Finset.sum_range_succ, ← ih, sel_eq, nadd]

/-! ## Faces and darts -/

theorem withFace_eq {α : Type} (fs : List Face) (j : ℕ) (K : Face → α) (bad : α) :
    withFace fs j K bad = (fs[j]?).elim bad K := by
  induction fs generalizing j with
  | nil => rfl
  | cons f fs ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

theorem dartIn_eq {α : Type} (j t : ℕ) (K : Dart → α) (bad : α) (f : Face) :
    dartIn j t K bad f = if t < f.nodes.length then K (dartOf j t f f.nodes.length) else bad := by
  unfold dartIn
  rw [frc_eq, sel_eq, nblt_eq, len_eq]
  simp only [decide_eq_true_eq]

theorem withDart_eq {α : Type} (fs : List Face) (j t : ℕ) (K : Dart → α) (bad : α) :
    withDart fs j t K bad =
      (fs[j]?).elim bad (fun f => if t < f.nodes.length then K (dartOf j t f f.nodes.length) else bad) := by
  unfold withDart
  rw [withFace_eq]
  congr 1
  funext f
  exact dartIn_eq j t K bad f

/-- The fields of a dart. -/
theorem dartOf_i (j t : ℕ) (f : Face) (ht : t < f.nodes.length) :
    (dartOf j t f f.nodes.length).i = fnode f.nodes t := by
  show nth f.nodes t = _; rw [nth_eq, fnode_lt ht]

theorem dartOf_i2 (j t : ℕ) (f : Face) :
    (dartOf j t f f.nodes.length).i2 = fnode f.nodes (t + 1) := by
  show nth f.nodes (Nat.mod (Nat.add t 1) f.nodes.length) = _
  rw [nth_eq, nmod, nadd]; rfl

theorem dartOf_i3 (j t : ℕ) (f : Face) :
    (dartOf j t f f.nodes.length).i3 = fnode f.nodes (t + (f.nodes.length - 1)) := by
  show nth f.nodes (Nat.mod (Nat.add t (Nat.sub f.nodes.length 1)) f.nodes.length) = _
  rw [nth_eq, nmod, nadd, nsub]; rfl

theorem dartOf_i4 (j t : ℕ) (f : Face) :
    (dartOf j t f f.nodes.length).i4 = fnode f.nodes (t + 2) := by
  show nth f.nodes (Nat.mod (Nat.add t 2) f.nodes.length) = _
  rw [nth_eq, nmod, nadd]; rfl

theorem dartOf_t2 (j t : ℕ) (f : Face) :
    (dartOf j t f f.nodes.length).t2 = (t + 1) % f.nodes.length := rfl

theorem dartOf_t3 (j t : ℕ) (f : Face) :
    (dartOf j t f f.nodes.length).t3 = (t + (f.nodes.length - 1)) % f.nodes.length := rfl

/-! ## Lists of terms -/

theorem evalT_posTerms (z : Var → ℝ) (mk : ℕ → Var) (c i : ℕ) (l : List ℕ) (t : ℕ) (acc : List (Var × ℕ)) :
    evalT z (posTerms mk c i l t acc) =
      (∑ s ∈ Finset.range l.length, if l.getD s 0 = i then (c : ℝ) * z (mk (t + s)) else 0) + evalT z acc := by
  induction l generalizing t with
  | nil => simp [posTerms]
  | cons a l ih =>
    show evalT z (sel (Nat.beq a i) ((mk t, c) :: posTerms mk c i l (Nat.add t 1) acc)
      (posTerms mk c i l (Nat.add t 1) acc)) = _
    rw [List.length_cons, Finset.sum_range_succ', sel_eq, nbeq_eq]
    simp only [decide_eq_true_eq, List.getD_cons_succ, List.getD_cons_zero, add_zero, nadd]
    have e : (∑ s ∈ Finset.range l.length, if l.getD s 0 = i then (c : ℝ) * z (mk (t + (s + 1))) else 0) =
        ∑ s ∈ Finset.range l.length, if l.getD s 0 = i then (c : ℝ) * z (mk (t + 1 + s)) else 0 :=
      Finset.sum_congr rfl (fun s _ => by rw [show t + (s + 1) = t + 1 + s by ring])
    rw [e]
    split_ifs with h
    · rw [evalT_cons, ih]; ring
    · rw [ih]; ring

/-- The sum over the darts `(j, t)` at the node `i` of the faces `fs` (indices from `j0`). -/
noncomputable def nodeSum (F : ℕ → ℕ → ℝ) (i : ℕ) : List Face → ℕ → ℝ
  | [], _ => 0
  | f :: fs, j0 => (∑ s ∈ Finset.range f.nodes.length, if f.nodes.getD s 0 = i then F j0 s else 0) +
      nodeSum F i fs (j0 + 1)

theorem evalT_nodeTerms (z : Var → ℝ) (mk : ℕ → ℕ → Var) (c i : ℕ) (fs : List Face) (j0 : ℕ) :
    evalT z (nodeTerms mk c i fs j0) = (c : ℝ) * nodeSum (fun j s => z (mk j s)) i fs j0 := by
  induction fs generalizing j0 with
  | nil => simp [nodeTerms, nodeSum]
  | cons f fs ih =>
    show evalT z (posTerms (mk j0) c i f.nodes 0 (nodeTerms mk c i fs (Nat.add j0 1))) = _
    rw [evalT_posTerms, nadd, ih, nodeSum, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> simp

theorem evalT_faceTerms (z : Var → ℝ) (mk : ℕ → Var) (c : ℕ) (l : List ℕ) (t : ℕ) :
    evalT z (faceTerms mk c l t) = ∑ s ∈ Finset.range l.length, (c : ℝ) * z (mk (t + s)) := by
  induction l generalizing t with
  | nil => show evalT z [] = _; simp
  | cons a l ih =>
    show evalT z ((mk t, c) :: faceTerms mk c l (Nat.add t 1)) = _
    rw [evalT_cons, ih, List.length_cons, Finset.sum_range_succ', nadd]
    simp only [add_zero]
    have e : ∑ s ∈ Finset.range l.length, (c : ℝ) * z (mk (t + (s + 1))) =
        ∑ s ∈ Finset.range l.length, (c : ℝ) * z (mk (t + 1 + s)) :=
      Finset.sum_congr rfl (fun s _ => by rw [show t + (s + 1) = t + 1 + s by ring])
    rw [e]
    ring

theorem evalT_maskTerms (z : Var → ℝ) (c m N : ℕ) :
    evalT z (maskTerms c m N) = ∑ i ∈ Finset.range N, if nb m i = true then (c : ℝ) * z (Var.yn i) else 0 := by
  induction N with
  | zero => show evalT z [] = _; simp
  | succ N ih =>
    show evalT z (sel (nb m N) ((Var.yn N, c) :: maskTerms c m N) (maskTerms c m N)) = _
    rw [Finset.sum_range_succ, sel_eq]
    split_ifs with h
    · rw [evalT_cons, ih]; ring
    · rw [ih]; ring

theorem nonempty_iff {α : Type} (l : List α) : nonempty l = true ↔ l ≠ [] := by
  cases l <;> simp [nonempty]

end Kepler.S9

#print axioms Kepler.S9.fnode_rotl
#print axioms Kepler.S9.nb_edgeMask
