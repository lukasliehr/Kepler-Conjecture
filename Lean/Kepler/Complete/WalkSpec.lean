import Kepler.Tame.Seed
import Kepler.Complete.HStep

/-!
# Completeness of the generation: what a candidate computes

`cand` (`Kepler/Tame/Basic.lean`) walks along the items of a candidate. Under the conditions under which no
step fails (`NValid`: a new vertex is below `15`; an old vertex has an offset above the last one; the adjacency
test of a chord fails), the walk computes the walk `PW` of `HStep.lean` on the vertex numbers (`nstep`,
`nfinal`), and the new edges are pairs of consecutive vertices of the new face.

* `encode`: the number `desc` of a list of items; `digit_encode`.
* `cand_eq`: `cand s ys ys.length rest n (encode its) = some c` with `c` given by `nfinal`.
-/

set_option linter.unusedSectionVars false

namespace Kepler.Complete

open Kepler.Tame
open Kepler.LP (frc sel band bor nb nth len BT frc_eq sel_true sel_false)

/-! ## Items and their number -/

/-- The number of a list of items (4 bits each). -/
def encode : List ℕ → ℕ
  | [] => 0
  | a :: l => a + 16 * encode l

theorem digit_encode : ∀ (l : List ℕ), (∀ a ∈ l, a < 16) → ∀ i, (encode l >>> (4 * i)) &&& 15 = l.getD i 0 := by
  intro l
  induction l with
  | nil => intro _ i; simp [encode]
  | cons a l ih =>
    intro h i
    have ha : a < 16 := h a List.mem_cons_self
    have e15 : ∀ x : ℕ, x &&& 15 = x % 16 := fun x => by
      rw [show (15 : ℕ) = 2 ^ 4 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
    cases i with
    | zero =>
      simp only [encode, Nat.mul_zero, Nat.shiftRight_zero, e15, List.getD_cons_zero]
      omega
    | succ i =>
      have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) i
      rw [List.getD_cons_succ, ← this]
      simp only [encode, Nat.shiftRight_eq_div_pow]
      rw [show 4 * (i + 1) = 4 + 4 * i by ring, pow_add, ← Nat.div_div_eq_div_mul]
      congr 2
      rw [show (2 : ℕ) ^ 4 = 16 by norm_num]
      omega

/-! ## The walk on vertex numbers -/

/-- One step of the walk on numbers: a new vertex gets the number `s.nv + k`. -/
def nstep (s : PG) (ys : List ℕ) (p : PW ℕ) (it : ℕ) : PW ℕ :=
  pwStep ys p it (if it = 0 then s.nv + p.k else ys.getD it 0)

/-- The walk on numbers along the items, then the last vertex `y_{L-1}`. -/
def nfinal (s : PG) (ys : List ℕ) : PW ℕ → List ℕ → PW ℕ
  | p, [] => nstep s ys p (ys.length - 1)
  | p, it :: its => nfinal s ys (nstep s ys p it) its

/-- An old vertex `it` passes the test of the walk: a chord is not an edge yet. -/
def OKold (s : PG) (ys : List ℕ) (p : PW ℕ) (it : ℕ) : Prop :=
  (p.run = [] ∧ it ≠ p.o + 1) → nb s.adj (16 * hd p.face + ys.getD it 0) = false

/-- No step of the walk fails. -/
def NValid (s : PG) (ys : List ℕ) : PW ℕ → List ℕ → Prop
  | p, [] => p.o + 1 < ys.length ∧ OKold s ys p (ys.length - 1)
  | p, it :: its => (if it = 0 then s.nv + p.k < 15 else p.o < it ∧ it + 1 < ys.length ∧ OKold s ys p it) ∧
      NValid s ys (nstep s ys p it) its

/-- The walk of `cand` and the walk on numbers. -/
structure WRel (ys : List ℕ) (w : Walk) (p : PW ℕ) : Prop where
  tail : w.tail = ys.drop p.o
  o : w.o = p.o
  run : w.run = p.run
  k : w.k = p.k
  face : w.face = p.face
  cuts : w.cuts = p.cuts.map mkF
  fne : p.face ≠ []
  f16 : ∀ x ∈ p.face, x < 16
  edges : ∀ a b, a < 16 → b < 16 → nb w.edges (16 * a + b) = true →
    ∃ e ∈ pathPairs p.face, e = (a, b) ∨ e = (b, a)

theorem nb_lor (x y i : ℕ) : nb (Nat.lor x y) i = (nb x i || nb y i) := by
  rw [nb_eq, nb_eq, nb_eq]
  exact Nat.testBit_or x y i

theorem nb_edgeBits {a b u v : ℕ} (ha : a < 16) (hb : b < 16) (hu : u < 16) (hv : v < 16)
    (h : nb (edgeBits u v) (16 * a + b) = true) : (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  have e : edgeBits u v = Nat.lor (2 ^ (16 * u + v)) (2 ^ (16 * v + u)) := by
    show Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 u) v)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 v) u)) = _
    rw [nshl, nshl, nadd, nadd, nmul, nmul, Nat.one_shiftLeft, Nat.one_shiftLeft]
  rw [e, nb_lor, nb_eq, nb_eq, Nat.testBit_two_pow, Nat.testBit_two_pow] at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · left; omega
  · right; omega

theorem hd_eq_head {l : List ℕ} (h : l ≠ []) : hd l = l.head h := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => rfl

/-- The edges after a step: the new edge joins the new vertex to the last one. -/
theorem edges_step {w : Walk} {p : PW ℕ} {x : ℕ} (hx : x < 16) (hp : p.face ≠ []) (h16 : ∀ y ∈ p.face, y < 16)
    (hE : ∀ a b, a < 16 → b < 16 → nb w.edges (16 * a + b) = true →
      ∃ e ∈ pathPairs p.face, e = (a, b) ∨ e = (b, a)) (hw : w.face = p.face) :
    ∀ a b, a < 16 → b < 16 → nb (Nat.lor w.edges (edgeBits (hd w.face) x)) (16 * a + b) = true →
      ∃ e ∈ pathPairs (x :: p.face), e = (a, b) ∨ e = (b, a) := by
  intro a b ha hb h
  obtain ⟨y, l, hyl⟩ := List.exists_cons_of_ne_nil hp
  rw [nb_lor, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨e, he, h'⟩ := hE a b ha hb h
    refine ⟨e, ?_, h'⟩
    rw [hyl] at he ⊢
    rw [pathPairs_cons_cons]
    exact List.mem_cons_of_mem _ he
  · rw [hw, hyl] at h
    have hy : y < 16 := h16 y (by rw [hyl]; exact List.mem_cons_self)
    rcases nb_edgeBits ha hb hy hx h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨(x, y), ?_, Or.inr (by rw [h1, h2])⟩
      rw [hyl, pathPairs_cons_cons]
      exact List.mem_cons_self
    · refine ⟨(x, y), ?_, Or.inl (by rw [h1, h2])⟩
      rw [hyl, pathPairs_cons_cons]
      exact List.mem_cons_self

theorem nb_zero (i : ℕ) : nb 0 i = false := by
  rw [nb_eq]
  exact Nat.zero_testBit i

theorem getD_eq_hd_drop {ys : List ℕ} {o : ℕ} (h : o < ys.length) : hd (ys.drop o) = ys.getD o 0 := by
  rw [List.drop_eq_getElem_cons h, hd_cons, List.getD_eq_getElem _ _ h]

/-- **A new vertex.** -/
theorem walkNew_eq {α : Type} (s : PG) (ys : List ℕ) (w : Walk) (p : PW ℕ) (K : Walk → α) (bad : α)
    (hw : WRel ys w p) (hv : s.nv + p.k < 15) :
    ∃ w', walkNew s w K bad = K w' ∧ WRel ys w' (nstep s ys p 0) := by
  have e : walkNew s w K bad = sel (Nat.blt (Nat.add s.nv w.k) 15)
      (K ⟨w.tail, w.o, Nat.add s.nv w.k :: w.run, Nat.add w.k 1, Nat.add s.nv w.k :: w.face, w.cuts, w.spr,
        Nat.lor w.edges (edgeBits (hd w.face) (Nat.add s.nv w.k))⟩) bad := rfl
  rw [e, hw.k, nadd, blt_true hv, sel_true]
  refine ⟨_, rfl, ?_⟩
  have en : nstep s ys p 0 = ⟨p.o, (s.nv + p.k) :: p.run, p.k + 1, (s.nv + p.k) :: p.face, p.cuts⟩ := by
    unfold nstep pwStep
    simp
  rw [en]
  refine ⟨hw.tail, hw.o, by simp [hw.run], by simp [nadd], by simp [hw.face], hw.cuts, by simp, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with h | h
    · omega
    · exact hw.f16 x h
  · exact edges_step (by omega) hw.fne hw.f16 hw.edges hw.face

/-- **An old vertex.** -/
theorem walkOld_eq {α : Type} (s : PG) (ys : List ℕ) (w : Walk) (p : PW ℕ) (o2 : ℕ) (K : Walk → α) (bad : α)
    (hw : WRel ys w p) (h1 : p.o < o2) (h2 : o2 < ys.length) (hys : ∀ v ∈ ys, v < 16)
    (hok : OKold s ys p o2) :
    ∃ w', walkOld s w o2 K bad = K w' ∧ WRel ys w' (nstep s ys p o2) := by
  have etl : dropN (Nat.sub o2 w.o) w.tail = ys.drop o2 := by
    rw [dropN_eq, hw.tail, nsub, hw.o, List.drop_drop]
    congr 1
    omega
  have e : walkOld s w o2 K bad =
      sel (band (isNil w.run) (Nat.beq (Nat.sub o2 w.o) 1))
        (K ⟨dropN (Nat.sub o2 w.o) w.tail, o2, [], w.k, hd (dropN (Nat.sub o2 w.o) w.tail) :: w.face, w.cuts,
          w.spr, w.edges⟩)
        (sel (band (isNil w.run)
            (nb s.adj (Nat.add (Nat.mul 16 (hd w.face)) (hd (dropN (Nat.sub o2 w.o) w.tail))))) bad
          (K ⟨dropN (Nat.sub o2 w.o) w.tail, o2, [], w.k, hd (dropN (Nat.sub o2 w.o) w.tail) :: w.face,
            mkF (app w.run (takeN (Nat.add (Nat.sub o2 w.o) 1) w.tail [])) :: w.cuts,
            Nat.add w.spr (spread (app w.run (takeN (Nat.add (Nat.sub o2 w.o) 1) w.tail []))),
            Nat.lor w.edges (edgeBits (hd w.face) (hd (dropN (Nat.sub o2 w.o) w.tail)))⟩)) := rfl
  rw [e, etl, getD_eq_hd_drop h2]
  have hx16 : ys.getD o2 0 < 16 := by
    rw [List.getD_eq_getElem _ _ h2]
    exact hys _ (List.getElem_mem h2)
  have ho2 : o2 ≠ 0 := by omega
  have hns : nstep s ys p o2 = pwStep ys p o2 (ys.getD o2 0) := by
    unfold nstep
    rw [if_neg ho2]
  have ecut : app w.run (takeN (Nat.add (Nat.sub o2 w.o) 1) w.tail []) = p.run ++ (ys.drop p.o).take (o2 - p.o + 1) := by
    rw [app_eq, takeN_eq, List.append_nil, hw.tail, hw.run, nadd, nsub, hw.o]
  cases hA : band (isNil w.run) (Nat.beq (Nat.sub o2 w.o) 1) with
  | true =>
    rw [sel_true]
    rw [band_eq, Bool.and_eq_true] at hA
    have hrun : p.run = [] := by rw [← hw.run]; exact (isNil_iff _).mp hA.1
    have hd1 : o2 = p.o + 1 := by
      have := (nbeq_iff _ _).mp hA.2
      rw [nsub, hw.o] at this
      omega
    have hst : pwStep ys p o2 (ys.getD o2 0) = ⟨o2, [], p.k, ys.getD o2 0 :: p.face, p.cuts⟩ := by
      unfold pwStep
      rw [if_neg ho2, if_pos ⟨hrun, hd1⟩]
    refine ⟨_, rfl, ?_⟩
    rw [hns, hst]
    refine ⟨by simp, rfl, rfl, hw.k, by simp [hw.face], hw.cuts, by simp, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with h | h
      · rw [h]; exact hx16
      · exact hw.f16 x h
    · intro a b ha hb h
      obtain ⟨e, he, h'⟩ := hw.edges a b ha hb h
      refine ⟨e, ?_, h'⟩
      obtain ⟨y, l, hyl⟩ := List.exists_cons_of_ne_nil hw.fne
      rw [hyl] at he ⊢
      rw [pathPairs_cons_cons]
      exact List.mem_cons_of_mem _ he
  | false =>
    rw [sel_false]
    have hnot : ¬ (p.run = [] ∧ o2 = p.o + 1) := by
      rintro ⟨hr, ho⟩
      have : band (isNil w.run) (Nat.beq (Nat.sub o2 w.o) 1) = true := by
        rw [band_eq, Bool.and_eq_true, isNil_iff, hw.run, nbeq_iff, nsub, hw.o]
        exact ⟨hr, by omega⟩
      rw [hA] at this
      exact Bool.noConfusion this
    cases hB : band (isNil w.run) (nb s.adj (Nat.add (Nat.mul 16 (hd w.face)) (ys.getD o2 0))) with
    | true =>
      exfalso
      rw [band_eq, Bool.and_eq_true] at hB
      have hrun : p.run = [] := by rw [← hw.run]; exact (isNil_iff _).mp hB.1
      have := hok ⟨hrun, fun h => hnot ⟨hrun, h⟩⟩
      rw [nadd, nmul, hw.face] at hB
      rw [this] at hB
      exact Bool.noConfusion hB.2
    | false =>
      rw [sel_false]
      have hst : pwStep ys p o2 (ys.getD o2 0) =
          ⟨o2, [], p.k, ys.getD o2 0 :: p.face, (p.run ++ (ys.drop p.o).take (o2 - p.o + 1)) :: p.cuts⟩ := by
        unfold pwStep
        rw [if_neg ho2, if_neg hnot]
      refine ⟨_, rfl, ?_⟩
      rw [hns, hst]
      refine ⟨by simp, rfl, rfl, hw.k, by simp [hw.face], by rw [ecut, hw.cuts]; rfl, by simp, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with h | h
        · rw [h]; exact hx16
        · exact hw.f16 x h
      · exact edges_step hx16 hw.fne hw.f16 hw.edges hw.face

/-- **The walk along the items.** -/
theorem walkItems_eq {α : Type} (s : PG) (ys : List ℕ) (desc : ℕ) (K : Walk → α) (bad : α)
    (hys : ∀ v ∈ ys, v < 16) :
    ∀ (its : List ℕ) (t : ℕ) (w : Walk) (p : PW ℕ),
      (∀ i, i < its.length → (desc >>> (4 * (t + i))) &&& 15 = its.getD i 0) →
      WRel ys w p → NValid s ys p its →
      ∃ w', walkItems s ys.length desc its.length t w K bad = K w' ∧ WRel ys w' (nfinal s ys p its) := by
  intro its
  induction its with
  | nil =>
    intro t w p _ hw hv
    have e : walkItems s ys.length desc 0 t w K bad = walkOld s w (Nat.sub ys.length 1) K bad := rfl
    rw [List.length_nil, e, nsub]
    exact walkOld_eq s ys w p _ K bad hw (by have := hv.1; omega) (by have := hv.1; omega) hys hv.2
  | cons it its ih =>
    intro t w p hd hw hv
    have e : walkItems s ys.length desc (its.length + 1) t w K bad =
        frc (Nat.land (Nat.shiftRight desc (Nat.mul 4 t)) 15) fun item =>
          sel (Nat.beq item 0)
            (walkNew s w (fun w' => walkItems s ys.length desc its.length (Nat.add t 1) w' K bad) bad)
            (walkOld s w item (fun w' => walkItems s ys.length desc its.length (Nat.add t 1) w' K bad) bad) := rfl
    rw [List.length_cons, e, frc_eq]
    have hitem : Nat.land (Nat.shiftRight desc (Nat.mul 4 t)) 15 = it := by
      have := hd 0 (by simp)
      rw [Nat.add_zero] at this
      exact this
    rw [hitem]
    have hd' : ∀ i, i < its.length → (desc >>> (4 * (Nat.add t 1 + i))) &&& 15 = its.getD i 0 := by
      intro i hi
      have := hd (i + 1) (by simp; omega)
      rw [show t + (i + 1) = Nat.add t 1 + i by rw [nadd]; ring] at this
      exact this
    obtain ⟨hv1, hv2⟩ := hv
    by_cases h0 : it = 0
    · subst h0
      rw [beq_true rfl, sel_true]
      rw [if_pos rfl] at hv1
      obtain ⟨w1, hw1, hrel1⟩ := walkNew_eq s ys w p _ bad hw hv1
      rw [hw1]
      exact ih (Nat.add t 1) w1 _ hd' hrel1 hv2
    · rw [beq_false h0, sel_false]
      rw [if_neg h0] at hv1
      obtain ⟨w1, hw1, hrel1⟩ := walkOld_eq s ys w p it _ bad hw hv1.1 (by omega) hys hv1.2.2
      rw [hw1]
      exact ih (Nat.add t 1) w1 _ hd' hrel1 hv2

/-- **What a valid candidate computes.** -/
theorem cand_eq (s : PG) (ys : List ℕ) (rest : List Face) (its : List ℕ) (hys : ∀ v ∈ ys, v < 16)
    (hne : ys ≠ []) (h16 : ∀ a ∈ its, a < 16) (hv : NValid s ys ⟨0, [], 0, [hd ys], []⟩ its) :
    ∃ w, cand s ys ys.length rest (its.length + 2) (encode its) =
        some (finish s ys rest (its.length + 2) w) ∧ WRel ys w (nfinal s ys ⟨0, [], 0, [hd ys], []⟩ its) := by
  have e : cand s ys ys.length rest (its.length + 2) (encode its) =
      walkItems s ys.length (encode its) (Nat.sub (its.length + 2) 2) 0 ⟨ys, 0, [], 0, [hd ys], [], 0, 0⟩
        (fun w => some (finish s ys rest (its.length + 2) w)) none := rfl
  rw [e, nsub, show its.length + 2 - 2 = its.length by omega]
  have hw0 : WRel ys ⟨ys, 0, [], 0, [hd ys], [], 0, 0⟩ ⟨0, [], 0, [hd ys], []⟩ := by
    refine ⟨by simp, rfl, rfl, rfl, rfl, rfl, by simp, ?_, ?_⟩
    · intro x hx
      rw [List.mem_singleton] at hx
      rw [hx]
      obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
      exact hys a List.mem_cons_self
    · intro a b _ _ h
      rw [nb_zero] at h
      exact Bool.noConfusion h
  obtain ⟨w, hw, hrel⟩ := walkItems_eq s ys (encode its) _ none hys its 0 _ _
    (fun i _ => by rw [Nat.zero_add]; exact digit_encode its h16 i) hw0 hv
  exact ⟨w, hw, hrel⟩

/-- The graph after a walk. -/
theorem finish_fields (s : PG) (ys : List ℕ) (rest : List Face) (n : ℕ) (w : Walk) :
    (finish s ys rest n w).nv = s.nv + w.k ∧ (finish s ys rest n w).fin = mkF w.face.reverse :: s.fin ∧
    (finish s ys rest n w).non = rest ++ w.cuts.reverse ∧ (finish s ys rest n w).adj = Nat.lor s.adj w.edges := by
  refine ⟨rfl, ?_, ?_, rfl⟩
  · show mkF (revApp w.face []) :: s.fin = _
    rw [revApp_eq, List.append_nil]
  · show appFaces rest (revFaces w.cuts []) = _
    rw [appFaces_eq, revFaces_eq, List.append_nil]

end Kepler.Complete
