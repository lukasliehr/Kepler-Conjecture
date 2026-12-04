import Kepler.Tame.Lemmas

/-!
# (C2) Tame plane graphs: what a step of the generation does

* `chosen_spec`: the face that is filled is a nonfinal face of the graph, rotated; the other nonfinal faces are
  the rest.
* `cand_spec`: a valid candidate adds one final face `vs` of `n` vertices and replaces the face `ys` by the
  faces `cuts`. Every vertex of the new faces is a vertex of `ys` or a new vertex, and every vertex of `ys` lies
  on one of the new faces.
* `descOK`, `cands_ok`: the candidates of the tables are well formed (the old vertices of a candidate have
  increasing offsets below the last one); an evaluation.
-/

namespace Kepler.Tame

open Kepler.LP (frc sel band bor nb nth len BT frc_eq sel_true sel_false)

/-! ## The choice -/

theorem pickLen_spec {α : Type} (L : ℕ) (fs : List Face) (K : Face → List Face → α) (bad : α) :
    pickLen L fs K bad = bad ∨
      ∃ f rest, pickLen L fs K bad = K f rest ∧ fs.Perm (f :: rest) ∧ f.len = L := by
  induction fs generalizing K with
  | nil => exact Or.inl rfl
  | cons f fs ih =>
    have e : pickLen L (f :: fs) K bad =
        sel (Nat.beq f.len L) (K f fs) (pickLen L fs (fun g rest => K g (f :: rest)) bad) := rfl
    rw [e]
    cases h : Nat.beq f.len L with
    | true =>
      rw [sel_true]
      exact Or.inr ⟨f, fs, rfl, List.Perm.refl _, (nbeq_iff _ _).mp h⟩
    | false =>
      rw [sel_false]
      rcases ih (fun g rest => K g (f :: rest)) with h1 | ⟨g, rest, h1, h2, h3⟩
      · exact Or.inl h1
      · exact Or.inr ⟨g, f :: rest, h1, (List.Perm.cons f h2).trans (List.Perm.swap g f rest), h3⟩

theorem bestPos_spec {α : Type} (cnt : ℕ) (l : List ℕ) :
    ∀ (i bc bp : ℕ) (K : ℕ → α), ∃ p, bestPos cnt l i bc bp K = K p := by
  induction l with
  | nil => intro i bc bp K; exact ⟨bp, rfl⟩
  | cons x l ih =>
    intro i bc bp K
    have e : bestPos cnt (x :: l) i bc bp K =
        frc (Nat.add (Nat.land (Nat.shiftRight cnt (Nat.mul 16 x)) 65535) 1) fun c =>
          sel (Nat.blt bc c) (bestPos cnt l (Nat.add i 1) c i K) (bestPos cnt l (Nat.add i 1) bc bp K) := rfl
    rw [e, frc_eq]
    cases Nat.blt bc (Nat.add (Nat.land (Nat.shiftRight cnt (Nat.mul 16 x)) 65535) 1) with
    | true => rw [sel_true]; exact ih _ _ _ K
    | false => rw [sel_false]; exact ih _ _ _ K

/-- The face that is filled is a nonfinal face, rotated; the rest are the other nonfinal faces. -/
theorem chosen_spec {s : PG} {ch : Chosen} (h : chosen s = some ch) :
    ∃ f p, s.non.Perm (f :: ch.rest) ∧ ch.ys = rot f.vs p ∧ ch.L = f.len ∧
      ch.fmask = Nat.land f.code 65535 := by
  have h' : pickLen (minLen s.non) s.non
      (fun f rest => bestPos s.cnt f.vs 0 0 0 fun p =>
        some (⟨rot f.vs p, minLen s.non, rest, Nat.land f.code 65535⟩ : Chosen)) none = some ch := h
  rcases pickLen_spec (minLen s.non) s.non
      (fun f rest => bestPos s.cnt f.vs 0 0 0 fun p =>
        some (⟨rot f.vs p, minLen s.non, rest, Nat.land f.code 65535⟩ : Chosen)) none with h1 | ⟨f, rest, h1, h2, h3⟩
  · rw [h1] at h'
    exact absurd h' (by simp)
  · rw [h1] at h'
    obtain ⟨p, hp⟩ := bestPos_spec s.cnt f.vs 0 0 0
      (fun p => some (⟨rot f.vs p, minLen s.non, rest, Nat.land f.code 65535⟩ : Chosen))
    have h'' : some (⟨rot f.vs p, minLen s.non, rest, Nat.land f.code 65535⟩ : Chosen) = some ch := by
      rw [← hp]
      exact h'
    have e := Option.some.inj h''
    subst e
    exact ⟨f, p, h2, rfl, h3.symm, rfl⟩

theorem mem_rot (l : List ℕ) (p v : ℕ) : v ∈ rot l p ↔ v ∈ l := by
  rw [rot_eq, List.mem_append]
  constructor
  · rintro (h | h)
    · exact List.mem_of_mem_drop h
    · exact List.mem_of_mem_take h
  · intro h
    rw [← List.take_append_drop p l, List.mem_append] at h
    exact h.symm

theorem length_rot (l : List ℕ) (p : ℕ) : (rot l p).length = l.length := by
  rw [rot_eq, List.length_append, List.length_drop, List.length_take]
  omega

/-! ## The walk -/

/-- The invariant of the walk along the face `ys` of the graph `s`. -/
structure WInv (s : PG) (ys : List ℕ) (w : Walk) : Prop where
  tail : w.tail = ys.drop w.o
  olt : w.o < ys.length
  face : ∀ v ∈ w.face, v ∈ ys ∨ (s.nv ≤ v ∧ v < s.nv + w.k)
  cuts : ∀ f ∈ w.cuts, f.WF ∧ f.vs ≠ [] ∧ ∀ v ∈ f.vs, v ∈ ys ∨ (s.nv ≤ v ∧ v < s.nv + w.k)
  cover : ∀ v ∈ ys.take (w.o + 1), v ∈ w.face ∨ ∃ f ∈ w.cuts, v ∈ f.vs
  run : ∀ v ∈ w.run, s.nv ≤ v ∧ v < s.nv + w.k
  k15 : s.nv + w.k ≤ 15

theorem walkNew_spec {α : Type} (s : PG) (ys : List ℕ) (w : Walk) (K : Walk → α) (bad : α)
    (hw : WInv s ys w) :
    walkNew s w K bad = bad ∨
      ∃ w', walkNew s w K bad = K w' ∧ WInv s ys w' ∧ w'.o = w.o ∧ w'.face.length = w.face.length + 1 := by
  have e : walkNew s w K bad = sel (Nat.blt (Nat.add s.nv w.k) 15)
      (K ⟨w.tail, w.o, Nat.add s.nv w.k :: w.run, Nat.add w.k 1, Nat.add s.nv w.k :: w.face, w.cuts, w.spr,
        Nat.lor w.edges (edgeBits (hd w.face) (Nat.add s.nv w.k))⟩) bad := rfl
  rw [e]
  cases h : Nat.blt (Nat.add s.nv w.k) 15 with
  | false => rw [sel_false]; exact Or.inl rfl
  | true =>
    rw [sel_true]
    have hlt : s.nv + w.k < 15 := Nat.blt_eq.mp h
    refine Or.inr ⟨_, rfl, ?_, rfl, rfl⟩
    refine ⟨hw.tail, hw.olt, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with h0 | h0
      · right
        rw [h0]
        show s.nv ≤ s.nv + w.k ∧ s.nv + w.k < s.nv + (w.k + 1)
        omega
      · rcases hw.face v h0 with h1 | h1
        · exact Or.inl h1
        · right
          show s.nv ≤ v ∧ v < s.nv + (w.k + 1)
          omega
    · intro f hf
      obtain ⟨h1, hne, h2⟩ := hw.cuts f hf
      refine ⟨h1, hne, fun v hv => ?_⟩
      rcases h2 v hv with h3 | h3
      · exact Or.inl h3
      · right
        show s.nv ≤ v ∧ v < s.nv + (w.k + 1)
        omega
    · intro v hv
      rcases hw.cover v hv with h1 | h1
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · exact Or.inr h1
    · intro v hv
      rcases List.mem_cons.mp hv with h0 | h0
      · rw [h0]
        show s.nv ≤ s.nv + w.k ∧ s.nv + w.k < s.nv + (w.k + 1)
        omega
      · have := hw.run v h0
        show s.nv ≤ v ∧ v < s.nv + (w.k + 1)
        omega
    · show s.nv + (w.k + 1) ≤ 15
      omega

theorem headD_drop_mem (ys : List ℕ) (o : ℕ) (h : o < ys.length) : (ys.drop o).headD 0 ∈ ys := by
  rw [List.drop_eq_getElem_cons h]
  exact List.getElem_mem h

theorem hd_eq (l : List ℕ) : hd l = l.headD 0 := by
  cases l <;> rfl

theorem mem_take_succ_drop (ys : List ℕ) (o n v : ℕ) (h : o < ys.length)
    (hv : v ∈ (ys.drop (o + 1)).take n) : v ∈ (ys.drop o).take (n + 1) := by
  rw [List.drop_eq_getElem_cons h, List.take_succ_cons]
  exact List.mem_cons_of_mem _ hv

theorem walkOld_spec {α : Type} (s : PG) (ys : List ℕ) (w : Walk) (o2 : ℕ) (K : Walk → α) (bad : α)
    (hw : WInv s ys w) (hys : ∀ v ∈ ys, v < 16) (h1 : w.o < o2) (h2 : o2 < ys.length) :
    walkOld s w o2 K bad = bad ∨
      ∃ w', walkOld s w o2 K bad = K w' ∧ WInv s ys w' ∧ w'.o = o2 ∧ w'.face.length = w.face.length + 1 := by
  have etl : dropN (Nat.sub o2 w.o) w.tail = ys.drop o2 := by
    rw [dropN_eq, hw.tail, nsub, List.drop_drop]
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
  rw [e, etl, hd_eq]
  have hx : (ys.drop o2).headD 0 ∈ ys := headD_drop_mem ys o2 h2
  -- the part of the face that is passed
  have hsplit : ys.take (o2 + 1) = ys.take (w.o + 1) ++ (ys.drop (w.o + 1)).take (o2 - w.o) := by
    have e1 : o2 + 1 = (w.o + 1) + (o2 - w.o) := by omega
    rw [e1, List.take_add]
  cases hA : band (isNil w.run) (Nat.beq (Nat.sub o2 w.o) 1) with
  | true =>
    rw [sel_true]
    rw [band_eq, Bool.and_eq_true] at hA
    have hrun : w.run = [] := (isNil_iff _).mp hA.1
    have hd1 : o2 - w.o = 1 := (nbeq_iff _ _).mp hA.2
    refine Or.inr ⟨_, rfl, ?_, rfl, rfl⟩
    refine ⟨rfl, h2, ?_, hw.cuts, ?_, ?_, hw.k15⟩
    · intro v hv
      rcases List.mem_cons.mp hv with h0 | h0
      · exact Or.inl (h0 ▸ hx)
      · exact hw.face v h0
    · intro v hv
      change v ∈ ys.take (o2 + 1) at hv
      rw [hsplit, List.mem_append] at hv
      rcases hv with h0 | h0
      · rcases hw.cover v h0 with h3 | h3
        · exact Or.inl (List.mem_cons_of_mem _ h3)
        · exact Or.inr h3
      · left
        have e2 : w.o + 1 = o2 := by omega
        rw [hd1, e2, List.drop_eq_getElem_cons h2, List.take_succ_cons, List.take_zero] at h0
        rw [List.drop_eq_getElem_cons h2]
        rw [List.mem_singleton] at h0
        rw [h0]
        exact List.mem_cons_self
    · intro v hv
      exact absurd hv List.not_mem_nil
  | false =>
    rw [sel_false]
    cases hB : band (isNil w.run)
        (nb s.adj (Nat.add (Nat.mul 16 (hd w.face)) ((ys.drop o2).headD 0))) with
    | true => rw [sel_true]; exact Or.inl rfl
    | false =>
      rw [sel_false]
      refine Or.inr ⟨_, rfl, ?_, rfl, rfl⟩
      have ecut : app w.run (takeN (Nat.add (Nat.sub o2 w.o) 1) w.tail []) =
          w.run ++ (ys.drop w.o).take (o2 - w.o + 1) := by
        rw [app_eq, takeN_eq, List.append_nil, hw.tail]
        rfl
      rw [ecut]
      refine ⟨rfl, h2, ?_, ?_, ?_, ?_, hw.k15⟩
      · intro v hv
        rcases List.mem_cons.mp hv with h0 | h0
        · exact Or.inl (h0 ▸ hx)
        · exact hw.face v h0
      · intro f hf
        rcases List.mem_cons.mp hf with h0 | h0
        · rw [h0]
          have hvs : ∀ v ∈ w.run ++ (ys.drop w.o).take (o2 - w.o + 1),
              v ∈ ys ∨ (s.nv ≤ v ∧ v < s.nv + w.k) := by
            intro v hv
            rcases List.mem_append.mp hv with h3 | h3
            · exact Or.inr (hw.run v h3)
            · exact Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h3))
          refine ⟨mkF_WF _ fun v hv => ?_, ?_, hvs⟩
          · rcases hvs v hv with h3 | h3
            · exact hys v h3
            · have := hw.k15
              omega
          · intro hnil
            have hl := congrArg List.length hnil
            have ho := hw.olt
            rw [mkF_eq] at hl
            simp only [List.length_append, List.length_take, List.length_drop, List.length_nil] at hl
            omega
        · exact hw.cuts f h0
      · intro v hv
        change v ∈ ys.take (o2 + 1) at hv
        rw [hsplit, List.mem_append] at hv
        rcases hv with h0 | h0
        · rcases hw.cover v h0 with h3 | h3
          · exact Or.inl (List.mem_cons_of_mem _ h3)
          · obtain ⟨f, hf, hvf⟩ := h3
            exact Or.inr ⟨f, List.mem_cons_of_mem _ hf, hvf⟩
        · right
          refine ⟨_, List.mem_cons_self, ?_⟩
          show v ∈ w.run ++ (ys.drop w.o).take (o2 - w.o + 1)
          exact List.mem_append.mpr (Or.inr (mem_take_succ_drop ys w.o (o2 - w.o) v hw.olt h0))
      · intro v hv
        exact absurd hv List.not_mem_nil

/-- The items of a candidate are well formed: an old vertex has an offset above the last one and below
`L - 1`. -/
def descOK (L desc : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, o => decide (o + 1 < L)
  | m + 1, t, o =>
    if (desc >>> (4 * t)) &&& 15 = 0 then descOK L desc m (t + 1) o
    else decide (o < (desc >>> (4 * t)) &&& 15 ∧ ((desc >>> (4 * t)) &&& 15) + 1 < L) &&
      descOK L desc m (t + 1) ((desc >>> (4 * t)) &&& 15)

theorem walkItems_spec {α : Type} (s : PG) (ys : List ℕ) (desc : ℕ) (hys : ∀ v ∈ ys, v < 16) :
    ∀ (m t : ℕ) (w : Walk) (K : Walk → α) (bad : α), WInv s ys w →
      descOK ys.length desc m t w.o = true →
      walkItems s ys.length desc m t w K bad = bad ∨
        ∃ w', walkItems s ys.length desc m t w K bad = K w' ∧ WInv s ys w' ∧ w'.o + 1 = ys.length ∧
          w'.face.length = w.face.length + m + 1 := by
  intro m
  induction m with
  | zero =>
    intro t w K bad hw hdo
    have e : walkItems s ys.length desc 0 t w K bad = walkOld s w (Nat.sub ys.length 1) K bad := rfl
    have hd' : w.o + 1 < ys.length := by
      have : descOK ys.length desc 0 t w.o = decide (w.o + 1 < ys.length) := rfl
      rw [this] at hdo
      exact of_decide_eq_true hdo
    rw [e]
    rcases walkOld_spec s ys w (Nat.sub ys.length 1) K bad hw hys (by rw [nsub]; omega) (by rw [nsub]; omega)
      with h1 | ⟨w', h1, h2, h3, h4⟩
    · exact Or.inl h1
    · refine Or.inr ⟨w', h1, h2, ?_, by omega⟩
      rw [h3, nsub]
      omega
  | succ m ih =>
    intro t w K bad hw hdo
    have e : walkItems s ys.length desc (m + 1) t w K bad =
        frc (Nat.land (Nat.shiftRight desc (Nat.mul 4 t)) 15) fun item =>
          sel (Nat.beq item 0)
            (walkNew s w (fun w' => walkItems s ys.length desc m (Nat.add t 1) w' K bad) bad)
            (walkOld s w item (fun w' => walkItems s ys.length desc m (Nat.add t 1) w' K bad) bad) := rfl
    rw [e, frc_eq]
    have eitem : Nat.land (Nat.shiftRight desc (Nat.mul 4 t)) 15 = (desc >>> (4 * t)) &&& 15 := rfl
    rw [eitem]
    have hdd : descOK ys.length desc (m + 1) t w.o =
        (if (desc >>> (4 * t)) &&& 15 = 0 then descOK ys.length desc m (t + 1) w.o
          else decide (w.o < (desc >>> (4 * t)) &&& 15 ∧ ((desc >>> (4 * t)) &&& 15) + 1 < ys.length) &&
            descOK ys.length desc m (t + 1) ((desc >>> (4 * t)) &&& 15)) := rfl
    rw [hdd] at hdo
    generalize (desc >>> (4 * t)) &&& 15 = item at hdo ⊢
    by_cases hi : item = 0
    · rw [if_pos hi] at hdo
      have hb : Nat.beq item 0 = true := (nbeq_iff _ _).mpr hi
      rw [hb, sel_true]
      rcases walkNew_spec s ys w (fun w' => walkItems s ys.length desc m (Nat.add t 1) w' K bad) bad hw
        with h1 | ⟨w1, h1, h2, h3, h4⟩
      · exact Or.inl h1
      · rw [h1]
        rcases ih (Nat.add t 1) w1 K bad h2 (by rw [h3]; exact hdo) with h5 | ⟨w', h5, h6, h7, h8⟩
        · exact Or.inl h5
        · exact Or.inr ⟨w', h5, h6, h7, by omega⟩
    · rw [if_neg hi, Bool.and_eq_true] at hdo
      have hb : Nat.beq item 0 = false := by
        cases hbb : Nat.beq item 0 with
        | false => rfl
        | true => exact absurd ((nbeq_iff _ _).mp hbb) hi
      rw [hb, sel_false]
      have hit := of_decide_eq_true hdo.1
      rcases walkOld_spec s ys w item (fun w' => walkItems s ys.length desc m (Nat.add t 1) w' K bad) bad hw hys
        hit.1 (by omega) with h1 | ⟨w1, h1, h2, h3, h4⟩
      · exact Or.inl h1
      · rw [h1]
        rcases ih (Nat.add t 1) w1 K bad h2 (by rw [h3]; exact hdo.2) with h5 | ⟨w', h5, h6, h7, h8⟩
        · exact Or.inl h5
        · exact Or.inr ⟨w', h5, h6, h7, by omega⟩

/-- **A valid candidate**: one new final face `vs` of `n` vertices; the face `ys` is replaced by the faces
`cuts`; the vertices of the new faces are vertices of `ys` or new, and every vertex of `ys` lies on a new
face. -/
theorem cand_spec {s c : PG} {ys : List ℕ} {rest : List Face} {n desc : ℕ}
    (h : cand s ys ys.length rest n desc = some c) (hys : ∀ v ∈ ys, v < 16) (hne : ys ≠ [])
    (hnv : s.nv ≤ 15) (hdesc : descOK ys.length desc (n - 2) 0 0 = true) (hn : 2 ≤ n) :
    ∃ vs cuts, c.fin = mkF vs :: s.fin ∧ c.non = rest ++ cuts ∧ vs.length = n ∧ s.nv ≤ c.nv ∧ c.nv ≤ 15 ∧
      c.base = s.base + dW n ∧
      (∀ v ∈ vs, v ∈ ys ∨ (s.nv ≤ v ∧ v < c.nv)) ∧
      (∀ f ∈ cuts, f.WF ∧ f.vs ≠ [] ∧ ∀ v ∈ f.vs, v ∈ ys ∨ (s.nv ≤ v ∧ v < c.nv)) ∧
      (∀ v ∈ ys, v ∈ vs ∨ ∃ f ∈ cuts, v ∈ f.vs) := by
  obtain ⟨a, tl, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hw0 : WInv s (a :: tl) ⟨a :: tl, 0, [], 0, [hd (a :: tl)], [], 0, 0⟩ := by
    refine ⟨rfl, by simp, ?_, ?_, ?_, ?_, by simpa using hnv⟩
    · intro v hv
      rw [List.mem_singleton] at hv
      rw [hv]
      exact Or.inl List.mem_cons_self
    · intro f hf
      exact absurd hf List.not_mem_nil
    · intro v hv
      left
      simpa [hd_cons] using hv
    · intro v hv
      exact absurd hv List.not_mem_nil
  have e : cand s (a :: tl) (a :: tl).length rest n desc =
      walkItems s (a :: tl).length desc (Nat.sub n 2) 0 ⟨a :: tl, 0, [], 0, [hd (a :: tl)], [], 0, 0⟩
        (fun w => some (finish s (a :: tl) rest n w)) none := rfl
  rw [e] at h
  rcases walkItems_spec s (a :: tl) desc hys (Nat.sub n 2) 0 _ (fun w => some (finish s (a :: tl) rest n w)) none
    hw0 hdesc with h1 | ⟨w, h1, h2, h3, h4⟩
  · rw [h1] at h
    exact absurd h (by simp)
  · rw [h1] at h
    have hc : finish s (a :: tl) rest n w = c := Option.some.inj h
    have hfin : finish s (a :: tl) rest n w =
        ⟨Nat.add s.nv w.k, mkF (revApp w.face []) :: s.fin, appFaces rest (revFaces w.cuts []),
          Nat.lor s.adj w.edges,
          Nat.add (Nat.sub s.cnt (spread (a :: tl))) (Nat.add (spread (revApp w.face [])) w.spr),
          Nat.add s.base (dW n)⟩ := rfl
    rw [hfin] at hc
    subst hc
    have hfull : (a :: tl).take (w.o + 1) = a :: tl := by
      rw [h3]
      exact List.take_length
    refine ⟨w.face.reverse, w.cuts.reverse, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · show mkF (revApp w.face []) :: s.fin = _
      rw [revApp_eq, List.append_nil]
    · show appFaces rest (revFaces w.cuts []) = _
      rw [appFaces_eq, revFaces_eq, List.append_nil]
    · rw [List.length_reverse, h4]
      show 1 + Nat.sub n 2 + 1 = n
      rw [nsub]
      omega
    · show s.nv ≤ s.nv + w.k
      omega
    · exact h2.k15
    · intro v hv
      exact h2.face v (List.mem_reverse.mp hv)
    · intro f hf
      exact h2.cuts f (List.mem_reverse.mp hf)
    · intro v hv
      rw [← hfull] at hv
      rcases h2.cover v hv with h5 | ⟨f, hf, hvf⟩
      · exact Or.inl (List.mem_reverse.mpr h5)
      · exact Or.inr ⟨f, List.mem_reverse.mpr hf, hvf⟩

/-! ## The tables of candidates -/

theorem cands_nil (L n : ℕ) (h : ¬ (3 ≤ L ∧ L ≤ 15 ∧ 3 ≤ n ∧ n ≤ 6)) : cands L n = [] := by
  have e : cands L n = sel (band (Nat.ble 3 L) (band (Nat.ble L 15) (band (Nat.ble 3 n) (Nat.ble n 6))))
      (candsTab.get (Nat.add (Nat.mul 8 L) n)) [] := rfl
  rw [e]
  cases hb : band (Nat.ble 3 L) (band (Nat.ble L 15) (band (Nat.ble 3 n) (Nat.ble n 6))) with
  | false => rfl
  | true =>
    exfalso
    apply h
    simp only [band_eq, Bool.and_eq_true, Nat.ble_eq] at hb
    exact hb

set_option maxRecDepth 100000 in
/-- **The candidates of the tables are well formed.** -/
theorem cands_ok (L n : ℕ) : ∀ desc ∈ cands L n, descOK L desc (n - 2) 0 0 = true := by
  by_cases h : 3 ≤ L ∧ L ≤ 15 ∧ 3 ≤ n ∧ n ≤ 6
  · obtain ⟨h1, h2, h3, h4⟩ := h
    interval_cases L <;> interval_cases n <;> decide +kernel
  · rw [cands_nil L n h]
    intro desc hd
    exact absurd hd List.not_mem_nil

end Kepler.Tame
