import Kepler.Analytic.Final.S9Geo

/-!
# Section 9: realized cuts of the faces

* `AltOK σ F ps`: `ps` is one of the alternatives (Qa)–(Hb) of the face `F` (as listed by `alts`), and its
  condition holds for the lengths `D σ G i j = |σ G_i - σ G_j|` of the rotated face `G = rotl F r`.
* `PiecesOK σ F ps`: `ps` is the uncut face, or a realized alternative.
* `CutL σ a fs`: the list `fs` is obtained from the faces of `a`, in their order, by replacing each face by
  realized pieces.
* `altOK_exists`: every face with four, five or six nodes has a realized alternative (Section 9, "For every
  face one of these applies").
-/

namespace Kepler.S9

open Kepler.LP GGraph

/-- The distance of the nodes at the positions `i`, `j` of `G`. -/
noncomputable def D (σ : ℕ → R3) (G : List ℕ) (i j : ℕ) : ℝ := dist (σ (fnode G i)) (σ (fnode G j))

theorem D_comm (σ : ℕ → R3) (G : List ℕ) (i j : ℕ) : D σ G i j = D σ G j i := dist_comm _ _

theorem D_rotl (σ : ℕ → R3) {G : List ℕ} {r : ℕ} (hr : r < G.length) (i j : ℕ) :
    D σ (rotl G r) i j = D σ G (i + r) (j + r) := by
  unfold D; rw [fnode_rotl hr, fnode_rotl hr]

theorem D_mod (σ : ℕ → R3) (G : List ℕ) (i j : ℕ) : D σ G (i % G.length) (j % G.length) = D σ G i j := by
  unfold D; rw [fnode_mod, fnode_mod]

/-- The perimeter of a triangle. -/
noncomputable def perim (σ : ℕ → R3) (l : List ℕ) : ℝ := D σ l 0 1 + D σ l 1 2 + D σ l 2 0

/-- A face without the flags `big`, `small`. -/
def unflag (P : Face) : Face := ⟨P.nodes, P.kind, false, false⟩

theorem unflag_piece (ns : List ℕ) (k : FKind) : unflag (piece ns k) = piece ns k := rfl

/-! ## Realized alternatives -/

/-- **The realized alternatives of a face.** -/
def AltOK (σ : ℕ → R3) (F : List ℕ) (ps : List Face) : Prop :=
  (F.length = 4 ∧ ∃ r, r < 2 ∧ ps = quad1 .ff (rotl F r) ∧ D σ (rotl F r) 0 2 ≤ √8 ∧
      D σ (rotl F r) 0 2 ≤ D σ (rotl F r) 1 3) ∨
  (F.length = 4 ∧ ∃ r, r < 2 ∧ ps = quad1 .sf (rotl F r) ∧ √8 ≤ D σ (rotl F r) 0 2 ∧ D σ (rotl F r) 0 2 ≤ 3 ∧
      D σ (rotl F r) 0 2 ≤ D σ (rotl F r) 1 3) ∨
  (F.length = 4 ∧ ps = [piece F .diag3] ∧ 3 ≤ D σ F 0 2 ∧ 3 ≤ D σ F 1 3) ∨
  (F.length = 5 ∧ ps = [piece F .flatFree] ∧ ∀ i, i < 5 → √8 ≤ D σ F i (i + 2)) ∨
  (F.length = 5 ∧ ∃ r, r < 5 ∧ ps = pent1 (rotl F r) ∧ D σ (rotl F r) 0 2 ≤ √8 ∧ √8 ≤ D σ (rotl F r) 0 3 ∧
      √8 ≤ D σ (rotl F r) 2 4) ∨
  (F.length = 5 ∧ ∃ r, r < 5 ∧ ps = pent2 (rotl F r) ∧ D σ (rotl F r) 0 2 ≤ √8 ∧ D σ (rotl F r) 2 4 ≤ √8) ∨
  (F.length = 6 ∧ ps = [piece F .flatFree]) ∨
  (F.length = 6 ∧ ∃ r, r < 6 ∧ ps = hex1 (rotl F r) ∧ D σ (rotl F r) 0 2 ≤ √8)

/-- The pieces of one face: the face itself, or a realized alternative. -/
def PiecesOK (σ : ℕ → R3) (F : List ℕ) (ps : List Face) : Prop := ps = [piece F .std] ∨ AltOK σ F ps

/-- **The faces of a branch are realized pieces of the faces of `a`**, in the order of `a`. -/
inductive CutL (σ : ℕ → R3) : List (List ℕ) → List Face → Prop
  | nil : CutL σ [] []
  | cons {F : List ℕ} {ps : List Face} {a : List (List ℕ)} {fs : List Face} :
      PiecesOK σ F ps → CutL σ a fs → CutL σ (F :: a) (ps ++ fs)

/-! ## Lists of fixed length -/

theorem list4 {G : List ℕ} (h : G.length = 4) : ∃ g0 g1 g2 g3, G = [g0, g1, g2, g3] := by
  rcases G with _ | ⟨g0, _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, _ | ⟨g4, G⟩⟩⟩⟩⟩ <;> simp at h ⊢

theorem list5 {G : List ℕ} (h : G.length = 5) : ∃ g0 g1 g2 g3 g4, G = [g0, g1, g2, g3, g4] := by
  rcases G with _ | ⟨g0, _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, _ | ⟨g4, _ | ⟨g5, G⟩⟩⟩⟩⟩⟩ <;> simp at h ⊢

theorem list6 {G : List ℕ} (h : G.length = 6) : ∃ g0 g1 g2 g3 g4 g5, G = [g0, g1, g2, g3, g4, g5] := by
  rcases G with _ | ⟨g0, _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, _ | ⟨g4, _ | ⟨g5, _ | ⟨g6, G⟩⟩⟩⟩⟩⟩⟩ <;> simp at h ⊢

/-! ## The pieces of the alternatives: nodes, kinds, flags -/

/-- The pieces of an alternative are not faces of the kind `std`, and have no flags. -/
def Plain (ps : List Face) : Prop := ∀ P ∈ ps, P.kind.isStd = false ∧ unflag P = P

theorem quad1_plain {k : FKind} (hk : k.isStd = false) (G : List ℕ) : Plain (quad1 k G) := by
  intro P hP
  unfold quad1 at hP
  split at hP
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl <;> exact ⟨hk, rfl⟩
  · simp at hP

theorem pent1_plain (G : List ℕ) : Plain (pent1 G) := by
  intro P hP
  unfold pent1 at hP
  split at hP
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · simp at hP

theorem pent2_plain (G : List ℕ) : Plain (pent2 G) := by
  intro P hP
  unfold pent2 at hP
  split at hP
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · simp at hP

theorem hex1_plain (G : List ℕ) : Plain (hex1 G) := by
  intro P hP
  unfold hex1 at hP
  split at hP
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · simp at hP

theorem altOK_plain {σ : ℕ → R3} {F : List ℕ} {ps : List Face} (h : AltOK σ F ps) : Plain ps := by
  rcases h with ⟨-, r, -, rfl, -⟩ | ⟨-, r, -, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, r, -, rfl, -⟩ |
    ⟨-, r, -, rfl, -⟩ | ⟨-, rfl⟩ | ⟨-, r, -, rfl, -⟩
  · exact quad1_plain rfl _
  · exact quad1_plain rfl _
  · intro P hP; simp only [List.mem_singleton] at hP; subst hP; exact ⟨rfl, rfl⟩
  · intro P hP; simp only [List.mem_singleton] at hP; subst hP; exact ⟨rfl, rfl⟩
  · exact pent1_plain _
  · exact pent2_plain _
  · intro P hP; simp only [List.mem_singleton] at hP; subst hP; exact ⟨rfl, rfl⟩
  · exact hex1_plain _

/-- The nodes of the pieces of an alternative are the nodes of the face. -/
theorem quad1_nodes (k : FKind) {G : List ℕ} (h : G.length = 4) (i : ℕ) :
    (∃ P ∈ quad1 k G, i ∈ P.nodes) ↔ i ∈ G := by
  obtain ⟨g0, g1, g2, g3, rfl⟩ := list4 h
  simp only [quad1, piece, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  tauto

theorem pent1_nodes {G : List ℕ} (h : G.length = 5) (i : ℕ) : (∃ P ∈ pent1 G, i ∈ P.nodes) ↔ i ∈ G := by
  obtain ⟨g0, g1, g2, g3, g4, rfl⟩ := list5 h
  simp only [pent1, piece, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  tauto

theorem pent2_nodes {G : List ℕ} (h : G.length = 5) (i : ℕ) : (∃ P ∈ pent2 G, i ∈ P.nodes) ↔ i ∈ G := by
  obtain ⟨g0, g1, g2, g3, g4, rfl⟩ := list5 h
  simp only [pent2, piece, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  tauto

theorem hex1_nodes {G : List ℕ} (h : G.length = 6) (i : ℕ) : (∃ P ∈ hex1 G, i ∈ P.nodes) ↔ i ∈ G := by
  obtain ⟨g0, g1, g2, g3, g4, g5, rfl⟩ := list6 h
  simp only [hex1, piece, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  tauto

theorem piecesOK_nodes {σ : ℕ → R3} {F : List ℕ} {ps : List Face} (h : PiecesOK σ F ps) (i : ℕ) :
    (∃ P ∈ ps, i ∈ P.nodes) ↔ i ∈ F := by
  rcases h with rfl | h
  · simp [piece]
  rcases h with ⟨hl, r, hr, rfl, -⟩ | ⟨hl, r, hr, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨hl, r, hr, rfl, -⟩ |
    ⟨hl, r, hr, rfl, -⟩ | ⟨-, rfl⟩ | ⟨hl, r, hr, rfl, -⟩
  · rw [quad1_nodes _ (by rw [rotl_length F (by omega)]; exact hl), mem_rotl]
  · rw [quad1_nodes _ (by rw [rotl_length F (by omega)]; exact hl), mem_rotl]
  · simp [piece]
  · simp [piece]
  · rw [pent1_nodes (by rw [rotl_length F (by omega)]; exact hl), mem_rotl]
  · rw [pent2_nodes (by rw [rotl_length F (by omega)]; exact hl), mem_rotl]
  · simp [piece]
  · rw [hex1_nodes (by rw [rotl_length F (by omega)]; exact hl), mem_rotl]

/-! ## `CutL` -/

theorem CutL.append {σ : ℕ → R3} {a1 a2 : List (List ℕ)} {g1 g2 : List Face} (h1 : CutL σ a1 g1)
    (h2 : CutL σ a2 g2) : CutL σ (a1 ++ a2) (g1 ++ g2) := by
  induction h1 with
  | nil => simpa using h2
  | cons hp _ ih => rw [List.cons_append, List.append_assoc]; exact CutL.cons hp ih

theorem CutL.mem {σ : ℕ → R3} {a : List (List ℕ)} {gs : List Face} (h : CutL σ a gs) {P : Face} (hP : P ∈ gs) :
    ∃ F ∈ a, ∃ ps, PiecesOK σ F ps ∧ P ∈ ps := by
  induction h with
  | nil => simp at hP
  | @cons F ps a fs hp _ ih =>
    rcases List.mem_append.mp hP with h1 | h1
    · exact ⟨F, List.mem_cons_self, ps, hp, h1⟩
    · obtain ⟨F', hF', ps', h', h''⟩ := ih h1
      exact ⟨F', List.mem_cons_of_mem _ hF', ps', h', h''⟩

theorem CutL.nodes {σ : ℕ → R3} {a : List (List ℕ)} {gs : List Face} (h : CutL σ a gs) (i : ℕ) :
    (∃ P ∈ gs, i ∈ P.nodes) ↔ ∃ F ∈ a, i ∈ F := by
  induction h with
  | nil => simp
  | @cons F ps a fs hp _ ih =>
    have e : (∃ P ∈ ps ++ fs, i ∈ P.nodes) ↔ (∃ P ∈ ps, i ∈ P.nodes) ∨ (∃ P ∈ fs, i ∈ P.nodes) := by
      simp only [List.mem_append, or_and_right, exists_or]
    rw [e, ih, piecesOK_nodes hp]
    simp only [List.mem_cons, exists_eq_or_imp]

/-- A piece of the kind `std` is a face of `a`. -/
theorem CutL.std {σ : ℕ → R3} {a : List (List ℕ)} {gs : List Face} (h : CutL σ a gs) {P : Face} (hP : P ∈ gs)
    (hs : P.kind.isStd = true) : P.nodes ∈ a ∧ P = piece P.nodes .std := by
  obtain ⟨F, hF, ps, hps, hPps⟩ := h.mem hP
  rcases hps with rfl | halt
  · simp only [List.mem_singleton] at hPps
    subst hPps
    exact ⟨hF, rfl⟩
  · have := (altOK_plain halt P hPps).1
    rw [hs] at this
    exact absurd this (by simp)

theorem CutL.init (σ : ℕ → R3) (a : List (List ℕ)) : CutL σ a (a.map fun ns => piece ns .std) := by
  induction a with
  | nil => exact CutL.nil
  | cons F a ih =>
    show CutL σ (F :: a) ([piece F .std] ++ a.map fun ns => piece ns .std)
    exact CutL.cons (Or.inl rfl) ih


/-- The pieces have at least three nodes. -/
theorem quad1_len (k : FKind) {G : List ℕ} (h : G.length = 4) : ∀ P ∈ quad1 k G, P.nodes.length = 3 := by
  obtain ⟨g0, g1, g2, g3, rfl⟩ := list4 h
  intro P hP
  simp only [quad1, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl <;> rfl

theorem pent1_len {G : List ℕ} (h : G.length = 5) : ∀ P ∈ pent1 G, 3 ≤ P.nodes.length := by
  obtain ⟨g0, g1, g2, g3, g4, rfl⟩ := list5 h
  intro P hP
  simp only [pent1, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl <;> simp [piece]

theorem pent2_len {G : List ℕ} (h : G.length = 5) : ∀ P ∈ pent2 G, 3 ≤ P.nodes.length := by
  obtain ⟨g0, g1, g2, g3, g4, rfl⟩ := list5 h
  intro P hP
  simp only [pent2, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl <;> simp [piece]

theorem hex1_len {G : List ℕ} (h : G.length = 6) : ∀ P ∈ hex1 G, 3 ≤ P.nodes.length := by
  obtain ⟨g0, g1, g2, g3, g4, g5, rfl⟩ := list6 h
  intro P hP
  simp only [hex1, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl <;> simp [piece]

theorem piecesOK_len {σ : ℕ → R3} {F : List ℕ} {ps : List Face} (h : PiecesOK σ F ps) (hF : 3 ≤ F.length) :
    ∀ P ∈ ps, 3 ≤ P.nodes.length := by
  intro P hP
  rcases h with rfl | h
  · simp only [List.mem_singleton] at hP; subst hP; exact hF
  rcases h with ⟨hl, r, hr, rfl, -⟩ | ⟨hl, r, hr, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨hl, r, hr, rfl, -⟩ |
    ⟨hl, r, hr, rfl, -⟩ | ⟨-, rfl⟩ | ⟨hl, r, hr, rfl, -⟩
  · rw [quad1_len _ (by rw [rotl_length F (by omega)]; exact hl) P hP]
  · rw [quad1_len _ (by rw [rotl_length F (by omega)]; exact hl) P hP]
  · simp only [List.mem_singleton] at hP; subst hP; exact hF
  · simp only [List.mem_singleton] at hP; subst hP; exact hF
  · exact pent1_len (by rw [rotl_length F (by omega)]; exact hl) P hP
  · exact pent2_len (by rw [rotl_length F (by omega)]; exact hl) P hP
  · simp only [List.mem_singleton] at hP; subst hP; exact hF
  · exact hex1_len (by rw [rotl_length F (by omega)]; exact hl) P hP

theorem CutL.len {σ : ℕ → R3} {a : List (List ℕ)} {gs : List Face} (h : CutL σ a gs)
    (ha : ∀ F ∈ a, 3 ≤ F.length) : ∀ P ∈ gs, 3 ≤ P.nodes.length := by
  intro P hP
  obtain ⟨F, hF, ps, hps, hm⟩ := h.mem hP
  exact piecesOK_len hps (ha F hF) P hm

/-! ## `firstCut` -/

theorem firstCut_append_plain {ps : List Face} (hp : ∀ P ∈ ps, P.kind.isStd = false) (gs : List Face) :
    firstCut (ps ++ gs) = (firstCut gs).map (fun x => (ps ++ x.1, x.2.1, x.2.2)) := by
  induction ps with
  | nil => simp only [List.nil_append]; cases firstCut gs <;> rfl
  | cons P ps ih =>
    have hP := hp P List.mem_cons_self
    have ih' := ih (fun Q hQ => hp Q (List.mem_cons_of_mem _ hQ))
    show (match P.kind.isStd && Nat.blt 3 P.nodes.length with
      | true => some ([], P, ps ++ gs)
      | false => match firstCut (ps ++ gs) with
        | none => none
        | some (pre, g, suf) => some (P :: pre, g, suf)) = _
    rw [hP, Bool.false_and, ih']
    cases firstCut gs <;> rfl

theorem firstCut_spec {fs pre suf : List Face} {f : Face} (h : firstCut fs = some (pre, f, suf)) :
    fs = pre ++ f :: suf ∧ f.kind.isStd = true ∧ 3 < f.nodes.length := by
  induction fs generalizing pre with
  | nil => simp [firstCut] at h
  | cons g fs ih =>
    unfold firstCut at h
    cases hg : (g.kind.isStd && Nat.blt 3 g.nodes.length) with
    | true =>
      rw [hg] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, Nat.blt_eq] at hg
      exact ⟨rfl, hg.1, hg.2⟩
    | false =>
      rw [hg] at h
      cases hc : firstCut fs with
      | none => rw [hc] at h; simp at h
      | some x =>
        obtain ⟨pre', g', suf'⟩ := x
        rw [hc] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨e, h1, h2⟩ := ih hc
        exact ⟨by rw [e]; rfl, h1, h2⟩

theorem firstCut_map_unflag (fs : List Face) :
    firstCut (fs.map unflag) = (firstCut fs).map (fun x => (x.1.map unflag, unflag x.2.1, x.2.2.map unflag)) := by
  induction fs with
  | nil => rfl
  | cons g fs ih =>
    show (match (unflag g).kind.isStd && Nat.blt 3 (unflag g).nodes.length with
      | true => some ([], unflag g, fs.map unflag)
      | false => match firstCut (fs.map unflag) with
        | none => none
        | some (pre, g', suf) => some (unflag g :: pre, g', suf)) =
      (match g.kind.isStd && Nat.blt 3 g.nodes.length with
      | true => some ([], g, fs)
      | false => match firstCut fs with
        | none => none
        | some (pre, g', suf) => some (g :: pre, g', suf)).map _
    show (match g.kind.isStd && Nat.blt 3 g.nodes.length with
      | true => some ([], unflag g, fs.map unflag)
      | false => match firstCut (fs.map unflag) with
        | none => none
        | some (pre, g', suf) => some (unflag g :: pre, g', suf)) = _
    cases g.kind.isStd && Nat.blt 3 g.nodes.length with
    | true => rfl
    | false =>
      rw [ih]
      cases firstCut fs with
      | none => rfl
      | some x => rfl

/-- **The face that `firstCut` finds** is an uncut face of `a`; the faces before and after it are realized
pieces of the faces of `a` before and after it. -/
theorem CutL.first_cut {σ : ℕ → R3} {a : List (List ℕ)} {gs : List Face} (h : CutL σ a gs) {pre suf : List Face}
    {f : Face} (hf : firstCut gs = some (pre, f, suf)) :
    ∃ a1 a2, a = a1 ++ f.nodes :: a2 ∧ CutL σ a1 pre ∧ CutL σ a2 suf := by
  induction h generalizing pre with
  | nil => simp [Kepler.LP.firstCut] at hf
  | @cons F ps a fs hp hcut ih =>
    rcases hp with rfl | halt
    · -- the uncut face `F`
      have e : firstCut ([piece F .std] ++ fs) = (match (piece F .std).kind.isStd &&
          Nat.blt 3 (piece F .std).nodes.length with
          | true => some ([], piece F .std, fs)
          | false => match firstCut fs with
            | none => none
            | some (pre, g, suf) => some (piece F .std :: pre, g, suf)) := rfl
      rw [e] at hf
      cases hb : ((piece F .std).kind.isStd && Nat.blt 3 (piece F .std).nodes.length) with
      | true =>
        rw [hb] at hf
        simp only [Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl, rfl⟩ := hf
        exact ⟨[], a, rfl, CutL.nil, hcut⟩
      | false =>
        rw [hb] at hf
        cases hc : firstCut fs with
        | none => rw [hc] at hf; simp at hf
        | some x =>
          obtain ⟨pre', g', suf'⟩ := x
          rw [hc] at hf
          simp only [Option.some.injEq, Prod.mk.injEq] at hf
          obtain ⟨rfl, rfl, rfl⟩ := hf
          obtain ⟨a1, a2, e1, h1, h2⟩ := ih hc
          refine ⟨F :: a1, a2, by rw [e1]; rfl, ?_, h2⟩
          exact CutL.cons (Or.inl rfl) h1
    · -- an alternative: its pieces are not `std`
      have hpl := altOK_plain halt
      rw [firstCut_append_plain (fun P hP => (hpl P hP).1)] at hf
      cases hc : firstCut fs with
      | none => rw [hc] at hf; simp at hf
      | some x =>
        obtain ⟨pre', g', suf'⟩ := x
        rw [hc] at hf
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl, rfl⟩ := hf
        obtain ⟨a1, a2, e1, h1, h2⟩ := ih hc
        exact ⟨F :: a1, a2, by rw [e1]; rfl, CutL.cons (Or.inr halt) h1, h2⟩

/-! ## Every face has a realized alternative -/

theorem rotl_zero (F : List ℕ) : rotl F 0 = F := by simp [rotl]

theorem alts4 {F : List ℕ} (h : F.length = 4) :
    alts F = some [quad1 .ff (rotl F 0), quad1 .ff (rotl F 1), quad1 .sf (rotl F 0), quad1 .sf (rotl F 1),
      [piece F .diag3]] := by
  simp only [alts, h]

theorem alts5 {F : List ℕ} (h : F.length = 5) :
    alts F = some ([piece F .flatFree] :: ([0, 1, 2, 3, 4].map fun i => pent1 (rotl F i)) ++
      ([0, 1, 2, 3, 4].map fun i => pent2 (rotl F i))) := by
  simp only [alts, h]

theorem alts6 {F : List ℕ} (h : F.length = 6) :
    alts F = some ([piece F .flatFree] :: [0, 1, 2, 3, 4, 5].map fun i => hex1 (rotl F i)) := by
  simp only [alts, h]

/-- **Every face with four, five or six nodes has a realized alternative** (the text: "For every face one of
these applies"). -/
theorem altOK_exists (σ : ℕ → R3) {F : List ℕ} (h : F.length = 4 ∨ F.length = 5 ∨ F.length = 6) :
    ∃ as, alts F = some as ∧ ∃ ps ∈ as, AltOK σ F ps := by
  have s8 : (0 : ℝ) ≤ √8 := Real.sqrt_nonneg 8
  rcases h with h4 | h5 | h6
  · refine ⟨_, alts4 h4, ?_⟩
    have e1 : ∀ i j, D σ (rotl F 1) i j = D σ F (i + 1) (j + 1) := D_rotl σ (by omega)
    have e0 : ∀ i j, D σ (rotl F 0) i j = D σ F i j := fun i j => by rw [rotl_zero]
    have d40 : D σ F 2 4 = D σ F 2 0 := by
      rw [← D_mod σ F 2 4, h4]
    -- the shorter diagonal
    rcases le_total (D σ F 0 2) (D σ F 1 3) with hd | hd
    · rcases le_total (D σ F 0 2) √8 with h8 | h8
      · exact ⟨_, by simp, Or.inl ⟨h4, 0, by norm_num, rfl, by rw [e0]; exact h8, by rw [e0, e0]; exact hd⟩⟩
      · rcases le_total (D σ F 0 2) 3 with h3 | h3
        · exact ⟨_, by simp, Or.inr (Or.inl ⟨h4, 0, by norm_num, rfl, by rw [e0]; exact h8, by rw [e0]; exact h3,
            by rw [e0, e0]; exact hd⟩)⟩
        · exact ⟨_, by simp, Or.inr (Or.inr (Or.inl ⟨h4, rfl, h3, by linarith⟩))⟩
    · have g02 : D σ (rotl F 1) 0 2 = D σ F 1 3 := by rw [e1]
      have g13 : D σ (rotl F 1) 1 3 = D σ F 0 2 := by rw [e1, d40, D_comm]
      rcases le_total (D σ F 1 3) √8 with h8 | h8
      · exact ⟨_, by simp, Or.inl ⟨h4, 1, by norm_num, rfl, by rw [g02]; exact h8, by rw [g02, g13]; exact hd⟩⟩
      · rcases le_total (D σ F 1 3) 3 with h3 | h3
        · exact ⟨_, by simp, Or.inr (Or.inl ⟨h4, 1, by norm_num, rfl, by rw [g02]; exact h8, by rw [g02]; exact h3,
            by rw [g02, g13]; exact hd⟩)⟩
        · exact ⟨_, by simp, Or.inr (Or.inr (Or.inl ⟨h4, rfl, by linarith, h3⟩))⟩
  · refine ⟨_, alts5 h5, ?_⟩
    by_cases hall : ∀ i, i < 5 → √8 ≤ D σ F i (i + 2)
    · exact ⟨_, by simp, Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, rfl, hall⟩)))⟩
    push Not at hall
    obtain ⟨i, hi, hlt⟩ := hall
    have ei : ∀ p q, D σ (rotl F i) p q = D σ F (p + i) (q + i) := D_rotl σ (by omega)
    have g02 : D σ (rotl F i) 0 2 ≤ √8 := by rw [ei, zero_add, add_comm 2 i]; exact hlt.le
    by_cases hp1 : √8 ≤ D σ (rotl F i) 0 3 ∧ √8 ≤ D σ (rotl F i) 2 4
    · refine ⟨pent1 (rotl F i), ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, i, hi, rfl, g02, hp1.1, hp1.2⟩))))⟩
      interval_cases i <;> simp
    rw [not_and_or] at hp1
    push Not at hp1
    rcases hp1 with h03 | h24
    · -- the diagonal `G₃ G₀` shares the node `G₀` with `G₀ G₂`: (Pc) after rotating by `3`
      set r := (i + 3) % 5 with hr
      have hr5 : r < 5 := Nat.mod_lt _ (by norm_num)
      have er : ∀ p q, D σ (rotl F r) p q = D σ F (p + r) (q + r) := D_rotl σ (by omega)
      have k1 : D σ (rotl F r) 0 2 = D σ (rotl F i) 0 3 := by
        rw [er, ei, D_comm σ F (0 + i), ← D_mod σ F, ← D_mod σ F (3 + i), h5]
        congr 1 <;> omega
      have k2 : D σ (rotl F r) 2 4 = D σ (rotl F i) 0 2 := by
        rw [er, ei, ← D_mod σ F, ← D_mod σ F (0 + i), h5]
        congr 1 <;> omega
      refine ⟨pent2 (rotl F r), ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨h5, r, hr5, rfl, by rw [k1]; exact h03.le, by rw [k2]; exact g02⟩)))))⟩
      interval_cases r <;> simp
    · refine ⟨pent2 (rotl F i), ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨h5, i, hi, rfl, g02, h24.le⟩)))))⟩
      interval_cases i <;> simp
  · refine ⟨_, alts6 h6, ?_⟩
    by_cases hex : ∃ i, i < 6 ∧ D σ F i (i + 2) ≤ √8
    · obtain ⟨i, hi, hle⟩ := hex
      have ei : ∀ p q, D σ (rotl F i) p q = D σ F (p + i) (q + i) := D_rotl σ (by omega)
      refine ⟨hex1 (rotl F i), ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨h6, i, hi, rfl, by rw [ei, zero_add, add_comm 2 i]; exact hle⟩))))))⟩
      interval_cases i <;> simp
    · exact ⟨_, by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, rfl⟩))))))⟩

end Kepler.S9
