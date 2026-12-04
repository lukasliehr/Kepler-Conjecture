import Kepler.Analytic.Final.S9Cut

/-!
# Section 9: the realization predicate of a branch

`RB σ a n br`: the packing realizes the branch `br`.

* `cut`: the faces of `br` (without their flags) are realized pieces of the faces of `a` (`CutL`);
* `big`, `small`: the flags of the triangles of the graph hold (perimeter `≥ 6.25`, resp. `≤ 6.25`);
* `lo`, `hi`, `mid`, `top`: the classes of the nodes hold (`|σ v| ≤ 2.18`, `≥ 2.18`, `≤ 2.36`, `≥ 2.36`), the
  classes `mid`, `top` refine `hi`, and no node is in `mid` and in `top`;
* `short`, `long`: the classes of the edges hold (`≤ 2.25`, `≥ 2.25`), no edge is in both, and no edge of a small
  triangle is long.

The last conditions are not consequences of the geometry (a length may be exactly `2.25`); they are kept along
the tree by the choice of the branch at each split, and they are what the deductions of `propagate` need.

* `rb_init`: the packing realizes the branch without data of `a`;
* `rb_prop`: the deductions keep `RB` (and do not find a contradiction);
* `rb_split`: one of the branches of every split that applies is realized.
-/

namespace Kepler.S9

open Kepler.LP GGraph

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

/-- **The packing realizes the branch `br`.** -/
structure RB (σ : ℕ → R3) (a : List (List ℕ)) (n : ℕ) (br : Branch) : Prop where
  cut : CutL σ a (br.faces.map unflag)
  big : ∀ P ∈ br.faces, P.big = true → P.kind = .std ∧ P.nodes.length = 3 ∧ 6.25 ≤ perim σ P.nodes
  small : ∀ P ∈ br.faces, P.small = true → P.kind = .std ∧ P.nodes.length = 3 ∧ perim σ P.nodes ≤ 6.25
  lo : ∀ v, nb br.lo v = true → v < n ∧ ‖σ v‖ ≤ 2.18
  hi : ∀ v, nb br.hi v = true → v < n ∧ 2.18 ≤ ‖σ v‖
  mid : ∀ v, nb br.mid v = true → nb br.hi v = true ∧ ‖σ v‖ ≤ 2.36
  top : ∀ v, nb br.top v = true → nb br.hi v = true ∧ 2.36 ≤ ‖σ v‖
  midtop : ∀ v, nb br.mid v = true → nb br.top v = false
  short : ∀ x y, x < n → y < n → nb br.short (ecode x y) = true → dist (σ x) (σ y) ≤ 2.25
  long : ∀ x y, x < n → y < n → nb br.long (ecode x y) = true → 2.25 ≤ dist (σ x) (σ y)
  sl : ∀ c, nb br.short c = true → nb br.long c = false
  sml : ∀ c, nb (smallEdges br.faces) c = true → nb br.long c = false

/-! ## Faces of a realized branch -/

theorem mem_map_unflag {fs : List Face} {P : Face} (h : P ∈ fs) : unflag P ∈ fs.map unflag :=
  List.mem_map_of_mem h

theorem RB.node_lt (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br) {P : Face}
    (hP : P ∈ br.faces) {v : ℕ} (hv : v ∈ P.nodes) : v < n := by
  have := (h.cut.nodes v).mp ⟨unflag P, mem_map_unflag hP, hv⟩
  exact (RealizesF.node_iff hR hC v).mp this

theorem RB.std_face {br : Branch} (h : RB σ a n br) {P : Face} (hP : P ∈ br.faces) (hs : P.kind.isStd = true) :
    P.nodes ∈ a := (h.cut.std (mem_map_unflag hP) hs).1

theorem RB.nodeMask_iff (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br) (i : ℕ) :
    nb (nodeMask br.faces) i = true ↔ i < n := by
  rw [nb_nodeMask, ← RealizesF.node_iff hR hC, ← h.cut.nodes i]
  simp only [List.mem_map, exists_exists_and_eq_and]
  rfl

/-! ## Triangles -/

theorem D_tri (σ : ℕ → R3) {l : List ℕ} (hl : l.length = 3) (t : ℕ) :
    D σ l t (t + 1) = D σ l 0 1 ∨ D σ l t (t + 1) = D σ l 1 2 ∨ D σ l t (t + 1) = D σ l 2 0 := by
  rw [← D_mod σ l t (t + 1), hl]
  have : t % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases h : t % 3
  · left; rw [show (t + 1) % 3 = 1 by omega]
  · right; left; rw [show (t + 1) % 3 = 2 by omega]
  · right; right; rw [show (t + 1) % 3 = 0 by omega]

/-- The edges of a triangle of `a` are at least `2`. -/
theorem tri_edge_ge (hR : Realizes W a n σ) (hC : Contravening W) {F : List ℕ} (hF : F ∈ a) (t : ℕ) :
    2 ≤ D σ F t (t + 1) := by
  have hk := RealizesF.three hR hF
  unfold D
  apply RealizesF.sep hR hC (RealizesF.fnode_lt' hR hF t) (RealizesF.fnode_lt' hR hF (t + 1))
  intro e
  rw [← fnode_mod F t, ← fnode_mod F (t + 1)] at e
  have := RealizesF.fnode_inj hR hC hF (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) e
  rw [Nat.add_mod] at this
  have h1 : 1 % F.length = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1] at this
  have h2 : t % F.length < F.length := Nat.mod_lt _ (by omega)
  rcases (show t % F.length + 1 < F.length ∨ t % F.length + 1 = F.length by omega) with h3 | h3
  · rw [Nat.mod_eq_of_lt h3] at this; omega
  · rw [h3, Nat.mod_self] at this; omega

/-- An edge of a small triangle is at most `2.25`. -/
theorem small_edge (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br) {P : Face}
    (hP : P ∈ br.faces) (hs : P.small = true) (t : ℕ) : D σ P.nodes t (t + 1) ≤ 2.25 := by
  obtain ⟨hk, hl, hper⟩ := h.small P hP hs
  have hF := h.std_face hP (by rw [hk]; rfl)
  have e0 := tri_edge_ge hR hC hF 0
  have e1 := tri_edge_ge hR hC hF 1
  have e2 := tri_edge_ge hR hC hF 2
  have e20 : D σ P.nodes 2 (2 + 1) = D σ P.nodes 2 0 := by rw [← D_mod σ P.nodes 2 3, hl]
  rw [e20] at e2
  unfold perim at hper
  rcases D_tri σ hl t with e | e | e <;> rw [e] <;> norm_num at e0 e1 e2 ⊢ <;> linarith

/-- A triangle with a long edge has perimeter at least `6.25`. -/
theorem long_perim (hR : Realizes W a n σ) (hC : Contravening W) {F : List ℕ} (hF : F ∈ a) (hl : F.length = 3)
    {t : ℕ} (ht : 2.25 ≤ D σ F t (t + 1)) : 6.25 ≤ perim σ F := by
  have e0 := tri_edge_ge hR hC hF 0
  have e1 := tri_edge_ge hR hC hF 1
  have e2 := tri_edge_ge hR hC hF 2
  have e20 : D σ F 2 (2 + 1) = D σ F 2 0 := by rw [← D_mod σ F 2 3, hl]
  rw [e20] at e2
  unfold perim
  rcases D_tri σ hl t with e | e | e <;> rw [e] at ht <;> norm_num at e0 e1 e2 ⊢ <;> linarith

theorem RB.len (hR : Realizes W a n σ) {br : Branch} (h : RB σ a n br) {P : Face} (hP : P ∈ br.faces) :
    3 ≤ P.nodes.length :=
  h.cut.len (fun F hF => RealizesF.three hR hF) (unflag P) (mem_map_unflag hP)

theorem RB.ne_nil (hR : Realizes W a n σ) {br : Branch} (h : RB σ a n br) {P : Face} (hP : P ∈ br.faces) :
    P.nodes ≠ [] := by
  intro e; have := h.len hR hP; rw [e] at this; simp at this

/-- The code of an edge of a face of a realized branch determines its length. -/
theorem edge_code (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br) {P : Face}
    (hP : P ∈ br.faces) {t x y : ℕ} (hx : x < n) (hy : y < n)
    (hc : ecode x y = ecode (fnode P.nodes t) (fnode P.nodes (t + 1))) :
    dist (σ x) (σ y) = D σ P.nodes t (t + 1) := by
  have hn := RealizesF.n_le hR hC
  have hne := h.ne_nil hR hP
  have h1 := h.node_lt hR hC hP (fnode_mem hne t)
  have h2 := h.node_lt hR hC hP (fnode_mem hne (t + 1))
  rcases ecode_inj (by omega) (by omega) (by omega) (by omega) hc with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · unfold D; rw [e1, e2]
  · unfold D; rw [e1, e2, dist_comm]

/-! ## `markBig`, `setAt`, `std3At` -/

theorem markBig_cons (long : ℕ) (f : Face) (fs : List Face) :
    markBig long (f :: fs) = sel (band (isStd3 f) (Nat.blt 0 (Nat.land (edgeMask f.nodes) long)))
      ⟨f.nodes, f.kind, true, f.small⟩ f :: markBig long fs := rfl

theorem markBig_map_unflag (long : ℕ) (fs : List Face) : (markBig long fs).map unflag = fs.map unflag := by
  induction fs with
  | nil => rfl
  | cons f fs ih => rw [markBig_cons, List.map_cons, List.map_cons, ih, sel_eq]; split_ifs <;> rfl

theorem mem_markBig {long : ℕ} {fs : List Face} {P : Face} (h : P ∈ markBig long fs) :
    P ∈ fs ∨ ∃ f ∈ fs, isStd3 f = true ∧ (∃ c, nb (edgeMask f.nodes) c = true ∧ nb long c = true) ∧
      P = ⟨f.nodes, f.kind, true, f.small⟩ := by
  induction fs with
  | nil => simp [markBig] at h
  | cons f fs ih =>
    rw [markBig_cons, List.mem_cons, sel_eq] at h
    rcases h with h | h
    · split_ifs at h with hc
      · rw [band_eq, Bool.and_eq_true] at hc
        exact Or.inr ⟨f, List.mem_cons_self, hc.1, land_pos_iff.mp hc.2, h⟩
      · exact Or.inl (h ▸ List.mem_cons_self)
    · rcases ih h with h1 | ⟨g, hg, h2⟩
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg, h2⟩

theorem smallEdges_markBig (long : ℕ) (fs : List Face) : smallEdges (markBig long fs) = smallEdges fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [markBig_cons]
    cases hc : band (isStd3 f) (Nat.blt 0 (Nat.land (edgeMask f.nodes) long))
    · show Nat.lor (sel (band (isStd3 f) f.small) (edgeMask f.nodes) 0) (smallEdges (markBig long fs)) = _
      rw [ih]; rfl
    · show Nat.lor (sel (band (isStd3 ⟨f.nodes, f.kind, true, f.small⟩) f.small) (edgeMask f.nodes) 0)
        (smallEdges (markBig long fs)) = _
      rw [ih]; rfl

theorem setAt_map_unflag (g : Face → Face) (hg : ∀ f, unflag (g f) = unflag f) :
    ∀ (fs : List Face) (j : ℕ), (setAt g fs j).map unflag = fs.map unflag
  | [], _ => rfl
  | f :: fs, 0 => by simp only [setAt, List.map_cons, hg]
  | f :: fs, j + 1 => by simp only [setAt, List.map_cons, setAt_map_unflag g hg fs j]

theorem mem_setAt {g : Face → Face} : ∀ {fs : List Face} {j : ℕ} {P : Face}, P ∈ setAt g fs j →
    P ∈ fs ∨ ∃ f, fs[j]? = some f ∧ P = g f
  | [], _, _, h => by simp [setAt] at h
  | f :: fs, 0, P, h => by
    simp only [setAt, List.mem_cons] at h
    rcases h with h | h
    · exact Or.inr ⟨f, rfl, h⟩
    · exact Or.inl (List.mem_cons_of_mem _ h)
  | f :: fs, j + 1, P, h => by
    simp only [setAt, List.mem_cons] at h
    rcases h with h | h
    · exact Or.inl (h ▸ List.mem_cons_self)
    · rcases mem_setAt h with h1 | h1
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · exact Or.inr h1

theorem std3At_spec : ∀ {fs : List Face} {j : ℕ}, std3At fs j = true → ∃ f, fs[j]? = some f ∧ isStd3 f = true
  | [], _, h => by simp [std3At] at h
  | f :: fs, 0, h => ⟨f, rfl, h⟩
  | f :: fs, j + 1, h => std3At_spec (fs := fs) (j := j) h

theorem isStd3_spec {f : Face} (h : isStd3 f = true) : f.kind = .std ∧ f.nodes.length = 3 := by
  rw [isStd3_eq, Bool.and_eq_true, decide_eq_true_iff] at h
  refine ⟨?_, h.2⟩
  cases hk : f.kind <;> rw [hk] at h <;> first | rfl | exact absurd h.1 (by simp [FKind.isStd])

/-! ## The branch without data -/

/-- **The packing realizes the branch without data.** -/
theorem rb_init (a : List (List ℕ)) : RB σ a n (init a) where
  cut := by
    show CutL σ a ((a.map fun ns => piece ns .std).map unflag)
    rw [List.map_map]
    exact CutL.init σ a
  big := by
    intro P hP hb
    simp only [init, List.mem_map] at hP
    obtain ⟨F, -, rfl⟩ := hP
    simp [piece] at hb
  small := by
    intro P hP hb
    simp only [init, List.mem_map] at hP
    obtain ⟨F, -, rfl⟩ := hP
    simp [piece] at hb
  lo := by intro v h; rw [show (init a).lo = 0 from rfl, nb_zero] at h; exact absurd h (by simp)
  hi := by intro v h; rw [show (init a).hi = 0 from rfl, nb_zero] at h; exact absurd h (by simp)
  mid := by intro v h; rw [show (init a).mid = 0 from rfl, nb_zero] at h; exact absurd h (by simp)
  top := by intro v h; rw [show (init a).top = 0 from rfl, nb_zero] at h; exact absurd h (by simp)
  midtop := by intro v h; rw [show (init a).mid = 0 from rfl, nb_zero] at h; exact absurd h (by simp)
  short := by intro x y _ _ h; rw [show (init a).short = 0 from rfl, nb_zero] at h; exact absurd h (by simp)
  long := by intro x y _ _ h; rw [show (init a).long = 0 from rfl, nb_zero] at h; exact absurd h (by simp)
  sl := by intro c h; rw [show (init a).short = 0 from rfl, nb_zero] at h; exact absurd h (by simp)
  sml := by
    intro c h
    rw [nb_smallEdges] at h
    obtain ⟨P, hP, -, hs, -⟩ := h
    simp only [init, List.mem_map] at hP
    obtain ⟨F, -, rfl⟩ := hP
    simp [piece] at hs

/-! ## The deductions -/

/-- The branch after the deductions on the faces and edges, with new classes `lo'`, `mid'` of nodes. -/
theorem rb_mk (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br) (lo' mid' : ℕ)
    (hlo : ∀ v, nb lo' v = true → v < n ∧ ‖σ v‖ ≤ 2.18)
    (hmid : ∀ v, nb mid' v = true → nb br.hi v = true ∧ ‖σ v‖ ≤ 2.36)
    (hmt : ∀ v, nb mid' v = true → nb br.top v = false) :
    RB σ a n ⟨markBig br.long br.faces, lo', br.hi, mid', br.top, Nat.lor br.short (smallEdges br.faces),
      br.long⟩ where
  cut := by rw [markBig_map_unflag]; exact h.cut
  big := by
    intro P hP hb
    rcases mem_markBig hP with hP' | ⟨f, hf, hs, ⟨c, hc1, hc2⟩, rfl⟩
    · exact h.big P hP' hb
    · obtain ⟨hk, hl⟩ := isStd3_spec hs
      refine ⟨hk, hl, ?_⟩
      obtain ⟨t, ht, rfl⟩ := (nb_edgeMask _ _).mp hc1
      have hne := h.ne_nil hR hf
      have hF := h.std_face hf (by rw [hk]; rfl)
      have hlong := h.long _ _ (h.node_lt hR hC hf (fnode_mem hne t)) (h.node_lt hR hC hf (fnode_mem hne (t + 1))) hc2
      exact long_perim hR hC hF hl hlong
  small := by
    intro P hP hs
    rcases mem_markBig hP with hP' | ⟨f, hf, -, -, rfl⟩
    · exact h.small P hP' hs
    · exact h.small f hf hs
  lo := hlo
  hi := h.hi
  mid := hmid
  top := h.top
  midtop := hmt
  short := by
    intro x y hx hy hc
    rw [nb_lor, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact h.short x y hx hy hc
    · rw [nb_smallEdges] at hc
      obtain ⟨P, hP, -, hs, he⟩ := hc
      obtain ⟨t, -, ht⟩ := (nb_edgeMask _ _).mp he
      rw [edge_code hR hC h hP hx hy ht]
      exact small_edge hR hC h hP hs t
  long := h.long
  sl := by
    intro c hc
    rw [nb_lor, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact h.sl c hc
    · exact h.sml c hc
  sml := by intro c hc; rw [smallEdges_markBig] at hc; exact h.sml c hc

end Kepler.S9
