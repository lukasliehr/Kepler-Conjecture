import Kepler.Complete.Cands

/-!
# Completeness of the generation: the invariant of the simulation

A partial graph `s` of the generation and a map `φ` of its vertex numbers to the vertices of the plane map `H`:

* `s` is well formed, `φ` is injective on the vertices of `s`;
* every final face of `s` is mapped onto the vertex cycle of a face of `H` (`FinRep`);
* every nonfinal face of `s` is mapped onto a simple cycle of `H`;
* every face of `H` is the image of exactly one final face, or lies in the region of exactly one nonfinal face;
* every edge bit of `s.adj` is an edge of `H` with a dart on a final face;
* every vertex of `s` lies on a final face.

`inv_seed`: the seed of the series `M` with a face of `H` of `M` vertices. `chosen_some`: a graph with a nonfinal face
has a chosen face.
-/

set_option linter.unusedSectionVars false

namespace Kepler.Complete

open Kepler.Tame PMap
open Kepler.LP (frc sel band bor nb nth len BT frc_eq sel_true sel_false)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ## Lists -/

theorem upFrom_eq : ∀ n k : ℕ, upFrom n k = List.range' k n := by
  intro n
  induction n with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    show k :: upFrom n (Nat.add k 1) = List.range' k (n + 1)
    rw [ih, List.range'_succ]

theorem downTo_eq : ∀ n : ℕ, downTo n = (List.range n).reverse := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show n :: downTo n = (List.range (n + 1)).reverse
    rw [ih, List.range_succ, List.reverse_append]
    rfl

theorem rot_eq_rotate (l : List ℕ) (p : ℕ) : rot l p = l.rotate (min p l.length) := by
  rw [rot_eq]
  rcases le_total p l.length with h | h
  · rw [min_eq_left h, List.rotate_eq_drop_append_take h]
  · rw [min_eq_right h, List.drop_eq_nil_of_le h, List.take_of_length_le h, List.nil_append,
      List.rotate_length]

theorem mem_cycPairs_reverse {α : Type} (l : List α) (p : α × α) :
    p ∈ cycPairs l.reverse ↔ p.swap ∈ cycPairs l := by
  cases l with
  | nil => simp [cycPairs]
  | cons x t =>
    have hrot : (x :: t).reverse.rotate t.reverse.length = x :: t.reverse := by
      rw [List.reverse_cons, List.rotate_append_length_eq]
      rfl
    rw [← mem_cycPairs_rotate _ t.reverse.length, hrot, cycPairs_cons, cycPairs_cons]
    have e : x :: (t.reverse ++ [x]) = (x :: (t ++ [x])).reverse := by simp
    rw [e, pathPairs_reverse, List.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [Prod.swap_swap]
      exact List.mem_reverse.mp hq
    · intro h
      exact ⟨p.swap, List.mem_reverse.mpr h, Prod.swap_swap p⟩

theorem SCyc.reverse {l : List V} (h : SCyc G l) : SCyc G l.reverse := by
  refine ⟨List.nodup_reverse.mpr h.1, by rw [List.length_reverse]; exact h.2.1, ?_⟩
  intro p hp
  exact (h.2.2 _ ((mem_cycPairs_reverse l p).mp hp)).symm

/-! ## Faces of the plane map given by lists -/

namespace PMap

variable (H : PMap G)

/-- The list `l` is the vertex cycle of the face `F`, from one of its vertices on. -/
def FinRep (l : List V) (F : H.Fc) : Prop := ∃ d, H.face d = F ∧ H.fcyc d = l

theorem finRep_unique {l : List V} {F F' : H.Fc} (h : H.FinRep l F) (h' : H.FinRep l F') : F = F' := by
  obtain ⟨d, rfl, hd⟩ := h
  obtain ⟨d', rfl, hd'⟩ := h'
  rw [← hd'] at hd
  have h0 : d.fst = d'.fst := by
    have e1 := H.fcyc_head d
    have e2 := H.fcyc_head d'
    have hl : 0 < (H.fcyc d).length := by rw [H.length_fcyc]; exact H.flen_pos d
    rw [← e1, ← e2]
    simp only [hd]
  have h1 : d.snd = d'.snd := by
    have hl : 1 < (H.fcyc d).length := by
      rw [H.length_fcyc]
      by_contra h
      have hp := H.flen_pos d
      have hf1 : H.flen d = 1 := by omega
      have hp1 := H.pow_flen d
      rw [hf1, pow_one] at hp1
      have e : (H.φ d).fst = d.fst := congrArg (fun e : G.Dart => e.toProd.1) hp1
      rw [H.fst_φ] at e
      exact d.snd_ne_fst e
    have hl' : 1 < (H.fcyc d').length := by rw [← hd]; exact hl
    have e1 := H.getElem_fcyc d 1 hl
    have e2 := H.getElem_fcyc d' 1 hl'
    rw [pow_one, H.fst_φ] at e1 e2
    rw [← e1, ← e2]
    simp only [hd]
  rw [show d = d' from SimpleGraph.Dart.ext _ _ (Prod.ext h0 h1)]

theorem finRep_fcyc (d : G.Dart) (F : H.Fc) : H.FinRep (H.fcyc d) F ↔ F = H.face d := by
  constructor
  · intro h
    exact H.finRep_unique h ⟨d, rfl, rfl⟩
  · rintro rfl
    exact ⟨d, rfl, rfl⟩

/-- **The invariant of the simulation.** -/
structure Inv (M : ℕ) (s : PG) (φ : ℕ → V) : Prop where
  wf : s.WF M
  inj : ∀ a b, a < s.nv → b < s.nv → φ a = φ b → a = b
  fin : ∀ f ∈ s.fin, ∃ F, H.FinRep (f.vs.map φ) F
  non : ∀ f ∈ s.non, SCyc G (f.vs.map φ)
  part : ∀ F, (s.fin.map fun f => ind (H.FinRep (f.vs.map φ) F)).sum +
    (s.non.map fun f => ind (F ∈ H.reg (f.vs.map φ))).sum = 1
  adj : ∀ a b, a < 16 → b < 16 → nb s.adj (16 * a + b) = true →
    a < s.nv ∧ b < s.nv ∧ ∃ d : G.Dart, d.edge = s(φ a, φ b) ∧ ∃ f ∈ s.fin, H.FinRep (f.vs.map φ) (H.face d)
  cov : ∀ a, a < s.nv → ∃ f ∈ s.fin, a ∈ f.vs

theorem sum_ind_mem {α : Type*} (L : List α) (P : α → Prop) {a : α} (ha : a ∈ L) (h : P a) :
    1 ≤ (L.map fun x => ind (P x)).sum := by
  induction L with
  | nil => exact absurd ha List.not_mem_nil
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hm
    · rw [ind_pos h]
      have := sum_ind_nonneg L P
      linarith
    · have := ih hm
      have := ind_nonneg (P b)
      linarith

theorem sum_ind_zero {α : Type*} (L : List α) (P : α → Prop) (h : (L.map fun x => ind (P x)).sum = 0) :
    ∀ a ∈ L, ¬ P a := by
  intro a ha hP
  have := sum_ind_mem L P ha hP
  omega

/-- A final face is in no region. -/
theorem Inv.fin_not_reg {M : ℕ} {s : PG} {φ : ℕ → V} (hI : H.Inv M s φ) {f : Face} (hf : f ∈ s.fin) {F : H.Fc}
    (hF : H.FinRep (f.vs.map φ) F) : ∀ g ∈ s.non, F ∉ H.reg (g.vs.map φ) := by
  have e := hI.part F
  have h1 := sum_ind_mem s.fin (fun f => H.FinRep (f.vs.map φ) F) hf hF
  have h2 := sum_ind_nonneg s.non (fun g => F ∈ H.reg (g.vs.map φ))
  have h3 : (s.non.map fun g => ind (F ∈ H.reg (g.vs.map φ))).sum = 0 := by omega
  exact sum_ind_zero _ _ h3

end PMap

/-! ## The seed -/

theorem polyAdj_bit (m : ℕ) (hm : m ≤ 16) (hm0 : 0 < m) : ∀ k, k ≤ m → ∀ a b, a < 16 → b < 16 →
    nb (polyAdj m k) (16 * a + b) = true → ∃ i < k, (a = i ∧ b = (i + 1) % m) ∨ (a = (i + 1) % m ∧ b = i) := by
  intro k
  induction k with
  | zero => intro _ a b _ _ h; rw [show polyAdj m 0 = 0 from rfl, nb_zero] at h; exact Bool.noConfusion h
  | succ k ih =>
    intro hk a b ha hb h
    have e : polyAdj m (k + 1) = Nat.lor (edgeBits k ((k + 1) % m)) (polyAdj m k) := rfl
    rw [e, nb_lor, Bool.or_eq_true] at h
    rcases h with h | h
    · have h1 : (k + 1) % m < 16 := by
        have := Nat.mod_lt (k + 1) hm0
        omega
      rcases nb_edgeBits ha hb (by omega) h1 h with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact ⟨k, by omega, Or.inl ⟨h2, h3⟩⟩
      · exact ⟨k, by omega, Or.inr ⟨h2, h3⟩⟩
    · obtain ⟨i, hi, h'⟩ := ih (by omega) a b ha hb h
      exact ⟨i, by omega, h'⟩

namespace PMap

variable (H : PMap G)

/-- The region of the complement of a face. -/
theorem reg_compl {d₀ : G.Dart} (hs : H.FaceSimple d₀) : H.reg (H.fcyc d₀).reverse = {F | F ≠ H.face d₀} := by
  apply H.reg_eq (H.SCyc_fcyc hs).reverse
  intro d
  unfold cycD
  rw [mem_cycPairs_reverse, show d.toProd.swap = d.symm.toProd from rfl, H.mem_cycPairs_fcyc]
  constructor
  · rintro ⟨_, h2⟩
    by_contra h
    exact h2 h
  · intro h
    refine ⟨?_, fun h' => h' h⟩
    have := H.face_symm_ne hs h
    rwa [SimpleGraph.Dart.symm_symm] at this

/-- **The seed** of the series `M`, with a face of `H` of `M` vertices. -/
theorem inv_seed {M : ℕ} (hM1 : 3 ≤ M) (hM2 : M ≤ 6) (hsimp : ∀ d, H.FaceSimple d) (d₀ : G.Dart)
    (hd₀ : H.flen d₀ = M) : ∃ φ : ℕ → V, H.Inv M (seed M) φ := by
  set Z := H.fcyc d₀ with hZ
  have hZlen : Z.length = M := by rw [hZ, H.length_fcyc, hd₀]
  have hZnd : Z.Nodup := (hsimp d₀).2
  set φ : ℕ → V := fun i => Z.getD i d₀.fst with hφ
  have hφi : ∀ i (hi : i < M), φ i = Z[i]'(by omega) := fun i hi => List.getD_eq_getElem _ _ _
  have hmap : (List.range M).map φ = Z := by
    apply List.ext_getElem
    · simp [hZlen]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      exact hφi i (by simpa using h1)
  have hfin : (seed M).fin = [mkF (List.range M)] := by
    show [mkF (upFrom M 0)] = _
    rw [upFrom_eq, List.range_eq_range']
  have hnon : (seed M).non = [mkF (List.range M).reverse] := by
    show [mkF (downTo M)] = _
    rw [downTo_eq]
  have hnv : (seed M).nv = M := rfl
  have hfinR : H.FinRep ((mkF (List.range M)).vs.map φ) = fun F => F = H.face d₀ := by
    funext F
    rw [show (mkF (List.range M)).vs = List.range M from rfl, hmap, H.finRep_fcyc]
  refine ⟨φ, ⟨seed_WF M hM1 hM2, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a b ha hb h
    rw [hnv] at ha hb
    rw [hφi a ha, hφi b hb] at h
    exact (hZnd.getElem_inj_iff).mp h
  · intro f hf
    rw [hfin, List.mem_singleton] at hf
    rw [hf, hfinR]
    exact ⟨_, rfl⟩
  · intro f hf
    rw [hnon, List.mem_singleton] at hf
    rw [hf, show (mkF (List.range M).reverse).vs = (List.range M).reverse from rfl, List.map_reverse, hmap]
    exact (H.SCyc_fcyc (hsimp d₀)).reverse
  · intro F
    rw [hfin, hnon]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hfinR, show (mkF (List.range M).reverse).vs = (List.range M).reverse from rfl, List.map_reverse, hmap,
      H.reg_compl (hsimp d₀)]
    by_cases h : F = H.face d₀
    · rw [ind_pos h, ind_neg (show F ∉ {F : H.Fc | F ≠ H.face d₀} from fun h' => h' h)]
      rfl
    · rw [ind_neg h, ind_pos (show F ∈ {F : H.Fc | F ≠ H.face d₀} from h)]
      rfl
  · intro a b ha hb h
    obtain ⟨i, hi, hab⟩ := polyAdj_bit M (by omega) (by omega) M le_rfl a b ha hb h
    have hi1 : (i + 1) % M < M := Nat.mod_lt _ (by omega)
    have hpair : (Z[i]'(by omega), Z[(i + 1) % M]'(by omega)) ∈ cycPairs Z := by
      rw [mem_cycPairs]
      exact ⟨i, by omega, by simp [hZlen]⟩
    have hadj := (H.SCyc_fcyc (hsimp d₀)).2.2 _ hpair
    set dd : G.Dart := ⟨(Z[i]'(by omega), Z[(i + 1) % M]'(by omega)), hadj⟩
    have hdd : H.face dd = H.face d₀ := (H.mem_cycPairs_fcyc d₀ dd).mp hpair
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by rw [hnv]; omega, by rw [hnv]; omega, dd, ?_, mkF (List.range M), by rw [hfin]; simp, ?_⟩
      · show s(Z[a]'(by omega), Z[(a + 1) % M]'(by omega)) = s(φ a, φ ((a + 1) % M))
        rw [hφi a (by omega), hφi _ hi1]
      · rw [hfinR, hdd]
    · refine ⟨by rw [hnv]; omega, by rw [hnv]; omega, dd, ?_, mkF (List.range M), by rw [hfin]; simp, ?_⟩
      · show s(Z[b]'(by omega), Z[(b + 1) % M]'(by omega)) = s(φ ((b + 1) % M), φ b)
        rw [hφi b (by omega), hφi _ hi1, Sym2.eq_swap]
      · rw [hfinR, hdd]
  · intro a ha
    rw [hnv] at ha
    refine ⟨mkF (List.range M), by rw [hfin]; simp, ?_⟩
    show a ∈ List.range M
    exact List.mem_range.mpr ha

end PMap

/-! ## The choice -/

theorem minLen_mem : ∀ (fs : List Face), fs ≠ [] → (∀ f ∈ fs, f.len < 99) → ∃ f ∈ fs, f.len = minLen fs := by
  have key : ∀ (fs : List Face), (∀ f ∈ fs, f.len < 99) → minLen fs = 99 ∨ ∃ f ∈ fs, f.len = minLen fs := by
    intro fs
    induction fs with
    | nil => intro _; exact Or.inl rfl
    | cons f fs ih =>
      intro h
      have e : minLen (f :: fs) = sel (Nat.ble f.len (minLen fs)) f.len (minLen fs) := rfl
      rw [e]
      by_cases hle : f.len ≤ minLen fs
      · rw [ble_true hle, sel_true]
        exact Or.inr ⟨f, List.mem_cons_self, rfl⟩
      · rw [ble_false hle, sel_false]
        rcases ih (fun g hg => h g (List.mem_cons_of_mem _ hg)) with h1 | ⟨g, hg, h2⟩
        · exfalso
          have := h f List.mem_cons_self
          omega
        · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg, h2⟩
  intro fs hne h
  rcases key fs h with h1 | h1
  · exfalso
    obtain ⟨f, fs', rfl⟩ := List.exists_cons_of_ne_nil hne
    have e : minLen (f :: fs') = sel (Nat.ble f.len (minLen fs')) f.len (minLen fs') := rfl
    have hf := h f List.mem_cons_self
    rw [e] at h1
    by_cases hle : f.len ≤ minLen fs'
    · rw [ble_true hle, sel_true] at h1
      omega
    · rw [ble_false hle, sel_false] at h1
      omega
  · exact h1

theorem pickLen_some {α : Type} (L : ℕ) : ∀ (fs : List Face) (K : Face → List Face → α) (bad : α),
    (∃ f ∈ fs, f.len = L) → ∃ f rest, pickLen L fs K bad = K f rest := by
  intro fs
  induction fs with
  | nil => intro K bad h; obtain ⟨f, hf, _⟩ := h; exact absurd hf List.not_mem_nil
  | cons f fs ih =>
    intro K bad h
    have e : pickLen L (f :: fs) K bad =
        sel (Nat.beq f.len L) (K f fs) (pickLen L fs (fun g rest => K g (f :: rest)) bad) := rfl
    rw [e]
    by_cases hf : f.len = L
    · rw [beq_true hf, sel_true]
      exact ⟨f, fs, rfl⟩
    · rw [beq_false hf, sel_false]
      obtain ⟨g, hg, hgL⟩ := h
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact absurd hgL hf
      · obtain ⟨g', rest', h'⟩ := ih (fun g rest => K g (f :: rest)) bad ⟨g, hg', hgL⟩
        exact ⟨g', f :: rest', h'⟩

/-- **A graph with a nonfinal face has a chosen face.** -/
theorem chosen_some (s : PG) (hne : s.non ≠ []) (h99 : ∀ f ∈ s.non, f.len < 99) : ∃ ch, chosen s = some ch := by
  obtain ⟨f0, hf0, hlen⟩ := minLen_mem s.non hne h99
  have e : chosen s = frc (minLen s.non) fun L =>
      pickLen L s.non (fun f rest => bestPos s.cnt f.vs 0 0 0 fun p =>
        some (⟨rot f.vs p, L, rest, Nat.land f.code 65535⟩ : Chosen)) none := rfl
  rw [e, frc_eq]
  obtain ⟨f, rest, hp⟩ := pickLen_some (minLen s.non) s.non
    (fun f rest => bestPos s.cnt f.vs 0 0 0 fun p =>
      some (⟨rot f.vs p, minLen s.non, rest, Nat.land f.code 65535⟩ : Chosen)) none ⟨f0, hf0, hlen⟩
  rw [hp]
  obtain ⟨p, hp'⟩ := bestPos_spec s.cnt f.vs 0 0 0
    (fun p => some (⟨rot f.vs p, minLen s.non, rest, Nat.land f.code 65535⟩ : Chosen))
  exact ⟨_, hp'⟩

end Kepler.Complete
