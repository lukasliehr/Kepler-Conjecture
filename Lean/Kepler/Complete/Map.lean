import Mathlib

/-!
# Completeness of the generation: abstract plane maps

A plane map `PMap G` on a finite simple graph `G`: a face successor `φ` on the darts with
`(φ d).fst = d.snd`, such that the vertex rotation `ρ d = (φ d).symm` (which fixes the head of a dart) is
transitive on the darts with a common head, `G` is connected, and Euler's formula `|V| - |E| + |F| = 2` holds
for the faces, the classes of `Equiv.Perm.SameCycle φ`.

For the plane graph of a packing (`Kepler.GGraph`), `φ` is `step d = (d.2, prv d.2 d.1)`.

* `face d`: the face of a dart; `face_φ`, `face_eq_iff`.
* `dual_const`: a function on the faces that agrees on the two sides of every edge is constant.
* `bd X`: the boundary darts of a set of faces; `chain_eq`: the faces are determined by the boundary
  (counted with multiplicities), given one face outside; `bd_unique`, `regionOf`.
* `flen`, `fcyc`: the length and the vertex cycle of a face; `cycPairs`: the darts of a cyclic list.
-/

set_option linter.unusedSectionVars false

namespace Kepler.Complete

open Equiv Function

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The vertex rotation of a face successor: `(u, v) ↦ (w, v)` where `φ (u, v) = (v, w)`. -/
def rho (φ : Perm G.Dart) (d : G.Dart) : G.Dart := (φ d).symm

variable (G) in
/-- **A plane map** on the finite simple graph `G`. -/
structure PMap where
  φ : Perm G.Dart
  fst_φ : ∀ d, (φ d).fst = d.snd
  rot : ∀ d d' : G.Dart, d.snd = d'.snd → ∃ k : ℕ, (rho φ)^[k] d = d'
  conn : G.Connected
  euler : (Fintype.card V : ℤ) - Nat.card G.edgeSet + Nat.card (Quotient (Perm.SameCycle.setoid φ)) = 2

namespace PMap

variable (H : PMap G)

/-- The faces. -/
abbrev Fc : Type := Quotient (Perm.SameCycle.setoid H.φ)

/-- The face of a dart. -/
def face (d : G.Dart) : H.Fc := Quotient.mk _ d

theorem face_φ (d : G.Dart) : H.face (H.φ d) = H.face d := by
  apply Quotient.sound
  exact ⟨-1, by simp⟩

theorem face_φ_pow (d : G.Dart) (k : ℕ) : H.face ((H.φ ^ k) d) = H.face d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, face_φ, ih]

theorem face_eq_iff {d d' : G.Dart} : H.face d = H.face d' ↔ ∃ k : ℕ, (H.φ ^ k) d = d' := by
  constructor
  · intro h
    have h' : Perm.SameCycle H.φ d d' := Quotient.exact h
    exact h'.exists_nat_pow_eq
  · rintro ⟨k, rfl⟩
    exact (H.face_φ_pow d k).symm

theorem face_surj (F : H.Fc) : ∃ d, H.face d = F := Quotient.exists_rep F

theorem rho_snd (d : G.Dart) : (rho H.φ d).snd = d.snd := H.fst_φ d

theorem rho_iter_snd (d : G.Dart) (k : ℕ) : ((rho H.φ)^[k] d).snd = d.snd := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', rho_snd, ih]

theorem φ_rho (d : G.Dart) : H.φ d = (rho H.φ d).symm := by
  show H.φ d = (H.φ d).symm.symm
  rw [SimpleGraph.Dart.symm_symm]

/-! ## Dual connectivity -/

/-- **Dual connectivity**: a function on the faces that agrees on the two sides of every edge is constant. -/
theorem dual_const {α : Type*} (u : H.Fc → α) (hu : ∀ d, u (H.face d) = u (H.face d.symm)) (F F' : H.Fc) :
    u F = u F' := by
  -- around a vertex
  have h1 : ∀ d, u (H.face (rho H.φ d)) = u (H.face d) := by
    intro d
    have e : rho H.φ d = (H.φ d).symm := rfl
    rw [e, ← hu (H.φ d), H.face_φ]
  have h2 : ∀ d d' : G.Dart, d.snd = d'.snd → u (H.face d) = u (H.face d') := by
    intro d d' hdd
    obtain ⟨k, hk⟩ := H.rot d d' hdd
    rw [← hk]
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', h1, ih]
  -- along a walk
  have h3 : ∀ a b : V, G.Walk a b → ∀ d d' : G.Dart, d.snd = a → d'.snd = b → u (H.face d) = u (H.face d') := by
    intro a b w
    induction w with
    | nil => intro d d' h h'; exact h2 d d' (h.trans h'.symm)
    | @cons a c b hac w ih =>
      intro d d' h h'
      let e : G.Dart := ⟨(c, a), hac.symm⟩
      have he : u (H.face d) = u (H.face e) := h2 d e h
      have he' : u (H.face e) = u (H.face e.symm) := hu e
      exact he.trans (he'.trans (ih e.symm d' rfl h'))
  obtain ⟨d, rfl⟩ := H.face_surj F
  obtain ⟨d', rfl⟩ := H.face_surj F'
  obtain ⟨w⟩ := H.conn.preconnected d.snd d'.snd
  exact h3 _ _ w d d' rfl rfl

/-! ## Boundaries -/

/-- The boundary darts of a set of faces: the face of the dart is in the set, the face of its reverse is not. -/
def bd (X : Set H.Fc) (d : G.Dart) : Prop := H.face d ∈ X ∧ H.face d.symm ∉ X

/-- The indicator of a proposition, as an integer. -/
noncomputable def ind (p : Prop) : ℤ := by classical exact if p then 1 else 0

theorem ind_pos {p : Prop} (h : p) : ind p = 1 := by
  classical
  unfold ind
  rw [if_pos h]

theorem ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := by
  classical
  unfold ind
  rw [if_neg h]

theorem ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by
  rw [propext h]

theorem ind_bd (X : Set H.Fc) (d : G.Dart) :
    ind (H.face d ∈ X) - ind (H.face d.symm ∈ X) = ind (H.bd X d) - ind (H.bd X d.symm) := by
  unfold bd
  rw [SimpleGraph.Dart.symm_symm]
  by_cases h1 : H.face d ∈ X <;> by_cases h2 : H.face d.symm ∈ X
  · rw [ind_pos h1, ind_pos h2, ind_neg (fun h => h.2 h2), ind_neg (fun h => h.2 h1)] <;> norm_num
  · rw [ind_pos h1, ind_neg h2, ind_pos ⟨h1, h2⟩, ind_neg (fun h => h2 h.1)] <;> norm_num
  · rw [ind_neg h1, ind_pos h2, ind_neg (fun h => h1 h.1), ind_pos ⟨h2, h1⟩] <;> norm_num
  · rw [ind_neg h1, ind_neg h2, ind_neg (fun h => h1 h.1), ind_neg (fun h => h2 h.1)] <;> norm_num

/-- **The faces are determined by the boundary**: if the boundary of `X` is the sum of the boundaries of the
`Xs` (with multiplicities) and some face lies in none of them, then `X` is the sum of the `Xs`. -/
theorem chain_eq (X : Set H.Fc) (Xs : List (Set H.Fc))
    (hb : ∀ d, ind (H.bd X d) = (Xs.map fun Y => ind (H.bd Y d)).sum)
    (F₀ : H.Fc) (h0 : F₀ ∉ X) (h0s : ∀ Y ∈ Xs, F₀ ∉ Y) (F : H.Fc) :
    ind (F ∈ X) = (Xs.map fun Y => ind (F ∈ Y)).sum := by
  let u : H.Fc → ℤ := fun F => ind (F ∈ X) - (Xs.map fun Y => ind (F ∈ Y)).sum
  have key : ∀ (L : List (Set H.Fc)) (d : G.Dart),
      (L.map fun Y => ind (H.face d ∈ Y)).sum - (L.map fun Y => ind (H.face d.symm ∈ Y)).sum =
        (L.map fun Y => ind (H.bd Y d)).sum - (L.map fun Y => ind (H.bd Y d.symm)).sum := by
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
    have e4 := hb d.symm
    show ind (H.face d ∈ X) - (Xs.map fun Y => ind (H.face d ∈ Y)).sum =
      ind (H.face d.symm ∈ X) - (Xs.map fun Y => ind (H.face d.symm ∈ Y)).sum
    linarith
  have hc := H.dual_const u hu F F₀
  have hz : u F₀ = 0 := by
    show ind (F₀ ∈ X) - (Xs.map fun Y => ind (F₀ ∈ Y)).sum = 0
    rw [ind_neg h0]
    have : ∀ L : List (Set H.Fc), (∀ Y ∈ L, F₀ ∉ Y) → (L.map fun Y => ind (F₀ ∈ Y)).sum = 0 := by
      intro L hL
      induction L with
      | nil => rfl
      | cons Y L ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ind_neg (hL Y List.mem_cons_self), ih fun Z hZ => hL Z (List.mem_cons_of_mem _ hZ)]
        rfl
    rw [this Xs h0s]
    rfl
  have : u F = 0 := hc.trans hz
  show ind (F ∈ X) = _
  have h' : ind (F ∈ X) - (Xs.map fun Y => ind (F ∈ Y)).sum = 0 := this
  linarith

/-- **Uniqueness of a side**: two sets of faces with the same nonempty boundary are equal. -/
theorem bd_unique {X X' : Set H.Fc} (h : ∀ d, H.bd X d ↔ H.bd X' d) {d₀ : G.Dart} (hd₀ : H.bd X d₀) :
    X = X' := by
  have hc := H.chain_eq X [X'] (fun d => by simp [ind_congr (h d)]) (H.face d₀.symm) hd₀.2
    (fun Y hY => by
      rw [List.mem_singleton] at hY
      rw [hY]
      exact ((h d₀).mp hd₀).2)
  ext F
  have e := hc F
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at e
  by_cases h1 : F ∈ X <;> by_cases h2 : F ∈ X'
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · rw [ind_pos h1, ind_neg h2] at e; exact absurd e one_ne_zero
  · rw [ind_neg h1, ind_pos h2] at e; exact absurd e zero_ne_one
  · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩

/-- The region bounded by a set of darts: the union of all sets of faces with this boundary. -/
def regionOf (S : G.Dart → Prop) : Set H.Fc := {F | ∃ X : Set H.Fc, (∀ d, H.bd X d ↔ S d) ∧ F ∈ X}

theorem regionOf_eq {S : G.Dart → Prop} {X : Set H.Fc} (hX : ∀ d, H.bd X d ↔ S d) (hne : ∃ d, S d) :
    H.regionOf S = X := by
  obtain ⟨d₀, hd₀⟩ := hne
  ext F
  constructor
  · rintro ⟨Y, hY, hF⟩
    have e : Y = X := H.bd_unique (fun d => (hY d).trans (hX d).symm) ((hY d₀).mpr hd₀)
    rw [← e]
    exact hF
  · intro hF
    exact ⟨X, hX, hF⟩

theorem regionOf_congr {S S' : G.Dart → Prop} (h : ∀ d, S d ↔ S' d) : H.regionOf S = H.regionOf S' := by
  have : S = S' := funext fun d => propext (h d)
  rw [this]

/-! ## Faces as cyclic lists -/

/-- The length of the face of a dart. -/
noncomputable def flen (d : G.Dart) : ℕ := minimalPeriod H.φ d

/-- The vertex cycle of the face of a dart, from the tail of the dart on. -/
noncomputable def fcyc (d : G.Dart) : List V := (List.range (H.flen d)).map fun i => ((H.φ ^ i) d).fst

/-- The face of a dart is a simple cycle with at least three vertices. -/
def FaceSimple (d : G.Dart) : Prop := 3 ≤ H.flen d ∧ (H.fcyc d).Nodup

theorem flen_pos (d : G.Dart) : 0 < H.flen d :=
  minimalPeriod_pos_of_mem_periodicPts (H.φ.injective.mem_periodicPts d)

theorem pow_flen (d : G.Dart) : (H.φ ^ H.flen d) d = d := by
  rw [← Perm.iterate_eq_pow]
  exact iterate_minimalPeriod

theorem pow_mod_flen (d : G.Dart) (n : ℕ) : (H.φ ^ (n % H.flen d)) d = (H.φ ^ n) d := by
  rw [← Perm.iterate_eq_pow, ← Perm.iterate_eq_pow]
  exact iterate_mod_minimalPeriod_eq

theorem pow_inj_flen (d : G.Dart) {i j : ℕ} (hi : i < H.flen d) (hj : j < H.flen d)
    (h : (H.φ ^ i) d = (H.φ ^ j) d) : i = j := by
  rw [← Perm.iterate_eq_pow, ← Perm.iterate_eq_pow] at h
  exact iterate_injOn_Iio_minimalPeriod hi hj h

theorem flen_φ (d : G.Dart) : H.flen (H.φ d) = H.flen d := by
  unfold flen
  exact minimalPeriod_apply (H.φ.injective.mem_periodicPts d)

theorem pow_snd (d : G.Dart) (i : ℕ) : ((H.φ ^ i) d).snd = ((H.φ ^ (i + 1)) d).fst := by
  rw [pow_succ', Perm.mul_apply, H.fst_φ]

theorem length_fcyc (d : G.Dart) : (H.fcyc d).length = H.flen d := by
  simp [fcyc]

/-- The darts of a cyclic list of vertices: `(l₀, l₁), …, (l_{k-1}, l₀)`. -/
def cycPairs {α : Type*} (l : List α) : List (α × α) := l.zip (l.rotate 1)

/-- The darts of a cyclic list, as a predicate on the darts of `G`. -/
def cycD (l : List V) (d : G.Dart) : Prop := d.toProd ∈ cycPairs l

end PMap

end Kepler.Complete
