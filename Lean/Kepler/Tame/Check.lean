import Kepler.Tame.Data

/-!
# (C2) Tame plane graphs: the certified search (`Init` only)

The kernel walks the tree of the generation (`Basic.lean`) from a seed. Every graph of the tree has a tag in the
certificate:

* `E`: the graph is not final; its candidates follow in the order of the generation (sizes `3, ..., M`, and for
  each size the candidates of the table). Before the candidates of a size `n ≥ 4` a tag `Z` may say that this
  size and all larger ones are skipped.
* `K v`: the vertex `v` has no admissible completion (`killOK`).
* `B S`: the vertices of the set `S` have gains that reach the target together with the weights `d` of the final
  faces; no two of them lie on a common final face, and at most one of them lies on a nonfinal face (`boundOK`).
* `Z n S`: the same with `d(n)` added, for a set without vertices of the face that is filled (`skipOK`).
* `N`: the graph is final and has fewer than 13 vertices (`fewOK`).
* `W`: the graph is final and a dual solution of its weight program shows that it has no admissible weight below
  the target (`dualOK`).
* `I`: the graph is final and isomorphic to a graph of the list (`isoOK`).
* `H`: the graph is left to another theorem (the parts of a large tree).

`Explored M s` is what a successful walk establishes for the graph `s`. The tests are stated for the faces of
the graph; what they mean for the completions of the graph (no tame graph is lost) is `Sound.lean`.

The gain of a vertex with `p`, `q`, `r` final triangles, quadrilaterals and larger faces and `nf` nonfinal faces
is the least weight of its admissible completions above the weights `d` of its final faces (`gainOf`, a table).
-/

namespace Kepler.Tame

open Kepler.LP (frc sel band bor nb nth len BT)

/-! ## The data of a vertex -/

/-- The final faces at the vertex `v`: `K p q r fm` for the numbers of triangles, quadrilaterals and larger
faces and the set `fm` of their positions in the list; the list starts at the position `j`. -/
noncomputable def finData {α : Type} (v : Nat) :
    List Face → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → α) → α :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → α) → α)
    (fun _ p q r fm K => K p q r fm)
    (fun f _ ih j p q r fm K =>
      sel (f.has v)
        (sel (Nat.ble f.len 3) (ih (Nat.add j 1) (Nat.add p 1) q r (Nat.lor fm (Nat.shiftLeft 1 j)) K)
          (sel (Nat.beq f.len 4) (ih (Nat.add j 1) p (Nat.add q 1) r (Nat.lor fm (Nat.shiftLeft 1 j)) K)
            (ih (Nat.add j 1) p q (Nat.add r 1) (Nat.lor fm (Nat.shiftLeft 1 j)) K)))
        (ih (Nat.add j 1) p q r fm K))

/-- The number of the faces of the list at the vertex `v`. -/
noncomputable def countAt (v : Nat) : List Face → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun f _ ih => sel (f.has v) (Nat.add ih 1) ih)

/-- The data of the vertex `v`: `K p q r nf fm`. -/
noncomputable def vdata {α : Type} (s : PG) (v : Nat) (K : Nat → Nat → Nat → Nat → Nat → α) : α :=
  finData v s.fin 0 0 0 0 0 fun p q r fm => K p q r (countAt v s.non) fm

/-- The mark of a vertex without an admissible completion. -/
def BAD : Nat := 65535

/-- The field `i` of 16 bits of a number. -/
noncomputable def fld (t i : Nat) : Nat := Nat.land (Nat.shiftRight t (Nat.mul 16 i)) 65535

/-- **The gain** of a vertex with `p`, `q`, `r` final triangles, quadrilaterals, larger faces and `nf` nonfinal
faces, for the series with faces of at most `M` vertices; `BAD` if it has no admissible completion. -/
noncomputable def gainOf (M p q r nf : Nat) : Nat :=
  sel (Nat.ble (Nat.add (Nat.add p q) (Nat.add r nf)) 7)
    (fld (gainT M) (Nat.add (Nat.add p (Nat.mul 8 q)) (Nat.add (Nat.mul 64 r) (Nat.mul 512 nf))))
    BAD

/-- The bound `b(p, q)` of a vertex with `p` triangles and `q` quadrilaterals, in units of `10⁻⁴`. -/
noncomputable def bOf (p q : Nat) : Nat :=
  sel (band (Nat.ble p 7) (Nat.ble q 4)) (fld bT (Nat.add (Nat.mul 8 p) q)) TGT

/-- The bound of the five triangles at a vertex of the type `(5, 0, 1)`, in units of `10⁻⁴`. -/
def A501 : Nat := 6295

/-! ## The tests of a graph that is not completed -/

/-- **The vertex `v` has no admissible completion.** -/
noncomputable def killOK (M : Nat) (s : PG) (v : Nat) : Bool :=
  band (Nat.blt v s.nv) (band (Nat.blt v 16)
    (vdata s v fun p q r nf _ => Nat.beq (gainOf M p q r nf) BAD))

/-- The sum of the gains of the vertices `v < n` of the set `S`: `K acc` if they are vertices with a gain, no
two of them lie on a common final face (`used`: the final faces so far) and at most one of them lies on a
nonfinal face (`inc`); `false` otherwise. -/
noncomputable def setGain (M : Nat) (s : PG) (S : Nat) : Nat → Nat → Nat → Bool → (Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool → (Nat → Bool) → Bool) (fun acc _ _ K => K acc)
    (fun v ih acc used inc K =>
      sel (nb S v)
        (sel (Nat.blt v s.nv)
          (vdata s v fun p q r nf fm =>
            frc (gainOf M p q r nf) fun g =>
            sel (band (Nat.blt g BAD) (Nat.beq (Nat.land fm used) 0))
              (sel (Nat.beq nf 0) (ih (Nat.add acc g) (Nat.lor used fm) inc K)
                (sel inc false (ih (Nat.add acc g) (Nat.lor used fm) true K)))
              false)
          false)
        (ih acc used inc K))

/-- **The bound**: the gains of the set `S` reach the target together with the weights of the final faces. -/
noncomputable def boundOK (M : Nat) (s : PG) (S : Nat) : Bool :=
  setGain M s S 16 0 0 false fun acc => Nat.ble TGT (Nat.add s.base acc)

/-- **The bound for a size**: the same with `d(n)` added, for a set without vertices of the face that is
filled (`fmask`). -/
noncomputable def skipOK (M : Nat) (s : PG) (n S fmask : Nat) : Bool :=
  band (Nat.beq (Nat.land S fmask) 0)
    (setGain M s S 16 0 0 false fun acc => Nat.ble TGT (Nat.add (Nat.add s.base (dW n)) acc))

/-! ## The tests of a final graph -/

/-- The graph has fewer than 13 vertices. -/
noncomputable def fewOK (s : PG) : Bool := Nat.blt s.nv 13

/-- The multipliers of the vertices `v < n`: `K ya yt b` for the multipliers of the vertices whose bound is for
all their faces (`ya`), for their triangles only (`yt`: the type `(5, 0, 1)`), both with fields of 16 bits, and
the sum `b` of the multipliers times the bounds; `false` if a vertex with a multiplier has no bound. -/
noncomputable def dualVerts (s : PG) (ys : Nat) : Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool) (fun ya yt b K => K ya yt b)
    (fun v ih ya yt b K =>
      frc (fld ys v) fun y =>
      sel (Nat.beq y 0) (ih ya yt b K)
        (sel (Nat.blt v s.nv)
          (vdata s v fun p q r _ _ =>
            sel (Nat.beq r 0)
              (ih (Nat.add ya (Nat.shiftLeft y (Nat.mul 16 v))) yt (Nat.add b (Nat.mul y (bOf p q))) K)
              (sel (band (Nat.beq p 5) (band (Nat.beq q 0) (Nat.beq r 1)))
                (ih ya (Nat.add yt (Nat.shiftLeft y (Nat.mul 16 v))) (Nat.add b (Nat.mul y A501)) K)
                false))
          false))

/-- The sum of the fields of the vertices of a list. -/
noncomputable def sumFld (t : Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun v _ ih => Nat.add (fld t v) ih)

/-- The faces: `K total` for the sum of `(Y - c_F) d(F)` over the faces, where `c_F` is the sum of the
multipliers of the bounds that contain the face; `false` if some `c_F` exceeds `Y`. -/
noncomputable def dualFaces (Y ya yt : Nat) : List Face → Nat → (Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → (Nat → Bool) → Bool) (fun tot K => K tot)
    (fun f _ ih tot K =>
      frc (Nat.add (sumFld ya f.vs) (sel (Nat.ble f.len 3) (sumFld yt f.vs) 0)) fun c =>
      sel (Nat.ble c Y) (ih (Nat.add tot (Nat.mul (Nat.sub Y c) (dW f.len))) K) false)

/-- **The dual solution**: the multipliers `ys` of the bounds of the vertices, with the common denominator
`Y > 0`, show that every admissible weight is at least the target. -/
noncomputable def dualOK (s : PG) (Y ys : Nat) : Bool :=
  band (Nat.blt 0 Y)
    (dualVerts s ys 16 0 0 0 fun ya yt b =>
      dualFaces Y ya yt s.fin 0 fun tot => Nat.ble (Nat.mul Y TGT) (Nat.add tot b))

/-- The images of the vertices of a list under the map `ph` (4 bits for every vertex). -/
noncomputable def mapVs (ph : Nat) : List Nat → List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun v _ ih => Nat.land (Nat.shiftRight ph (Nat.mul 4 v)) 15 :: ih)

/-- The position of the first least entry of a list: `K pos` for the list from the position `i` on. -/
noncomputable def minPos {α : Type} : List Nat → Nat → Nat → Nat → (Nat → α) → α :=
  List.rec (motive := fun _ => Nat → Nat → Nat → (Nat → α) → α) (fun _ _ bp K => K bp)
    (fun x _ ih i bv bp K => sel (Nat.blt x bv) (ih (Nat.add i 1) x i K) (ih (Nat.add i 1) bv bp K))

/-- The digits of a list in the base 16, from the digit `1` on. -/
noncomputable def packVs : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun v _ ih => Nat.add v (Nat.mul 16 ih))

/-- The key of a face up to rotation: its length and its vertices from its least vertex on. -/
noncomputable def faceKey (vs : List Nat) : Nat :=
  minPos vs 0 99 0 fun p => Nat.add (len vs) (Nat.mul 16 (packVs (rot vs p)))

/-- The keys of the images of the faces; `refl`: the faces are reversed. -/
noncomputable def mapKeys (ph : Nat) (refl : Bool) : List Face → List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun f _ ih => sel refl (faceKey (revApp (mapVs ph f.vs) [])) (faceKey (mapVs ph f.vs)) :: ih)

/-- The number `x` is an entry of the list. -/
noncomputable def memN (x : Nat) : List Nat → Bool :=
  List.rec (motive := fun _ => Bool) false (fun a _ ih => bor (Nat.beq a x) ih)

/-- Every entry of the first list is an entry of the second. -/
noncomputable def subN (l m : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => band (memN a m) ih) l

/-- The keys of a graph of the list: `n` fields of 28 bits. -/
noncomputable def archKeys : Nat → Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih a => Nat.land a 268435455 :: ih (Nat.shiftRight a 28))

/-- The set of the images of the vertices `v < n`. -/
noncomputable def imgMask (ph : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun v ih => Nat.lor (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight ph (Nat.mul 4 v)) 15)) ih)

/-- **The isomorphism**: the map `ph` of the vertices (4 bits each; the bit 60: the orientation is reversed) is
a bijection onto the vertices of the graph `k` of the list, and the images of the faces are, up to rotation,
the faces of that graph. A graph of the list is a number: the number of its vertices (8 bits), of its faces
(8 bits), and the keys of its faces. -/
noncomputable def isoOK (s : PG) (k ph : Nat) : Bool :=
  frc (arch k) fun a =>
  band (Nat.beq (Nat.land a 255) s.nv)
    (band (Nat.beq (imgMask ph s.nv) (Nat.sub (Nat.shiftLeft 1 s.nv) 1))
      ((fun (ks ms : List Nat) => band (Nat.beq (len ms) (len ks)) (band (subN ms ks) (subN ks ms)))
        (archKeys (Nat.land (Nat.shiftRight a 8) 255) (Nat.shiftRight a 16))
        (mapKeys ph (nb ph 60) s.fin)))

/-! ## The walk -/

/-- The face that is filled: its vertices from the chosen vertex on, its length, the other nonfinal faces, its
set of vertices. -/
structure Chosen where
  ys : List Nat
  L : Nat
  rest : List Face
  fmask : Nat

/-- The choice of the face and the vertex of a graph that is not final. -/
noncomputable def chosen (s : PG) : Option Chosen :=
  choose s (fun ys L rest fmask => some ⟨ys, L, rest, fmask⟩) none

/-- The valid candidates of the size `n` for the numbers of the list. -/
noncomputable def kidsOf (s : PG) (ch : Chosen) (n : Nat) : List Nat → List PG
  | [] => []
  | desc :: ds =>
    match cand s ch.ys ch.L ch.rest n desc with
    | none => kidsOf s ch n ds
    | some c => c :: kidsOf s ch n ds

/-- The valid candidates of the sizes `n, ..., n + k - 1`. -/
noncomputable def kidsRange (s : PG) (ch : Chosen) : Nat → Nat → List PG
  | 0, _ => []
  | k + 1, n => kidsOf s ch n (cands ch.L n) ++ kidsRange s ch k (n + 1)

/-- **What a successful walk establishes for a graph**: it has a vertex without an admissible completion, or a
set of vertices whose gains reach the target; or it is final and has fewer than 13 vertices, or a dual solution
of its weight program, or an isomorphism onto a graph of the list; or its candidates of the sizes below
`3 + j` are explored, and the bound for the size `3 + j` holds if this size is at most `M`. -/
inductive Explored (M : Nat) : PG → Prop where
  | kill {s : PG} (v : Nat) (h : killOK M s v = true) : Explored M s
  | bound {s : PG} (S : Nat) (h : boundOK M s S = true) : Explored M s
  | few {s : PG} (hf : isFinal s = true) (h : fewOK s = true) : Explored M s
  | dual {s : PG} (Y ys : Nat) (hf : isFinal s = true) (h : dualOK s Y ys = true) : Explored M s
  | iso {s : PG} (k ph : Nat) (hf : isFinal s = true) (h : isoOK s k ph = true) : Explored M s
  | node {s : PG} {ch : Chosen} (j S : Nat) (hc : chosen s = some ch) (hj : j ≤ M - 2)
      (hs : j < M - 2 → skipOK M s (3 + j) S ch.fmask = true)
      (hk : ∀ c, c ∈ kidsRange s ch j 3 → Explored M c) : Explored M s

/-- The result of a walk: the rest of the certificate, the rest of the data of the leaves, and the graphs that
are left to other theorems. -/
abbrev Res := Option (Nat × List Nat × List PG)

/-- The walks of the valid candidates of the size `n` for the numbers of the list, one after the other. -/
noncomputable def kidsLoop (rec : PG → Nat → List Nat → List PG → Res) (s : PG) (ch : Chosen) (n : Nat) :
    List Nat → Nat → List Nat → List PG → Res
  | [], c, ld, obl => some (c, ld, obl)
  | desc :: ds, c, ld, obl =>
    match cand s ch.ys ch.L ch.rest n desc with
    | none => kidsLoop rec s ch n ds c ld obl
    | some x =>
      match rec x c ld obl with
      | none => none
      | some r => kidsLoop rec s ch n ds r.1 r.2.1 r.2.2

/-- The tag at the head of a certificate says that the sizes from `n` on are skipped: the kind `3`, the size
in the bits 20 to 23. -/
noncomputable def isSkip (c n : Nat) : Bool :=
  band (Nat.beq (Nat.land c 15) 3) (Nat.beq (Nat.land (Nat.shiftRight c 20) 15) n)

/-- The sizes `n, ..., n + k - 1`. -/
noncomputable def sizesLoop (rec : PG → Nat → List Nat → List PG → Res) (M : Nat) (s : PG) (ch : Chosen) :
    Nat → Nat → Nat → List Nat → List PG → Res
  | 0, _, c, ld, obl => some (c, ld, obl)
  | k + 1, n, c, ld, obl =>
    match isSkip c n with
    | true =>
      sel (skipOK M s n (Nat.land (Nat.shiftRight c 4) 65535) ch.fmask) (some (Nat.shiftRight c 24, ld, obl)) none
    | false =>
      match kidsLoop rec s ch n (cands ch.L n) c ld obl with
      | none => none
      | some r => sizesLoop rec M s ch k (n + 1) r.1 r.2.1 r.2.2

/-- The data of a leaf with two numbers. -/
noncomputable def leaf2 (ld : List Nat) (f : Nat → Nat → Bool) (c : Nat) (obl : List PG) : Res :=
  match ld with
  | a :: b :: ld' => sel (f a b) (some (c, ld', obl)) none
  | _ => none

/-- The walk of the graph `s` with the first tag of the certificate `c` (24 bits: the kind in the bits 0 to 3);
`rec` walks the candidates. -/
noncomputable def stepE (M : Nat) (rec : PG → Nat → List Nat → List PG → Res) (s : PG) (c : Nat)
    (ld : List Nat) (obl : List PG) : Res :=
  frc (Nat.land c 15) fun kind =>
  frc (Nat.land (Nat.shiftRight c 4) 65535) fun pay =>
  frc (Nat.shiftRight c 24) fun c' =>
  sel (Nat.beq kind 0)
    (match chosen s with
      | none => none
      | some ch => sizesLoop rec M s ch (M - 2) 3 c' ld obl)
    (sel (Nat.beq kind 1) (sel (killOK M s pay) (some (c', ld, obl)) none)
      (sel (Nat.beq kind 2) (sel (boundOK M s pay) (some (c', ld, obl)) none)
        (sel (Nat.beq kind 4) (some (c', ld, s :: obl))
          (sel (Nat.beq kind 5) (sel (band (isFinal s) (fewOK s)) (some (c', ld, obl)) none)
            (sel (Nat.beq kind 6) (leaf2 ld (fun a b => band (isFinal s) (dualOK s a b)) c' obl)
              (sel (Nat.beq kind 7) (leaf2 ld (fun a b => band (isFinal s) (isoOK s a b)) c' obl) none))))))

/-- The walk of a tree of height at most `f`. -/
noncomputable def explore (M : Nat) : Nat → PG → Nat → List Nat → List PG → Res
  | 0, _, _, _, _ => none
  | f + 1, s, c, ld, obl => stepE M (explore M f) s c ld obl

/-- The certificate `c` with the data `ld` of the leaves is a walk of the graph `s` that leaves the graphs
`obls` to other theorems. -/
noncomputable def checkP (M f : Nat) (s : PG) (c : Nat) (ld : List Nat) (obls : List PG) : Bool :=
  match explore M f s c ld [] with
  | some (_, [], o) => decide (o = obls)
  | _ => false

/-! ## A successful walk -/

theorem all_nil {α : Type} {P : α → Prop} : ∀ x, x ∈ ([] : List α) → P x :=
  fun _ h => absurd h List.not_mem_nil

theorem all_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (h : P a) (hl : ∀ x, x ∈ l → P x) :
    ∀ x, x ∈ a :: l → P x := by
  intro x hx
  rcases List.mem_cons.mp hx with h0 | h0
  · rw [h0]
    exact h
  · exact hl x h0

theorem all_append {α : Type} {P : α → Prop} {l m : List α} (hl : ∀ x, x ∈ l → P x) (hm : ∀ x, x ∈ m → P x) :
    ∀ x, x ∈ l ++ m → P x := by
  intro x hx
  rcases List.mem_append.mp hx with h0 | h0
  · exact hl x h0
  · exact hm x h0

/-- A walk that leaves some graphs open establishes `Explored` if these graphs are explored. -/
def RecOK (M : Nat) (rec : PG → Nat → List Nat → List PG → Res) : Prop :=
  ∀ (s : PG) (c : Nat) (ld : List Nat) (obl : List PG) (r : Nat × List Nat × List PG),
    rec s c ld obl = some r →
    ∃ new, r.2.2 = new ++ obl ∧ ((∀ b, b ∈ new → Explored M b) → Explored M s)

theorem kidsLoop_sound {M : Nat} {rec : PG → Nat → List Nat → List PG → Res} (hrec : RecOK M rec)
    (s : PG) (ch : Chosen) (n : Nat) :
    ∀ (ds : List Nat) (c : Nat) (ld : List Nat) (obl : List PG) (r : Nat × List Nat × List PG),
      kidsLoop rec s ch n ds c ld obl = some r →
      ∃ new, r.2.2 = new ++ obl ∧
        ((∀ b, b ∈ new → Explored M b) → ∀ x, x ∈ kidsOf s ch n ds → Explored M x) := by
  intro ds
  induction ds with
  | nil =>
    intro c ld obl r h
    have h2 : (c, ld, obl) = r := Option.some.inj h
    exact ⟨[], by rw [← h2]; rfl, fun _ => all_nil⟩
  | cons desc ds ih =>
    intro c ld obl r h
    cases hc : cand s ch.ys ch.L ch.rest n desc with
    | none =>
      have h1 : kidsLoop rec s ch n (desc :: ds) c ld obl = kidsLoop rec s ch n ds c ld obl := by
        show (match cand s ch.ys ch.L ch.rest n desc with
          | none => kidsLoop rec s ch n ds c ld obl
          | some x =>
            match rec x c ld obl with
            | none => none
            | some r => kidsLoop rec s ch n ds r.1 r.2.1 r.2.2) = _
        rw [hc]
      have h2 : kidsOf s ch n (desc :: ds) = kidsOf s ch n ds := by
        show (match cand s ch.ys ch.L ch.rest n desc with
          | none => kidsOf s ch n ds
          | some c => c :: kidsOf s ch n ds) = _
        rw [hc]
      rw [h1] at h
      rw [h2]
      exact ih c ld obl r h
    | some x =>
      have h2 : kidsOf s ch n (desc :: ds) = x :: kidsOf s ch n ds := by
        show (match cand s ch.ys ch.L ch.rest n desc with
          | none => kidsOf s ch n ds
          | some c => c :: kidsOf s ch n ds) = _
        rw [hc]
      cases hx : rec x c ld obl with
      | none =>
        have h1 : kidsLoop rec s ch n (desc :: ds) c ld obl = none := by
          show (match cand s ch.ys ch.L ch.rest n desc with
            | none => kidsLoop rec s ch n ds c ld obl
            | some x =>
              match rec x c ld obl with
              | none => none
              | some r => kidsLoop rec s ch n ds r.1 r.2.1 r.2.2) = _
          rw [hc]
          show (match rec x c ld obl with
            | none => none
            | some r => kidsLoop rec s ch n ds r.1 r.2.1 r.2.2) = _
          rw [hx]
        rw [h1] at h
        exact absurd h (by simp)
      | some r1 =>
        have h1 : kidsLoop rec s ch n (desc :: ds) c ld obl = kidsLoop rec s ch n ds r1.1 r1.2.1 r1.2.2 := by
          show (match cand s ch.ys ch.L ch.rest n desc with
            | none => kidsLoop rec s ch n ds c ld obl
            | some x =>
              match rec x c ld obl with
              | none => none
              | some r => kidsLoop rec s ch n ds r.1 r.2.1 r.2.2) = _
          rw [hc]
          show (match rec x c ld obl with
            | none => none
            | some r => kidsLoop rec s ch n ds r.1 r.2.1 r.2.2) = _
          rw [hx]
        rw [h1] at h
        obtain ⟨new1, e1, k1⟩ := hrec x c ld obl r1 hx
        obtain ⟨new2, e2, k2⟩ := ih r1.1 r1.2.1 r1.2.2 r h
        refine ⟨new2 ++ new1, by rw [e2, e1, List.append_assoc], fun hall => ?_⟩
        rw [h2]
        exact all_cons (k1 fun b hb => hall b (List.mem_append.mpr (Or.inr hb)))
          (k2 fun b hb => hall b (List.mem_append.mpr (Or.inl hb)))

theorem sizesLoop_sound {M : Nat} {rec : PG → Nat → List Nat → List PG → Res} (hrec : RecOK M rec)
    (s : PG) (ch : Chosen) :
    ∀ (k n c : Nat) (ld : List Nat) (obl : List PG) (r : Nat × List Nat × List PG),
      sizesLoop rec M s ch k n c ld obl = some r →
      ∃ new, r.2.2 = new ++ obl ∧ ∃ j S, j ≤ k ∧ (j < k → skipOK M s (n + j) S ch.fmask = true) ∧
        ((∀ b, b ∈ new → Explored M b) → ∀ x, x ∈ kidsRange s ch j n → Explored M x) := by
  intro k
  induction k with
  | zero =>
    intro n c ld obl r h
    have h2 : (c, ld, obl) = r := Option.some.inj h
    exact ⟨[], by rw [← h2]; rfl, 0, 0, Nat.le_refl 0, fun hlt => absurd hlt (Nat.lt_irrefl 0), fun _ => all_nil⟩
  | succ k ih =>
    intro n c ld obl r h
    cases hsk : isSkip c n with
    | true =>
      have h1 : sizesLoop rec M s ch (k + 1) n c ld obl =
          sel (skipOK M s n (Nat.land (Nat.shiftRight c 4) 65535) ch.fmask) (some (Nat.shiftRight c 24, ld, obl))
            none := by
        show (match isSkip c n with
          | true => sel (skipOK M s n (Nat.land (Nat.shiftRight c 4) 65535) ch.fmask)
              (some (Nat.shiftRight c 24, ld, obl)) none
          | false =>
            match kidsLoop rec s ch n (cands ch.L n) c ld obl with
            | none => none
            | some r => sizesLoop rec M s ch k (n + 1) r.1 r.2.1 r.2.2) = _
        rw [hsk]
      rw [h1] at h
      cases hok : skipOK M s n (Nat.land (Nat.shiftRight c 4) 65535) ch.fmask with
      | false =>
        rw [hok] at h
        exact absurd h (by simp [Kepler.LP.sel_false])
      | true =>
        rw [hok] at h
        have h2 : (Nat.shiftRight c 24, ld, obl) = r := Option.some.inj h
        exact ⟨[], by rw [← h2]; rfl, 0, Nat.land (Nat.shiftRight c 4) 65535, Nat.zero_le _,
          fun _ => hok, fun _ => all_nil⟩
    | false =>
      cases hkl : kidsLoop rec s ch n (cands ch.L n) c ld obl with
      | none =>
        have h1 : sizesLoop rec M s ch (k + 1) n c ld obl = none := by
          show (match isSkip c n with
            | true => sel (skipOK M s n (Nat.land (Nat.shiftRight c 4) 65535) ch.fmask)
                (some (Nat.shiftRight c 24, ld, obl)) none
            | false =>
              match kidsLoop rec s ch n (cands ch.L n) c ld obl with
              | none => none
              | some r => sizesLoop rec M s ch k (n + 1) r.1 r.2.1 r.2.2) = _
          rw [hsk]
          show (match kidsLoop rec s ch n (cands ch.L n) c ld obl with
            | none => none
            | some r => sizesLoop rec M s ch k (n + 1) r.1 r.2.1 r.2.2) = _
          rw [hkl]
        rw [h1] at h
        exact absurd h (by simp)
      | some r1 =>
        have h1 : sizesLoop rec M s ch (k + 1) n c ld obl = sizesLoop rec M s ch k (n + 1) r1.1 r1.2.1 r1.2.2 := by
          show (match isSkip c n with
            | true => sel (skipOK M s n (Nat.land (Nat.shiftRight c 4) 65535) ch.fmask)
                (some (Nat.shiftRight c 24, ld, obl)) none
            | false =>
              match kidsLoop rec s ch n (cands ch.L n) c ld obl with
              | none => none
              | some r => sizesLoop rec M s ch k (n + 1) r.1 r.2.1 r.2.2) = _
          rw [hsk]
          show (match kidsLoop rec s ch n (cands ch.L n) c ld obl with
            | none => none
            | some r => sizesLoop rec M s ch k (n + 1) r.1 r.2.1 r.2.2) = _
          rw [hkl]
        rw [h1] at h
        obtain ⟨new1, e1, k1⟩ := kidsLoop_sound hrec s ch n (cands ch.L n) c ld obl r1 hkl
        obtain ⟨new2, e2, j, S, hj, hs, k2⟩ := ih (n + 1) r1.1 r1.2.1 r1.2.2 r h
        refine ⟨new2 ++ new1, by rw [e2, e1, List.append_assoc], j + 1, S, Nat.succ_le_succ hj, ?_, fun hall => ?_⟩
        · intro hlt
          have e : n + (j + 1) = n + 1 + j := by omega
          rw [e]
          exact hs (by omega)
        · show ∀ x, x ∈ kidsOf s ch n (cands ch.L n) ++ kidsRange s ch j (n + 1) → Explored M x
          exact all_append (k1 fun b hb => hall b (List.mem_append.mpr (Or.inr hb)))
            (k2 fun b hb => hall b (List.mem_append.mpr (Or.inl hb)))

theorem leaf2_sound {ld : List Nat} {f : Nat → Nat → Bool} {c : Nat} {obl : List PG}
    {r : Nat × List Nat × List PG} (h : leaf2 ld f c obl = some r) :
    r.2.2 = obl ∧ ∃ a b, f a b = true := by
  unfold leaf2 at h
  split at h
  · next a b ld' =>
    cases hf : f a b with
    | false =>
      rw [hf] at h
      exact absurd h (by simp [Kepler.LP.sel_false])
    | true =>
      rw [hf] at h
      have h2 : (c, ld', obl) = r := Option.some.inj h
      exact ⟨by rw [← h2], a, b, hf⟩
  · exact absurd h (by simp)

theorem band_true {a b : Bool} (h : band a b = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide)

theorem stepE_sound {M : Nat} {rec : PG → Nat → List Nat → List PG → Res} (hrec : RecOK M rec) :
    RecOK M (stepE M rec) := by
  intro s c ld obl r h
  unfold stepE at h
  simp only [Kepler.LP.frc_eq] at h
  generalize Nat.land c 15 = kind at h
  generalize Nat.land (Nat.shiftRight c 4) 65535 = pay at h
  generalize Nat.shiftRight c 24 = c' at h
  cases h0 : Nat.beq kind 0 with
  | true =>
    rw [h0, Kepler.LP.sel_true] at h
    cases hch : chosen s with
    | none =>
      rw [hch] at h
      exact absurd h (by simp)
    | some ch =>
      rw [hch] at h
      obtain ⟨new, e, j, S, hj, hs, hk⟩ := sizesLoop_sound hrec s ch (M - 2) 3 c' ld obl r h
      exact ⟨new, e, fun hall => Explored.node j S hch hj hs (hk hall)⟩
  | false =>
    rw [h0, Kepler.LP.sel_false] at h
    cases h1 : Nat.beq kind 1 with
    | true =>
      rw [h1, Kepler.LP.sel_true] at h
      cases hk : killOK M s pay with
      | false =>
        rw [hk] at h
        exact absurd h (by simp [Kepler.LP.sel_false])
      | true =>
        rw [hk] at h
        have h2 : (c', ld, obl) = r := Option.some.inj h
        exact ⟨[], by rw [← h2]; rfl, fun _ => Explored.kill pay hk⟩
    | false =>
      rw [h1, Kepler.LP.sel_false] at h
      cases h2 : Nat.beq kind 2 with
      | true =>
        rw [h2, Kepler.LP.sel_true] at h
        cases hk : boundOK M s pay with
        | false =>
          rw [hk] at h
          exact absurd h (by simp [Kepler.LP.sel_false])
        | true =>
          rw [hk] at h
          have h3 : (c', ld, obl) = r := Option.some.inj h
          exact ⟨[], by rw [← h3]; rfl, fun _ => Explored.bound pay hk⟩
      | false =>
        rw [h2, Kepler.LP.sel_false] at h
        cases h4 : Nat.beq kind 4 with
        | true =>
          rw [h4, Kepler.LP.sel_true] at h
          have h3 : (c', ld, s :: obl) = r := Option.some.inj h
          exact ⟨[s], by rw [← h3]; rfl, fun hall => hall s List.mem_cons_self⟩
        | false =>
          rw [h4, Kepler.LP.sel_false] at h
          cases h5 : Nat.beq kind 5 with
          | true =>
            rw [h5, Kepler.LP.sel_true] at h
            cases hk : band (isFinal s) (fewOK s) with
            | false =>
              rw [hk] at h
              exact absurd h (by simp [Kepler.LP.sel_false])
            | true =>
              rw [hk] at h
              have h3 : (c', ld, obl) = r := Option.some.inj h
              obtain ⟨hf, hw⟩ := band_true hk
              exact ⟨[], by rw [← h3]; rfl, fun _ => Explored.few hf hw⟩
          | false =>
            rw [h5, Kepler.LP.sel_false] at h
            cases h6 : Nat.beq kind 6 with
            | true =>
              rw [h6, Kepler.LP.sel_true] at h
              obtain ⟨e, a, b, hab⟩ := leaf2_sound h
              obtain ⟨hf, hw⟩ := band_true hab
              exact ⟨[], by rw [e]; rfl, fun _ => Explored.dual a b hf hw⟩
            | false =>
              rw [h6, Kepler.LP.sel_false] at h
              cases h7 : Nat.beq kind 7 with
              | true =>
                rw [h7, Kepler.LP.sel_true] at h
                obtain ⟨e, a, b, hab⟩ := leaf2_sound h
                obtain ⟨hf, hw⟩ := band_true hab
                exact ⟨[], by rw [e]; rfl, fun _ => Explored.iso a b hf hw⟩
              | false =>
                rw [h7, Kepler.LP.sel_false] at h
                exact absurd h (by simp)

theorem explore_sound (M : Nat) : ∀ f : Nat, RecOK M (explore M f) := by
  intro f
  induction f with
  | zero =>
    intro s c ld obl r h
    exact absurd (show (none : Res) = some r from h) (by simp)
  | succ f ih =>
    intro s c ld obl r h
    exact stepE_sound ih s c ld obl r h

/-- **A walk whose open graphs are explored.** -/
theorem explored_of_checkP {M f : Nat} {s : PG} {c : Nat} {ld : List Nat} {obls : List PG}
    (h : checkP M f s c ld obls = true) (hp : ∀ x, x ∈ obls → Explored M x) : Explored M s := by
  unfold checkP at h
  split at h
  · next c' o heq =>
    have ho : o = obls := of_decide_eq_true h
    obtain ⟨new, e, hk⟩ := explore_sound M f s c ld [] (c', [], o) heq
    have hn : new = obls := by
      have e' : o = new ++ [] := e
      rw [← ho, e', List.append_nil]
    exact hk (hn ▸ hp)
  · exact absurd h (by simp)

end Kepler.Tame
