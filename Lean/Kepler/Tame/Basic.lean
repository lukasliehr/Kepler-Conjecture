import Kepler.LP.Basic

/-!
# (C2) Tame plane graphs: partial plane graphs and their generation (`Init` only)

**The claim** (Section 8 of the text, Computation `comp:classification`): every tame plane graph is isomorphic to
one of the 19,482 graphs of the list.

The generation of plane graphs is the one of Nipkow, Bauer and Schultz (`tamegen.c`): a partial plane graph has
final and nonfinal faces; a step fills one nonfinal face at one of its vertices with a new final face of 3 to `M`
vertices, in all possible ways; a graph without nonfinal faces is final. This file has the partial plane graphs
(`PG`), the seed (`seed`), the choice of the face and the vertex (`choose`) and one way of filling (`cand`).

* The nonfinal face that is filled is the first shortest one, and it is filled at its first vertex with the most
  faces. It is rotated so that this vertex comes first: `ys = [y₀, ..., y_{L-1}]`.
* A candidate of `n` vertices is a number `desc` of `n - 2` items of 4 bits: `0` is a new vertex, `o` is the
  vertex `y_o` of the face (`1 ≤ o ≤ L - 2`, increasing). The new final face is `y₀`, the vertices of the items,
  `y_{L-1}`. Between two consecutive old vertices `y_o`, `y_{o'}` of the new face with `k` new vertices
  `w₁, ..., w_k` between them, the nonfinal face `w_k, ..., w₁, y_o, ..., y_{o'}` is cut off, unless `k = 0` and
  `o' = o + 1`. A candidate is not valid if it has more than 15 vertices or joins two old vertices that are
  adjacent already.

A face carries its set of vertices and its length as one number (`code`), and a graph carries the set of its
edges (`adj`), the number of faces of every vertex (`cnt`) and the sum of the weights `d` of its final faces
(`base`). `adj` and `cnt` are used by the generation only (for the validity of a candidate and for the choice of
the vertex); the tests of `Check.lean` read the faces.
-/

namespace Kepler.Tame

open Kepler.LP (frc sel band bor nb nth len BT)

/-! ## Faces -/

/-- The set of the entries of a list of numbers, as a set of bits. -/
noncomputable def maskOf : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.lor (Nat.shiftLeft 1 a) ih)

/-- A face: its vertices in cyclic order, and its set of vertices plus `65536` times its length. -/
structure Face where
  vs : List Nat
  code : Nat
  deriving DecidableEq

/-- The code of a list of vertices. -/
noncomputable def codeOf (vs : List Nat) : Nat := Nat.add (maskOf vs) (Nat.mul 65536 (len vs))

/-- The face with the vertices `vs`. -/
noncomputable def mkF (vs : List Nat) : Face := frc (codeOf vs) fun c => ⟨vs, c⟩

/-- The length of a face. -/
noncomputable def Face.len (f : Face) : Nat := Nat.shiftRight f.code 16

/-- The vertex `v < 16` lies on the face. -/
noncomputable def Face.has (f : Face) (v : Nat) : Bool := nb f.code v

/-- The weight `d` of a face of length `n` in units of `10⁻⁴` (the constants of the list of Flyspeck:
`d(3) = 0`, `d(4) = 0.2058`, `d(5) = 0.4819`, `d(6) = 0.712`). -/
noncomputable def dW (n : Nat) : Nat :=
  sel (Nat.ble n 3) 0 (sel (Nat.beq n 4) 2058 (sel (Nat.beq n 5) 4819 7120))

/-- The target `1.541` in units of `10⁻⁴`. -/
def TGT : Nat := 15410

/-! ## Partial plane graphs -/

/-- A partial plane graph: the number of vertices, the final faces (the last one first), the nonfinal faces,
the set of edges (the bits `16 a + b` and `16 b + a`), the numbers of faces of the vertices (16 bits each) and
the sum of the weights `d` of the final faces. -/
structure PG where
  nv : Nat
  fin : List Face
  non : List Face
  adj : Nat
  cnt : Nat
  base : Nat
  deriving DecidableEq

/-- The two bits of the edge `{a, b}`. -/
noncomputable def edgeBits (a b : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 a) b)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 b) a))

/-- One unit in the field of every vertex of the list. -/
noncomputable def spread : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add (Nat.shiftLeft 1 (Nat.mul 16 a)) ih)

/-- The numbers `n - 1, ..., 0`. -/
noncomputable def downTo : Nat → List Nat :=
  Nat.rec (motive := fun _ => List Nat) [] (fun n ih => n :: ih)

/-- The numbers `k, ..., k + n - 1`. -/
noncomputable def upFrom : Nat → Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun _ ih k => k :: ih (Nat.add k 1))

/-- The edges of the polygon `0, ..., m - 1`. -/
noncomputable def polyAdj (m : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun i ih => Nat.lor (edgeBits i (Nat.mod (Nat.add i 1) m)) ih)

/-- The seed: the final face `0, ..., m - 1` and the nonfinal face `m - 1, ..., 0`. -/
noncomputable def seed (m : Nat) : PG :=
  ⟨m, [mkF (upFrom m 0)], [mkF (downTo m)], polyAdj m m, Nat.mul 2 (spread (downTo m)), dW m⟩

/-- A graph without nonfinal faces. -/
noncomputable def isFinal (s : PG) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) s.non

/-! ## The choice of the face and the vertex -/

/-- The least length of a face of the list (`99` for the empty list). -/
noncomputable def minLen : List Face → Nat :=
  List.rec (motive := fun _ => Nat) 99 (fun f _ ih => sel (Nat.ble f.len ih) f.len ih)

/-- `K f rest` for the first face `f` of length `L` and the other faces in their order; `bad` if there is
none. -/
noncomputable def pickLen {α : Type} (L : Nat) : List Face → (Face → List Face → α) → α → α :=
  List.rec (motive := fun _ => (Face → List Face → α) → α → α) (fun _ bad => bad)
    (fun f fs ih K bad => sel (Nat.beq f.len L) (K f fs) (ih (fun g rest => K g (f :: rest)) bad))

/-- The position of the first entry of the list with the largest field of `cnt`: `K pos` for the list from
the position `i` on, with the best field `bc` (plus one) and its position `bp` so far. -/
noncomputable def bestPos {α : Type} (cnt : Nat) : List Nat → Nat → Nat → Nat → (Nat → α) → α :=
  List.rec (motive := fun _ => Nat → Nat → Nat → (Nat → α) → α) (fun _ _ bp K => K bp)
    (fun x _ ih i bc bp K =>
      frc (Nat.add (Nat.land (Nat.shiftRight cnt (Nat.mul 16 x)) 65535) 1) fun c =>
      sel (Nat.blt bc c) (ih (Nat.add i 1) c i K) (ih (Nat.add i 1) bc bp K))

/-- The list without its first `n` entries. -/
noncomputable def dropN : Nat → List Nat → List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat) (fun l => l)
    (fun _ ih l => List.rec (motive := fun _ => List Nat) [] (fun _ t _ => ih t) l)

/-- The first `n` entries of the list, before `acc`. -/
noncomputable def takeN : Nat → List Nat → List Nat → List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat → List Nat) (fun _ acc => acc)
    (fun _ ih l acc => List.rec (motive := fun _ => List Nat) acc (fun a t _ => a :: ih t acc) l)

/-- The list `l` before `acc`. -/
noncomputable def app (l acc : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) acc (fun a _ ih => a :: ih) l

/-- The list rotated so that the entry at the position `p` comes first. -/
noncomputable def rot (l : List Nat) (p : Nat) : List Nat := app (dropN p l) (takeN p l [])

/-- The choice: `K ys L rest fmask` for the first shortest nonfinal face, rotated so that its first vertex with
the most faces comes first, its length, the other nonfinal faces and its set of vertices; `bad` for a final
graph. -/
noncomputable def choose {α : Type} (s : PG) (K : List Nat → Nat → List Face → Nat → α) (bad : α) : α :=
  frc (minLen s.non) fun L =>
    pickLen L s.non (fun f rest =>
      bestPos s.cnt f.vs 0 0 0 fun p => K (rot f.vs p) L rest (Nat.land f.code 65535)) bad

/-! ## One candidate -/

/-- The state of the walk along the face that is filled.

* `tail`: the face from the last old vertex of the new face on; `o`: the offset of this vertex.
* `run`: the new vertices since then, the last one first; `k`: the number of all new vertices.
* `face`: the vertices of the new face so far, the last one first.
* `cuts`: the faces cut off so far, the last one first; `spr`: the sum of their `spread`.
* `edges`: the new edges. -/
structure Walk where
  tail : List Nat
  o : Nat
  run : List Nat
  k : Nat
  face : List Nat
  cuts : List Face
  spr : Nat
  edges : Nat

/-- The first entry of a list (`0` for the empty list). -/
noncomputable def hd (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ _ => a) l

/-- A new vertex is added to the new face. -/
noncomputable def walkNew {α : Type} (s : PG) (w : Walk) (K : Walk → α) (bad : α) : α :=
  frc (Nat.add s.nv w.k) fun v =>
    sel (Nat.blt v 15)
      (K ⟨w.tail, w.o, v :: w.run, Nat.add w.k 1, v :: w.face, w.cuts, w.spr,
        Nat.lor w.edges (edgeBits (hd w.face) v)⟩)
      bad

/-- The list is empty. -/
noncomputable def isNil (l : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) l

/-- The old vertex `x` at the offset `o2` is added to the new face. If no new vertex lies between the last old
vertex and `x` and `x` is the next vertex of the face, nothing is cut off. Otherwise the candidate is not valid
if no new vertex lies between and the two old vertices are adjacent already; else a face is cut off. -/
noncomputable def walkOld {α : Type} (s : PG) (w : Walk) (o2 : Nat) (K : Walk → α) (bad : α) : α :=
  frc (Nat.sub o2 w.o) fun dlt =>
  (fun (tl : List Nat) =>
    frc (hd tl) fun x =>
    sel (band (isNil w.run) (Nat.beq dlt 1))
      (K ⟨tl, o2, [], w.k, x :: w.face, w.cuts, w.spr, w.edges⟩)
      (sel (band (isNil w.run) (nb s.adj (Nat.add (Nat.mul 16 (hd w.face)) x))) bad
        ((fun (cut : List Nat) =>
          K ⟨tl, o2, [], w.k, x :: w.face, mkF cut :: w.cuts, Nat.add w.spr (spread cut),
            Nat.lor w.edges (edgeBits (hd w.face) x)⟩)
          (app w.run (takeN (Nat.add dlt 1) w.tail [])))))
    (dropN dlt w.tail)

/-- The walk along the items `t, ..., n - 3` of the candidate `desc`, then the last vertex `y_{L-1}`. -/
noncomputable def walkItems {α : Type} (s : PG) (L desc : Nat) :
    Nat → Nat → Walk → (Walk → α) → α → α :=
  Nat.rec (motive := fun _ => Nat → Walk → (Walk → α) → α → α)
    (fun _ w K bad => walkOld s w (Nat.sub L 1) K bad)
    (fun _ ih t w K bad =>
      frc (Nat.land (Nat.shiftRight desc (Nat.mul 4 t)) 15) fun item =>
      sel (Nat.beq item 0)
        (walkNew s w (fun w' => ih (Nat.add t 1) w' K bad) bad)
        (walkOld s w item (fun w' => ih (Nat.add t 1) w' K bad) bad))

/-- The list reversed, before `acc`. -/
noncomputable def revApp (l : List Nat) : List Nat → List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc) (fun a _ ih acc => ih (a :: acc)) l

/-- The faces reversed, before `acc`. -/
noncomputable def revFaces (l : List Face) : List Face → List Face :=
  List.rec (motive := fun _ => List Face → List Face) (fun acc => acc) (fun a _ ih acc => ih (a :: acc)) l

/-- The faces `l` before `acc`. -/
noncomputable def appFaces (l acc : List Face) : List Face :=
  List.rec (motive := fun _ => List Face) acc (fun a _ ih => a :: ih) l

/-- The graph after a walk: the new final face of `n` vertices replaces the face with the vertices `ys`. -/
noncomputable def finish (s : PG) (ys : List Nat) (rest : List Face) (n : Nat) (w : Walk) : PG :=
  (fun (vs : List Nat) =>
    ⟨Nat.add s.nv w.k, mkF vs :: s.fin, appFaces rest (revFaces w.cuts []), Nat.lor s.adj w.edges,
      Nat.add (Nat.sub s.cnt (spread ys)) (Nat.add (spread vs) w.spr), Nat.add s.base (dW n)⟩)
    (revApp w.face [])

/-- **A candidate**: the graph `s` with the face `ys` (of length `L`) filled by a final face of `n` vertices as
the number `desc` says; `none` if the candidate is not valid. `rest` are the other nonfinal faces. -/
noncomputable def cand (s : PG) (ys : List Nat) (L : Nat) (rest : List Face) (n desc : Nat) : Option PG :=
  walkItems s L desc (Nat.sub n 2) 0 ⟨ys, 0, [], 0, [hd ys], [], 0, 0⟩
    (fun w => some (finish s ys rest n w)) none

end Kepler.Tame
