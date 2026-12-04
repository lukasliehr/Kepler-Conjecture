import Kepler.LP.Model

/-!
# (C3) Linear programs: the branches of a graph

The branch without data of a graph (`init`), the deductions (`propagate`) and the split rules (`applySplit`) of
Section 9 of the text, as in `Certificates/LinearPrograms/src/lpbranch.py`.

* `propagate`: the edges of a small triangle are at most `2.25`; a triangle with an edge of length at least
  `2.25` is big; for 13 nodes, `Σ (|v| - 2) ≤ 0.52` bounds the number of nodes with `|v| ≥ 2.18` or `≥ 2.36`
  and, if one of them is `≥ 2.36` or two are `≥ 2.18`, forces the others below `2.18` resp. `2.36`. The result
  is `none` if the branch is contradictory.
* `applySplit br r`: the branches that replace `br` under the rule `r`, or `none` if the rule does not apply.
  Every contravening packing that realizes `br` realizes one of them.
-/

namespace Kepler.LP

/-! ## The branch without data -/

/-- A face of the graph without data. -/
def piece (ns : List Nat) (k : FKind) : Face := ⟨ns, k, false, false⟩

/-- The branch without data of a graph, which is given by the list of its faces. -/
def init (g : List (List Nat)) : Branch := ⟨g.map fun ns => piece ns .std, 0, 0, 0, 0, 0, 0⟩

/-! ## Sets of edges -/

/-- The edges of a face from the node `a` on; `first` is the first node of the face. -/
noncomputable def edgeMaskAux (first : Nat) : List Nat → Nat
  | [] => 0
  | [a] => setBit 0 (ecode a first)
  | a :: b :: l => Nat.lor (setBit 0 (ecode a b)) (edgeMaskAux first (b :: l))

/-- The set of the edges of a face. -/
noncomputable def edgeMask : List Nat → Nat
  | [] => 0
  | a :: l => edgeMaskAux a (a :: l)

/-- The set of the edges of the faces of a branch. -/
noncomputable def allEdges : List Face → Nat
  | [] => 0
  | f :: fs => Nat.lor (edgeMask f.nodes) (allEdges fs)

/-- A triangle of the graph. -/
noncomputable def isStd3 (f : Face) : Bool := band f.kind.isStd (Nat.beq (len f.nodes) 3)

/-! ## Deductions -/

/-- The edges of the small triangles. -/
noncomputable def smallEdges : List Face → Nat
  | [] => 0
  | f :: fs => Nat.lor (sel (band (isStd3 f) f.small) (edgeMask f.nodes) 0) (smallEdges fs)

/-- The triangles of the graph with an edge of the set `long` become big. -/
noncomputable def markBig (long : Nat) : List Face → List Face
  | [] => []
  | f :: fs =>
    sel (band (isStd3 f) (Nat.blt 0 (Nat.land (edgeMask f.nodes) long))) ⟨f.nodes, f.kind, true, f.small⟩ f ::
      markBig long fs

/-- The branch with the deductions, or `none` if it is contradictory. -/
noncomputable def propagate (br : Branch) : Option Branch :=
  let se := smallEdges br.faces
  sel (bor (Nat.blt 0 (Nat.land se br.long)) (Nat.blt 0 (Nat.land br.short br.long))) none
    (let fs := markBig br.long br.faces
     let short := Nat.lor br.short se
     let nm := nodeMask br.faces
     sel (Nat.beq (popc nm 16) 13)
       (let highish := diffM (diffM br.hi br.mid) br.top
        let ch := popc br.top 16
        let cm := Nat.add (popc br.mid 16) (popc highish 16)
        sel (Nat.blt 52 (Nat.add (Nat.mul 36 ch) (Nat.mul 18 cm))) none
          (sel (bor (Nat.blt 0 ch) (Nat.ble 2 cm))
            (some ⟨fs, Nat.lor br.lo (diffM nm br.hi), br.hi, Nat.lor br.mid highish, br.top, short, br.long⟩)
            (some ⟨fs, br.lo, br.hi, br.mid, br.top, short, br.long⟩)))
       (some ⟨fs, br.lo, br.hi, br.mid, br.top, short, br.long⟩))

/-! ## The split rules -/

/-- The split rules.

* `face`: the first face of the kind `std` with more than three nodes is replaced by its alternatives
  (quadrilateral: 5, pentagon: 11, hexagon: 7).
* `tri j`: the triangle `j` of the graph is big or small.
* `node v`: `|v| ≤ 2.18` or `|v| ≥ 2.18`.
* `mid v`: for `|v| ≥ 2.18`: `|v| ≤ 2.36` or `|v| ≥ 2.36`.
* `edge a b`: the edge `{a, b}` has length at most `2.25` or at least `2.25`. -/
inductive Rule where
  | face
  | tri (j : Nat)
  | node (v : Nat)
  | mid (v : Nat)
  | edge (a b : Nat)
  deriving DecidableEq

/-- The list rotated by `i`. -/
def rotl (xs : List Nat) (i : Nat) : List Nat := xs.drop i ++ xs.take i

/-- A quadrilateral cut along the diagonal from its first to its third node: two triangles of the kind `k`,
each with its apex first. -/
def quad1 (k : FKind) : List Nat → List Face
  | [y0, y1, y2, y3] => [piece [y1, y2, y0] k, piece [y3, y0, y2] k]
  | _ => []

/-- A pentagon cut along the diagonal from its first to its third node: a flat triangle and a quadrilateral. -/
def pent1 : List Nat → List Face
  | [y0, y1, y2, y3, y4] => [piece [y1, y2, y0] .ff, piece [y4, y0, y2, y3] .apex4]
  | _ => []

/-- A pentagon cut along two diagonals from its third node: two flat triangles and an A-triangle. -/
def pent2 : List Nat → List Face
  | [y0, y1, y2, y3, y4] => [piece [y1, y2, y0] .ff, piece [y2, y4, y0] .af, piece [y3, y4, y2] .ff]
  | _ => []

/-- A hexagon cut along the diagonal from its first to its third node: a flat triangle and a pentagon. -/
def hex1 : List Nat → List Face
  | [y0, y1, y2, y3, y4, y5] => [piece [y1, y2, y0] .ff, piece [y5, y0, y2, y3, y4] .apex5]
  | _ => []

/-- The alternatives of a face of the graph with four, five or six nodes: the lists of its pieces. -/
def alts (ns : List Nat) : Option (List (List Face)) :=
  match ns.length with
  | 4 => some [quad1 .ff (rotl ns 0), quad1 .ff (rotl ns 1), quad1 .sf (rotl ns 0), quad1 .sf (rotl ns 1),
      [piece ns .diag3]]
  | 5 => some ([piece ns .flatFree] ::
      ([0, 1, 2, 3, 4].map fun i => pent1 (rotl ns i)) ++ ([0, 1, 2, 3, 4].map fun i => pent2 (rotl ns i)))
  | 6 => some ([piece ns .flatFree] :: [0, 1, 2, 3, 4, 5].map fun i => hex1 (rotl ns i))
  | _ => none

/-- The faces before the first face of the kind `std` with more than three nodes, this face, the faces after
it. -/
def firstCut : List Face → Option (List Face × Face × List Face)
  | [] => none
  | f :: fs =>
    match f.kind.isStd && Nat.blt 3 f.nodes.length with
    | true => some ([], f, fs)
    | false =>
      match firstCut fs with
      | none => none
      | some (pre, g, suf) => some (f :: pre, g, suf)

/-- The list with `g` applied to its entry `n`. -/
def setAt (g : Face → Face) : List Face → Nat → List Face
  | [], _ => []
  | f :: fs, 0 => g f :: fs
  | f :: fs, n + 1 => f :: setAt g fs n

/-- The face with the index `n`, if it is a triangle of the graph. -/
noncomputable def std3At : List Face → Nat → Bool
  | [], _ => false
  | f :: _, 0 => isStd3 f
  | _ :: fs, n + 1 => std3At fs n

/-- The branches that replace `br` under a rule, or `none` if the rule does not apply. -/
noncomputable def applySplit (br : Branch) : Rule → Option (List Branch)
  | .face =>
    match firstCut br.faces with
    | none => none
    | some (pre, f, suf) =>
      match alts f.nodes with
      | none => none
      | some as =>
        some (as.map fun ps => ⟨pre ++ ps ++ suf, br.lo, br.hi, br.mid, br.top, br.short, br.long⟩)
  | .tri j =>
    match std3At br.faces j with
    | false => none
    | true =>
      some [⟨setAt (fun f => ⟨f.nodes, f.kind, true, f.small⟩) br.faces j, br.lo, br.hi, br.mid, br.top, br.short, br.long⟩,
        ⟨setAt (fun f => ⟨f.nodes, f.kind, f.big, true⟩) br.faces j, br.lo, br.hi, br.mid, br.top, br.short, br.long⟩]
  | .node v =>
    match nb (nodeMask br.faces) v with
    | false => none
    | true =>
      some [⟨br.faces, setBit br.lo v, br.hi, br.mid, br.top, br.short, br.long⟩,
        ⟨br.faces, br.lo, setBit br.hi v, br.mid, br.top, br.short, br.long⟩]
  | .mid v =>
    match nb br.hi v with
    | false => none
    | true =>
      some [⟨br.faces, br.lo, br.hi, setBit br.mid v, br.top, br.short, br.long⟩,
        ⟨br.faces, br.lo, br.hi, br.mid, setBit br.top v, br.short, br.long⟩]
  | .edge a b =>
    match nb (allEdges br.faces) (ecode a b) with
    | false => none
    | true =>
      some [⟨br.faces, br.lo, br.hi, br.mid, br.top, setBit br.short (ecode a b), br.long⟩,
        ⟨br.faces, br.lo, br.hi, br.mid, br.top, br.short, setBit br.long (ecode a b)⟩]

end Kepler.LP
