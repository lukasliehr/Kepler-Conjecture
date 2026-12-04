/-!
# (C3) Linear programs: branches, variables, rows (`Init` only)

**The claim** (Section 9 of the text, Computation `comp:lp`). For each of the 19,482 graphs there is a finite
tree of branches, obtained from the branch without data by the split rules, each of whose leaves is empty or has
an infeasible linear program; the infeasibility is certified by nonnegative integer multipliers of the rows.

This file has the data of the model:

* `Face`, `Branch`: a branch of a graph is a list of faces (pieces) with their kinds, and the classes of nodes
  and edges, as sets of bits.
* `Var`: the variables of the linear program of a branch.
* `Row`: a row `Σ c·v - Σ c'·v' ≥ rp - rn` with natural coefficients (the coefficients of the model times the
  common denominator `D` of `Data.lean`).
* `Sym`, `DSet`, `Fam`: an inequality family of Flyspeck's model `body.mod`: a kind of darts and a linear
  inequality in the fourteen quantities of a dart.
* `Head`, `RowId`: the names of the rows of the model.

All functions of the linear programs are written for evaluation in the kernel: every number that is used more
than once is first evaluated to a numeral (`frc`), and the frequent functions are recursors.
-/

namespace Kepler.LP

/-! ## Evaluation once -/

/-- `F v`, with the value of `v` as a numeral: the recursor needs the numeral of `v + 1` before it can take a
step. -/
noncomputable def frc {α : Type} (v : Nat) (F : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (F 0) (fun m _ => F m) (Nat.add v 1)

theorem frc_eq {α : Type} (v : Nat) (F : Nat → α) : frc v F = F v := rfl

/-- `x` if `b`, else `y`. -/
noncomputable def sel {α : Type} (b : Bool) (x y : α) : α := Bool.rec (motive := fun _ => α) y x b

theorem sel_true {α : Type} (x y : α) : sel true x y = x := rfl
theorem sel_false {α : Type} (x y : α) : sel false x y = y := rfl

/-- `a` and `b`; `b` is evaluated only if `a` holds. -/
noncomputable def band (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a

/-- `a` or `b`; `b` is evaluated only if `a` fails. -/
noncomputable def bor (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) b true a

/-- The bit `i` of `m`. -/
noncomputable def nb (m i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1

/-- `m` with the bit `i`. -/
def setBit (m i : Nat) : Nat := Nat.lor m (Nat.shiftLeft 1 i)

/-- The bits of `x` that are not bits of `y`. -/
def diffM (x y : Nat) : Nat := Nat.xor x (Nat.land x y)

/-- The number of the edge `{a, b}` in a set of edges. -/
noncomputable def ecode (a b : Nat) : Nat :=
  sel (Nat.ble a b) (Nat.add (Nat.mul 16 a) b) (Nat.add (Nat.mul 16 b) a)

/-- The edge `{a, b}` belongs to the set `m`. -/
noncomputable def eb (m a b : Nat) : Bool := nb m (ecode a b)

/-- The entry `n` of a list of numbers (`0` beyond its end). -/
noncomputable def nth (l : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun a _ ih n => Nat.rec (motive := fun _ => Nat) a (fun m _ => ih m) n) l

/-- The length of a list of numbers. -/
noncomputable def len (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.add ih 1) l

/-- A table with numbers as keys: `node c l r` has the keys below `c` in `l` and the others in `r`. -/
inductive BT (α : Type) where
  | leaf (x : α)
  | node (c : Nat) (l r : BT α)

/-- The entry of a table with the key `k`. -/
noncomputable def BT.get {α : Type} : BT α → Nat → α :=
  BT.rec (motive := fun _ => Nat → α) (fun x _ => x) (fun c _ _ il ir k => sel (Nat.blt k c) (il k) (ir k))

/-! ## Faces and branches -/

/-- The kinds of the faces of a branch (Section 9 of the text; the names of Flyspeck's model in brackets).

* `std`: a face of the graph without a choice of an alternative.
* `flatFree` [`std56_flat_free`]: a pentagon or hexagon all of whose diagonals are at least `√8`: (Pa), (Hb).
* `diag3` [`std4_diag3`]: a quadrilateral with both diagonals at least `3`: (Qc).
* `ff` [`apex_flat`]: a flat triangle; its first node is the apex, opposite to the cut edge, which has a length
  in `[2.52, √8]`.
* `sf` [`apex_sup_flat`]: a super-flat triangle: the cut edge has a length in `[√8, 3]`: (Qb).
* `af` [`apex_A`]: the triangle between two flat triangles of a pentagon: (Pc).
* `apex4`: the quadrilateral that remains of a pentagon: (Pb). `apex5`: the pentagon that remains of a hexagon:
  (Ha). -/
inductive FKind where
  | std | flatFree | diag3 | ff | sf | af | apex4 | apex5
  deriving DecidableEq

/-- A face of the graph that is not cut. -/
def FKind.isFace : FKind → Bool
  | .std => true | .flatFree => true | .diag3 => true | _ => false
def FKind.isStd : FKind → Bool
  | .std => true | _ => false
def FKind.isFlatFree : FKind → Bool
  | .flatFree => true | _ => false
def FKind.isDiag3 : FKind → Bool
  | .diag3 => true | _ => false
def FKind.isFF : FKind → Bool
  | .ff => true | _ => false
def FKind.isSF : FKind → Bool
  | .sf => true | _ => false
def FKind.isAF : FKind → Bool
  | .af => true | _ => false
def FKind.isApex4 : FKind → Bool
  | .apex4 => true | _ => false
def FKind.isApex5 : FKind → Bool
  | .apex5 => true | _ => false

/-- A face of a branch: its nodes in the cyclic order of the graph, its kind, and for a triangle of the graph
whether its perimeter is known to be at least `6.25` (`big`) or at most `6.25` (`small`). -/
structure Face where
  nodes : List Nat
  kind : FKind
  big : Bool
  small : Bool
  deriving DecidableEq

/-- A branch of a graph: the faces, and sets of nodes and of edges as sets of bits.

* `lo`, `hi`: the nodes `v` with `|v| ≤ 2.18`, with `|v| ≥ 2.18` (the bit `v`).
* `mid`, `top`: the nodes with `|v| ≤ 2.36`, with `|v| ≥ 2.36`, among those of `hi`.
* `short`, `long`: the edges `{a, b}` of length at most `2.25`, at least `2.25` (the bit `ecode a b`). -/
structure Branch where
  faces : List Face
  lo : Nat
  hi : Nat
  mid : Nat
  top : Nat
  short : Nat
  long : Nat
  deriving DecidableEq

/-! ## Variables and rows -/

/-- The variables of the linear program of a branch.

* `yn i`: the length `|v_i|` of the node `i`.
* `ye a b` (`a < b`): the length of the edge `{a, b}` of a face of the branch.
* `az j t`: the angle of the face `j` at its node at the position `t`; `rh j t`: this angle times `ρ(|v|)`.
* `sol j`: the area `σ` of the face `j`; `tau j`: its `τ`. -/
inductive Var where
  | yn (i : Nat)
  | ye (a b : Nat)
  | az (j t : Nat)
  | rh (j t : Nat)
  | sol (j : Nat)
  | tau (j : Nat)

/-- The number of slots of a packed linear form. -/
def NS : Nat := 1032

/-- The number of pairs below `b`. -/
def tri (b : Nat) : Nat := Nat.div (Nat.mul b (Nat.sub b 1)) 2

/-- The slot of a variable in a packed linear form; `NS` for a variable out of the range of the checker
(at most 16 nodes, 64 faces, 6 nodes of a face). The nodes come first, then the edges, then 14 slots for
every face. -/
noncomputable def Var.slot : Var → Nat
  | .yn i => sel (Nat.blt i 16) i NS
  | .ye a b => sel (Nat.blt a b) (sel (Nat.blt b 16) (Nat.add 16 (Nat.add (tri b) a)) NS) NS
  | .az j t => sel (Nat.blt t 6) (sel (Nat.blt j 64) (Nat.add 136 (Nat.add (Nat.mul 14 j) t)) NS) NS
  | .rh j t => sel (Nat.blt t 6) (sel (Nat.blt j 64) (Nat.add 142 (Nat.add (Nat.mul 14 j) t)) NS) NS
  | .sol j => sel (Nat.blt j 64) (Nat.add 148 (Nat.mul 14 j)) NS
  | .tau j => sel (Nat.blt j 64) (Nat.add 149 (Nat.mul 14 j)) NS

/-- A row of a linear program: `Σ c·v` over `pos` minus `Σ c·v` over `neg` is at least `rp - rn`. -/
structure Row where
  pos : List (Var × Nat)
  neg : List (Var × Nat)
  rp : Nat
  rn : Nat

/-- The edge variable of the nodes `a`, `b`. -/
noncomputable def yE (a b : Nat) : Var := sel (Nat.ble a b) (Var.ye a b) (Var.ye b a)

/-! ## Inequality families -/

/-- The quantities of a dart, in the names of `body.mod`. For the dart at the node `v` of a face, with the
next node `v₊` and the previous node `v₋` of the face: the angles of the face at `v`, `v₊`, `v₋`; these angles
times `ρ`; the lengths `y1 = |v|`, `y2 = |v₊|`, `y3 = |v₋|`, `y4` of the edge from `v₊` to the node after it
(in a triangle: the edge opposite to `v`), `y5 = |v₋ - v|`, `y6 = |v - v₊|`; `τ` and the area of the face. -/
inductive Sym where
  | azim | azim2 | azim3 | rhazim | rhazim2 | rhazim3 | y1 | y2 | y3 | y4 | y5 | y6 | tau | sol

/-- The kinds of darts of the inequality families (the index sets of `body.mod`; `DSet.mem` in `Model.lean`). -/
inductive DSet where
  | dart_std3 | dart_std3_big | dart_std3_small | dart_std4 | dart3
  | apex_flat | apex_sup_flat | apex_A | apex4 | apex5
  | dartX | dartY | dart4_diag3
  | dart_std3_200_218 | apex_std3_hll | apex_std3_lhh | dart_std3_small_200_218 | dart_std3_big_200_218
  | apex_std3_small_hll | apex_flat_hll
  | dart_mll_w | dart_mll_n | dart_Hll_n | dart_Hll_w
  | apexf4 | apexff4 | apexf5 | apexff5 | apexfA | apexffA
  | dart_std3_lw | dart_std3_mini | apex_flat_l | apex_flat_h | apex_std3_lll_xww | apex_std3_lll_wxx

/-- An inequality family: for every dart of the kind `set`, the sum of `pos` minus the sum of `neg` is at least
`rp - rn`. -/
structure Fam where
  set : DSet
  pos : List (Sym × Nat)
  neg : List (Sym × Nat)
  rp : Nat
  rn : Nat

/-! ## The names of the rows -/

/-- The rows of the model that are not instances of a family (`head.mod` of Flyspeck's model as transcribed in
`lpmodel.py`; the names are those of `lpmodel.py`). -/
inductive Head where
  | azimSumLo | azimSumHi | rhazimSumLo | rhazimSumHi
  | solLo | solHi | tauLo | tauHi
  | main
  | RHA | RHB | RHBLO | RHBHI
  | yy1 | yy2 | yy3 | yy4 | yy5 | yy6 | yy7 | yy8 | yy9 | yy10
  | yy11 | yy12 | yy13 | yy14 | yy15 | yy16
  | tauStd | tauB5h | tauB4h | tau5h
  | perimZ | yapexSupFlat | crossdiag

/-- The name of a row: the family `f` at the dart at the position `t` of the face `j`, or a row of the kind `h`
with two numbers (a node; a face; a face and a position; two faces). -/
inductive RowId where
  | fam (f j t : Nat)
  | head (h : Head) (a b : Nat)

end Kepler.LP
