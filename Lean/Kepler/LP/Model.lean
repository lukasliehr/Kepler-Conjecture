import Kepler.LP.Data

/-!
# (C3) Linear programs: the rows of a branch

`rowAt br id` is the row with the name `id` of the linear program of the branch `br`, if the branch has this row.
The linear program of a branch is the set of these rows, with the bounds of the variables (`Check.lean`). It is
the model of `Certificates/LinearPrograms/src/lpmodel.py` (the function `build`): the inequality families of
`body.mod` at the darts of their kinds (`famRow`), and the rows of `head.mod` (`headRow`). The row `crossdiag`
belongs to every branch (in `lpmodel.py` it is added on request; it holds for every contravening packing,
Section 9 of the text).

All coefficients and right sides are those of `lpmodel.py` times the common denominator `cD` (`Data.lean`).

A dart is a position `t` of a face `j`: the corner of the face at its node `i`. `i2` is the next node of the
face and `i3` the previous one, at the positions `t2` and `t3`; `i4` is the node after `i2`.
-/

namespace Kepler.LP

/-! ## Darts -/

/-- A dart with the data of its face. -/
structure Dart where
  j : Nat
  t : Nat
  t2 : Nat
  t3 : Nat
  k : Nat
  i : Nat
  i2 : Nat
  i3 : Nat
  i4 : Nat
  kind : FKind
  big : Bool
  small : Bool

/-- `K f` for the face `f` with the index `j`, or `bad`. -/
noncomputable def withFace {α : Type} (fs : List Face) (j : Nat) (K : Face → α) (bad : α) : α :=
  List.rec (motive := fun _ => Nat → α) (fun _ => bad)
    (fun f _ ih n => Nat.rec (motive := fun _ => α) (K f) (fun m _ => ih m) n) fs j

/-- The dart at the position `t` of the face `f` with the index `j` and with `k` nodes. -/
noncomputable def dartOf (j t : Nat) (f : Face) (k : Nat) : Dart :=
  ⟨j, t, Nat.mod (Nat.add t 1) k, Nat.mod (Nat.add t (Nat.sub k 1)) k, k, nth f.nodes t,
    nth f.nodes (Nat.mod (Nat.add t 1) k), nth f.nodes (Nat.mod (Nat.add t (Nat.sub k 1)) k),
    nth f.nodes (Nat.mod (Nat.add t 2) k), f.kind, f.big, f.small⟩

/-- `K d` for the dart `d` at the position `t` of the face `f`, or `bad`. -/
noncomputable def dartIn {α : Type} (j t : Nat) (K : Dart → α) (bad : α) (f : Face) : α :=
  frc (len f.nodes) fun k => sel (Nat.blt t k) (K (dartOf j t f k)) bad

/-- `K d` for the dart `d` at the position `t` of the face `j`, or `bad`. -/
noncomputable def withDart {α : Type} (fs : List Face) (j t : Nat) (K : Dart → α) (bad : α) : α :=
  withFace fs j (dartIn j t K bad) bad

/-! ## The kinds of darts -/

/-- A dart of a triangle of the graph. -/
noncomputable def std3 (d : Dart) : Bool := band d.kind.isFace (Nat.beq d.k 3)

/-- The three nodes of the dart are low (`|v| ≤ 2.18`). -/
noncomputable def lll (br : Branch) (d : Dart) : Bool :=
  band (nb br.lo d.i3) (band (nb br.lo d.i) (nb br.lo d.i2))

/-- The node of the dart is high (`|v| ≥ 2.18`), its two neighbours are low. -/
noncomputable def hll (br : Branch) (d : Dart) : Bool :=
  band (nb br.lo d.i3) (band (nb br.hi d.i) (nb br.lo d.i2))

/-- The node of the dart is low, its two neighbours are high. -/
noncomputable def lhh (br : Branch) (d : Dart) : Bool :=
  band (nb br.hi d.i3) (band (nb br.lo d.i) (nb br.hi d.i2))

/-- The dart at the position `t` of a face with the property `kd`. -/
noncomputable def apexOf (d : Dart) (kd : Bool) (t : Nat) : Bool := band kd (Nat.beq d.t t)

/-- The dart `d` of the branch `br` belongs to the kind `s` (the index sets of `head.mod`, as in `lpmodel.py`). -/
noncomputable def DSet.mem : DSet → Branch → Dart → Bool
  | .dart_std3 => fun br d => std3 d
  | .dart_std3_big => fun br d => band (std3 d) d.big
  | .dart_std3_small => fun br d => band (std3 d) d.small
  | .dart_std4 => fun br d => band d.kind.isFace (Nat.beq d.k 4)
  | .dart3 => fun br d => Nat.beq d.k 3
  | .apex_flat => fun br d => apexOf d d.kind.isFF 0
  | .apex_sup_flat => fun br d => apexOf d d.kind.isSF 0
  | .apex_A => fun br d => apexOf d d.kind.isAF 0
  | .apex4 => fun br d => apexOf d d.kind.isApex4 0
  | .apex5 => fun br d => apexOf d d.kind.isApex5 0
  | .dartX => fun br d =>
    bor (band d.kind.isApex5 (bor (Nat.beq d.t 0) (bor (Nat.beq (Nat.add d.t 1) d.k) (Nat.beq (Nat.add d.t 2) d.k))))
      (band d.kind.isFace (bor (Nat.beq d.k 4) (bor (Nat.beq d.k 5) (Nat.beq d.k 6))))
  | .dartY => fun br d =>
    bor (apexOf d d.kind.isSF 0) (band d.kind.isApex4 (bor (Nat.beq d.t 0) (Nat.beq (Nat.add d.t 1) d.k)))
  | .dart4_diag3 => fun br d => d.kind.isDiag3
  | .dart_std3_200_218 => fun br d => band (std3 d) (lll br d)
  | .apex_std3_hll => fun br d => band (std3 d) (hll br d)
  | .apex_std3_lhh => fun br d => band (std3 d) (lhh br d)
  | .dart_std3_small_200_218 => fun br d => band (std3 d) (band (lll br d) d.small)
  | .dart_std3_big_200_218 => fun br d => band (std3 d) (band (lll br d) d.big)
  | .apex_std3_small_hll => fun br d => band (std3 d) (band (hll br d) d.small)
  | .apex_flat_hll => fun br d => band (apexOf d d.kind.isFF 0) (hll br d)
  | .dart_mll_w => fun br d => band (std3 d) (band (hll br d) (band (eb br.long d.i2 d.i4) (nb br.mid d.i)))
  | .dart_mll_n => fun br d => band (std3 d) (band (hll br d) (band (eb br.short d.i2 d.i4) (nb br.mid d.i)))
  | .dart_Hll_n => fun br d => band (std3 d) (band (hll br d) (band (eb br.short d.i2 d.i4) (nb br.top d.i)))
  | .dart_Hll_w => fun br d => band (std3 d) (band (hll br d) (band (eb br.long d.i2 d.i4) (nb br.top d.i)))
  | .apexf4 => fun br d => apexOf d d.kind.isApex4 1
  | .apexff4 => fun br d => apexOf d d.kind.isApex4 2
  | .apexf5 => fun br d => apexOf d d.kind.isApex5 1
  | .apexff5 => fun br d => apexOf d d.kind.isApex5 2
  | .apexfA => fun br d => apexOf d d.kind.isAF 1
  | .apexffA => fun br d => apexOf d d.kind.isAF 2
  | .dart_std3_lw => fun br d => band (std3 d) (band d.big (band (eb br.long d.i2 d.i4) (nb br.lo d.i)))
  | .dart_std3_mini => fun br d =>
    band (std3 d) (band (lll br d)
      (bor d.small (band (eb br.short d.i d.i2) (band (eb br.short d.i2 d.i4) (eb br.short d.i3 d.i)))))
  | .apex_flat_l => fun br d => band (apexOf d d.kind.isFF 0) (nb br.lo d.i)
  | .apex_flat_h => fun br d => band (apexOf d d.kind.isFF 0) (nb br.hi d.i)
  | .apex_std3_lll_xww => fun br d => band (std3 d) (band (lll br d) (band (eb br.long d.i d.i2) (eb br.long d.i3 d.i)))
  | .apex_std3_lll_wxx => fun br d => band (std3 d) (band (lll br d) (eb br.long d.i2 d.i4))

/-! ## The rows of the families -/

/-- The variable of a quantity of a dart. -/
noncomputable def Sym.var : Sym → Dart → Var
  | .azim => fun d => .az d.j d.t
  | .azim2 => fun d => .az d.j d.t2
  | .azim3 => fun d => .az d.j d.t3
  | .rhazim => fun d => .rh d.j d.t
  | .rhazim2 => fun d => .rh d.j d.t2
  | .rhazim3 => fun d => .rh d.j d.t3
  | .y1 => fun d => .yn d.i
  | .y2 => fun d => .yn d.i2
  | .y3 => fun d => .yn d.i3
  | .y4 => fun d => yE d.i2 d.i4
  | .y5 => fun d => yE d.i3 d.i
  | .y6 => fun d => yE d.i d.i2
  | .tau => fun d => .tau d.j
  | .sol => fun d => .sol d.j

/-- The terms of a family at a dart. -/
noncomputable def symTerms (d : Dart) : List (Sym × Nat) → List (Var × Nat) :=
  List.rec (motive := fun _ => List (Var × Nat)) [] (fun sc _ ih => (sc.1.var d, sc.2) :: ih)

/-- The row of the family `f` at the dart at the position `t` of the face `j`. -/
noncomputable def famRow (br : Branch) (f j t : Nat) : Option Row :=
  Option.rec (motive := fun _ => Option Row) none
    (fun F => withDart br.faces j t
      (fun d => sel (F.set.mem br d) (some ⟨symTerms d F.pos, symTerms d F.neg, F.rp, F.rn⟩) none) none)
    (family f)

/-! ## The other rows -/

/-- The row `r d` for the dart `d` at the position `t` of the face `j`, if `c d` holds. -/
noncomputable def dartRow (br : Branch) (j t : Nat) (c : Dart → Bool) (r : Dart → Row) : Option Row :=
  withDart br.faces j t (fun d => sel (c d) (some (r d)) none) none

/-- The row `r` if `c` holds. -/
noncomputable def rowIf (c : Bool) (r : Row) : Option Row := sel c (some r) none

/-- The terms `c · mk t` for the positions `t` at which a face has the node `i`, from the position `t` on,
before `acc`. -/
noncomputable def posTerms (mk : Nat → Var) (c i : Nat) : List Nat → Nat → List (Var × Nat) → List (Var × Nat) :=
  List.rec (motive := fun _ => Nat → List (Var × Nat) → List (Var × Nat)) (fun _ acc => acc)
    (fun a _ ih t acc => sel (Nat.beq a i) ((mk t, c) :: ih (Nat.add t 1) acc) (ih (Nat.add t 1) acc))

/-- The terms `c · mk j t` for all darts `(j, t)` at the node `i`; the faces of the list have the indices from
`j` on. -/
noncomputable def nodeTerms (mk : Nat → Nat → Var) (c i : Nat) : List Face → Nat → List (Var × Nat) :=
  List.rec (motive := fun _ => Nat → List (Var × Nat)) (fun _ => [])
    (fun f _ ih j => posTerms (mk j) c i f.nodes 0 (ih (Nat.add j 1)))

/-- The terms `c · mk t` for all positions of a face, from the position `t` on. -/
noncomputable def faceTerms (mk : Nat → Var) (c : Nat) : List Nat → Nat → List (Var × Nat) :=
  List.rec (motive := fun _ => Nat → List (Var × Nat)) (fun _ => [])
    (fun _ _ ih t => (mk t, c) :: ih (Nat.add t 1))

/-- The list is not empty. -/
noncomputable def nonempty {α : Type} (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun _ _ _ => true) l

/-- The set of the nodes of a face. -/
noncomputable def nodeBits : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.lor (Nat.shiftLeft 1 a) ih)

/-- The set of the nodes of a branch. -/
noncomputable def nodeMask : List Face → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun f _ ih => Nat.lor (nodeBits f.nodes) ih)

/-- The number of elements below `n` of a set of bits. -/
noncomputable def popc (m : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i ih => Nat.add ih (sel (nb m i) 1 0))

/-- The terms `c · yn i` for the nodes `i < n` of the set `m`. -/
noncomputable def maskTerms (c m : Nat) : Nat → List (Var × Nat) :=
  Nat.rec (motive := fun _ => List (Var × Nat)) [] (fun i ih => sel (nb m i) ((Var.yn i, c) :: ih) ih)

/-- The two super-flat triangles `j1`, `j2` of a quadrilateral, with their darts `x`, `y` at the apex: the
diagonal runs from `x.i2 = y.i4` to `x.i4 = y.i2`. -/
noncomputable def pairRow (br : Branch) (j1 j2 : Nat) (r : Dart → Dart → Option Row) : Option Row :=
  sel (Nat.beq j1 j2) none
    (withDart br.faces j1 0 (fun x => withDart br.faces j2 0 (fun y =>
      sel (band x.kind.isSF (band y.kind.isSF (band (Nat.beq y.i2 x.i4) (Nat.beq y.i4 x.i2)))) (r x y) none)
      none) none)

/-- A row of a face `j` of the branch: `r f k` for the face `f` with `k` nodes. -/
noncomputable def faceRow (br : Branch) (j b : Nat) (r : Face → Nat → Option Row) : Option Row :=
  sel (Nat.beq b 0) (withFace br.faces j (fun f => frc (len f.nodes) fun k => r f k) none) none

/-- The row with the name `h a b` of the branch `br` (`lpmodel.py`, the part "head.mod constraints"). In the comments `y4`, `y5`,
`y6` are the lengths of a dart as in `Sym`. -/
noncomputable def headRow : Head → Branch → Nat → Nat → Option Row
  -- the angles at the node `a` add up to `2π`
  | .azimSumLo => fun br a b => (fun T => rowIf (band (Nat.beq b 0) (nonempty T)) ⟨T, [], c2PiL, 0⟩) (nodeTerms Var.az cD a br.faces 0)
  | .azimSumHi => fun br a b => (fun T => rowIf (band (Nat.beq b 0) (nonempty T)) ⟨[], T, 0, c2PiU⟩) (nodeTerms Var.az cD a br.faces 0)
  -- the angles times `ρ` at the node `a` add up to `2π ρ(|v|)`, and `ρ` is affine
  | .rhazimSumLo => fun br a b => (fun T => rowIf (band (Nat.beq b 0) (nonempty T)) ⟨T, [(.yn a, cRhzLo)], cRhzLoRp, cRhzLoRn⟩)
      (nodeTerms Var.rh cD a br.faces 0)
  | .rhazimSumHi => fun br a b => (fun T => rowIf (band (Nat.beq b 0) (nonempty T)) ⟨[(.yn a, cRhzHi)], T, cRhzHiRp, cRhzHiRn⟩)
      (nodeTerms Var.rh cD a br.faces 0)
  -- the area of the face `a` is the sum of its angles minus `(k - 2) π`; `τ` likewise
  | .solLo => fun br a b => faceRow br a b fun f k =>
      some ⟨[(.sol a, cD)], faceTerms (Var.az a) cD f.nodes 0, 0, Nat.mul (Nat.sub k 2) cPiU⟩
  | .solHi => fun br a b => faceRow br a b fun f k =>
      some ⟨faceTerms (Var.az a) cD f.nodes 0, [(.sol a, cD)], Nat.mul (Nat.sub k 2) cPiL, 0⟩
  | .tauLo => fun br a b => faceRow br a b fun f k =>
      some ⟨[(.tau a, cD)], faceTerms (Var.rh a) cD f.nodes 0, 0, Nat.mul (Nat.sub k 2) cPiSolU⟩
  | .tauHi => fun br a b => faceRow br a b fun f k =>
      some ⟨faceTerms (Var.rh a) cD f.nodes 0, [(.tau a, cD)], Nat.mul (Nat.sub k 2) cPiSolL, 0⟩
  -- `Σ (2.52 - |v|) / 0.52 ≥ 12` over the nodes
  | .main => fun br a b => frc (nodeMask br.faces) fun m =>
      rowIf (band (Nat.beq a 0) (Nat.beq b 0)) ⟨[], maskTerms cLn m 16, c12, Nat.mul (popc m 16) c252Ln⟩
  -- `azim ≤ rhazim ≤ ρ(2.52) azim`, and the bounds with `ρ(2.18)` for low and for high nodes
  | .RHA => fun br a b => dartRow br a b (fun _ => true) fun d => ⟨[(.rh d.j d.t, cD)], [(.az d.j d.t, cD)], 0, 0⟩
  | .RHB => fun br a b => dartRow br a b (fun _ => true) fun d => ⟨[(.az d.j d.t, cRhb)], [(.rh d.j d.t, cD)], 0, 0⟩
  | .RHBLO => fun br a b => dartRow br a b (fun d => nb br.lo d.i) fun d => ⟨[(.az d.j d.t, cRhoU)], [(.rh d.j d.t, cD)], 0, 0⟩
  | .RHBHI => fun br a b => dartRow br a b (fun d => nb br.hi d.i) fun d => ⟨[(.rh d.j d.t, cD)], [(.az d.j d.t, cRhoL)], 0, 0⟩
  -- the perimeter of a big triangle is at least `6.25`, that of a small triangle at most `6.25`
  | .yy1 => fun br a b => dartRow br a b (DSet.dart_std3_big.mem br) fun d =>
      ⟨[(Sym.y4.var d, cD), (Sym.y5.var d, cD), (Sym.y6.var d, cD)], [], c625, 0⟩
  | .yy2 => fun br a b => dartRow br a b (DSet.dart_std3_small.mem br) fun d =>
      ⟨[], [(Sym.y4.var d, cD), (Sym.y5.var d, cD), (Sym.y6.var d, cD)], 0, c625⟩
  -- the classes of the node `a`
  | .yy3 => fun br a b => rowIf (band (Nat.beq b 0) (nb br.hi a)) ⟨[(.yn a, cD)], [], c218, 0⟩
  | .yy4 => fun br a b => rowIf (band (Nat.beq b 0) (nb br.lo a)) ⟨[], [(.yn a, cD)], 0, c218⟩
  | .yy5 => fun br a b => rowIf (band (Nat.beq b 0) (nb br.top a)) ⟨[(.yn a, cD)], [], c236, 0⟩
  | .yy6 => fun br a b => rowIf (band (Nat.beq b 0) (nb br.mid a)) ⟨[], [(.yn a, cD)], 0, c236⟩
  | .yy7 => fun br a b => rowIf (band (Nat.beq b 0) (nb br.mid a)) ⟨[(.yn a, cD)], [], c218, 0⟩
  -- the classes of the edge of the dart; an edge of a face of the graph is at most `2.52`
  | .yy8 => fun br a b => dartRow br a b (fun d => eb br.long d.i d.i2) fun d => ⟨[(Sym.y6.var d, cD)], [], c225, 0⟩
  | .yy9 => fun br a b => dartRow br a b (fun d => eb br.short d.i d.i2) fun d => ⟨[], [(Sym.y6.var d, cD)], 0, c225⟩
  | .yy10 => fun br a b => dartRow br a b (fun d => d.kind.isFace) fun d => ⟨[], [(Sym.y6.var d, cD)], 0, c252⟩
  -- the cut edge of a flat triangle is at least `2.52`, of a super-flat triangle at least `√8`; the other edges
  -- of these triangles are at most `2.52`; an edge of a triangle is at most `√8`, except the cut edge of a
  -- super-flat triangle; the edge of an A-triangle opposite to its apex is at most `2.52`
  | .yy11 => fun br a b => dartRow br a b (DSet.apex_flat.mem br) fun d => ⟨[(Sym.y4.var d, cD)], [], c252, 0⟩
  | .yy12 => fun br a b => dartRow br a b (DSet.apex_sup_flat.mem br) fun d => ⟨[(Sym.y4.var d, cD)], [], cSqrt8L, 0⟩
  | .yy13 => fun br a b => dartRow br a b (fun d => bor (DSet.apex_flat.mem br d) (DSet.apex_sup_flat.mem br d)) fun d =>
      ⟨[], [(Sym.y5.var d, cD)], 0, c252⟩
  | .yy14 => fun br a b => dartRow br a b (fun d => bor (DSet.apex_flat.mem br d) (DSet.apex_sup_flat.mem br d)) fun d =>
      ⟨[], [(Sym.y6.var d, cD)], 0, c252⟩
  | .yy15 => fun br a b => dartRow br a b (fun d => band (Nat.beq d.k 3) (sel (DSet.apex_sup_flat.mem br d) false true)) fun d =>
      ⟨[], [(Sym.y4.var d, cD)], 0, cSqrt8U⟩
  | .yy16 => fun br a b => dartRow br a b (DSet.apex_A.mem br) fun d => ⟨[], [(Sym.y4.var d, cD)], 0, c252⟩
  -- `τ ≥ d(k)` for a face of the graph with `k` nodes
  | .tauStd => fun br a b => faceRow br a b fun f k =>
      sel f.kind.isFace
        (sel (Nat.beq k 3) (some ⟨[(.tau a, cD)], [], 0, 0⟩)
          (sel (Nat.beq k 4) (some ⟨[(.tau a, cD)], [], c206, 0⟩)
            (sel (Nat.beq k 5) (some ⟨[(.tau a, cD)], [], c4819, 0⟩)
              (sel (Nat.beq k 6) (some ⟨[(.tau a, cD)], [], c712, 0⟩) none))))
        none
  -- `τ ≥ 0.616` for the pentagon of (Ha), `τ ≥ 0.477` for the quadrilateral of (Pb), `τ ≥ 0.616` for (Pa)
  | .tauB5h => fun br a b => faceRow br a b fun f _ => rowIf f.kind.isApex5 ⟨[(.tau a, cD)], [], c616, 0⟩
  | .tauB4h => fun br a b => faceRow br a b fun f _ => rowIf f.kind.isApex4 ⟨[(.tau a, cD)], [], c477, 0⟩
  | .tau5h => fun br a b => faceRow br a b fun f k => rowIf (band f.kind.isFlatFree (Nat.beq k 5)) ⟨[(.tau a, cD)], [], c616, 0⟩
  -- the perimeter of a quadrilateral with both diagonals at least `3` is at least `8.472`
  | .perimZ => fun br a b => withDart br.faces a b (fun d => sel d.kind.isDiag3
      (withDart br.faces a (Nat.mod (Nat.add b 2) d.k) (fun e =>
        some ⟨[(yE d.i3 d.i, cD), (yE d.i d.i2, cD), (yE e.i3 e.i, cD), (yE e.i e.i2, cD)], [], c8472, 0⟩) none)
      none) none
  -- the two super-flat triangles of a quadrilateral with the diagonal `d`:
  -- perimeter `- 7.99 ≥ 2.75 (d - √8)`
  | .yapexSupFlat => fun br a b => pairRow br a b fun x y =>
      some ⟨[(yE x.i3 x.i, cD), (yE x.i x.i2, cD), (yE y.i3 y.i, cD), (yE y.i y.i2, cD)], [(yE x.i2 x.i4, c275)],
        cYapex, 0⟩
  -- crossdiag: at the end `v = x.i2` of the diagonal, with the neighbours `v₊`, `v₋` in the quadrilateral:
  -- angle `≥ 1.903 + 0.4 (|v| - 2) - 0.49688 (|v₊| + |v₋| + |v - v₊| + |v - v₋| - 8) + (d - √8)`
  | .crossdiag => fun br a b => pairRow br a b fun x _ =>
      withDart br.faces a 1 (fun p => withDart br.faces b 2 (fun q =>
        some ⟨[(.az a 1, cD), (.az b 2, cD), (.yn q.i2, c49688), (.yn p.i3, c49688), (yE p.i3 p.i, c49688),
            (yE q.i q.i2, c49688)],
          [(.yn p.i, c04), (yE x.i2 x.i4, cD)], cCross, 0⟩) none) none

/-- **The row with the name `id` of the linear program of the branch `br`.** -/
noncomputable def rowAt (br : Branch) : RowId → Option Row
  | .fam f j t => famRow br f j t
  | .head h a b => headRow h br a b

end Kepler.LP
