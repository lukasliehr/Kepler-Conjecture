import Kepler.Tame.Check

/-!
# (C2) Tame plane graphs: the number of a graph that is given by its faces

`archNum g` is the number of `Archive.lean` for a graph `g` that is given as a list of faces (with the vertices
`0, ..., n - 1`): the number of vertices, the number of faces, and the keys of the faces (`faceKey`: the length
and the vertices from the least one on). The graphs of the linear programs (`Kepler.LP.Gen.g<k>`) have the
numbers `arch k` (`Gen/Link*.lean`, an evaluation).
-/

namespace Kepler.Tame

open Kepler.LP (frc sel band bor nb nth len BT)

/-- The largest entry plus one of a list and `m`. -/
noncomputable def maxL : List Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun m => m)
    (fun v _ ih m => ih (sel (Nat.blt m (Nat.add v 1)) (Nat.add v 1) m))

/-- The number of vertices of a graph with the vertices `0, ..., n - 1`. -/
noncomputable def nvOf : List (List Nat) → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun f _ ih => maxL f ih)

/-- The keys of the faces, 28 bits each. -/
noncomputable def keysNum : List (List Nat) → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun f _ ih => Nat.add (faceKey f) (Nat.shiftLeft ih 28))

/-- The number of faces. -/
noncomputable def lenL : List (List Nat) → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.add ih 1)

/-- **The number of a graph that is given by its faces.** -/
noncomputable def archNum (g : List (List Nat)) : Nat :=
  Nat.add (nvOf g) (Nat.add (Nat.mul 256 (lenL g)) (Nat.mul 65536 (keysNum g)))

end Kepler.Tame
