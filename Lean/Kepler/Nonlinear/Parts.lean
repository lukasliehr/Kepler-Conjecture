import Kepler.Nonlinear.Tree

/-!
# (C1) Nonlinear inequalities: the test of a large tree from the tests of its parts

A large tree is tested in parts (subtrees with their boxes, one theorem each by evaluation in the kernel).
`Tree.lean` joins two halves by `check_split`; for a tree with many thousand parts the elaborator would have to
compute the box of every part again. Here the kernel does it:

* `PTree`: a tree of bisections whose leaves are the trees of the parts; `PTree.expand` is the whole tree.
* `PTree.leaves`: the list of the parts with their boxes, computed by bisection from the box of the tree.
* `AllOK fs ps`: every part of the list passes the test.
* `check_of_leaves`: if every part of `PTree.leaves` passes, the whole tree passes.

The generated modules prove `AllOK` for consecutive segments of the list (`AllOK.split`), and the kernel compares
each segment of `PTree.leaves` with the list of the parts of a group of certificate files.
-/

namespace Kepler.Nonlinear

/-- A tree of bisections whose leaves are trees (the parts). -/
inductive PTree where
  | ref (t : Tree)
  | split (i : Nat) (l r : PTree)

/-- The whole tree. -/
noncomputable def PTree.expand : PTree → Tree :=
  PTree.rec (motive := fun _ => Tree) (fun t => t) (fun i _ _ l r => Tree.split i l r)

/-- The parts with their boxes, in the order of the tree, before the list `acc`. -/
noncomputable def PTree.leaves : PTree → Box → List (Tree × Box) → List (Tree × Box) :=
  PTree.rec (motive := fun _ => Box → List (Tree × Box) → List (Tree × Box))
    (fun t b acc => (t, b) :: acc)
    (fun i _ _ ihl ihr b acc => ihl (boxL b i) (ihr (boxR b i) acc))

theorem PTree.expand_ref (t : Tree) : (PTree.ref t).expand = t := rfl
theorem PTree.expand_split (i : Nat) (l r : PTree) : (PTree.split i l r).expand = Tree.split i l.expand r.expand := rfl
theorem PTree.leaves_ref (t : Tree) (b : Box) (acc : List (Tree × Box)) :
    (PTree.ref t).leaves b acc = (t, b) :: acc := rfl
theorem PTree.leaves_split (i : Nat) (l r : PTree) (b : Box) (acc : List (Tree × Box)) :
    (PTree.split i l r).leaves b acc = l.leaves (boxL b i) (r.leaves (boxR b i) acc) := rfl

/-- Every part of the list passes the test. -/
def AllOK (fs : List (Box → Bool)) (ps : List (Tree × Box)) : Prop := ∀ p ∈ ps, check fs p.1 p.2 = true

theorem AllOK.nil (fs : List (Box → Bool)) : AllOK fs [] := fun _ h => absurd h (List.not_mem_nil)

theorem AllOK.cons {fs : List (Box → Bool)} {t : Tree} {b : Box} {ps : List (Tree × Box)}
    (h : check fs t b = true) (hs : AllOK fs ps) : AllOK fs ((t, b) :: ps) := by
  intro p hp
  rcases List.mem_cons.mp hp with h0 | h0
  · rw [h0]
    exact h
  · exact hs p h0

theorem AllOK.of_eq {fs : List (Box → Bool)} {l ps : List (Tree × Box)} (e : l = ps) (h : AllOK fs ps) :
    AllOK fs l := e ▸ h

/-- A list all of whose parts pass, from its first `n` parts and the rest. -/
theorem AllOK.split {fs : List (Box → Bool)} {l : List (Tree × Box)} (n : Nat)
    (h1 : AllOK fs (l.take n)) (h2 : AllOK fs (l.drop n)) : AllOK fs l := by
  intro p hp
  rw [← List.take_append_drop n l] at hp
  rcases List.mem_append.mp hp with h0 | h0
  · exact h1 p h0
  · exact h2 p h0

theorem PTree.check_expand (fs : List (Box → Bool)) : ∀ (pt : PTree) (b : Box) (acc : List (Tree × Box)),
    AllOK fs (pt.leaves b acc) → check fs pt.expand b = true ∧ AllOK fs acc
  | .ref t, b, acc, h => by
    rw [PTree.leaves_ref] at h
    exact ⟨h (t, b) List.mem_cons_self, fun p hp => h p (List.mem_cons_of_mem _ hp)⟩
  | .split i l r, b, acc, h => by
    rw [PTree.leaves_split] at h
    obtain ⟨hl, h2⟩ := PTree.check_expand fs l (boxL b i) _ h
    obtain ⟨hr, h3⟩ := PTree.check_expand fs r (boxR b i) _ h2
    rw [PTree.expand_split]
    exact ⟨check_split hl hr, h3⟩

/-- **The test of a tree from the tests of its parts.** -/
theorem check_of_leaves {fs : List (Box → Bool)} {pt : PTree} {b : Box} (h : AllOK fs (pt.leaves b [])) :
    check fs pt.expand b = true :=
  (PTree.check_expand fs pt b [] h).1

end Kepler.Nonlinear
