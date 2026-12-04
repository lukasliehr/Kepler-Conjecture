import Kepler.Nonlinear.Kernel

/-!
# (C1) Nonlinear inequalities: the test of a tree from the tests of its parts

The tree of an entry is tested in parts: every part is a subtree with its box, and one theorem by evaluation in
the kernel. `check_split` joins the theorems of the two halves of a box; the kernel compares the boxes
`boxL b i` and `boxR b i` with the boxes of the parts by evaluation.
-/

namespace Kepler.Nonlinear

theorem frc_eq {α : Type} (v : Nat) (F : Nat → α) : frc v F = F v := rfl

theorem withT_eq {R : Type} (T : CAP.TaylorModel.TM) (k : CAP.TaylorModel.TM → R) : withT T k = k T := by
  cases T with
  | mk v a s e ok => cases ok <;> rfl

theorem check_leaf (fs : List (Box → Bool)) (d : Nat) (b : Box) : check fs (Tree.leaf d) b = nthF fs d b := rfl

theorem check_split_eq (fs : List (Box → Bool)) (i : Nat) (l r : Tree) (b : Box) :
    check fs (Tree.split i l r) b = (check fs l (boxL b i) && check fs r (boxR b i)) := by
  show Bool.rec (motive := fun _ => Bool) false (check fs r (boxR b i)) (check fs l (boxL b i)) = _
  cases check fs l (boxL b i) <;> rfl

/-- The test of a tree from the tests of its two subtrees. -/
theorem check_split {fs : List (Box → Bool)} {i : Nat} {l r : Tree} {b : Box}
    (hl : check fs l (boxL b i) = true) (hr : check fs r (boxR b i) = true) :
    check fs (Tree.split i l r) b = true := by
  rw [check_split_eq, hl, hr]
  rfl

end Kepler.Nonlinear
