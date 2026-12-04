import Kepler.Analytic.Tame.Corner

/-!
# A contravening packing realizes a graph of the list (the interface of Section 9)

`Realizes W a n σ`: the map `σ` takes the nodes `0, …, n-1` of the graph `a` (a list of faces, each a list of nodes
in cyclic order) bijectively onto the packing `W`; for every face `f` of `a` the sequence `t ↦ σ f[t mod |f|]` is a
facial walk of the plane graph `G(W)`, with its orientation (`GGraph.Walk`); and every dart of `G(W)` lies on
exactly one face of `a`, at exactly one position.

Section 9 shows that no contravening packing realizes a graph whose linear programs are refuted; the link to (C2)
(`Kepler.Complete.Geom.tame_final_geom`, `Kepler.Tame.tame_refuted`) produces a realized graph, after replacing
the packing by its mirror image if the isomorphism reverses the orientation.
-/

namespace Kepler

open GGraph

/-- The node at the position `t` of the face `f` (positions modulo the length). -/
def fnode (f : List ℕ) (t : ℕ) : ℕ := f.getD (t % f.length) 0

/-- **The packing `W` realizes the graph `a` through `σ`.** -/
structure Realizes (W : Finset R3) (a : List (List ℕ)) (n : ℕ) (σ : ℕ → R3) : Prop where
  mem : ∀ i < n, σ i ∈ W
  inj : ∀ i < n, ∀ j < n, σ i = σ j → i = j
  surj : ∀ w ∈ W, ∃ i < n, σ i = w
  nodes : ∀ f ∈ a, ∀ v ∈ f, v < n
  walk : ∀ f ∈ a, Walk (pgraph W) (fun t => σ (fnode f t)) f.length
  darts : ∀ d : R3 × R3, (pgraph W).E d.1 d.2 → ∃! jt : ℕ × ℕ, jt.1 < a.length ∧
    jt.2 < (a.getD jt.1 []).length ∧
    d = (σ (fnode (a.getD jt.1 []) jt.2), σ (fnode (a.getD jt.1 []) (jt.2 + 1)))

end Kepler
