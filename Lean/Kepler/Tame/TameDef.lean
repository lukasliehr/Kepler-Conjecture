import Kepler.Tame.Weights

/-!
# (C2) Tame plane graphs: the definition of a tame final graph

A final graph of the generation is a list of faces, each a cyclic list of vertices. `Tame g` is Definition
`tame` of the text (Section 8) for such a graph, with the constants of the list of Flyspeck (which are at most
those of the text, so that a graph that is tame in the sense of the text is tame here):

* it has at least 13 vertices;
* every vertex lies on 3 to 7 faces;
* a vertex on at least 6 faces, one of them with five or more vertices, has the type `(5, 0, 1)`: five
  triangles, no quadrilateral, one larger face;
* there are weights `t` of the faces with `t(F) ≥ d(|F|)`, with the sum over the faces at a vertex of a type
  `(p, q, 0)` at least `b(p, q)`, with the sum over the five triangles at a vertex of the type `(5, 0, 1)` at
  least `0.6295`, and with the sum over all faces below the target `1.541` (in units of `10⁻⁴`).

The conditions of Definition `tame` that concern the shape of the graph (a plane graph, faces of 3 to 6
vertices, at most 15 vertices) are not part of `Tame`: the theorem `classification` is about the graphs that
the generation produces.
-/

namespace Kepler.Tame

/-- **A tame final graph.** -/
structure Tame (s : PG) : Prop where
  nv13 : 13 ≤ s.nv
  deg : ∀ v, v < s.nv → 3 ≤ cntV v s.fin ∧ cntV v s.fin ≤ 7
  typ : ∀ v, v < s.nv → 6 ≤ cntV v s.fin → 1 ≤ tR v s.fin →
    tP v s.fin = 5 ∧ tQ v s.fin = 0 ∧ tR v s.fin = 1
  wt : ∃ ts : List ℝ, Adm s.fin ts ∧
    (∀ v, v < s.nv → tR v s.fin = 0 → (bOf (tP v s.fin) (tQ v s.fin) : ℝ) ≤ wsum (atV v) s.fin ts) ∧
    (∀ v, v < s.nv → tP v s.fin = 5 → tQ v s.fin = 0 → tR v s.fin = 1 →
      (A501 : ℝ) ≤ wsum (triV v) s.fin ts) ∧
    wsum (fun _ => true) s.fin ts < (TGT : ℝ)

end Kepler.Tame
