import Kepler.Analytic.Graph.Cover

/-!
# Admissible graphs are connected

A set `C` of nodes closed under the edges gives the admissible graph `G.restrict C` with the same rotation, the
same facial walks and the same periods (`restrict_prv`, `restrict_per`). If `C` and its complement were both
nonempty, Euler's formula `V - E + F = 2` would hold for both pieces and for `G`, whose counts are the sums:
`2 + 2 = 2`. Hence **`closed_eq`**: a nonempty closed set of nodes is all of `N`, and **`connected`**: any two
nodes are joined by a path of edges.
-/

namespace Kepler

namespace GGraph

open Classical

variable {G : GGraph}

theorem minimalPeriod_congr {α : Type*} {f g : α → α} {x : α} (h : ∀ n, f^[n] x = g^[n] x) :
    Function.minimalPeriod f x = Function.minimalPeriod g x := by
  have hp : ∀ n, Function.IsPeriodicPt f n x ↔ Function.IsPeriodicPt g n x := fun n => by
    unfold Function.IsPeriodicPt Function.IsFixedPt; rw [h n]
  apply Nat.dvd_antisymm
  · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, hp]; exact Function.isPeriodicPt_minimalPeriod g x
  · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, ← hp]; exact Function.isPeriodicPt_minimalPeriod f x

/-- A set of nodes closed under the edges. -/
structure Closed (G : GGraph) (C : Finset R3) : Prop where
  sub : C ⊆ G.N
  closed : ∀ a b, a ∈ C → G.E a b → b ∈ C

/-- The restriction of a graph to a set of nodes. -/
def restrict (G : GGraph) (C : Finset R3) : GGraph := ⟨C, fun a b => G.E a b ∧ a ∈ C⟩

theorem restrict_adm (hG : G.Adm) {C : Finset R3} (hC : G.Closed C) : (G.restrict C).Adm where
  pre :=
    { ne_zero := fun a ha => hG.pre.ne_zero a (hC.sub ha)
      ray_ne := fun a ha b hb hab c hc => hG.pre.ray_ne a (hC.sub ha) b (hC.sub hb) hab c hc
      symm := fun a b h => ⟨hG.pre.symm a b h.1, hC.closed a b h.2 h.1⟩
      edge_mem := fun a b h => ⟨h.2, hC.closed a b h.2 h.1, (hG.pre.edge_mem a b h.1).2.2⟩
      edge_indep := fun a b h => hG.pre.edge_indep a b h.1
      node_off_edge := fun a b c h hc hca hcb => hG.pre.node_off_edge a b c h.1 (hC.sub hc) hca hcb
      edges_disjoint := fun a b a' b' h h' => hG.pre.edges_disjoint a b a' b' h.1 h'.1
      edges_common := fun a b b' h h' => hG.pre.edges_common a b b' h.1 h'.1 }
  surr := fun a ha => by
    obtain ⟨⟨b, hb⟩, h2⟩ := hG.surr a (hC.sub ha)
    refine ⟨⟨b, hb, ha⟩, fun b' hb' => ?_⟩
    obtain ⟨c, hc, hcb, hlt⟩ := h2 b' hb'.1
    exact ⟨c, ⟨hc, ha⟩, hcb, hlt⟩

theorem restrict_prv (hG : G.Adm) {C : Finset R3} (hC : G.Closed C) {a c : R3} (ha : a ∈ C) (hac : G.E a c) :
    (G.restrict C).prv a c = G.prv a c := by
  obtain ⟨h1, h2, h3⟩ := prv_spec hG hac
  exact prv_unique (restrict_adm hG hC) ⟨hac, ha⟩ ⟨h1, ha⟩ h2 (fun x hx hxc => h3 x hx.1 hxc)

theorem restrict_iter (hG : G.Adm) {C : Finset R3} (hC : G.Closed C) {d : R3 × R3} (hd : d.1 ∈ C)
    (hE : G.E d.1 d.2) (n : ℕ) : (G.restrict C).step^[n] d = G.step^[n] d ∧
      (G.step^[n] d).1 ∈ C ∧ G.E (G.step^[n] d).1 (G.step^[n] d).2 := by
  induction n with
  | zero => exact ⟨rfl, hd, hE⟩
  | succ n ih =>
    obtain ⟨e, hm, hE'⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e]
    have hm2 : (G.step^[n] d).2 ∈ C := hC.closed _ _ hm hE'
    have hE2 : G.E (G.step^[n] d).2 (G.step^[n] d).1 := hG.pre.symm _ _ hE'
    refine ⟨?_, hm2, prv_mem hG hE2⟩
    show ((G.step^[n] d).2, (G.restrict C).prv (G.step^[n] d).2 (G.step^[n] d).1) =
      ((G.step^[n] d).2, G.prv (G.step^[n] d).2 (G.step^[n] d).1)
    rw [restrict_prv hG hC hm2 hE2]

theorem restrict_per (hG : G.Adm) {C : Finset R3} (hC : G.Closed C) {d : R3 × R3} (hd : d.1 ∈ C)
    (hE : G.E d.1 d.2) : (G.restrict C).per d = G.per d :=
  minimalPeriod_congr fun n => (restrict_iter hG hC hd hE n).1

theorem restrict_darts (hG : G.Adm) {C : Finset R3} (hC : G.Closed C) :
    (G.restrict C).darts = G.darts.filter (fun d => d.1 ∈ C) := by
  ext d
  rw [mem_darts (restrict_adm hG hC).pre, Finset.mem_filter, mem_darts hG.pre]
  rfl

/-- **A nonempty set of nodes closed under the edges is all of `N`.** -/
theorem closed_eq (hG : G.Adm) {C : Finset R3} (hC : G.Closed C) (hne : C.Nonempty) : C = G.N := by
  by_contra hCN
  set D := G.N \ C with hD
  have hDne : D.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hCN (Finset.Subset.antisymm hC.sub (Finset.sdiff_eq_empty_iff_subset.mp h))
  have hDC : G.Closed D := ⟨Finset.sdiff_subset, fun a b ha hab => by
    obtain ⟨haN, haC⟩ := Finset.mem_sdiff.mp ha
    refine Finset.mem_sdiff.mpr ⟨(hG.pre.edge_mem a b hab).2.1, fun hbC => haC ?_⟩
    exact hC.closed b a hbC (hG.pre.symm a b hab)⟩
  have hAC := restrict_adm hG hC
  have hAD := restrict_adm hG hDC
  have eC := euler hAC hne
  have eD := euler hAD hDne
  have eG := euler hG (hne.mono hC.sub)
  -- the counts add up
  have hN : (G.N.card : ℝ) = C.card + D.card := by
    rw [hD, Finset.card_sdiff_of_subset hC.sub]
    have := Finset.card_le_card hC.sub
    push_cast [this]
    ring
  have hsplit : ∀ f : R3 × R3 → ℝ, ∑ d ∈ G.darts, f d =
      ∑ d ∈ (G.restrict C).darts, f d + ∑ d ∈ (G.restrict D).darts, f d := by
    intro f
    rw [restrict_darts hG hC, restrict_darts hG hDC, ← Finset.sum_filter_add_sum_filter_not G.darts (fun d => d.1 ∈ C)]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_filter, hD, Finset.mem_sdiff]
    constructor
    · rintro ⟨hd, h⟩
      exact ⟨hd, ((mem_darts hG.pre).mp hd |> fun hE => (hG.pre.edge_mem _ _ hE).1), h⟩
    · rintro ⟨hd, -, h⟩
      exact ⟨hd, h⟩
  have hdarts : (G.darts.card : ℝ) = (G.restrict C).darts.card + (G.restrict D).darts.card := by
    have := hsplit (fun _ => 1)
    simpa using this
  have hfaces : (G.faces.card : ℝ) = (G.restrict C).faces.card + (G.restrict D).faces.card := by
    rw [← sum_inv_per hG, ← sum_inv_per hAC, ← sum_inv_per hAD, hsplit]
    congr 1
    · apply Finset.sum_congr rfl
      intro d hd
      rw [restrict_darts hG hC, Finset.mem_filter] at hd
      rw [restrict_per hG hC hd.2 ((mem_darts hG.pre).mp hd.1)]
    · apply Finset.sum_congr rfl
      intro d hd
      rw [restrict_darts hG hDC, Finset.mem_filter] at hd
      rw [restrict_per hG hDC hd.2 ((mem_darts hG.pre).mp hd.1)]
  have hNC : ((G.restrict C).N.card : ℝ) = C.card := rfl
  have hND : ((G.restrict D).N.card : ℝ) = D.card := rfl
  linarith

/-- **Admissible graphs are connected.** -/
theorem connected (hG : G.Adm) {a b : R3} (ha : a ∈ G.N) (hb : b ∈ G.N) : Relation.ReflTransGen G.E a b := by
  set C := G.N.filter (fun c => Relation.ReflTransGen G.E a c) with hCdef
  have hC : G.Closed C := ⟨Finset.filter_subset _ _, fun c d hc hcd => by
    obtain ⟨-, hac⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨(hG.pre.edge_mem c d hcd).2.1, hac.tail hcd⟩⟩
  have haC : a ∈ C := Finset.mem_filter.mpr ⟨ha, Relation.ReflTransGen.refl⟩
  have := closed_eq hG hC ⟨a, haC⟩
  rw [← this] at hb
  exact (Finset.mem_filter.mp hb).2

end GGraph

end Kepler

#print axioms Kepler.GGraph.connected
