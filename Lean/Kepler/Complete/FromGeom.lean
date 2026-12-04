import Kepler.Complete.GeomConn
import Kepler.Complete.TameH

/-!
# Completeness of the generation: the plane map of an admissible graph

For an admissible graph `G : Kepler.GGraph` (`Graph/Rot.lean`): the simple graph `sg G` on the nodes, the face
successor `phiG` (the step `step d = (d.2, prv d.2 d.1)` of `Graph/Walk.lean` on the darts) and

* `rotCyc_of_adm`: the rotation `prv a` at every node is one cycle on its neighbours (the azimuths from a fixed
  neighbour increase along `nxt`);
* `pmapOf`: the plane map; connectivity is `conn_of_adm` (`GeomConn.lean`), Euler's formula is
  `Kepler.GGraph.euler`;
* `faceSimple_pmapOf`: the faces are simple cycles of at least three vertices (`Walk.fan`, `three_le_per`);
* `flen_pmapOf`: the length of a face is `G.per` of the dart.

Connectivity is not proved here (a geometric fact about `G`).
-/

set_option linter.unusedSectionVars false

namespace Kepler.Complete

open Kepler Kepler.GGraph Function

namespace Geom

variable {G : GGraph}

/-- The nodes, as a type. -/
abbrev Nd (G : GGraph) := {a : R3 // a ∈ G.N}

noncomputable instance (G : GGraph) : DecidableEq (Nd G) := Classical.decEq _

/-- The simple graph of an admissible graph. -/
def sg (G : GGraph) (hG : G.Pre) : SimpleGraph (Nd G) where
  Adj a b := G.E a.1 b.1
  symm := ⟨fun _ _ h => hG.symm _ _ h⟩
  loopless := ⟨fun _ h => (hG.edge_mem _ _ h).2.2 rfl⟩

noncomputable instance (hG : G.Pre) : DecidableRel (sg G hG).Adj := Classical.decRel _

/-- A dart as a pair of points. -/
def toR {hG : G.Pre} (d : (sg G hG).Dart) : R3 × R3 := (d.fst.1, d.snd.1)

theorem toR_inj {hG : G.Pre} : Injective (toR (hG := hG)) := by
  intro d d' h
  apply SimpleGraph.Dart.ext
  simp only [toR, Prod.mk.injEq] at h
  exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)

theorem toR_edge {hG : G.Pre} (d : (sg G hG).Dart) : G.E (toR d).1 (toR d).2 := d.adj

/-- The step on the darts. -/
noncomputable def stepD (hG : G.Adm) (d : (sg G hG.pre).Dart) : (sg G hG.pre).Dart :=
  ⟨(d.snd, ⟨G.prv d.snd.1 d.fst.1, (hG.pre.edge_mem _ _ (prv_mem hG (hG.pre.symm _ _ d.adj))).2.1⟩),
    prv_mem hG (hG.pre.symm _ _ d.adj)⟩

theorem toR_stepD (hG : G.Adm) (d : (sg G hG.pre).Dart) : toR (stepD hG d) = G.step (toR d) := rfl

theorem stepD_inj (hG : G.Adm) : Injective (stepD hG) := by
  intro d d' h
  apply toR_inj
  apply step_inj hG (toR_edge d) (toR_edge d')
  rw [← toR_stepD hG, ← toR_stepD hG, h]

/-- **The face successor** of an admissible graph. -/
noncomputable def phiG (hG : G.Adm) : Equiv.Perm (sg G hG.pre).Dart :=
  Equiv.ofBijective (stepD hG) (Finite.injective_iff_bijective.mp (stepD_inj hG))

theorem phiG_apply (hG : G.Adm) (d : (sg G hG.pre).Dart) : phiG hG d = stepD hG d := rfl

theorem toR_pow (hG : G.Adm) (d : (sg G hG.pre).Dart) (n : ℕ) : toR ((phiG hG ^ n) d) = G.step^[n] (toR d) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, phiG_apply, toR_stepD, ih, iterate_succ_apply']

theorem flen_eq_per (hG : G.Adm) (d : (sg G hG.pre).Dart) :
    minimalPeriod (phiG hG) d = G.per (toR d) := by
  unfold per
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro n
  show (⇑(phiG hG))^[n] d = d ↔ G.step^[n] (toR d) = toR d
  rw [Equiv.Perm.iterate_eq_pow, ← toR_pow hG d n]
  exact ⟨fun h => by rw [h], fun h => toR_inj h⟩

/-- The rotation `prv a` at every node is one cycle on its neighbours. -/
def RotCyc (G : GGraph) : Prop := ∀ a ∈ G.N, ∀ b c, G.E a b → G.E a c → ∃ k : ℕ, (G.prv a)^[k] b = c

/-- `G` is connected. -/
def Conn (G : GGraph) : Prop := ∀ a ∈ G.N, ∀ b ∈ G.N, Relation.ReflTransGen G.E a b

/-! ## The rotation at a node is one cycle -/

theorem nxt_iter_mem (hG : G.Adm) {a b : R3} (hab : G.E a b) (k : ℕ) : G.E a ((G.nxt a)^[k] b) := by
  induction k with
  | zero => exact hab
  | succ k ih => rw [iterate_succ_apply']; exact (nxt_spec hG ih).1

/-- The neighbour that follows `x` has the next azimuth from `b₀`. -/
theorem azim_succ (hG : G.Adm) {a b0 x c : R3} (hb0 : G.E a b0) (hx : G.E a x) (hc : G.E a c)
    (hxc : azim a b0 x < azim a b0 c) :
    azim a b0 x < azim a b0 (G.nxt a x) ∧ azim a b0 (G.nxt a x) ≤ azim a b0 c := by
  obtain ⟨hy, hyx, hmin⟩ := nxt_spec hG hx
  have hi := hG.pre.edge_indep
  have hcx : c ≠ x := by rintro rfl; exact lt_irrefl _ hxc
  have e1 : azim a x c = azim a b0 c - azim a b0 x := by
    rcases azim_add (hi _ _ hb0) (hi _ _ hx) (hi _ _ hc) with h | h
    · linarith
    · have := (azim_mem a x c).2
      have := (azim_mem a b0 c).2
      exfalso
      linarith
  have hle := hmin c hc hcx
  have hpos : 0 < azim a x (G.nxt a x) :=
    lt_of_le_of_ne (azim_mem a x _).1 (Ne.symm (azim_ne_zero hG.pre hx hy (Ne.symm hyx)))
  rcases azim_add (hi _ _ hb0) (hi _ _ hx) (hi _ _ hy) with h | h
  · constructor <;> linarith
  · have := (azim_mem a b0 (G.nxt a x)).1
    have := (azim_mem a b0 c).2
    exfalso
    linarith

/-- **Every neighbour is reached by the rotation `nxt` from any neighbour.** -/
theorem nxt_trans (hG : G.Adm) {a b0 c : R3} (hb0 : G.E a b0) (hc : G.E a c) :
    ∃ k, (G.nxt a)^[k] b0 = c := by
  classical
  by_contra hno
  push Not at hno
  have hcb : b0 ≠ c := hno 0
  have hθb : azim a b0 b0 = 0 := azim_self (hG.pre.edge_indep _ _ hb0)
  have hθc : 0 < azim a b0 c :=
    lt_of_le_of_ne (azim_mem a b0 c).1 (Ne.symm (azim_ne_zero hG.pre hb0 hc hcb))
  set A := (G.nbrs a).filter (fun x => (∃ k, (G.nxt a)^[k] b0 = x) ∧ azim a b0 x < azim a b0 c) with hA
  have hb0A : b0 ∈ A := by
    rw [hA, Finset.mem_filter, G.mem_nbrs]
    exact ⟨⟨(hG.pre.edge_mem _ _ hb0).2.1, hb0⟩, ⟨0, rfl⟩, by rw [hθb]; exact hθc⟩
  obtain ⟨x, hxA, hmax⟩ := A.exists_max_image (azim a b0) ⟨b0, hb0A⟩
  rw [hA, Finset.mem_filter, G.mem_nbrs] at hxA
  obtain ⟨⟨_, hxE⟩, ⟨k, hk⟩, hxc⟩ := hxA
  obtain ⟨h1, h2⟩ := azim_succ hG hb0 hxE hc hxc
  have hyE := (nxt_spec hG hxE).1
  rcases lt_or_eq_of_le h2 with h3 | h3
  · have hyA : G.nxt a x ∈ A := by
      rw [hA, Finset.mem_filter, G.mem_nbrs]
      exact ⟨⟨(hG.pre.edge_mem _ _ hyE).2.1, hyE⟩, ⟨k + 1, by rw [iterate_succ_apply', hk]⟩, h3⟩
    have := hmax _ hyA
    linarith
  · have := azim_inj hG.pre hb0 hyE hc h3
    exact hno (k + 1) (by rw [iterate_succ_apply', hk]; exact this)

theorem prv_iter_nxt_iter (hG : G.Adm) {a : R3} : ∀ (k : ℕ) (c : R3), G.E a c →
    (G.prv a)^[k] ((G.nxt a)^[k] c) = c := by
  intro k
  induction k with
  | zero => intro c _; rfl
  | succ k ih =>
    intro c hc
    rw [iterate_succ_apply, iterate_succ_apply', prv_nxt hG (nxt_iter_mem hG hc k)]
    exact ih c hc

/-- **The rotation at a node of an admissible graph is one cycle.** -/
theorem rotCyc_of_adm (hG : G.Adm) : RotCyc G := by
  intro a _ b c hb hc
  obtain ⟨k, hk⟩ := nxt_trans hG hc hb
  exact ⟨k, by rw [← hk]; exact prv_iter_nxt_iter hG k c hc⟩

theorem toR_rho (hG : G.Adm) (d : (sg G hG.pre).Dart) :
    toR (rho (phiG hG) d) = (G.prv d.snd.1 d.fst.1, d.snd.1) := rfl

theorem rho_snd' (hG : G.Adm) (d : (sg G hG.pre).Dart) : (rho (phiG hG) d).snd = d.snd := rfl

theorem toR_rho_iter (hG : G.Adm) (d : (sg G hG.pre).Dart) (k : ℕ) :
    toR ((rho (phiG hG))^[k] d) = ((G.prv d.snd.1)^[k] d.fst.1, d.snd.1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', toR_rho]
    have h1 : ((rho (phiG hG))^[k] d).snd.1 = d.snd.1 := congrArg Prod.snd ih
    have h2 : ((rho (phiG hG))^[k] d).fst.1 = (G.prv d.snd.1)^[k] d.fst.1 := congrArg Prod.fst ih
    rw [h1, h2, iterate_succ_apply']

theorem rot_of (hG : G.Adm) (hrot : RotCyc G) (d d' : (sg G hG.pre).Dart) (h : d.snd = d'.snd) :
    ∃ k : ℕ, (rho (phiG hG))^[k] d = d' := by
  have ha : d.snd.1 ∈ G.N := d.snd.2
  have hb : G.E d.snd.1 d.fst.1 := hG.pre.symm _ _ d.adj
  have hc : G.E d.snd.1 d'.fst.1 := by rw [h]; exact hG.pre.symm _ _ d'.adj
  obtain ⟨k, hk⟩ := hrot _ ha _ _ hb hc
  refine ⟨k, toR_inj ?_⟩
  rw [toR_rho_iter, hk]
  show (d'.fst.1, d.snd.1) = (d'.fst.1, d'.snd.1)
  rw [h]

theorem conn_of (hG : G.Adm) (hN : G.N.Nonempty) (hconn : Conn G) : (sg G hG.pre).Connected := by
  have key : ∀ x y, Relation.ReflTransGen G.E x y → ∀ (hx : x ∈ G.N) (hy : y ∈ G.N),
      (sg G hG.pre).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y h
    induction h with
    | refl => intro hx hy; exact SimpleGraph.Reachable.refl _
    | @tail b c _ hbc ih =>
      intro hx hc
      have hb : b ∈ G.N := (hG.pre.edge_mem _ _ hbc).1
      exact (ih hx hb).trans (SimpleGraph.Adj.reachable (G := sg G hG.pre) (u := ⟨b, hb⟩) (v := ⟨c, hc⟩) hbc)
  obtain ⟨a, ha⟩ := hN
  have : Nonempty (Nd G) := ⟨⟨a, ha⟩⟩
  exact ⟨fun u v => key u.1 v.1 (hconn u.1 u.2 v.1 v.2) u.2 v.2⟩

theorem card_dart (hG : G.Adm) : Fintype.card (sg G hG.pre).Dart = G.darts.card := by
  classical
  have himg : (Finset.univ.image (toR (hG := hG.pre))) = G.darts := by
    ext e
    rw [Finset.mem_image, mem_darts hG.pre]
    constructor
    · rintro ⟨d, _, rfl⟩
      exact toR_edge d
    · intro he
      exact ⟨⟨(⟨e.1, (hG.pre.edge_mem _ _ he).1⟩, ⟨e.2, (hG.pre.edge_mem _ _ he).2.1⟩), he⟩,
        Finset.mem_univ _, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ toR_inj, Finset.card_univ]

/-- The faces of the plane map and the faces of `G`. -/
noncomputable def fmap (hG : G.Adm) : Quotient (Equiv.Perm.SameCycle.setoid (phiG hG)) → {x // x ∈ G.faces} :=
  Quotient.lift (fun d => ⟨G.orbit (toR d), Finset.mem_image.mpr ⟨toR d, (mem_darts hG.pre).mpr (toR_edge d), rfl⟩⟩)
    (by
      intro d d' h
      apply Subtype.ext
      obtain ⟨k, rfl⟩ := (show Equiv.Perm.SameCycle (phiG hG) d d' from h).exists_nat_pow_eq
      show G.orbit (toR d) = G.orbit (toR ((phiG hG ^ k) d))
      rw [toR_pow, orbit_iter hG (toR_edge d)])

theorem fmap_bij (hG : G.Adm) : Bijective (fmap hG) := by
  constructor
  · intro F F' h
    obtain ⟨d, rfl⟩ := Quotient.exists_rep F
    obtain ⟨d', rfl⟩ := Quotient.exists_rep F'
    have h' : G.orbit (toR d) = G.orbit (toR d') := congrArg Subtype.val h
    apply Quotient.sound
    have hm : toR d' ∈ G.orbit (toR d) := by rw [h']; exact self_mem_orbit hG (toR_edge d')
    obtain ⟨i, _, hi⟩ := mem_orbit.mp hm
    refine ⟨i, ?_⟩
    apply toR_inj
    rw [zpow_natCast, toR_pow, hi]
  · rintro ⟨x, hx⟩
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    have he' := (mem_darts hG.pre).mp he
    refine ⟨Quotient.mk _ ⟨(⟨e.1, (hG.pre.edge_mem _ _ he').1⟩, ⟨e.2, (hG.pre.edge_mem _ _ he').2.1⟩), he'⟩, ?_⟩
    rfl

theorem euler_of (hG : G.Adm) (hN : G.N.Nonempty) :
    (Fintype.card (Nd G) : ℤ) - Nat.card (sg G hG.pre).edgeSet +
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (phiG hG))) = 2 := by
  classical
  have he := euler hG hN
  have hV : Fintype.card (Nd G) = G.N.card := Fintype.card_coe G.N
  have hD := card_dart hG
  have hE : Fintype.card (sg G hG.pre).Dart = 2 * Nat.card (sg G hG.pre).edgeSet := by
    rw [SimpleGraph.dart_card_eq_twice_card_edges, SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  have hF : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (phiG hG))) = G.faces.card := by
    rw [Nat.card_eq_of_bijective _ (fmap_bij hG), Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hF, hV]
  have h1 : (G.darts.card : ℝ) = 2 * Nat.card (sg G hG.pre).edgeSet := by rw [← hD, hE]; push_cast; ring
  rw [h1] at he
  have h2 : ((G.N.card : ℤ) - Nat.card (sg G hG.pre).edgeSet + G.faces.card : ℝ) = 2 := by
    push_cast
    linarith
  exact_mod_cast h2

/-- **The plane map of an admissible graph.** -/
noncomputable def pmapOf (hG : G.Adm) (hN : G.N.Nonempty) : PMap (sg G hG.pre) where
  φ := phiG hG
  fst_φ := fun _ => rfl
  rot := rot_of hG (rotCyc_of_adm hG)
  conn := conn_of hG hN (conn_of_adm hG)
  euler := euler_of hG hN

theorem flen_pmapOf (hG : G.Adm) (hN : G.N.Nonempty)
    (d : (sg G hG.pre).Dart) : (pmapOf hG hN).flen d = G.per (toR d) :=
  flen_eq_per hG d

/-- **The faces of the plane map of an admissible graph are simple cycles** (`Walk.fan`). -/
theorem faceSimple_pmapOf (hG : G.Adm) (hN : G.N.Nonempty)
    (d : (sg G hG.pre).Dart) : (pmapOf hG hN).FaceSimple d := by
  set H := pmapOf hG hN
  have hfl : H.flen d = G.per (toR d) := flen_eq_per hG d
  refine ⟨by rw [hfl]; exact three_le_per hG (toR_edge d), ?_⟩
  have hfan := (Walk.fan hG (walk_of_dart hG (toR_edge d))).1
  unfold PMap.fcyc
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj hij
  rw [List.mem_range, hfl] at hi hj
  apply hfan i j hi hj
  have e : ∀ n, ((H.φ ^ n) d).fst.1 = G.vtx (toR d) n := fun n => by
    show (toR ((phiG hG ^ n) d)).1 = _
    rw [toR_pow]
    rfl
  rw [← e, ← e, hij]

/-- **Completeness for the plane graph of an admissible graph**: if `G` has at most `15` nodes, its faces have at most `M` vertices and one has `M` (`3 ≤ M ≤ 6`), and its plane
map is tame, then the generation of the series `M` reaches a tame final graph isomorphic to it: the hypotheses of
`Kepler.Tame.classification`. -/
theorem tame_final_geom (hG : G.Adm) (hN : G.N.Nonempty)
    {M : ℕ} (hM1 : 3 ≤ M) (hM2 : M ≤ 6) (hV : G.N.card ≤ 15)
    (hle : ∀ d ∈ G.darts, G.per d ≤ M) (hex : ∃ d ∈ G.darts, G.per d = M)
    (ht : (pmapOf hG hN).TameH) :
    ∃ g φ, Kepler.Tame.Reach M (Kepler.Tame.seed M) g ∧ Kepler.Tame.isFinal g = true ∧ Kepler.Tame.Tame g ∧
      (pmapOf hG hN).Corr g φ := by
  apply (pmapOf hG hN).tame_final hM1 hM2 (by rw [Fintype.card_coe]; exact hV)
    (faceSimple_pmapOf hG hN) _ _ ht
  · intro d
    rw [flen_pmapOf]
    exact hle _ ((mem_darts hG.pre).mpr (toR_edge d))
  · obtain ⟨e, he, hper⟩ := hex
    have he' := (mem_darts hG.pre).mp he
    refine ⟨⟨(⟨e.1, (hG.pre.edge_mem _ _ he').1⟩, ⟨e.2, (hG.pre.edge_mem _ _ he').2.1⟩), he'⟩, ?_⟩
    rw [flen_pmapOf]
    exact hper

end Geom

end Kepler.Complete

#print axioms Kepler.Complete.Geom.tame_final_geom
