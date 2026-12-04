# Completeness of the generation of plane graphs (`Kepler/Complete`)

**State (4 December 2026): Lean verified** (no `sorry`, no `native_decide`, no new axioms; every result below
depends on `[propext, Classical.choice, Quot.sound]`, `mem_cands` on `[propext, Quot.sound]`; see `All.lean`).
Built on the server with `scripts/build.py` (module by module); not committed.

Every tame plane graph arises, up to isomorphism, in the generation of `Kepler/Tame/Basic.lean`
(`Reach M (seed M) g`), for the choice of face and vertex made there. With `Kepler.Tame.classification` this
gives Computation `comp:classification` for all tame plane graphs.

## Key observation

The simulation works for **every** choice of nonfinal face and of its vertex: at each step, whatever nonfinal
face `ys = [y₀, …, y_{L-1}]` the generation picks, the plane map `H` has a face `F` inside the region bounded by
`ys` that contains the edge `y_{L-1} → y₀`, and `F` is one of the candidates (`cand`). So nothing about `minLen`,
`pickLen`, `bestPos` or the field `cnt` is needed (only `chosen_spec`). `Reach` (Reach.lean) is the unpruned step
relation (all candidates of the sizes `3, …, M` of the tables `cands`); pruning is only in `Explored`/`Check.lean`.

## Main statements

```lean
-- Map.lean: a plane map on a finite simple graph G
structure PMap where
  φ : Perm G.Dart                                -- face successor
  fst_φ : ∀ d, (φ d).fst = d.snd
  rot : ∀ d d' : G.Dart, d.snd = d'.snd → ∃ k : ℕ, (rho φ)^[k] d = d'   -- rho d = (φ d).symm
  conn : G.Connected
  euler : (Fintype.card V : ℤ) - Nat.card G.edgeSet + Nat.card (Quotient (Perm.SameCycle.setoid φ)) = 2

-- Main.lean: g and H are isomorphic (orientation preserving)
structure Corr (g : PG) (φ : ℕ → V) : Prop where
  inj : ∀ a b, a < g.nv → b < g.nv → φ a = φ b → a = b
  surj : ∀ v, ∃ a, a < g.nv ∧ φ a = v
  vs : ∀ f ∈ g.fin, ∀ a ∈ f.vs, a < g.nv
  face : ∀ f ∈ g.fin, ∃ d, H.fcyc d = f.vs.map φ          -- a final face is a face cycle of H
  uniq : ∀ F, (g.fin.map fun f => ind (H.FinRep (f.vs.map φ) F)).sum = 1   -- each face of H exactly once

theorem Kepler.Complete.PMap.completeness (H : PMap G) {M : ℕ} (hM1 : 3 ≤ M) (hM2 : M ≤ 6)
    (hV : Fintype.card V ≤ 15) (hsimp : ∀ d, H.FaceSimple d) (hle : ∀ d, H.flen d ≤ M)
    (hex : ∃ d, H.flen d = M) :
    ∃ g φ, Reach M (seed M) g ∧ isFinal g = true ∧ g.WF M ∧ H.Corr g φ

-- TameH.lean: conditions (2)-(4) of Definition `tame` for H, constants of Kepler.Tame.Tame
structure TameH : Prop where
  nv13 : 13 ≤ Fintype.card V
  deg : ∀ v, 3 ≤ H.nAt v ∧ H.nAt v ≤ 7
  typ : ∀ v, 6 ≤ H.nAt v → 1 ≤ H.rAt v → H.pAt v = 5 ∧ H.qAt v = 0 ∧ H.rAt v = 1
  wt : ∃ t : H.Fc → ℝ, (∀ F, (dW (H.fl F) : ℝ) ≤ t F) ∧
    (∀ v, H.rAt v = 0 → (bOf (H.pAt v) (H.qAt v) : ℝ) ≤ ∑ F ∈ H.facesAt v, t F) ∧
    (∀ v, H.pAt v = 5 → H.qAt v = 0 → H.rAt v = 1 → (A501 : ℝ) ≤ ∑ F ∈ H.trisAt v, t F) ∧
    ∑ F, t F < (TGT : ℝ)

theorem Kepler.Complete.PMap.tame_of_corr : H.Corr g φ → H.TameH → Tame g
theorem Kepler.Complete.PMap.tame_final (same hypotheses as completeness) (ht : H.TameH) :
    ∃ g φ, Reach M (seed M) g ∧ isFinal g = true ∧ Tame g ∧ H.Corr g φ
      -- exactly the hypotheses of Kepler.Tame.classification
theorem Kepler.Complete.PMap.nAt_eq_degree (hsimp : ∀ d, H.FaceSimple d) (v : V) : H.nAt v = G.degree v

-- FromGeom.lean, GeomConn.lean, GeomDict.lean: the plane graph of an admissible Kepler.GGraph
theorem Kepler.Complete.Geom.rotCyc_of_adm (hG : G.Adm) : RotCyc G      -- prv a is one cycle on the nbrs
theorem Kepler.Complete.Geom.conn_of_adm (hG : G.Adm) :
    ∀ a ∈ G.N, ∀ b ∈ G.N, Relation.ReflTransGen G.E a b                 -- G is connected
noncomputable def pmapOf (hG : G.Adm) (hN : G.N.Nonempty) : PMap (sg G hG.pre)   -- φ = step
theorem faceSimple_pmapOf : (pmapOf hG hN).FaceSimple d        -- Walk.fan, three_le_per
theorem flen_pmapOf : (pmapOf hG hN).flen d = G.per (toR d)
theorem Kepler.Complete.Geom.tame_final_geom (hG : G.Adm) (hN : G.N.Nonempty) {M : ℕ} (hM1 : 3 ≤ M)
    (hM2 : M ≤ 6) (hV : G.N.card ≤ 15) (hle : ∀ d ∈ G.darts, G.per d ≤ M)
    (hex : ∃ d ∈ G.darts, G.per d = M) (ht : (pmapOf hG hN).TameH) :
    ∃ g φ, Reach M (seed M) g ∧ isFinal g = true ∧ Tame g ∧ (pmapOf hG hN).Corr g φ
theorem Kepler.Complete.Geom.tameH_of_geom : (conditions on G.darts, G.per and a weight τ on the darts
    constant along faces, e.g. tauF; total `∑ e ∈ G.darts, τ e / G.per e < TGT`) → (pmapOf hG hN).TameH
theorem Kepler.Complete.Geom.tauF_step (hG : G.Adm) (d) (hd : G.E d.1 d.2) : tauF G (G.step d) = tauF G d
```

## Proof structure (files)

| File | Contents |
|---|---|
| `Map.lean` | `PMap`, faces (`SameCycle` classes), `dual_const` (dual connectivity), boundaries `bd`, the chain lemma `chain_eq`, `bd_unique`, `regionOf`, `fcyc`, `cycPairs` |
| `Z2.lean` | incidences mod 2: `A·S = 0`, `rank S = |V|-1`, `rank A = rank Aᵀ = |F|-1`, with Euler `ker A = range S` |
| `Cycle.lean` | simple cycles `SCyc`, their edges, rotation invariance |
| `Jordan.lean` | **Jordan curve theorem** `sjct`: a simple cycle bounds a set of faces (left faces connected around the cycle; a dual path from left to right would give an odd cycle mod 2); `reg`, `bd_reg` |
| `Split.lean` | `pathPairs`, `chain_eq'`, interior vertices (`interior`), **`path_split`**: a region cut by a path through its inside is the disjoint union of two regions |
| `Face.lean` | the vertex cycle of a simple face is a simple cycle bounding exactly that face |
| `HStep.lean` | the walk of a candidate for any vertex type (`PW`, `pwStep`); `hwalk_all`: along the face `F` inside the region of `Y` at the edge `(Y_{L-1}, Y₀)` the old vertices are increasing (`ItemsOK`), the cut faces are simple cycles, `R = {F} ⊔ regions of the cuts` |
| `WalkSpec.lean` | what `cand` computes (`walkNew_eq`, `walkOld_eq`, `walkItems_eq`, `cand_eq`) under `NValid` |
| `Cands.lean` | the tables `cands L n` are the lexicographic enumerations (`decide +kernel`, 52 cases), so every well formed item list is a candidate (`mem_cands`) |
| `Sim.lean`, `SimLemmas.lean`, `SimStep.lean` | invariant `Inv`, the seed (`inv_seed`), `chosen_some`, the image of the walk on numbers is the walk on `H` (`nfinal_stream`, `pwRun_map`), validity from chords/counts (`nv_stream`, `nvalid_of_NV`), **`inv_step`** |
| `Main.lean` | induction on `#faces - |fin|`, `Corr`, **`completeness`** |
| `TameH.lean`, `Dict.lean` | `TameH`, `tame_of_corr`, `tame_final`, `nAt_eq_degree`, faces at a vertex = darts out of it, `sum_faces` |
| `FromGeom.lean`, `GeomConn.lean`, `GeomDict.lean`, `GeomTau.lean` | `GGraph` → `PMap` (Euler from `GGraph.euler`, rotation cycles, connectivity by the covering argument of `cover`), `tame_final_geom`, `tameH_of_geom`, `tauF_step` |

## What is left for the composition (not in this folder)

For the plane graph `G = pgraph W` of a contravening packing (`hG : G.Adm`):
* `G.N.card ≤ 15` and `13 ≤ G.N.card` (Lemma `contravening`);
* face sizes: `M := max per ∈ {3,…,6}` (`three_le_per`, Lemma `face-size`), so `hle`, `hex`;
* the hypotheses of `tameH_of_geom` (Lemma `node-types`, Computation `table`, Theorem `main-local`, Lemma
  `target`), with the constants of `Kepler.Tame.Tame` (at most those of the text); `τ = tauF G` is constant along
  faces (`tauF_step`), and `∑ e ∈ G.darts, τ e / G.per e` is the left side of Lemma `target`;
* then `Kepler.Tame.classification hM1 hM2 hr hf ht` gives `isoOK g k ph`; relating the graph `k` of the list to
  `G` (through `Corr` and the meaning of `isoOK`) is the link to (C3).
