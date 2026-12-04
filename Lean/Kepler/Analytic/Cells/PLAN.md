# Sections 4 and 5: plan and state of the formalization (`Kepler.NegligibleG`)

Target: `Kepler.NegligibleG` (Main.lean). The text proves it as Theorem `G` (Section 5.3) from Lemma `accounting`
(2), Theorem `cluster` (1), (2), and the facts of Section 4 on Marchal cells.

## State

**Lean verified** (axioms `propext`, `Classical.choice`, `Quot.sound`; no `sorry`):

* `Kepler.negligibleG_of : MarchalCells → CellClaims → NegligibleG` (`Cells/Main.lean`);
* `Kepler.negligibleG_of_entries : MarchalCells → Cells.EntriesQ → Cells.ClaimsOpen → NegligibleG`
  (`Cells/C1.lean`), where `EntriesQ` is a list of 299 entries of (C1) and `ClaimsOpen` the claims not yet derived;
* `Kepler.kepler_of_cells : MainEstimate → MarchalCells → CellClaims → KeplerConjecture`.

**Remaining hypotheses**:

* `MarchalCells` (Section 4 and Lemmas `gamma-formulas`, `wedges`, `23cell`): every saturated packing has a
  `CellSystem` with `Shapes` and `Clusters`. Nothing of Section 4 (Voronoi faces, Rogers simplices, Marchal cells,
  the partition, the angle sums) is formalized yet.
* `ClaimsOpen`: `ClaimTSK3`, `ClaimTSK4` (Computation `TSKAJXY`), `ClaimQ8`, `ClaimQ13`.
* `EntriesQ`: entries of (C1) (proved on the server in the generated modules `Kepler/Nonlinear/Gen/I<index>`).

## Layers (files)

1. `Basic.lean`: `CellSystem V` (cells, vertex sets `V ∩ X`, `sol`, `dih`; measurable, a.e. disjoint, finitely many in
   a ball, `X ⊆ B̄(v, 3)`, bounded number of cells at a vertex, `sol, dih ≥ 0`, `Σ sol = 4π`, `Σ dih ≤ 2π`);
   `γ` (`gam`), critical pairs (`ECo`), `wt`, `β` (`beta`, with `Σ_{e ∈ EC(X)} β = 0`), `Γ` (`Gam`); Lemma `count`
   (2) (`card_shell_le`).
2. `Accounting.lean`: Lemma `accounting` (2). `TheoremG.lean`: `negligible_of_cluster` (Theorem `G` from
   Theorem `cluster`).
3. `Claims.lean`: bounds for `σ₀, τ₀, m₁, m₂`; Lemma `2cell` (`tfun_gt`, `tfun_nonneg`); `γ₄`, `γ₃`, `dih1`,
   `delta`, `rad2`, `eta`, `kcount`, `betaY`, `g4`, `g3`, `dl`, `g23` in the functions of the list; the claims
   `ClaimTSK3`, `ClaimTSK4`, `ClaimQ1` … `ClaimQ13` (`ClusterClaims`) as real statements.
4. `ClusterData.lean`, `ClusterProof.lean`: the data of a cluster (`ClusterData`, `Valid`), the facts (Q1)-(Q12) per
   wedge, `lower_sum`, `cancel` (Step 1), the configurations `C_{3,3}`, `C_{4,4}`, `C_{4,3}`, `C_{5,4}`, `C_{5,3}`,
   `C_{6,3}`, and `sum_g_nonneg` (Section 5.6).
5. `Main.lean`: `Shapes`, `Clusters`, `cluster1`, `cluster2` (Theorem `cluster`), `MarchalCells`, `CellClaims`,
   `negligibleG_of`.
6. Claims from entries: `EntryLemmas.lean` (boxes, `γ₄` in the form of the entries, symmetries `v₂ ↔ v₃`,
   `v₀ ↔ v₁`), `GenSupport.lean`, `ClaimsC1.lean` (Q1, Q2, Q3, Q4 for 4-cells, Q6, Q12), `GenGLF.lean` (`γ₄ > 0` for
   non-quarters, 64 entries), `GenQ5c.lean`, `ClaimsQ5.lean` (Q5), `ZTSupport.lean`, `GenQ7.lean`, `ClaimsQ7.lean`
   (Q7), `ClaimsQ9.lean` (Q9 from its entries and (Q8); the relabelling of the 3-cell), `ClaimsQ10.lean` (Q4 for
   23-cells, Q10), `ClaimsQ11.lean` (Q11, with the arctan bounds of the window `α ∈ [1.946, 2.089]`), `C1.lean`
   (assembly). `Gen*.lean` are written by the scripts `Cells/gen/gen_glf.py`, `gen_q5c.py`, `gen_q7.py` (with
   `entrygen.py`: they parse the boxes of the entries in `Kepler/Ineq/Statements.lean` and emit one case per cutoff
   pattern; run with `python3 -I`).

## Deviations from the text, and gaps of the text filled here

* `β(e, X)`: Section 5.2 defines it for 4-cells with exactly two critical edges, opposite; Section 5.7 uses it only
  when the other four edges are subcritical (the derivations of (Q5) "exactly one small leaf" and (Q7) need this).
  Theorem `G` only needs `Σ_{e ∈ EC(X)} β = 0`, so `β` is defined with the subcritical condition (`BetaPair`).
* Step 1 of Section 5.6 concludes that the configuration is `C_{3,3}`, `C_{4,4}`, `C_{4,3}` or `C_{5,4}`; the
  computation given there does not exclude `C_{5,3}`, `C_{6,3}` (`k = 3` 4-cells and 2 or 3 23-cells). They are
  treated in `conf53`, `conf63` like `C_{5,4}`. (`C_{n,4}` with `n ≥ 6` is excluded by the same computation as for
  blocks `3 + 1`.) `C_{5,4}` is proved with a shorter case analysis (`conf54`).
* `Cell4` records that both faces through the spine have circumradius `< √2` (they are leaves); this is used with
  `CIHTIUM` in (Q5).
* `Wedge23` (the data of a 23-cell) contains both statements of Lemma `23cell` (the simplex `y`, and for `y₄ > √8`
  the simplex `y'` with `y₄ = √8`) and the triangle inequality `y₄ ≤ y₅ + y₆` used for (Q11); these are geometric
  (turning the end leaf about the spine), so they are part of the geometric hypothesis `MarchalCells`.

## Next steps

* The rescaled forms (`dih_x_div_sqrtdelta_posbranch`, `sol_euler_x_div_sqrtdelta`): Eriksson's formula for the
  solid angle; then (Q8), `g3pos`, `TSKAJXY`.
* (Q13): the 230 entries of `OXLZLEZ` and the coverage of `ox3q1h.py`.
* Section 4: Voronoi faces, Rogers simplices, Marchal cells, partition, angle sums, and the data of `Shapes`,
  `Clusters` for the Marchal cells.
