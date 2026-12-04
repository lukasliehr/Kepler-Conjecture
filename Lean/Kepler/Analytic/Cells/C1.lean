import Kepler.Analytic.Cells.Main
import Kepler.Analytic.Cells.ClaimsQ5
import Kepler.Analytic.Cells.ClaimsQ7
import Kepler.Analytic.Cells.ClaimsQ11

/-!
# `NegligibleG` from the Marchal cells, entries of (C1), and the claims not yet derived

* `EntriesQ`: the entries of (C1) from which (Q1)-(Q7), (Q9), (Q10) (these two with (Q8)), (Q11) and (Q12) are
  derived here (`ClaimsC1.lean`, `ClaimsQ5.lean`, `ClaimsQ7.lean`, `ClaimsQ9.lean`, `ClaimsQ10.lean`,
  `ClaimsQ11.lean`, and the generated `GenGLF.lean`, `GenQ5c.lean`, `GenQ7.lean`): 299 entries (2 for (Q1), 6 for
  (Q2), 2 for (Q3), 1 + 1 for (Q4), 64 + 4 + 24 + 5 for (Q5), 6 for (Q6), 162 + 1 for (Q7), 12 for (Q9), 4 for
  (Q10), 4 for (Q11), 1 for (Q12)).
* `ClaimsOpen`: the claims of Computations `TSKAJXY` and `cluster` that are not derived from entries here:
  `TSKAJXY` for 3- and 4-cells and (Q8) (they use the rescaled functions `…_div_sqrtdelta` of the list, and the
  solid angle by Eriksson's formula), and (Q13) (the 46 records of `OXLZLEZ` and the coverage check of
  `ox3q1h.py`, which is not in Lean).
* **`negligibleG_of_entries`**: `MarchalCells → EntriesQ → ClaimsOpen → NegligibleG`.
-/

namespace Kepler

open scoped Real

namespace Cells

open Ineq

/-- The entries of (C1) used for (Q1)-(Q7) and (Q12). -/
structure EntriesQ : Prop where
  -- (Q1) `BIXPCGW 9455898160`
  e235 : Entry0235
  e236 : Entry0236
  -- (Q2) `QITNPEA 5653753305`, `6206775865`, `3848804089`
  e586 : Entry0586
  e587 : Entry0587
  e590 : Entry0590
  e591 : Entry0591
  e583 : Entry0583
  e584 : Entry0584
  -- (Q3) `FHBVYXZv2 a`
  e244 : Entry0244
  e245 : Entry0245
  -- (Q4) for 4-cells: `BIXPCGW 6652007036 a2`
  e231 : Entry0231
  -- (Q5): `GLFVCVK4 2477216213` (64), `GLFVCVK4a 8328676778` (4), `QITNPEA1 … 9063653052 A` (24),
  -- `BIXPCGW 1738910218 a2`, `7080972881 a2`, `7274157868 a` (2), `CIHTIUM`
  glf : EntriesGLF
  glfa : EntriesGLFa
  qitnpea1 : EntriesQITNPEA1
  e230 : Entry0230
  e232 : Entry0232
  e233 : Entry0233
  e234 : Entry0234
  e238 : Entry0238
  -- (Q6) `QITNPEA 2134082733` (4), `QITNPEA 9939613598` (2)
  e578 : Entry0578
  e579 : Entry0579
  e580 : Entry0580
  e581 : Entry0581
  e592 : Entry0592
  e593 : Entry0593
  -- (Q7) `ZTGIJCF4 i₃ i₄ i₅ i₆ 1821661595` (162), `MKFKQWU`
  zt : EntriesZT
  e336 : Entry0336
  -- (Q12) `JSPEVYT`
  e335 : Entry0335
  -- (Q9) `FHBVYXZ a, b` (4), `QITNPEA 5400790175 a, b` (8)
  e240 : Entry0240
  e241 : Entry0241
  e242 : Entry0242
  e243 : Entry0243
  e570 : Entry0570
  e571 : Entry0571
  e572 : Entry0572
  e573 : Entry0573
  e574 : Entry0574
  e575 : Entry0575
  e576 : Entry0576
  e577 : Entry0577
  -- (Q4) for 23-cells: `GCKBQEA`
  e247 : Entry0247
  -- (Q10) `TEWNSCJ` (2), `PEMKWKU` (2)
  e632 : Entry0632
  e633 : Entry0633
  e568 : Entry0568
  e569 : Entry0569
  -- (Q11) `TXQTPVC` (2), `IXPOTPA` (2)
  e642 : Entry0642
  e643 : Entry0643
  e332 : Entry0332
  e333 : Entry0333

/-- The claims that are not derived from entries here. -/
structure ClaimsOpen : Prop where
  tsk3 : ClaimTSK3
  tsk4 : ClaimTSK4
  q8 : ClaimQ8
  q13 : ClaimQ13

/-- The cell inequalities from the entries and the open claims. -/
theorem cellClaims_of (hE : EntriesQ) (hO : ClaimsOpen) : CellClaims where
  tsk3 := hO.tsk3
  tsk4 := hO.tsk4
  cluster :=
    { q1 := claimQ1_of hE.e235 hE.e236
      q2 := claimQ2_of hE.e586 hE.e587 hE.e590 hE.e591 hE.e583 hE.e584
      q3 := claimQ3_of hE.e244 hE.e245
      q4a := claimQ4a_of hE.e231
      q4b := claimQ4b_of hE.e247
      q5 := claimQ5_of hE.glf hE.glfa hE.qitnpea1 hE.e230 hE.e232 hE.e233 hE.e234 hE.e238
      q6 := claimQ6_of hE.e578 hE.e579 hE.e580 hE.e581 hE.e592 hE.e593
      q7 := claimQ7_of hE.zt hE.glf hE.e336
      q8 := hO.q8
      q9 := claimQ9_of hE.e240 hE.e241 hE.e242 hE.e243 hE.e570 hE.e571 hE.e572 hE.e573 hE.e574 hE.e575
        hE.e576 hE.e577 hE.glf hO.q8
      q10 := claimQ10_of hE.e632 hE.e633 hE.e568 hE.e569 (claimQ12_of hE.e335) hO.q8
      q11 := claimQ11_of hE.e642 hE.e643 hE.e332 hE.e333
      q12 := claimQ12_of hE.e335
      q13 := hO.q13 }

end Cells

/-- **Theorem `G` from the Marchal cells, entries of (C1) and the open claims.** -/
theorem negligibleG_of_entries (h4 : MarchalCells) (hE : Cells.EntriesQ) (hO : Cells.ClaimsOpen) :
    NegligibleG :=
  negligibleG_of h4 (Cells.cellClaims_of hE hO)

end Kepler

#print axioms Kepler.negligibleG_of
#print axioms Kepler.negligibleG_of_entries
#print axioms Kepler.kepler_of_cells
#print axioms Kepler.CellSystem.negligible_of_cluster
#print axioms Kepler.Cells.ClusterData.sum_g_nonneg
#print axioms Kepler.Cells.cellClaims_of
