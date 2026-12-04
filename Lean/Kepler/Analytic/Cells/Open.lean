import Kepler.Analytic.Cells.C1
import Kepler.Analytic.Cells.OpenTSK4
import Kepler.Analytic.Cells.OpenQ13

/-!
# The four claims of Section 5 that `C1.lean` left open (`ClaimsOpen`), from entries of (C1)

* `ClaimTSK3` (Computation `TSKAJXY`, 3-cells): `claimTSK3_of` (`OpenG3.lean`), from `QZECFIC wt0 corner`
  (`Corner4`), `QZECFIC wt0` (620), `QZECFIC wt0 sqrt8` (621), `QZECFIC wt2 A split(3/4)` (627), `CIHTIUM` (238).
* `ClaimTSK4` (Computation `TSKAJXY`, 4-cells): `claimTSK4_of` (`OpenTSK4.lean`), from `TSKAJXY-RIBCYXU sharp`
  (`Corner0`), `TSKAJXY-IYOUOBF sharp v2` (`Corner1`, 807, 808) and `TSKAJXY-GXSABWC DIV`, `IYOUOBF sym`,
  `RIBCYXU sym`, `TADIAMB`, `WKGUESB sym`, `XLLIPLS`, `delta_x4`, `eulerA` (634 to 641).
* `ClaimQ8`: `claimQ8_of` (`OpenG3.lean`), from `QZECFIC wt1` (622, 623), `QZECFIC wt2 A` (624 to 627), `CIHTIUM`.
* `ClaimQ13`: `claimQ13_of` (`OpenQ13.lean`), from the 230 entries `OXLZLEZ 6346351218 i n` (338 to 567).

The rescaled forms of the list (Section 5.7) are proved in `OpenSol.lean`: Eriksson's formula for the solid angle
(`sol_eriksson`) and the rescaled acute dihedral angle (`dihatn_rescaled`). The coverage check of `ox3q1h.py` is
the decision tree `q13_cover` (written by `gen/gen_q13.py`).

**`claimsOpen_of : EntriesOpen → ClaimsOpen`**, and `negligibleG_of_entries_open : MarchalCells → EntriesQ →
EntriesOpen → NegligibleG`.
-/

namespace Kepler

open scoped Real

namespace Cells

open Ineq

/-- The entries of (C1) for the four claims of `ClaimsOpen` (249 entries and three corner cases). -/
structure EntriesOpen : Prop where
  -- `CIHTIUM`
  e238 : Entry0238
  -- `QZECFIC wt0`, `wt0 sqrt8`, `wt1`, `wt2 A`
  e620 : Entry0620
  e621 : Entry0621
  e622 : Entry0622
  e623 : Entry0623
  e624 : Entry0624
  e625 : Entry0625
  e626 : Entry0626
  e627 : Entry0627
  -- `TSKAJXY-GXSABWC DIV`, `IYOUOBF sym`, `RIBCYXU sym`, `TADIAMB`, `WKGUESB sym`, `XLLIPLS`, `delta_x4`, `eulerA`
  e634 : Entry0634
  e635 : Entry0635
  e636 : Entry0636
  e637 : Entry0637
  e638 : Entry0638
  e639 : Entry0639
  e640 : Entry0640
  e641 : Entry0641
  -- `TSKAJXY-IYOUOBF sharp v2 case1_tm`, `case2_tm`
  e807 : Entry0807
  e808 : Entry0808
  -- the corner cases `TSKAJXY-RIBCYXU sharp case_tm`, `TSKAJXY-IYOUOBF sharp v2 case0_tm`, `QZECFIC wt0 corner`
  c0 : Corner0
  c1 : Corner1
  c4 : Corner4
  -- `OXLZLEZ 6346351218 i n`
  ox : EntriesOX

/-- **The four open claims of Section 5 from entries of (C1).** -/
theorem claimsOpen_of (h : EntriesOpen) : ClaimsOpen where
  tsk3 := claimTSK3_of h.e238 h.e620 h.e621 h.e627 h.c4
  tsk4 := claimTSK4_of h.e634 h.e635 h.e636 h.e637 h.e638 h.e639 h.e640 h.e641 h.e807 h.e808 h.c0 h.c1
  q8 := claimQ8_of h.e238 h.e622 h.e623 h.e624 h.e625 h.e626 h.e627
  q13 := claimQ13_of h.ox

end Cells

/-- **Theorem `G` from the Marchal cells and entries of (C1).** -/
theorem negligibleG_of_entries_open (h4 : MarchalCells) (hE : Cells.EntriesQ) (hO : Cells.EntriesOpen) :
    NegligibleG :=
  negligibleG_of_entries h4 hE (Cells.claimsOpen_of hO)

end Kepler

#print axioms Kepler.Cells.sol_eriksson
#print axioms Kepler.Cells.claimTSK3_of
#print axioms Kepler.Cells.claimTSK4_of
#print axioms Kepler.Cells.claimQ8_of
#print axioms Kepler.Cells.claimQ13_of
#print axioms Kepler.Cells.claimsOpen_of
#print axioms Kepler.negligibleG_of_entries_open
