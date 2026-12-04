import Kepler.Analytic.Final.S9FamBox

/-!
# Section 9: inequality families (written by `certgen/s9/famgen.py`)

The rows of the families `fam0`, `fam1`, `fam2`, `fam3`, `fam4`, `fam5`, `fam6`, `fam7`, `fam8`, `fam9`, `fam10`, `fam11`, `fam12`, `fam13`, `fam14`, `fam15`, `fam16`, `fam17`, `fam18`, `fam19` for the values of the quantities of a dart.
-/

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace Kepler.S9

open Kepler.LP
open scoped Real

/-- The family `fam0` (`ineq32`, ID `3137600529`, darts `apex_flat_h`, direct). -/
theorem fam_0 (hE : Ineq.Entry0047) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_flat_h X) :
    (fam0.rp : ℝ) - fam0.rn ≤ evalS v fam0.pos - evalS v fam0.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam1` (`ineq33`, ID `6284721194`, darts `apex_std3_hll`, direct). -/
theorem fam_1 (hE : Ineq.Entry0122) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_hll X) :
    (fam1.rp : ℝ) - fam1.rn ≤ evalS v fam1.pos - evalS v fam1.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam2` (`ineq34`, ID `9185711902`, darts `apex_std3_hll`, direct). -/
theorem fam_2 (hE : Ineq.Entry0213) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_hll X) :
    (fam2.rp : ℝ) - fam2.rn ≤ evalS v fam2.pos - evalS v fam2.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam3` (`ineq35`, ID `6725783616`, darts `apex_flat`, direct). -/
theorem fam_3 (hE : Ineq.Entry0129) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_flat X) :
    (fam3.rp : ℝ) - fam3.rn ≤ evalS v fam3.pos - evalS v fam3.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam4` (`ineq36`, ID `1248932983`, darts `apex_std3_lhh`, direct). -/
theorem fam_4 (hE : Ineq.Entry0003) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_lhh X) :
    (fam4.rp : ℝ) - fam4.rn ≤ evalS v fam4.pos - evalS v fam4.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam5` (`ineq37`, ID `1836408787`, darts `apex_std3_lhh`, direct). -/
theorem fam_5 (hE : Ineq.Entry0020) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_lhh X) :
    (fam5.rp : ℝ) - fam5.rn ≤ evalS v fam5.pos - evalS v fam5.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam6` (`ineq38`, ID `5943578801`, darts `apex_sup_flat`, direct). -/
theorem fam_6 (hE : Ineq.Entry0114) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_sup_flat X) :
    (fam6.rp : ℝ) - fam6.rn ≤ evalS v fam6.pos - evalS v fam6.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam7` (`ineq39`, ID `2763799127`, darts `apex_sup_flat`, direct). -/
theorem fam_7 (hE : Ineq.Entry0043) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_sup_flat X) :
    (fam7.rp : ℝ) - fam7.rn ≤ evalS v fam7.pos - evalS v fam7.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam8` (`ineq40`, ID `4306175952`, darts `dart_mll_n`, direct). -/
theorem fam_8 (hE : Ineq.Entry0071) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_mll_n X) :
    (fam8.rp : ℝ) - fam8.rn ≤ evalS v fam8.pos - evalS v fam8.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam9` (`ineq41`, ID `2923748598`, darts `dart_mll_n`, direct). -/
theorem fam_9 (hE : Ineq.Entry0044) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_mll_n X) :
    (fam9.rp : ℝ) - fam9.rn ≤ evalS v fam9.pos - evalS v fam9.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam9, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam10` (`ineq42`, ID `6410081357`, darts `apex_std3_lll_wxx`, direct). -/
theorem fam_10 (hE : Ineq.Entry0124) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_lll_wxx X) :
    (fam10.rp : ℝ) - fam10.rn ≤ evalS v fam10.pos - evalS v fam10.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam11` (`ineq43`, ID `7316455966`, darts `apex_std3_lll_wxx`, direct). -/
theorem fam_11 (hE : Ineq.Entry0142) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_lll_wxx X) :
    (fam11.rp : ℝ) - fam11.rn ≤ evalS v fam11.pos - evalS v fam11.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam11, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam12` (`ineq44`, ID `3425739813`, darts `apex_flat`, direct). -/
theorem fam_12 (hE : Ineq.Entry0053) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_flat X) :
    (fam12.rp : ℝ) - fam12.rn ≤ evalS v fam12.pos - evalS v fam12.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam12, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam13` (`ineq45`, ID `5756588587`, darts `apex_std3_lll_wxx`, direct). -/
theorem fam_13 (hE : Ineq.Entry0111) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_lll_wxx X) :
    (fam13.rp : ℝ) - fam13.rn ≤ evalS v fam13.pos - evalS v fam13.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam13, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam14` (`ineq46`, ID `4222324842`, darts `apex_std3_lll_xww`, direct). -/
theorem fam_14 (hE : Ineq.Entry0069) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_lll_xww X) :
    (fam14.rp : ℝ) - fam14.rn ≤ evalS v fam14.pos - evalS v fam14.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam14, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam15` (`ineq47`, ID `9641946727`, darts `apex_flat_l`, direct). -/
theorem fam_15 (hE : Ineq.Entry0223) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_flat_l X) :
    (fam15.rp : ℝ) - fam15.rn ≤ evalS v fam15.pos - evalS v fam15.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam15, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam16` (`ineq48`, ID `2390583444`, darts `dart_std3_mini`, direct). -/
theorem fam_16 (hE : Ineq.Entry0033) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_std3_mini X) :
    (fam16.rp : ℝ) - fam16.rn ≤ evalS v fam16.pos - evalS v fam16.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam16, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam17` (`ineq49`, ID `7291663656`, darts `apex_flat`, direct). -/
theorem fam_17 (hE : Ineq.Entry0141) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_flat X) :
    (fam17.rp : ℝ) - fam17.rn ≤ evalS v fam17.pos - evalS v fam17.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam17, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam18` (`ineq50`, ID `6987934000`, darts `dart_mll_w`, direct). -/
theorem fam_18 (hE : Ineq.Entry0137) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_mll_w X) :
    (fam18.rp : ℝ) - fam18.rn ≤ evalS v fam18.pos - evalS v fam18.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam18, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam19` (`ineq51`, ID `7819193535`, darts `dart_std3_lw`, direct). -/
theorem fam_19 (hE : Ineq.Entry0186) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_std3_lw X) :
    (fam19.rp : ℝ) - fam19.rn ≤ evalS v fam19.pos - evalS v fam19.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam19, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

end Kepler.S9
