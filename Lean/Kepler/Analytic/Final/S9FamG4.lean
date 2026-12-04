import Kepler.Analytic.Final.S9FamBox

/-!
# Section 9: inequality families (written by `certgen/s9/famgen.py`)

The rows of the families `fam80`, `fam81`, `fam82`, `fam83`, `fam84`, `fam85`, `fam88`, `fam89`, `fam90`, `fam91`, `fam92`, `fam93`, `fam94`, `fam95`, `fam96`, `fam97`, `fam98`, `fam99`, `fam100`, `fam101` for the values of the quantities of a dart.
-/

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace Kepler.S9

open Kepler.LP
open scoped Real

/-- The family `fam80` (`ineq112`, ID `1395142356`, darts `dart_std3`, direct). -/
theorem fam_80 (hE : Ineq.Entry0008) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_std3 X) :
    (fam80.rp : ℝ) - fam80.rn ≤ evalS v fam80.pos - evalS v fam80.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam80, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam81` (`ineq113`, ID `4667071578`, darts `dart_std3`, direct). -/
theorem fam_81 (hE : Ineq.Entry0077) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_std3 X) :
    (fam81.rp : ℝ) - fam81.rn ≤ evalS v fam81.pos - evalS v fam81.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam81, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam82` (`ineq114`, ID `8519146937`, darts `dart_std3`, direct). -/
theorem fam_82 (hE : Ineq.Entry0204) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_std3 X) :
    (fam82.rp : ℝ) - fam82.rn ≤ evalS v fam82.pos - evalS v fam82.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam82, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam83` (`ineq115`, ID `3296257235`, darts `dart_std3`, direct). -/
theorem fam_83 (hE : Ineq.Entry0051) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_std3 X) :
    (fam83.rp : ℝ) - fam83.rn ≤ evalS v fam83.pos - evalS v fam83.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam83, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam84` (`ineq116`, ID `5490182221`, darts `dart_std3`, direct). -/
theorem fam_84 (hE : Ineq.Entry0099) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_std3 X) :
    (fam84.rp : ℝ) - fam84.rn ≤ evalS v fam84.pos - evalS v fam84.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam84, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam85` (`ineq117`, ID `5735387903`, darts `dart_std3`, direct). -/
theorem fam_85 (hE : Ineq.Entry0109) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_std3 X) :
    (fam85.rp : ℝ) - fam85.rn ≤ evalS v fam85.pos - evalS v fam85.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam85, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam88` (`ineq0`, ID `3137600529`, darts `apex_flat_h`, reflected). -/
theorem fam_88 (hE : Ineq.Entry0047) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_flat_h X) :
    (fam88.rp : ℝ) - fam88.rn ≤ evalS v fam88.pos - evalS v fam88.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam88, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam89` (`ineq1`, ID `6284721194`, darts `apex_std3_hll`, reflected). -/
theorem fam_89 (hE : Ineq.Entry0122) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_hll X) :
    (fam89.rp : ℝ) - fam89.rn ≤ evalS v fam89.pos - evalS v fam89.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam89, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam90` (`ineq2`, ID `9185711902`, darts `apex_std3_hll`, reflected). -/
theorem fam_90 (hE : Ineq.Entry0213) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_hll X) :
    (fam90.rp : ℝ) - fam90.rn ≤ evalS v fam90.pos - evalS v fam90.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam90, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam91` (`ineq3`, ID `6725783616`, darts `apex_flat`, reflected). -/
theorem fam_91 (hE : Ineq.Entry0129) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_flat X) :
    (fam91.rp : ℝ) - fam91.rn ≤ evalS v fam91.pos - evalS v fam91.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam91, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam92` (`ineq4`, ID `1248932983`, darts `apex_std3_lhh`, reflected). -/
theorem fam_92 (hE : Ineq.Entry0003) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_lhh X) :
    (fam92.rp : ℝ) - fam92.rn ≤ evalS v fam92.pos - evalS v fam92.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam92, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam93` (`ineq5`, ID `1836408787`, darts `apex_std3_lhh`, reflected). -/
theorem fam_93 (hE : Ineq.Entry0020) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_lhh X) :
    (fam93.rp : ℝ) - fam93.rn ≤ evalS v fam93.pos - evalS v fam93.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam93, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam94` (`ineq6`, ID `5943578801`, darts `apex_sup_flat`, reflected). -/
theorem fam_94 (hE : Ineq.Entry0114) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_sup_flat X) :
    (fam94.rp : ℝ) - fam94.rn ≤ evalS v fam94.pos - evalS v fam94.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam94, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam95` (`ineq7`, ID `2763799127`, darts `apex_sup_flat`, reflected). -/
theorem fam_95 (hE : Ineq.Entry0043) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_sup_flat X) :
    (fam95.rp : ℝ) - fam95.rn ≤ evalS v fam95.pos - evalS v fam95.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam95, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam96` (`ineq8`, ID `4306175952`, darts `dart_mll_n`, reflected). -/
theorem fam_96 (hE : Ineq.Entry0071) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_mll_n X) :
    (fam96.rp : ℝ) - fam96.rn ≤ evalS v fam96.pos - evalS v fam96.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam96, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam97` (`ineq9`, ID `2923748598`, darts `dart_mll_n`, reflected). -/
theorem fam_97 (hE : Ineq.Entry0044) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_mll_n X) :
    (fam97.rp : ℝ) - fam97.rn ≤ evalS v fam97.pos - evalS v fam97.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam97, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam98` (`ineq10`, ID `6410081357`, darts `apex_std3_lll_wxx`, reflected). -/
theorem fam_98 (hE : Ineq.Entry0124) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_lll_wxx X) :
    (fam98.rp : ℝ) - fam98.rn ≤ evalS v fam98.pos - evalS v fam98.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam98, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam99` (`ineq11`, ID `7316455966`, darts `apex_std3_lll_wxx`, reflected). -/
theorem fam_99 (hE : Ineq.Entry0142) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_lll_wxx X) :
    (fam99.rp : ℝ) - fam99.rn ≤ evalS v fam99.pos - evalS v fam99.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam99, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam100` (`ineq12`, ID `3425739813`, darts `apex_flat`, reflected). -/
theorem fam_100 (hE : Ineq.Entry0053) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_flat X) :
    (fam100.rp : ℝ) - fam100.rn ≤ evalS v fam100.pos - evalS v fam100.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam100, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam101` (`ineq13`, ID `5756588587`, darts `apex_std3_lll_wxx`, reflected). -/
theorem fam_101 (hE : Ineq.Entry0111) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_lll_wxx X) :
    (fam101.rp : ℝ) - fam101.rn ≤ evalS v fam101.pos - evalS v fam101.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam101, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

end Kepler.S9
