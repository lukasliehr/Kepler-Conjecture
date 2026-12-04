import Kepler.Analytic.Final.S9FamBox

/-!
# Section 9: inequality families (written by `certgen/s9/famgen.py`)

The rows of the families `fam102`, `fam103`, `fam104`, `fam105`, `fam106`, `fam107`, `fam108`, `fam109`, `fam110`, `fam111`, `fam112`, `fam113`, `fam114`, `fam115`, `fam116`, `fam117`, `fam118`, `fam119` for the values of the quantities of a dart.
-/

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace Kepler.S9

open Kepler.LP
open scoped Real

/-- The family `fam102` (`ineq14`, ID `4222324842`, darts `apex_std3_lll_xww`, reflected). -/
theorem fam_102 (hE : Ineq.Entry0069) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_lll_xww X) :
    (fam102.rp : ℝ) - fam102.rn ≤ evalS v fam102.pos - evalS v fam102.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam102, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam103` (`ineq15`, ID `9641946727`, darts `apex_flat_l`, reflected). -/
theorem fam_103 (hE : Ineq.Entry0223) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_flat_l X) :
    (fam103.rp : ℝ) - fam103.rn ≤ evalS v fam103.pos - evalS v fam103.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam103, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam104` (`ineq16`, ID `2390583444`, darts `dart_std3_mini`, reflected). -/
theorem fam_104 (hE : Ineq.Entry0033) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_std3_mini X) :
    (fam104.rp : ℝ) - fam104.rn ≤ evalS v fam104.pos - evalS v fam104.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam104, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam105` (`ineq17`, ID `7291663656`, darts `apex_flat`, reflected). -/
theorem fam_105 (hE : Ineq.Entry0141) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_flat X) :
    (fam105.rp : ℝ) - fam105.rn ≤ evalS v fam105.pos - evalS v fam105.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam105, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam106` (`ineq18`, ID `6987934000`, darts `dart_mll_w`, reflected). -/
theorem fam_106 (hE : Ineq.Entry0137) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_mll_w X) :
    (fam106.rp : ℝ) - fam106.rn ≤ evalS v fam106.pos - evalS v fam106.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam106, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam107` (`ineq19`, ID `7819193535`, darts `dart_std3_lw`, reflected). -/
theorem fam_107 (hE : Ineq.Entry0186) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_std3_lw X) :
    (fam107.rp : ℝ) - fam107.rn ≤ evalS v fam107.pos - evalS v fam107.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam107, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam108` (`ineq20`, ID `8384511215`, darts `apex_flat`, reflected). -/
theorem fam_108 (hE : Ineq.Entry0200) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_flat X) :
    (fam108.rp : ℝ) - fam108.rn ≤ evalS v fam108.pos - evalS v fam108.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam108, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam109` (`ineq21`, ID `4750199435`, darts `apex_flat`, reflected). -/
theorem fam_109 (hE : Ineq.Entry0085) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_flat X) :
    (fam109.rp : ℝ) - fam109.rn ≤ evalS v fam109.pos - evalS v fam109.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam109, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam110` (`ineq22`, ID `1894886027`, darts `dart_Hll_w`, reflected). -/
theorem fam_110 (hE : Ineq.Entry0021) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_Hll_w X) :
    (fam110.rp : ℝ) - fam110.rn ≤ evalS v fam110.pos - evalS v fam110.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam110, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam111` (`ineq23`, ID `5835568093`, darts `dart_Hll_n`, reflected). -/
theorem fam_111 (hE : Ineq.Entry0113) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_Hll_n X) :
    (fam111.rp : ℝ) - fam111.rn ≤ evalS v fam111.pos - evalS v fam111.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam111, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam112` (`ineq24`, ID `4002562507`, darts `dart_mll_n`, reflected). -/
theorem fam_112 (hE : Ineq.Entry0064) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_mll_n X) :
    (fam112.rp : ℝ) - fam112.rn ≤ evalS v fam112.pos - evalS v fam112.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam112, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam113` (`ineq25`, ID `7409690040`, darts `dart_mll_w`, reflected). -/
theorem fam_113 (hE : Ineq.Entry0144) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_mll_w X) :
    (fam113.rp : ℝ) - fam113.rn ≤ evalS v fam113.pos - evalS v fam113.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam113, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam114` (`ineq26`, ID `4041673283`, darts `apex_std3_small_hll`, reflected). -/
theorem fam_114 (hE : Ineq.Entry0066) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_small_hll X) :
    (fam114.rp : ℝ) - fam114.rn ≤ evalS v fam114.pos - evalS v fam114.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam114, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam115` (`ineq27`, ID `1284543870`, darts `apex_std3_small_hll`, reflected). -/
theorem fam_115 (hE : Ineq.Entry0004) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_small_hll X) :
    (fam115.rp : ℝ) - fam115.rn ≤ evalS v fam115.pos - evalS v fam115.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam115, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam116` (`ineq28`, ID `7743522046`, darts `apex_std3_hll`, reflected). -/
theorem fam_116 (hE : Ineq.Entry0183) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_hll X) :
    (fam116.rp : ℝ) - fam116.rn ≤ evalS v fam116.pos - evalS v fam116.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam116, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam117` (`ineq29`, ID `5298513205`, darts `apex_std3_hll`, reflected). -/
theorem fam_117 (hE : Ineq.Entry0094) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_hll X) :
    (fam117.rp : ℝ) - fam117.rn ≤ evalS v fam117.pos - evalS v fam117.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam117, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam118` (`ineq30`, ID `9756015945`, darts `apex_flat`, reflected). -/
theorem fam_118 (hE : Ineq.Entry0225) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_flat X) :
    (fam118.rp : ℝ) - fam118.rn ≤ evalS v fam118.pos - evalS v fam118.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam118, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam119` (`ineq31`, ID `5000076558`, darts `apex_flat`, reflected). -/
theorem fam_119 (hE : Ineq.Entry0091) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_flat X) :
    (fam119.rp : ℝ) - fam119.rn ≤ evalS v fam119.pos - evalS v fam119.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e
  simp only [evalS, fam119, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

end Kepler.S9
