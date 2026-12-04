import Kepler.Analytic.Final.S9FamBox

/-!
# Section 9: inequality families (written by `certgen/s9/famgen.py`)

The rows of the families `fam20`, `fam21`, `fam22`, `fam23`, `fam24`, `fam25`, `fam26`, `fam27`, `fam28`, `fam29`, `fam30`, `fam31`, `fam32`, `fam33`, `fam34`, `fam35`, `fam36`, `fam37`, `fam38`, `fam39` for the values of the quantities of a dart.
-/

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace Kepler.S9

open Kepler.LP
open scoped Real

/-- The family `fam20` (`ineq52`, ID `8384511215`, darts `apex_flat`, direct). -/
theorem fam_20 (hE : Ineq.Entry0200) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_flat X) :
    (fam20.rp : ℝ) - fam20.rn ≤ evalS v fam20.pos - evalS v fam20.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam20, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam21` (`ineq53`, ID `4750199435`, darts `apex_flat`, direct). -/
theorem fam_21 (hE : Ineq.Entry0085) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_flat X) :
    (fam21.rp : ℝ) - fam21.rn ≤ evalS v fam21.pos - evalS v fam21.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam21, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam22` (`ineq54`, ID `1894886027`, darts `dart_Hll_w`, direct). -/
theorem fam_22 (hE : Ineq.Entry0021) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_Hll_w X) :
    (fam22.rp : ℝ) - fam22.rn ≤ evalS v fam22.pos - evalS v fam22.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam22, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam23` (`ineq55`, ID `5835568093`, darts `dart_Hll_n`, direct). -/
theorem fam_23 (hE : Ineq.Entry0113) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_Hll_n X) :
    (fam23.rp : ℝ) - fam23.rn ≤ evalS v fam23.pos - evalS v fam23.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam23, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam24` (`ineq56`, ID `4002562507`, darts `dart_mll_n`, direct). -/
theorem fam_24 (hE : Ineq.Entry0064) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_mll_n X) :
    (fam24.rp : ℝ) - fam24.rn ≤ evalS v fam24.pos - evalS v fam24.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam24, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam25` (`ineq57`, ID `7409690040`, darts `dart_mll_w`, direct). -/
theorem fam_25 (hE : Ineq.Entry0144) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_mll_w X) :
    (fam25.rp : ℝ) - fam25.rn ≤ evalS v fam25.pos - evalS v fam25.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam25, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam26` (`ineq58`, ID `9925287433`, darts `dart_Hll_w`, direct). -/
theorem fam_26 (hE : Ineq.Entry0228) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_Hll_w X) :
    (fam26.rp : ℝ) - fam26.rn ≤ evalS v fam26.pos - evalS v fam26.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam26, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam27` (`ineq59`, ID `4841020453`, darts `dart_Hll_n`, direct). -/
theorem fam_27 (hE : Ineq.Entry0089) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_Hll_n X) :
    (fam27.rp : ℝ) - fam27.rn ≤ evalS v fam27.pos - evalS v fam27.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam27, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam28` (`ineq60`, ID `3139693500`, darts `dart_mll_n`, direct). -/
theorem fam_28 (hE : Ineq.Entry0048) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_mll_n X) :
    (fam28.rp : ℝ) - fam28.rn ≤ evalS v fam28.pos - evalS v fam28.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam28, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam29` (`ineq61`, ID `3872614111`, darts `dart_mll_w`, direct). -/
theorem fam_29 (hE : Ineq.Entry0063) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_mll_w X) :
    (fam29.rp : ℝ) - fam29.rn ≤ evalS v fam29.pos - evalS v fam29.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam29, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam30` (`ineq62`, ID `4041673283`, darts `apex_std3_small_hll`, direct). -/
theorem fam_30 (hE : Ineq.Entry0066) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_small_hll X) :
    (fam30.rp : ℝ) - fam30.rn ≤ evalS v fam30.pos - evalS v fam30.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam30, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam31` (`ineq63`, ID `1284543870`, darts `apex_std3_small_hll`, direct). -/
theorem fam_31 (hE : Ineq.Entry0004) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_small_hll X) :
    (fam31.rp : ℝ) - fam31.rn ≤ evalS v fam31.pos - evalS v fam31.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam31, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam32` (`ineq64`, ID `6619134733`, darts `apex_std3_small_hll`, direct). -/
theorem fam_32 (hE : Ineq.Entry0127) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_small_hll X) :
    (fam32.rp : ℝ) - fam32.rn ≤ evalS v fam32.pos - evalS v fam32.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam32, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam33` (`ineq65`, ID `8657368829`, darts `apex_std3_small_hll`, direct). -/
theorem fam_33 (hE : Ineq.Entry0207) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_small_hll X) :
    (fam33.rp : ℝ) - fam33.rn ≤ evalS v fam33.pos - evalS v fam33.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam33, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam34` (`ineq66`, ID `7743522046`, darts `apex_std3_hll`, direct). -/
theorem fam_34 (hE : Ineq.Entry0183) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_hll X) :
    (fam34.rp : ℝ) - fam34.rn ≤ evalS v fam34.pos - evalS v fam34.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam34, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam35` (`ineq67`, ID `5298513205`, darts `apex_std3_hll`, direct). -/
theorem fam_35 (hE : Ineq.Entry0094) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_hll X) :
    (fam35.rp : ℝ) - fam35.rn ≤ evalS v fam35.pos - evalS v fam35.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam35, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam36` (`ineq68`, ID `3636849632`, darts `apex_std3_hll`, direct). -/
theorem fam_36 (hE : Ineq.Entry0058) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_hll X) :
    (fam36.rp : ℝ) - fam36.rn ≤ evalS v fam36.pos - evalS v fam36.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam36, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam37` (`ineq69`, ID `6836427086`, darts `apex_std3_hll`, direct). -/
theorem fam_37 (hE : Ineq.Entry0133) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_hll X) :
    (fam37.rp : ℝ) - fam37.rn ≤ evalS v fam37.pos - evalS v fam37.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam37, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam38` (`ineq70`, ID `2151506422`, darts `apex_std3_hll`, direct). -/
theorem fam_38 (hE : Ineq.Entry0028) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_std3_hll X) :
    (fam38.rp : ℝ) - fam38.rn ≤ evalS v fam38.pos - evalS v fam38.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam38, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam39` (`ineq71`, ID `181212899 5`, darts `apexff5`, the angle at the diagonal 6.3504). -/
theorem fam_39 (hE : Ineq.Entry0018) (hD : Ineq.Entry0819) {v : Sym → ℝ} {X : SX} (hv : NTV v X) (hb : KB_apexff5 X) :
    (fam39.rp : ℝ) - fam39.rn ≤ evalS v fam39.pos - evalS v fam39.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have hd := hD X.x1 X.x2 X.x3 6.3504 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by norm_num, by norm_num⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  have hm := dih_mono (c := 6.3504) hv.x1pos hv.delta (by linarith) b4
  have e := hE X.x1 X.x2 X.x3 6.3504 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by norm_num, by norm_num⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam39, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.y1, hv.y2, hv.y3, hv.y5, hv.y6]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

end Kepler.S9
