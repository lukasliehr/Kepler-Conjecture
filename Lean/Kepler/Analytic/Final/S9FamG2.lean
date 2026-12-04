import Kepler.Analytic.Final.S9FamBox

/-!
# Section 9: inequality families (written by `certgen/s9/famgen.py`)

The rows of the families `fam40`, `fam41`, `fam42`, `fam43`, `fam44`, `fam45`, `fam46`, `fam47`, `fam48`, `fam49`, `fam50`, `fam51`, `fam52`, `fam53`, `fam54`, `fam55`, `fam56`, `fam57`, `fam58`, `fam59` for the values of the quantities of a dart.
-/

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace Kepler.S9

open Kepler.LP
open scoped Real

/-- The family `fam40` (`ineq72`, ID `181212899 4`, darts `apexf5`, the angle at the diagonal 6.3504). -/
theorem fam_40 (hE : Ineq.Entry0017) (hD : Ineq.Entry0818) {v : Sym → ℝ} {X : SX} (hv : NTV v X) (hb : KB_apexf5 X) :
    (fam40.rp : ℝ) - fam40.rn ≤ evalS v fam40.pos - evalS v fam40.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have hd := hD X.x1 X.x2 X.x3 6.3504 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by norm_num, by norm_num⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  have hm := dih_mono (c := 6.3504) hv.x1pos hv.delta (by linarith) b4
  have e := hE X.x1 X.x2 X.x3 6.3504 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by norm_num, by norm_num⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam40, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.y1, hv.y2, hv.y3, hv.y5, hv.y6]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam41` (`ineq73`, ID `181212899 3`, darts `apexff4`, the angle at the diagonal 8). -/
theorem fam_41 (hE : Ineq.Entry0016) (hD : Ineq.Entry0817) {v : Sym → ℝ} {X : SX} (hv : NTV v X) (hb : KB_apexff4 X) :
    (fam41.rp : ℝ) - fam41.rn ≤ evalS v fam41.pos - evalS v fam41.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have hd := hD X.x1 X.x2 X.x3 8 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by norm_num, by norm_num⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  have hm := dih_mono (c := 8) hv.x1pos hv.delta (by linarith) b4
  have e := hE X.x1 X.x2 X.x3 8 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by norm_num, by norm_num⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam41, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.y1, hv.y2, hv.y3, hv.y5, hv.y6]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam42` (`ineq74`, ID `181212899 2`, darts `apexf4`, the angle at the diagonal 8). -/
theorem fam_42 (hE : Ineq.Entry0015) (hD : Ineq.Entry0816) {v : Sym → ℝ} {X : SX} (hv : NTV v X) (hb : KB_apexf4 X) :
    (fam42.rp : ℝ) - fam42.rn ≤ evalS v fam42.pos - evalS v fam42.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have hd := hD X.x1 X.x2 X.x3 8 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by norm_num, by norm_num⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  have hm := dih_mono (c := 8) hv.x1pos hv.delta (by linarith) b4
  have e := hE X.x1 X.x2 X.x3 8 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by norm_num, by norm_num⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam42, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.y1, hv.y2, hv.y3, hv.y5, hv.y6]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam43` (`ineq75`, ID `181212899 1`, darts `apexfA`, direct). -/
theorem fam_43 (hE : Ineq.Entry0014) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apexfA X) :
    (fam43.rp : ℝ) - fam43.rn ≤ evalS v fam43.pos - evalS v fam43.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam43, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam44` (`ineq76`, ID `181212899 0`, darts `apexffA`, direct). -/
theorem fam_44 (hE : Ineq.Entry0013) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apexffA X) :
    (fam44.rp : ℝ) - fam44.rn ≤ evalS v fam44.pos - evalS v fam44.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam45` (`ineq77`, ID `8611785756`, darts `dart_std3_big_200_218`, direct). -/
theorem fam_45 (hE : Ineq.Entry0205) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_std3_big_200_218 X) :
    (fam45.rp : ℝ) - fam45.rn ≤ evalS v fam45.pos - evalS v fam45.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6, hbig⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  rcases e with e | e <;>
  · simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
    simp only [evalS, fam45, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
    have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
    push_cast
    linarith

/-- The family `fam46` (`ineq78`, ID `8282573160`, darts `apex_flat_hll`, direct). -/
theorem fam_46 (hE : Ineq.Entry0196) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_flat_hll X) :
    (fam46.rp : ℝ) - fam46.rn ≤ evalS v fam46.pos - evalS v fam46.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam46, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam47` (`ineq79`, ID `4491491732`, darts `dart_std3_mini`, direct). -/
theorem fam_47 (hE : Ineq.Entry0072) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_std3_mini X) :
    (fam47.rp : ℝ) - fam47.rn ≤ evalS v fam47.pos - evalS v fam47.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam47, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam48` (`ineq80`, ID `1550635295`, darts `dart_std3_mini`, direct). -/
theorem fam_48 (hE : Ineq.Entry0009) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_std3_mini X) :
    (fam48.rp : ℝ) - fam48.rn ≤ evalS v fam48.pos - evalS v fam48.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam49` (`ineq81`, ID `9229542852`, darts `dart_std3_mini`, direct). -/
theorem fam_49 (hE : Ineq.Entry0215) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_std3_mini X) :
    (fam49.rp : ℝ) - fam49.rn ≤ evalS v fam49.pos - evalS v fam49.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam49, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam50` (`ineq82`, ID `1085358243`, darts `apex_sup_flat`, direct). -/
theorem fam_50 (hE : Ineq.Entry0001) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_sup_flat X) :
    (fam50.rp : ℝ) - fam50.rn ≤ evalS v fam50.pos - evalS v fam50.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam50, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam51` (`ineq83`, ID `3566713650`, darts `apex_sup_flat`, direct). -/
theorem fam_51 (hE : Ineq.Entry0056) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_sup_flat X) :
    (fam51.rp : ℝ) - fam51.rn ≤ evalS v fam51.pos - evalS v fam51.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam51, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam52` (`ineq84`, ID `7718591733`, darts `apex_sup_flat`, direct). -/
theorem fam_52 (hE : Ineq.Entry0181) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_sup_flat X) :
    (fam52.rp : ℝ) - fam52.rn ≤ evalS v fam52.pos - evalS v fam52.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam52, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam53` (`ineq85`, ID `7863247282`, darts `apex_sup_flat`, direct). -/
theorem fam_53 (hE : Ineq.Entry0188) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_sup_flat X) :
    (fam53.rp : ℝ) - fam53.rn ≤ evalS v fam53.pos - evalS v fam53.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam54` (`ineq86`, ID `1642527039`, darts `apex_sup_flat`, direct). -/
theorem fam_54 (hE : Ineq.Entry0012) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_sup_flat X) :
    (fam54.rp : ℝ) - fam54.rn ≤ evalS v fam54.pos - evalS v fam54.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam55` (`ineq87`, ID `4840774900`, darts `apex_sup_flat`, direct). -/
theorem fam_55 (hE : Ineq.Entry0088) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_sup_flat X) :
    (fam55.rp : ℝ) - fam55.rn ≤ evalS v fam55.pos - evalS v fam55.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam55, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam56` (`ineq88`, ID `5451229371`, darts `apex_sup_flat`, direct). -/
theorem fam_56 (hE : Ineq.Entry0098) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_apex_sup_flat X) :
    (fam56.rp : ℝ) - fam56.rn ≤ evalS v fam56.pos - evalS v fam56.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam56, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

/-- The family `fam57` (`ineq89`, ID `6224332984`, darts `dart_std3_big`, direct). -/
theorem fam_57 (hE : Ineq.Entry0121) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_std3_big X) :
    (fam57.rp : ℝ) - fam57.rn ≤ evalS v fam57.pos - evalS v fam57.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6, hbig⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  rcases e with e | e <;>
  · simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
    simp only [evalS, fam57, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
    have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
    push_cast
    linarith

/-- The family `fam58` (`ineq90`, ID `7761782916`, darts `dart_std3_big`, direct). -/
theorem fam_58 (hE : Ineq.Entry0184) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_std3_big X) :
    (fam58.rp : ℝ) - fam58.rn ≤ evalS v fam58.pos - evalS v fam58.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6, hbig⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  rcases e with e | e <;>
  · simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
    simp only [evalS, fam58, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
    have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
    push_cast
    linarith

/-- The family `fam59` (`ineq91`, ID `9291937879`, darts `dart_std3_small`, direct). -/
theorem fam_59 (hE : Ineq.Entry0217) {v : Sym → ℝ} {X : SX} (hv : TriV v X) (hb : KB_dart_std3_small X) :
    (fam59.rp : ℝ) - fam59.rn ≤ evalS v fam59.pos - evalS v fam59.neg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have e := hE X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 ⟨by first | linarith [b1.1] | (norm_num; linarith [b1.1]), by first | linarith [b1.2] | (norm_num; linarith [b1.2])⟩ ⟨by first | linarith [b2.1] | (norm_num; linarith [b2.1]), by first | linarith [b2.2] | (norm_num; linarith [b2.2])⟩ ⟨by first | linarith [b3.1] | (norm_num; linarith [b3.1]), by first | linarith [b3.2] | (norm_num; linarith [b3.2])⟩ ⟨by first | linarith [b4.1] | (norm_num; linarith [b4.1]), by first | linarith [b4.2] | (norm_num; linarith [b4.2])⟩ ⟨by first | linarith [b5.1] | (norm_num; linarith [b5.1]), by first | linarith [b5.2] | (norm_num; linarith [b5.2])⟩ ⟨by first | linarith [b6.1] | (norm_num; linarith [b6.1]), by first | linarith [b6.2] | (norm_num; linarith [b6.2])⟩
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, Ineq.sqrt8, one_mul, mul_one] at e
  simp only [evalS, fam59, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol]
  have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi
  push_cast
  linarith

end Kepler.S9
