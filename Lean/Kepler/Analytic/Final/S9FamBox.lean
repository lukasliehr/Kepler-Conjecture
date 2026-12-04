import Kepler.Analytic.Final.S9FamBase

/-!
# Section 9: inequality families (written by `certgen/s9/famgen.py`)

The boxes `KB_<kind>` of the kinds of darts (the boxes of the entries of the families of the kind), and the bundle `S9Entries` of the entries of the list used in Section 9.
-/

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace Kepler.S9

open Kepler.LP
open scoped Real

/-- The box of the darts `apex_A`. -/
def KB_apex_A (X : SX) : Prop :=
  ((4 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x4 ∧ X.x4 ≤ 6.3504) ∧
    ((6.3504 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 8) ∧
    ((6.3504 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 8)

/-- The box of the darts `apex_flat`. -/
def KB_apex_flat (X : SX) : Prop :=
  ((4 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 6.3504) ∧
    ((6.3504 : ℝ) ≤ X.x4 ∧ X.x4 ≤ 8) ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 6.3504)

/-- The box of the darts `apex_flat_h`. -/
def KB_apex_flat_h (X : SX) : Prop :=
  ((4.7524 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 6.3504) ∧
    ((6.3504 : ℝ) ≤ X.x4 ∧ X.x4 ≤ 8) ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 6.3504)

/-- The box of the darts `apex_flat_hll`. -/
def KB_apex_flat_hll (X : SX) : Prop :=
  ((4.7524 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 4.7524) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 4.7524) ∧
    ((6.3504 : ℝ) ≤ X.x4 ∧ X.x4 ≤ 8) ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 6.3504)

/-- The box of the darts `apex_flat_l`. -/
def KB_apex_flat_l (X : SX) : Prop :=
  ((4 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 4.7524) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 6.3504) ∧
    ((6.3504 : ℝ) ≤ X.x4 ∧ X.x4 ≤ 8) ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 6.3504)

/-- The box of the darts `apex_std3_hll`. -/
def KB_apex_std3_hll (X : SX) : Prop :=
  ((4.7524 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 4.7524) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 4.7524) ∧
    ((4 : ℝ) ≤ X.x4 ∧ X.x4 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 6.3504)

/-- The box of the darts `apex_std3_lhh`. -/
def KB_apex_std3_lhh (X : SX) : Prop :=
  ((4 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 4.7524) ∧
    ((4.7524 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 6.3504) ∧
    ((4.7524 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x4 ∧ X.x4 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 6.3504)

/-- The box of the darts `apex_std3_lll_wxx`. -/
def KB_apex_std3_lll_wxx (X : SX) : Prop :=
  ((4 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 4.7524) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 4.7524) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 4.7524) ∧
    ((5.0625 : ℝ) ≤ X.x4 ∧ X.x4 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 6.3504)

/-- The box of the darts `apex_std3_lll_xww`. -/
def KB_apex_std3_lll_xww (X : SX) : Prop :=
  ((4 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 4.7524) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 4.7524) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 4.7524) ∧
    ((4 : ℝ) ≤ X.x4 ∧ X.x4 ≤ 6.3504) ∧
    ((5.0625 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 6.3504) ∧
    ((5.0625 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 6.3504)

/-- The box of the darts `apex_std3_small_hll`. -/
def KB_apex_std3_small_hll (X : SX) : Prop :=
  ((4.7524 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 4.7524) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 4.7524) ∧
    ((4 : ℝ) ≤ X.x4 ∧ X.x4 ≤ 5.0625) ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 5.0625) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 5.0625)

/-- The box of the darts `apex_sup_flat`. -/
def KB_apex_sup_flat (X : SX) : Prop :=
  ((4 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 6.3504) ∧
    ((8 : ℝ) ≤ X.x4 ∧ X.x4 ≤ 9) ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 6.3504)

/-- The box of the darts `apexf4`. -/
def KB_apexf4 (X : SX) : Prop :=
  ((4 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 6.3504) ∧
    (8 : ℝ) ≤ X.x4 ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 6.3504) ∧
    ((6.3504 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 8)

/-- The box of the darts `apexf5`. -/
def KB_apexf5 (X : SX) : Prop :=
  ((4 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 6.3504) ∧
    (6.3504 : ℝ) ≤ X.x4 ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 6.3504) ∧
    ((6.3504 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 8)

/-- The box of the darts `apexfA`. -/
def KB_apexfA (X : SX) : Prop :=
  ((4 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 6.3504) ∧
    ((6.3504 : ℝ) ≤ X.x4 ∧ X.x4 ≤ 8) ∧
    ((6.3504 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 8) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 6.3504)

/-- The box of the darts `apexff4`. -/
def KB_apexff4 (X : SX) : Prop :=
  ((4 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 6.3504) ∧
    (8 : ℝ) ≤ X.x4 ∧
    ((6.3504 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 8) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 6.3504)

/-- The box of the darts `apexff5`. -/
def KB_apexff5 (X : SX) : Prop :=
  ((4 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 6.3504) ∧
    (6.3504 : ℝ) ≤ X.x4 ∧
    ((6.3504 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 8) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 6.3504)

/-- The box of the darts `apexffA`. -/
def KB_apexffA (X : SX) : Prop :=
  ((4 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 6.3504) ∧
    ((6.3504 : ℝ) ≤ X.x4 ∧ X.x4 ≤ 8) ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 6.3504) ∧
    ((6.3504 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 8)

/-- The box of the darts `dart4_diag3`. -/
def KB_dart4_diag3 (X : SX) : Prop :=
  ((4 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 6.3504) ∧
    (9 : ℝ) ≤ X.x4 ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 6.3504)

/-- The box of the darts `dartX`. -/
def KB_dartX (X : SX) : Prop :=
  ((4 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 6.3504) ∧
    (6.3504 : ℝ) ≤ X.x4 ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 6.3504)

/-- The box of the darts `dartY`. -/
def KB_dartY (X : SX) : Prop :=
  ((4 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 6.3504) ∧
    (8 : ℝ) ≤ X.x4 ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 6.3504)

/-- The box of the darts `dart_Hll_n`. -/
def KB_dart_Hll_n (X : SX) : Prop :=
  ((5.5696 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 4.7524) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 4.7524) ∧
    ((4 : ℝ) ≤ X.x4 ∧ X.x4 ≤ 5.0625) ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 6.3504)

/-- The box of the darts `dart_Hll_w`. -/
def KB_dart_Hll_w (X : SX) : Prop :=
  ((5.5696 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 4.7524) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 4.7524) ∧
    ((5.0625 : ℝ) ≤ X.x4 ∧ X.x4 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 6.3504)

/-- The box of the darts `dart_mll_n`. -/
def KB_dart_mll_n (X : SX) : Prop :=
  ((4.7524 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 5.5696) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 4.7524) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 4.7524) ∧
    ((4 : ℝ) ≤ X.x4 ∧ X.x4 ≤ 5.0625) ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 6.3504)

/-- The box of the darts `dart_mll_w`. -/
def KB_dart_mll_w (X : SX) : Prop :=
  ((4.7524 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 5.5696) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 4.7524) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 4.7524) ∧
    ((5.0625 : ℝ) ≤ X.x4 ∧ X.x4 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 6.3504)

/-- The box of the darts `dart_std3`. -/
def KB_dart_std3 (X : SX) : Prop :=
  ((4 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x4 ∧ X.x4 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 6.3504)

/-- The box of the darts `dart_std3_big`. -/
def KB_dart_std3_big (X : SX) : Prop :=
  ((4 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x4 ∧ X.x4 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 6.3504) ∧
    (6.25 : ℝ) ≤ √X.x4 + √X.x5 + √X.x6

/-- The box of the darts `dart_std3_big_200_218`. -/
def KB_dart_std3_big_200_218 (X : SX) : Prop :=
  ((4 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 4.7524) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 4.7524) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 4.7524) ∧
    ((4 : ℝ) ≤ X.x4 ∧ X.x4 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 6.3504) ∧
    (6.25 : ℝ) ≤ √X.x4 + √X.x5 + √X.x6

/-- The box of the darts `dart_std3_lw`. -/
def KB_dart_std3_lw (X : SX) : Prop :=
  ((4 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 4.7524) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 6.3504) ∧
    ((5.0625 : ℝ) ≤ X.x4 ∧ X.x4 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 6.3504)

/-- The box of the darts `dart_std3_mini`. -/
def KB_dart_std3_mini (X : SX) : Prop :=
  ((4 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 4.7524) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 4.7524) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 4.7524) ∧
    ((4 : ℝ) ≤ X.x4 ∧ X.x4 ≤ 5.0625) ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 5.0625) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 5.0625)

/-- The box of the darts `dart_std3_small`. -/
def KB_dart_std3_small (X : SX) : Prop :=
  ((4 : ℝ) ≤ X.x1 ∧ X.x1 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x2 ∧ X.x2 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x3 ∧ X.x3 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ X.x4 ∧ X.x4 ≤ 5.0625) ∧
    ((4 : ℝ) ≤ X.x5 ∧ X.x5 ≤ 5.0625) ∧
    ((4 : ℝ) ≤ X.x6 ∧ X.x6 ≤ 5.0625)

/-- **The entries of the list used in Section 9.** -/
structure S9Entries : Prop where
  e0001 : Ineq.Entry0001
  e0003 : Ineq.Entry0003
  e0004 : Ineq.Entry0004
  e0008 : Ineq.Entry0008
  e0009 : Ineq.Entry0009
  e0011 : Ineq.Entry0011
  e0012 : Ineq.Entry0012
  e0013 : Ineq.Entry0013
  e0014 : Ineq.Entry0014
  e0015 : Ineq.Entry0015
  e0016 : Ineq.Entry0016
  e0017 : Ineq.Entry0017
  e0018 : Ineq.Entry0018
  e0020 : Ineq.Entry0020
  e0021 : Ineq.Entry0021
  e0025 : Ineq.Entry0025
  e0028 : Ineq.Entry0028
  e0033 : Ineq.Entry0033
  e0038 : Ineq.Entry0038
  e0039 : Ineq.Entry0039
  e0042 : Ineq.Entry0042
  e0043 : Ineq.Entry0043
  e0044 : Ineq.Entry0044
  e0045 : Ineq.Entry0045
  e0047 : Ineq.Entry0047
  e0048 : Ineq.Entry0048
  e0049 : Ineq.Entry0049
  e0051 : Ineq.Entry0051
  e0052 : Ineq.Entry0052
  e0053 : Ineq.Entry0053
  e0054 : Ineq.Entry0054
  e0055 : Ineq.Entry0055
  e0056 : Ineq.Entry0056
  e0058 : Ineq.Entry0058
  e0062 : Ineq.Entry0062
  e0063 : Ineq.Entry0063
  e0064 : Ineq.Entry0064
  e0066 : Ineq.Entry0066
  e0067 : Ineq.Entry0067
  e0069 : Ineq.Entry0069
  e0071 : Ineq.Entry0071
  e0072 : Ineq.Entry0072
  e0077 : Ineq.Entry0077
  e0085 : Ineq.Entry0085
  e0088 : Ineq.Entry0088
  e0089 : Ineq.Entry0089
  e0091 : Ineq.Entry0091
  e0094 : Ineq.Entry0094
  e0096 : Ineq.Entry0096
  e0098 : Ineq.Entry0098
  e0099 : Ineq.Entry0099
  e0107 : Ineq.Entry0107
  e0109 : Ineq.Entry0109
  e0111 : Ineq.Entry0111
  e0112 : Ineq.Entry0112
  e0113 : Ineq.Entry0113
  e0114 : Ineq.Entry0114
  e0115 : Ineq.Entry0115
  e0116 : Ineq.Entry0116
  e0120 : Ineq.Entry0120
  e0121 : Ineq.Entry0121
  e0122 : Ineq.Entry0122
  e0123 : Ineq.Entry0123
  e0124 : Ineq.Entry0124
  e0127 : Ineq.Entry0127
  e0128 : Ineq.Entry0128
  e0129 : Ineq.Entry0129
  e0133 : Ineq.Entry0133
  e0137 : Ineq.Entry0137
  e0138 : Ineq.Entry0138
  e0141 : Ineq.Entry0141
  e0142 : Ineq.Entry0142
  e0143 : Ineq.Entry0143
  e0144 : Ineq.Entry0144
  e0181 : Ineq.Entry0181
  e0182 : Ineq.Entry0182
  e0183 : Ineq.Entry0183
  e0184 : Ineq.Entry0184
  e0186 : Ineq.Entry0186
  e0188 : Ineq.Entry0188
  e0191 : Ineq.Entry0191
  e0194 : Ineq.Entry0194
  e0195 : Ineq.Entry0195
  e0196 : Ineq.Entry0196
  e0197 : Ineq.Entry0197
  e0199 : Ineq.Entry0199
  e0200 : Ineq.Entry0200
  e0202 : Ineq.Entry0202
  e0204 : Ineq.Entry0204
  e0205 : Ineq.Entry0205
  e0207 : Ineq.Entry0207
  e0208 : Ineq.Entry0208
  e0209 : Ineq.Entry0209
  e0210 : Ineq.Entry0210
  e0213 : Ineq.Entry0213
  e0214 : Ineq.Entry0214
  e0215 : Ineq.Entry0215
  e0216 : Ineq.Entry0216
  e0217 : Ineq.Entry0217
  e0219 : Ineq.Entry0219
  e0223 : Ineq.Entry0223
  e0225 : Ineq.Entry0225
  e0226 : Ineq.Entry0226
  e0227 : Ineq.Entry0227
  e0228 : Ineq.Entry0228
  e0229 : Ineq.Entry0229
  e0334 : Ineq.Entry0334
  e0813 : Ineq.Entry0813
  e0814 : Ineq.Entry0814
  e0815 : Ineq.Entry0815
  e0816 : Ineq.Entry0816
  e0817 : Ineq.Entry0817
  e0818 : Ineq.Entry0818
  e0819 : Ineq.Entry0819

end Kepler.S9
