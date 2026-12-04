import Kepler.Analytic.Local.QuadGProof

/-!
# Pentagons and hexagons (Section 7): slicing

For local fans (`LFan`, strictly convex):

* `lfan_shift`, `lfan_subP`: the polygon started at another vertex, and the pieces `x a, …, x b` cut off by a
  diagonal, are again local fans;
* `q4_split13`: a convex quadrilateral sliced along `v 1 v 3`;
* `pent_split`: a convex pentagon sliced along `x 0 x 2` into the triangle `x 0, x 1, x 2` and the quadrilateral
  `pentQ x = (x 0, x 2, x 3, x 4)`;
* `hex_split2`: a convex hexagon sliced along `x 0 x 2` into the triangle `x 0, x 1, x 2` and the pentagon
  `hexP x = (x 0, x 2, x 3, x 4, x 5)`; `hex_split3`: sliced along `x 0 x 3` into the quadrilaterals
  `hexQ1 x = (x 3, x 0, x 1, x 2)` and `hexQ2 x = (x 0, x 3, x 4, x 5)`;
* the diagonals of pentagons and hexagons (`lfan_diag5`, `lfan_diag6a`, `lfan_diag6b`).
-/

namespace Kepler

open Set Filter Topology
open scoped Real RealInnerProductSpace

theorem lfan_shift {x : ℕ → R3} {k : ℕ} (hL : LFan x k) (m : ℕ) : LFan (fun n => x (n + m)) k where
  conv := hL.conv.shift m
  norm_ge _ := hL.norm_ge _
  norm_le _ := hL.norm_le _
  sep i j hi hj hij := by
    apply lfan_sep_mod hL
    intro h
    apply hij
    have h' : i % k = j % k := Nat.ModEq.add_right_cancel' m h
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h'

theorem lfan_subP {x : ℕ → R3} {k : ℕ} (hL : LFan x k) {a b : ℕ} (h1 : 2 ≤ b - a) (h2 : b < a + k) :
    LFan (subP x a b) (b - a + 1) where
  conv := hL.conv.sub h1 h2
  norm_ge _ := hL.norm_ge _
  norm_le _ := hL.norm_le _
  sep i j hi hj hij := by
    rw [subP_of_le (by omega), subP_of_le (by omega)]
    apply lfan_sep_mod hL
    intro h
    apply hij
    have h' : i % k = j % k := Nat.ModEq.add_left_cancel' a h
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'

/-- A convex quadrilateral sliced along `v 1 v 3`. -/
theorem q4_split13 {v : ℕ → R3} (hc : ConvPoly v 4) :
    tauP v 4 = tauTri (sx (v 2) (v 1) (v 3)) + tauTri (sx (v 0) (v 1) (v 3)) := by
  have hs := q4_split (hc.shift 1)
  rw [tauP_shift hc 1] at hs
  have y3 : v (3 + 1) = v 0 := hc.x_k
  rw [hs, y3]

/-! ## Pentagons -/

/-- The quadrilateral `x 0, x 2, x 3, x 4` cut off from a pentagon by the diagonal `x 0 x 2`. -/
def pentQ (x : ℕ → R3) : ℕ → R3 := fun n => subP x 2 5 (n + 3)

theorem pq_0 (x : ℕ → R3) : pentQ x 0 = x 5 := rfl
theorem pq_1 (x : ℕ → R3) : pentQ x 1 = x 2 := rfl
theorem pq_2 (x : ℕ → R3) : pentQ x 2 = x 3 := rfl
theorem pq_3 (x : ℕ → R3) : pentQ x 3 = x 4 := rfl
theorem pq_4 (x : ℕ → R3) : pentQ x 4 = x 5 := rfl

theorem lfan_pq {x : ℕ → R3} (hL : LFan x 5) : LFan (pentQ x) 4 :=
  lfan_shift (lfan_subP hL (a := 2) (b := 5) (by norm_num) (by norm_num)) 3

/-- **A convex pentagon sliced along `x 0 x 2`**. -/
theorem pent_split {x : ℕ → R3} (hL : LFan x 5) : tauP x 5 = tauTri (sx (x 1) (x 0) (x 2)) + tauP (pentQ x) 4 := by
  have hs := tauP_split hL.conv (m := 2) le_rfl (by norm_num)
  norm_num at hs
  have hA := hL.conv.sub (a := 0) (b := 2) (by norm_num) (by norm_num)
  have hB := hL.conv.sub (a := 2) (b := 5) (by norm_num) (by norm_num)
  have tA := ConvPoly.tri_tau_eq hA 0
  have a0 : subP x 0 2 0 = x 0 := by rw [subP_of_le (by norm_num)]
  have a1 : subP x 0 2 (0 + 1) = x 1 := by rw [subP_of_le (by norm_num)]
  have a2 : subP x 0 2 (0 + 2) = x 2 := by rw [subP_of_le (by norm_num)]
  rw [a0, a1, a2, tauTri_swap] at tA
  have tB : tauP (pentQ x) 4 = tauP (subP x 2 5) 4 := tauP_shift hB 3
  rw [hs, tA, tB]

/-! ## Hexagons -/

/-- The pentagon `x 0, x 2, x 3, x 4, x 5` cut off from a hexagon by the diagonal `x 0 x 2`. -/
def hexP (x : ℕ → R3) : ℕ → R3 := fun n => subP x 2 6 (n + 4)

theorem hp_0 (x : ℕ → R3) : hexP x 0 = x 6 := rfl
theorem hp_1 (x : ℕ → R3) : hexP x 1 = x 2 := rfl
theorem hp_2 (x : ℕ → R3) : hexP x 2 = x 3 := rfl
theorem hp_3 (x : ℕ → R3) : hexP x 3 = x 4 := rfl
theorem hp_4 (x : ℕ → R3) : hexP x 4 = x 5 := rfl
theorem hp_5 (x : ℕ → R3) : hexP x 5 = x 6 := rfl

theorem lfan_hp {x : ℕ → R3} (hL : LFan x 6) : LFan (hexP x) 5 :=
  lfan_shift (lfan_subP hL (a := 2) (b := 6) (by norm_num) (by norm_num)) 4

/-- **A convex hexagon sliced along `x 0 x 2`**. -/
theorem hex_split2 {x : ℕ → R3} (hL : LFan x 6) : tauP x 6 = tauTri (sx (x 1) (x 0) (x 2)) + tauP (hexP x) 5 := by
  have hs := tauP_split hL.conv (m := 2) le_rfl (by norm_num)
  norm_num at hs
  have hA := hL.conv.sub (a := 0) (b := 2) (by norm_num) (by norm_num)
  have hB := hL.conv.sub (a := 2) (b := 6) (by norm_num) (by norm_num)
  have tA := ConvPoly.tri_tau_eq hA 0
  have a0 : subP x 0 2 0 = x 0 := by rw [subP_of_le (by norm_num)]
  have a1 : subP x 0 2 (0 + 1) = x 1 := by rw [subP_of_le (by norm_num)]
  have a2 : subP x 0 2 (0 + 2) = x 2 := by rw [subP_of_le (by norm_num)]
  rw [a0, a1, a2, tauTri_swap] at tA
  have tB : tauP (hexP x) 5 = tauP (subP x 2 6) 5 := tauP_shift hB 4
  rw [hs, tA, tB]

/-- The quadrilateral `x 3, x 0, x 1, x 2` cut off from a hexagon by the diagonal `x 0 x 3`. -/
def hexQ1 (x : ℕ → R3) : ℕ → R3 := fun n => subP x 0 3 (n + 3)

/-- The quadrilateral `x 0, x 3, x 4, x 5` cut off from a hexagon by the diagonal `x 0 x 3`. -/
def hexQ2 (x : ℕ → R3) : ℕ → R3 := fun n => subP x 3 6 (n + 3)

theorem hq1_0 (x : ℕ → R3) : hexQ1 x 0 = x 3 := rfl
theorem hq1_1 (x : ℕ → R3) : hexQ1 x 1 = x 0 := rfl
theorem hq1_2 (x : ℕ → R3) : hexQ1 x 2 = x 1 := rfl
theorem hq1_3 (x : ℕ → R3) : hexQ1 x 3 = x 2 := rfl
theorem hq1_4 (x : ℕ → R3) : hexQ1 x 4 = x 3 := rfl
theorem hq2_0 (x : ℕ → R3) : hexQ2 x 0 = x 6 := rfl
theorem hq2_1 (x : ℕ → R3) : hexQ2 x 1 = x 3 := rfl
theorem hq2_2 (x : ℕ → R3) : hexQ2 x 2 = x 4 := rfl
theorem hq2_3 (x : ℕ → R3) : hexQ2 x 3 = x 5 := rfl
theorem hq2_4 (x : ℕ → R3) : hexQ2 x 4 = x 6 := rfl

theorem lfan_hq1 {x : ℕ → R3} (hL : LFan x 6) : LFan (hexQ1 x) 4 :=
  lfan_shift (lfan_subP hL (a := 0) (b := 3) (by norm_num) (by norm_num)) 3

theorem lfan_hq2 {x : ℕ → R3} (hL : LFan x 6) : LFan (hexQ2 x) 4 :=
  lfan_shift (lfan_subP hL (a := 3) (b := 6) (by norm_num) (by norm_num)) 3

/-- **A convex hexagon sliced along `x 0 x 3`**. -/
theorem hex_split3 {x : ℕ → R3} (hL : LFan x 6) : tauP x 6 = tauP (hexQ1 x) 4 + tauP (hexQ2 x) 4 := by
  have hs := tauP_split hL.conv (m := 3) (by norm_num) (by norm_num)
  norm_num at hs
  have hA := hL.conv.sub (a := 0) (b := 3) (by norm_num) (by norm_num)
  have hB := hL.conv.sub (a := 3) (b := 6) (by norm_num) (by norm_num)
  have tA : tauP (hexQ1 x) 4 = tauP (subP x 0 3) 4 := tauP_shift hA 3
  have tB : tauP (hexQ2 x) 4 = tauP (subP x 3 6) 4 := tauP_shift hB 3
  rw [hs, tA, tB]

/-! ## Diagonals -/

theorem lfan_diag5 {x : ℕ → R3} (hL : LFan x 5) {c : ℝ} (hD : DiagGe x 5 c) (n : ℕ) :
    c ≤ dist (x n) (x (n + 2)) := by
  rw [hL.conv.mod n, hL.conv.mod (n + 2)]
  have : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  interval_cases h : n % 5
  · rw [show (n + 2) % 5 = 2 by omega]; exact hD 0 2 le_rfl (by norm_num) (by omega)
  · rw [show (n + 2) % 5 = 3 by omega]; exact hD 1 3 le_rfl (by norm_num) (by omega)
  · rw [show (n + 2) % 5 = 4 by omega]; exact hD 2 4 le_rfl (by norm_num) (by omega)
  · rw [show (n + 2) % 5 = 0 by omega, dist_comm]; exact hD 0 3 (by norm_num) (by norm_num) (by omega)
  · rw [show (n + 2) % 5 = 1 by omega, dist_comm]; exact hD 1 4 (by norm_num) (by norm_num) (by omega)

theorem lfan_diag6a {x : ℕ → R3} (hL : LFan x 6) {c : ℝ} (hD : DiagGe x 6 c) (n : ℕ) :
    c ≤ dist (x n) (x (n + 2)) := by
  rw [hL.conv.mod n, hL.conv.mod (n + 2)]
  have : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases h : n % 6
  · rw [show (n + 2) % 6 = 2 by omega]; exact hD 0 2 le_rfl (by norm_num) (by omega)
  · rw [show (n + 2) % 6 = 3 by omega]; exact hD 1 3 le_rfl (by norm_num) (by omega)
  · rw [show (n + 2) % 6 = 4 by omega]; exact hD 2 4 le_rfl (by norm_num) (by omega)
  · rw [show (n + 2) % 6 = 5 by omega]; exact hD 3 5 le_rfl (by norm_num) (by omega)
  · rw [show (n + 2) % 6 = 0 by omega, dist_comm]; exact hD 0 4 (by norm_num) (by norm_num) (by omega)
  · rw [show (n + 2) % 6 = 1 by omega, dist_comm]; exact hD 1 5 (by norm_num) (by norm_num) (by omega)

theorem lfan_diag6b {x : ℕ → R3} (hL : LFan x 6) {c : ℝ} (hD : DiagGe x 6 c) (n : ℕ) :
    c ≤ dist (x n) (x (n + 3)) := by
  rw [hL.conv.mod n, hL.conv.mod (n + 3)]
  have : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases h : n % 6
  · rw [show (n + 3) % 6 = 3 by omega]; exact hD 0 3 (by norm_num) (by norm_num) (by omega)
  · rw [show (n + 3) % 6 = 4 by omega]; exact hD 1 4 (by norm_num) (by norm_num) (by omega)
  · rw [show (n + 3) % 6 = 5 by omega]; exact hD 2 5 (by norm_num) (by norm_num) (by omega)
  · rw [show (n + 3) % 6 = 0 by omega, dist_comm]; exact hD 0 3 (by norm_num) (by norm_num) (by omega)
  · rw [show (n + 3) % 6 = 1 by omega, dist_comm]; exact hD 1 4 (by norm_num) (by norm_num) (by omega)
  · rw [show (n + 3) % 6 = 2 by omega, dist_comm]; exact hD 2 5 (by norm_num) (by norm_num) (by omega)

/-- The edges of a local fan are `≥ 2`. -/
theorem lfan_edge {x : ℕ → R3} {k : ℕ} (hL : LFan x k) (hk : 3 ≤ k) (n : ℕ) : 2 ≤ dist (x n) (x (n + 1)) := by
  apply lfan_sep_mod hL
  intro h
  have e : (n + 1) % k = (n % k + 1) % k := by rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega)]
  have h' : n % k = (n % k + 1) % k := h.trans e
  have hlt : n % k < k := Nat.mod_lt _ (by omega)
  rcases Nat.lt_or_ge (n % k + 1) k with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h'
    omega
  · have : n % k + 1 = k := by omega
    rw [this, Nat.mod_self] at h'
    omega

end Kepler

#print axioms Kepler.pent_split
#print axioms Kepler.hex_split2
#print axioms Kepler.hex_split3
