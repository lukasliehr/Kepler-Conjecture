import Kepler.Analytic.Cells.OpenQ13Cells

/-!
# (Q13): the records 0 to 11 of `OXLZLEZ 6346351218 i n`

Written by `gen/gen_q13.py`. On the box of a record (the spine `y₁`, the edge `c₀` of the `β`-cell opposite the
spine and the edges `c₁, c₂, c₃` of the quarters opposite the spine), the four cell entries give
`gⱼ > -(p αⱼ + qⱼ y₁ + rⱼ σⱼ + sⱼ)` and the combination entry, at `z = (a + b)/2` for the four leaves, gives
`2π p + Σ qⱼ y₁ + Σ rⱼ σⱼ + Σ sⱼ < 0`; with `Σ αⱼ = 2π`, `Σ gⱼ > 0`.
-/

namespace Kepler

open scoped Real

namespace Cells

open Ineq Kepler.Nonlinear

/-- The record 0: entries 338 (combination), 384, 430, 476, 522 (the cells). -/
theorem oxRec0 (e0 : Entry0338) (e1 : Entry0384) (e2 : Entry0430) (e3 : Entry0476) (e4 : Entry0522)
    {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ} (hq : Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3)
    (yl : ((2 : ℝ) * hminus) ≤ y1) (yh : y1 ≤ ((2 : ℝ) * (1.26 : ℝ)))
    (u0 : ((2 : ℝ) * (1.26 : ℝ)) ≤ c0) (v0 : c0 ≤ ((2 : ℝ) * (1.3254 : ℝ)))
    (u1 : (2 : ℝ) ≤ c1) (v1 : c1 ≤ ((2 : ℝ) * hminus))
    (u2 : (2 : ℝ) ≤ c2) (v2 : c2 ≤ ((2 : ℝ) * hminus))
    (u3 : (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) ≤ c3) (v3 : c3 ≤ ((2 : ℝ) * hminus)) :
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3 := by
  have bY : ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) := ⟨xlo_hm yl, xhi_252 hq.ny1 yh⟩
  have bc0 : ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) ≤ c0 ^ 2 ∧ c0 ^ 2 ≤ ((((2 : ℝ) * (1.3254 : ℝ)) * (2 : ℝ)) * (1.3254 : ℝ)) :=
    ⟨xlo_252 u0, xhi_hp hq.nc0 v0⟩
  have bc1 : (4 : ℝ) ≤ c1 ^ 2 ∧ c1 ^ 2 ≤ ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) :=
    ⟨xlo_2 u1, xhi_hm hq.nc1 v1⟩
  have bc2 : (4 : ℝ) ≤ c2 ^ 2 ∧ c2 ^ 2 ≤ ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) :=
    ⟨xlo_2 u2, xhi_hm hq.nc2 v2⟩
  have bc3 : ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) ≤ c3 ^ 2 ∧ c3 ^ 2 ≤ ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) :=
    ⟨xlo_dy (by norm_num [hminus]) u3, xhi_hm hq.nc3 v3⟩
  have I0 := e1 (y1 ^ 2) (a0 ^ 2) (a1 ^ 2) (c0 ^ 2) (b1 ^ 2) (b0 ^ 2) bY hq.sa0 hq.sa1 bc0 hq.sb1 hq.sb0
  have C0 := oxB_LH (P := (-(0.129913 : ℝ))) (Q := (0.060416 : ℝ)) (R2 := (-(0.002372 : ℝ))) (R3 := (-(0.002372 : ℝ))) (R5 := (-(0.002372 : ℝ))) (R6 := (-(0.002372 : ℝ))) (S := (0.113134 : ℝ))
    hq.ny1 hq.na0 hq.na1 hq.nc0 hq.nb1 hq.nb0 yh u0
    hq.ta0 hq.ta1 hq.tb1 hq.tb0 I0
  have I1 := e2 (y1 ^ 2) (a1 ^ 2) (a2 ^ 2) (c1 ^ 2) (b2 ^ 2) (b1 ^ 2) bY hq.sa1 hq.sa2 bc1 hq.sb2 hq.sb1
  have C1 := oxQ_L (P := (-(0.129913 : ℝ))) (Q := (-(0.01764 : ℝ))) (R2 := (0.002372 : ℝ)) (R3 := (0.002372 : ℝ)) (R5 := (0.002372 : ℝ)) (R6 := (0.002372 : ℝ)) (S := (0.198777 : ℝ))
    hq.ny1 hq.na1 hq.na2 hq.nc1 hq.nb2 hq.nb1 yh hq.tc1
    hq.ta1 hq.ta2 hq.tb2 hq.tb1 I1
  have I2 := e3 (y1 ^ 2) (a2 ^ 2) (a3 ^ 2) (c2 ^ 2) (b3 ^ 2) (b2 ^ 2) bY hq.sa2 hq.sa3 bc2 hq.sb3 hq.sb2
  have C2 := oxQ_L (P := (-(0.129913 : ℝ))) (Q := (-(0.045166 : ℝ))) (R2 := (-(0.002372 : ℝ))) (R3 := (-(0.002372 : ℝ))) (R5 := (-(0.002372 : ℝ))) (R6 := (-(0.002372 : ℝ))) (S := (0.306092 : ℝ))
    hq.ny1 hq.na2 hq.na3 hq.nc2 hq.nb3 hq.nb2 yh hq.tc2
    hq.ta2 hq.ta3 hq.tb3 hq.tb2 I2
  have I3 := e4 (y1 ^ 2) (a3 ^ 2) (a0 ^ 2) (c3 ^ 2) (b0 ^ 2) (b3 ^ 2) bY hq.sa3 hq.sa0 bc3 hq.sb0 hq.sb3
  have C3 := oxQ_L (P := (-(0.129913 : ℝ))) (Q := (-(0.021777 : ℝ))) (R2 := (0.002372 : ℝ)) (R3 := (0.002372 : ℝ)) (R5 := (0.002372 : ℝ)) (R6 := (0.002372 : ℝ)) (S := (0.259166 : ℝ))
    hq.ny1 hq.na3 hq.na0 hq.nc3 hq.nb0 hq.nb3 yh hq.tc3
    hq.ta3 hq.ta0 hq.tb0 hq.tb3 I3
  have C := e0 y1 ((a1 + b1) / 2) ((a2 + b2) / 2) ((a3 + b3) / 2) ((a0 + b0) / 2) 1 ⟨yl, yh⟩ hq.z1 hq.z2 hq.z3
    hq.z0 ⟨le_refl _, le_refl _⟩
  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5] at C
  rw [hq.g0, hq.g1, hq.g2, hq.g3]
  linarith [hq.hsum]

/-- The record 1: entries 339 (combination), 385, 431, 477, 523 (the cells). -/
theorem oxRec1 (e0 : Entry0339) (e1 : Entry0385) (e2 : Entry0431) (e3 : Entry0477) (e4 : Entry0523)
    {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ} (hq : Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3)
    (yl : ((2 : ℝ) * hminus) ≤ y1) (yh : y1 ≤ ((2 : ℝ) * (1.26 : ℝ)))
    (u0 : ((2 : ℝ) * (1.26 : ℝ)) ≤ c0) (v0 : c0 ≤ ((2 : ℝ) * (1.3254 : ℝ)))
    (u1 : (2 : ℝ) ≤ c1) (v1 : c1 ≤ ((2 : ℝ) * hminus))
    (u2 : (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) ≤ c2) (v2 : c2 ≤ ((2 : ℝ) * hminus))
    (u3 : (2 : ℝ) ≤ c3) (v3 : c3 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3 := by
  have bY : ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) := ⟨xlo_hm yl, xhi_252 hq.ny1 yh⟩
  have bc0 : ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) ≤ c0 ^ 2 ∧ c0 ^ 2 ≤ ((((2 : ℝ) * (1.3254 : ℝ)) * (2 : ℝ)) * (1.3254 : ℝ)) :=
    ⟨xlo_252 u0, xhi_hp hq.nc0 v0⟩
  have bc1 : (4 : ℝ) ≤ c1 ^ 2 ∧ c1 ^ 2 ≤ ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) :=
    ⟨xlo_2 u1, xhi_hm hq.nc1 v1⟩
  have bc2 : ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) ≤ c2 ^ 2 ∧ c2 ^ 2 ≤ ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) :=
    ⟨xlo_dy (by norm_num [hminus]) u2, xhi_hm hq.nc2 v2⟩
  have bc3 : (4 : ℝ) ≤ c3 ^ 2 ∧ c3 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u3, xhi_dy hq.nc3 v3⟩
  have I0 := e1 (y1 ^ 2) (a0 ^ 2) (a1 ^ 2) (c0 ^ 2) (b1 ^ 2) (b0 ^ 2) bY hq.sa0 hq.sa1 bc0 hq.sb1 hq.sb0
  have C0 := oxB_LH (P := (-(0.129699 : ℝ))) (Q := (0.060316 : ℝ)) (R2 := (-(0.002264 : ℝ))) (R3 := (-(0.002264 : ℝ))) (R5 := (-(0.002264 : ℝ))) (R6 := (-(0.002264 : ℝ))) (S := (0.112116 : ℝ))
    hq.ny1 hq.na0 hq.na1 hq.nc0 hq.nb1 hq.nb0 yh u0
    hq.ta0 hq.ta1 hq.tb1 hq.tb0 I0
  have I1 := e2 (y1 ^ 2) (a1 ^ 2) (a2 ^ 2) (c1 ^ 2) (b2 ^ 2) (b1 ^ 2) bY hq.sa1 hq.sa2 bc1 hq.sb2 hq.sb1
  have C1 := oxQ_L (P := (-(0.129699 : ℝ))) (Q := (-(0.019214 : ℝ))) (R2 := (0.002264 : ℝ)) (R3 := (0.002264 : ℝ)) (R5 := (0.002264 : ℝ)) (R6 := (0.002264 : ℝ)) (S := (0.203309 : ℝ))
    hq.ny1 hq.na1 hq.na2 hq.nc1 hq.nb2 hq.nb1 yh hq.tc1
    hq.ta1 hq.ta2 hq.tb2 hq.tb1 I1
  have I2 := e3 (y1 ^ 2) (a2 ^ 2) (a3 ^ 2) (c2 ^ 2) (b3 ^ 2) (b2 ^ 2) bY hq.sa2 hq.sa3 bc2 hq.sb3 hq.sb2
  have C2 := oxQ_L (P := (-(0.129699 : ℝ))) (Q := (-(0.021887 : ℝ))) (R2 := (-(0.002264 : ℝ))) (R3 := (-(0.002264 : ℝ))) (R5 := (-(0.002264 : ℝ))) (R6 := (-(0.002264 : ℝ))) (S := (0.29619 : ℝ))
    hq.ny1 hq.na2 hq.na3 hq.nc2 hq.nb3 hq.nb2 yh hq.tc2
    hq.ta2 hq.ta3 hq.tb3 hq.tb2 I2
  have I3 := e4 (y1 ^ 2) (a3 ^ 2) (a0 ^ 2) (c3 ^ 2) (b0 ^ 2) (b3 ^ 2) bY hq.sa3 hq.sa0 bc3 hq.sb0 hq.sb3
  have C3 := oxQ_L (P := (-(0.129699 : ℝ))) (Q := (-(0.019214 : ℝ))) (R2 := (0.002264 : ℝ)) (R3 := (0.002264 : ℝ)) (R5 := (0.002264 : ℝ)) (R6 := (0.002264 : ℝ)) (S := (0.203309 : ℝ))
    hq.ny1 hq.na3 hq.na0 hq.nc3 hq.nb0 hq.nb3 yh hq.tc3
    hq.ta3 hq.ta0 hq.tb0 hq.tb3 I3
  have C := e0 y1 ((a1 + b1) / 2) ((a2 + b2) / 2) ((a3 + b3) / 2) ((a0 + b0) / 2) 1 ⟨yl, yh⟩ hq.z1 hq.z2 hq.z3
    hq.z0 ⟨le_refl _, le_refl _⟩
  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5] at C
  rw [hq.g0, hq.g1, hq.g2, hq.g3]
  linarith [hq.hsum]

/-- The record 2: entries 350 (combination), 396, 442, 488, 534 (the cells). -/
theorem oxRec2 (e0 : Entry0350) (e1 : Entry0396) (e2 : Entry0442) (e3 : Entry0488) (e4 : Entry0534)
    {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ} (hq : Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3)
    (yl : ((2 : ℝ) * hminus) ≤ y1) (yh : y1 ≤ ((2 : ℝ) * (1.26 : ℝ)))
    (u0 : ((2 : ℝ) * (1.26 : ℝ)) ≤ c0) (v0 : c0 ≤ ((2 : ℝ) * (1.3254 : ℝ)))
    (u1 : (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) ≤ c1) (v1 : c1 ≤ ((2 : ℝ) * hminus))
    (u2 : (2 : ℝ) ≤ c2) (v2 : c2 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)))
    (u3 : (2 : ℝ) ≤ c3) (v3 : c3 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3 := by
  have bY : ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) := ⟨xlo_hm yl, xhi_252 hq.ny1 yh⟩
  have bc0 : ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) ≤ c0 ^ 2 ∧ c0 ^ 2 ≤ ((((2 : ℝ) * (1.3254 : ℝ)) * (2 : ℝ)) * (1.3254 : ℝ)) :=
    ⟨xlo_252 u0, xhi_hp hq.nc0 v0⟩
  have bc1 : ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) ≤ c1 ^ 2 ∧ c1 ^ 2 ≤ ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) :=
    ⟨xlo_dy (by norm_num [hminus]) u1, xhi_hm hq.nc1 v1⟩
  have bc2 : (4 : ℝ) ≤ c2 ^ 2 ∧ c2 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u2, xhi_dy hq.nc2 v2⟩
  have bc3 : (4 : ℝ) ≤ c3 ^ 2 ∧ c3 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u3, xhi_dy hq.nc3 v3⟩
  have I0 := e1 (y1 ^ 2) (a0 ^ 2) (a1 ^ 2) (c0 ^ 2) (b1 ^ 2) (b0 ^ 2) bY hq.sa0 hq.sa1 bc0 hq.sb1 hq.sb0
  have C0 := oxB_LH (P := (-(0.129913 : ℝ))) (Q := (0.060416 : ℝ)) (R2 := (-(0.002372 : ℝ))) (R3 := (-(0.002372 : ℝ))) (R5 := (-(0.002372 : ℝ))) (R6 := (-(0.002372 : ℝ))) (S := (0.113134 : ℝ))
    hq.ny1 hq.na0 hq.na1 hq.nc0 hq.nb1 hq.nb0 yh u0
    hq.ta0 hq.ta1 hq.tb1 hq.tb0 I0
  have I1 := e2 (y1 ^ 2) (a1 ^ 2) (a2 ^ 2) (c1 ^ 2) (b2 ^ 2) (b1 ^ 2) bY hq.sa1 hq.sa2 bc1 hq.sb2 hq.sb1
  have C1 := oxQ_L (P := (-(0.129913 : ℝ))) (Q := (-(0.021777 : ℝ))) (R2 := (0.002372 : ℝ)) (R3 := (0.002372 : ℝ)) (R5 := (0.002372 : ℝ)) (R6 := (0.002372 : ℝ)) (S := (0.259166 : ℝ))
    hq.ny1 hq.na1 hq.na2 hq.nc1 hq.nb2 hq.nb1 yh hq.tc1
    hq.ta1 hq.ta2 hq.tb2 hq.tb1 I1
  have I2 := e3 (y1 ^ 2) (a2 ^ 2) (a3 ^ 2) (c2 ^ 2) (b3 ^ 2) (b2 ^ 2) bY hq.sa2 hq.sa3 bc2 hq.sb3 hq.sb2
  have C2 := oxQ_L (P := (-(0.129913 : ℝ))) (Q := (-(0.045166 : ℝ))) (R2 := (-(0.002372 : ℝ))) (R3 := (-(0.002372 : ℝ))) (R5 := (-(0.002372 : ℝ))) (R6 := (-(0.002372 : ℝ))) (S := (0.306092 : ℝ))
    hq.ny1 hq.na2 hq.na3 hq.nc2 hq.nb3 hq.nb2 yh hq.tc2
    hq.ta2 hq.ta3 hq.tb3 hq.tb2 I2
  have I3 := e4 (y1 ^ 2) (a3 ^ 2) (a0 ^ 2) (c3 ^ 2) (b0 ^ 2) (b3 ^ 2) bY hq.sa3 hq.sa0 bc3 hq.sb0 hq.sb3
  have C3 := oxQ_L (P := (-(0.129913 : ℝ))) (Q := (-(0.01764 : ℝ))) (R2 := (0.002372 : ℝ)) (R3 := (0.002372 : ℝ)) (R5 := (0.002372 : ℝ)) (R6 := (0.002372 : ℝ)) (S := (0.198777 : ℝ))
    hq.ny1 hq.na3 hq.na0 hq.nc3 hq.nb0 hq.nb3 yh hq.tc3
    hq.ta3 hq.ta0 hq.tb0 hq.tb3 I3
  have C := e0 y1 ((a1 + b1) / 2) ((a2 + b2) / 2) ((a3 + b3) / 2) ((a0 + b0) / 2) 1 ⟨yl, yh⟩ hq.z1 hq.z2 hq.z3
    hq.z0 ⟨le_refl _, le_refl _⟩
  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5] at C
  rw [hq.g0, hq.g1, hq.g2, hq.g3]
  linarith [hq.hsum]

/-- The record 3: entries 361 (combination), 407, 453, 499, 545 (the cells). -/
theorem oxRec3 (e0 : Entry0361) (e1 : Entry0407) (e2 : Entry0453) (e3 : Entry0499) (e4 : Entry0545)
    {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ} (hq : Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3)
    (yl : ((2 : ℝ) * hminus) ≤ y1) (yh : y1 ≤ ((2 : ℝ) * (1.26 : ℝ)))
    (u0 : ((2 : ℝ) * (1.26 : ℝ)) ≤ c0) (v0 : c0 ≤ ((2 : ℝ) * (1.3254 : ℝ)))
    (u1 : (2 : ℝ) ≤ c1) (v1 : c1 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)))
    (u2 : (2 : ℝ) ≤ c2) (v2 : c2 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)))
    (u3 : (2 : ℝ) ≤ c3) (v3 : c3 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3 := by
  have bY : ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) := ⟨xlo_hm yl, xhi_252 hq.ny1 yh⟩
  have bc0 : ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) ≤ c0 ^ 2 ∧ c0 ^ 2 ≤ ((((2 : ℝ) * (1.3254 : ℝ)) * (2 : ℝ)) * (1.3254 : ℝ)) :=
    ⟨xlo_252 u0, xhi_hp hq.nc0 v0⟩
  have bc1 : (4 : ℝ) ≤ c1 ^ 2 ∧ c1 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u1, xhi_dy hq.nc1 v1⟩
  have bc2 : (4 : ℝ) ≤ c2 ^ 2 ∧ c2 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u2, xhi_dy hq.nc2 v2⟩
  have bc3 : (4 : ℝ) ≤ c3 ^ 2 ∧ c3 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u3, xhi_dy hq.nc3 v3⟩
  have I0 := e1 (y1 ^ 2) (a0 ^ 2) (a1 ^ 2) (c0 ^ 2) (b1 ^ 2) (b0 ^ 2) bY hq.sa0 hq.sa1 bc0 hq.sb1 hq.sb0
  have C0 := oxB_LH (P := (0.114872 : ℝ)) (Q := (-(0.133539 : ℝ))) (R2 := (0.080919 : ℝ)) (R3 := (0.080919 : ℝ)) (R5 := (0.080919 : ℝ)) (R6 := (0.080919 : ℝ)) (S := (-(0.532524 : ℝ)))
    hq.ny1 hq.na0 hq.na1 hq.nc0 hq.nb1 hq.nb0 yh u0
    hq.ta0 hq.ta1 hq.tb1 hq.tb0 I0
  have I1 := e2 (y1 ^ 2) (a1 ^ 2) (a2 ^ 2) (c1 ^ 2) (b2 ^ 2) (b1 ^ 2) bY hq.sa1 hq.sa2 bc1 hq.sb2 hq.sb1
  have C1 := oxQ_L (P := (0.114872 : ℝ)) (Q := (-(0.148605 : ℝ))) (R2 := (-(0.080919 : ℝ))) (R3 := (-(0.080919 : ℝ))) (R5 := (-(0.080919 : ℝ))) (R6 := (-(0.080919 : ℝ))) (S := (0.855148 : ℝ))
    hq.ny1 hq.na1 hq.na2 hq.nc1 hq.nb2 hq.nb1 yh hq.tc1
    hq.ta1 hq.ta2 hq.tb2 hq.tb1 I1
  have I2 := e3 (y1 ^ 2) (a2 ^ 2) (a3 ^ 2) (c2 ^ 2) (b3 ^ 2) (b2 ^ 2) bY hq.sa2 hq.sa3 bc2 hq.sb3 hq.sb2
  have C2 := oxQ_L (P := (0.114872 : ℝ)) (Q := (-(0.08743 : ℝ))) (R2 := (0.080919 : ℝ)) (R3 := (0.080919 : ℝ)) (R5 := (0.080919 : ℝ)) (R6 := (0.080919 : ℝ)) (S := (-(0.593722 : ℝ)))
    hq.ny1 hq.na2 hq.na3 hq.nc2 hq.nb3 hq.nb2 yh hq.tc2
    hq.ta2 hq.ta3 hq.tb3 hq.tb2 I2
  have I3 := e4 (y1 ^ 2) (a3 ^ 2) (a0 ^ 2) (c3 ^ 2) (b0 ^ 2) (b3 ^ 2) bY hq.sa3 hq.sa0 bc3 hq.sb0 hq.sb3
  have C3 := oxQ_L (P := (0.114872 : ℝ)) (Q := (-(0.148605 : ℝ))) (R2 := (-(0.080919 : ℝ))) (R3 := (-(0.080919 : ℝ))) (R5 := (-(0.080919 : ℝ))) (R6 := (-(0.080919 : ℝ))) (S := (0.855148 : ℝ))
    hq.ny1 hq.na3 hq.na0 hq.nc3 hq.nb0 hq.nb3 yh hq.tc3
    hq.ta3 hq.ta0 hq.tb0 hq.tb3 I3
  have C := e0 y1 ((a1 + b1) / 2) ((a2 + b2) / 2) ((a3 + b3) / 2) ((a0 + b0) / 2) 1 ⟨yl, yh⟩ hq.z1 hq.z2 hq.z3
    hq.z0 ⟨le_refl _, le_refl _⟩
  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5] at C
  rw [hq.g0, hq.g1, hq.g2, hq.g3]
  linarith [hq.hsum]

/-- The record 4: entries 372 (combination), 418, 464, 510, 556 (the cells). -/
theorem oxRec4 (e0 : Entry0372) (e1 : Entry0418) (e2 : Entry0464) (e3 : Entry0510) (e4 : Entry0556)
    {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ} (hq : Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3)
    (yl : ((2 : ℝ) * hminus) ≤ y1) (yh : y1 ≤ ((2 : ℝ) * (1.26 : ℝ)))
    (u0 : ((2 : ℝ) * hminus) ≤ c0) (v0 : c0 ≤ ((2 : ℝ) * (1.26 : ℝ)))
    (u1 : (2 : ℝ) ≤ c1) (v1 : c1 ≤ ((2 : ℝ) * hminus))
    (u2 : (2 : ℝ) ≤ c2) (v2 : c2 ≤ ((2 : ℝ) * hminus))
    (u3 : (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) ≤ c3) (v3 : c3 ≤ ((2 : ℝ) * hminus)) :
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3 := by
  have bY : ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) := ⟨xlo_hm yl, xhi_252 hq.ny1 yh⟩
  have bc0 : ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) ≤ c0 ^ 2 ∧ c0 ^ 2 ≤ ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) :=
    ⟨xlo_hm u0, xhi_252 hq.nc0 v0⟩
  have bc1 : (4 : ℝ) ≤ c1 ^ 2 ∧ c1 ^ 2 ≤ ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) :=
    ⟨xlo_2 u1, xhi_hm hq.nc1 v1⟩
  have bc2 : (4 : ℝ) ≤ c2 ^ 2 ∧ c2 ^ 2 ≤ ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) :=
    ⟨xlo_2 u2, xhi_hm hq.nc2 v2⟩
  have bc3 : ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) ≤ c3 ^ 2 ∧ c3 ^ 2 ≤ ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) :=
    ⟨xlo_dy (by norm_num [hminus]) u3, xhi_hm hq.nc3 v3⟩
  have I0 := e1 (y1 ^ 2) (a0 ^ 2) (a1 ^ 2) (c0 ^ 2) (b1 ^ 2) (b0 ^ 2) bY hq.sa0 hq.sa1 bc0 hq.sb1 hq.sb0
  have C0 := oxB_LL (P := (-(0.065103 : ℝ))) (Q := (0.008732 : ℝ)) (R2 := (0.024884 : ℝ)) (R3 := (0.024884 : ℝ)) (R5 := (0.024884 : ℝ)) (R6 := (0.024884 : ℝ)) (S := (-(0.097156 : ℝ)))
    hq.ny1 hq.na0 hq.na1 hq.nc0 hq.nb1 hq.nb0 yh v0
    hq.ta0 hq.ta1 hq.tb1 hq.tb0 I0
  have I1 := e2 (y1 ^ 2) (a1 ^ 2) (a2 ^ 2) (c1 ^ 2) (b2 ^ 2) (b1 ^ 2) bY hq.sa1 hq.sa2 bc1 hq.sb2 hq.sb1
  have C1 := oxQ_L (P := (-(0.065103 : ℝ))) (Q := (-(0.072591 : ℝ))) (R2 := (-(0.024884 : ℝ))) (R3 := (-(0.024884 : ℝ))) (R5 := (-(0.024884 : ℝ))) (R6 := (-(0.024884 : ℝ))) (S := (0.464803 : ℝ))
    hq.ny1 hq.na1 hq.na2 hq.nc1 hq.nb2 hq.nb1 yh hq.tc1
    hq.ta1 hq.ta2 hq.tb2 hq.tb1 I1
  have I2 := e3 (y1 ^ 2) (a2 ^ 2) (a3 ^ 2) (c2 ^ 2) (b3 ^ 2) (b2 ^ 2) bY hq.sa2 hq.sa3 bc2 hq.sb3 hq.sb2
  have C2 := oxQ_L (P := (-(0.065103 : ℝ))) (Q := (-(0.042651 : ℝ))) (R2 := (0.024884 : ℝ)) (R3 := (0.024884 : ℝ)) (R5 := (0.024884 : ℝ)) (R6 := (0.024884 : ℝ)) (S := (-(0.008797 : ℝ)))
    hq.ny1 hq.na2 hq.na3 hq.nc2 hq.nb3 hq.nb2 yh hq.tc2
    hq.ta2 hq.ta3 hq.tb3 hq.tb2 I2
  have I3 := e4 (y1 ^ 2) (a3 ^ 2) (a0 ^ 2) (c3 ^ 2) (b0 ^ 2) (b3 ^ 2) bY hq.sa3 hq.sa0 bc3 hq.sb0 hq.sb3
  have C3 := oxQ_L (P := (-(0.065103 : ℝ))) (Q := (-(0.055356 : ℝ))) (R2 := (-(0.024884 : ℝ))) (R3 := (-(0.024884 : ℝ))) (R5 := (-(0.024884 : ℝ))) (R6 := (-(0.024884 : ℝ))) (S := (0.458108 : ℝ))
    hq.ny1 hq.na3 hq.na0 hq.nc3 hq.nb0 hq.nb3 yh hq.tc3
    hq.ta3 hq.ta0 hq.tb0 hq.tb3 I3
  have C := e0 y1 ((a1 + b1) / 2) ((a2 + b2) / 2) ((a3 + b3) / 2) ((a0 + b0) / 2) 1 ⟨yl, yh⟩ hq.z1 hq.z2 hq.z3
    hq.z0 ⟨le_refl _, le_refl _⟩
  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5] at C
  rw [hq.g0, hq.g1, hq.g2, hq.g3]
  linarith [hq.hsum]

/-- The record 5: entries 379 (combination), 425, 471, 517, 563 (the cells). -/
theorem oxRec5 (e0 : Entry0379) (e1 : Entry0425) (e2 : Entry0471) (e3 : Entry0517) (e4 : Entry0563)
    {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ} (hq : Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3)
    (yl : ((2 : ℝ) * hminus) ≤ y1) (yh : y1 ≤ ((2 : ℝ) * (1.26 : ℝ)))
    (u0 : ((2 : ℝ) * hminus) ≤ c0) (v0 : c0 ≤ ((2 : ℝ) * (1.26 : ℝ)))
    (u1 : (2 : ℝ) ≤ c1) (v1 : c1 ≤ ((2 : ℝ) * hminus))
    (u2 : (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) ≤ c2) (v2 : c2 ≤ ((2 : ℝ) * hminus))
    (u3 : (2 : ℝ) ≤ c3) (v3 : c3 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3 := by
  have bY : ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) := ⟨xlo_hm yl, xhi_252 hq.ny1 yh⟩
  have bc0 : ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) ≤ c0 ^ 2 ∧ c0 ^ 2 ≤ ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) :=
    ⟨xlo_hm u0, xhi_252 hq.nc0 v0⟩
  have bc1 : (4 : ℝ) ≤ c1 ^ 2 ∧ c1 ^ 2 ≤ ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) :=
    ⟨xlo_2 u1, xhi_hm hq.nc1 v1⟩
  have bc2 : ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) ≤ c2 ^ 2 ∧ c2 ^ 2 ≤ ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) :=
    ⟨xlo_dy (by norm_num [hminus]) u2, xhi_hm hq.nc2 v2⟩
  have bc3 : (4 : ℝ) ≤ c3 ^ 2 ∧ c3 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u3, xhi_dy hq.nc3 v3⟩
  have I0 := e1 (y1 ^ 2) (a0 ^ 2) (a1 ^ 2) (c0 ^ 2) (b1 ^ 2) (b0 ^ 2) bY hq.sa0 hq.sa1 bc0 hq.sb1 hq.sb0
  have C0 := oxB_LL (P := (-(0.065103 : ℝ))) (Q := (0.029778 : ℝ)) (R2 := (0.027449 : ℝ)) (R3 := (0.027449 : ℝ)) (R5 := (0.027449 : ℝ)) (R6 := (0.027449 : ℝ)) (S := (-(0.170713 : ℝ)))
    hq.ny1 hq.na0 hq.na1 hq.nc0 hq.nb1 hq.nb0 yh v0
    hq.ta0 hq.ta1 hq.tb1 hq.tb0 I0
  have I1 := e2 (y1 ^ 2) (a1 ^ 2) (a2 ^ 2) (c1 ^ 2) (b2 ^ 2) (b1 ^ 2) bY hq.sa1 hq.sa2 bc1 hq.sb2 hq.sb1
  have C1 := oxQ_L (P := (-(0.065103 : ℝ))) (Q := (-(0.072591 : ℝ))) (R2 := (-(0.027449 : ℝ))) (R3 := (-(0.027449 : ℝ))) (R5 := (-(0.027449 : ℝ))) (R6 := (-(0.027449 : ℝ))) (S := (0.485323 : ℝ))
    hq.ny1 hq.na1 hq.na2 hq.nc1 hq.nb2 hq.nb1 yh hq.tc1
    hq.ta1 hq.ta2 hq.tb2 hq.tb1 I1
  have I2 := e3 (y1 ^ 2) (a2 ^ 2) (a3 ^ 2) (c2 ^ 2) (b3 ^ 2) (b2 ^ 2) bY hq.sa2 hq.sa3 bc2 hq.sb3 hq.sb2
  have C2 := oxQ_L (P := (-(0.065103 : ℝ))) (Q := (-(0.055356 : ℝ))) (R2 := (0.027449 : ℝ)) (R3 := (0.027449 : ℝ)) (R5 := (0.027449 : ℝ)) (R6 := (0.027449 : ℝ)) (S := (0.039438 : ℝ))
    hq.ny1 hq.na2 hq.na3 hq.nc2 hq.nb3 hq.nb2 yh hq.tc2
    hq.ta2 hq.ta3 hq.tb3 hq.tb2 I2
  have I3 := e4 (y1 ^ 2) (a3 ^ 2) (a0 ^ 2) (c3 ^ 2) (b0 ^ 2) (b3 ^ 2) bY hq.sa3 hq.sa0 bc3 hq.sb0 hq.sb3
  have C3 := oxQ_L (P := (-(0.065103 : ℝ))) (Q := (-(0.072591 : ℝ))) (R2 := (-(0.027449 : ℝ))) (R3 := (-(0.027449 : ℝ))) (R5 := (-(0.027449 : ℝ))) (R6 := (-(0.027449 : ℝ))) (S := (0.485323 : ℝ))
    hq.ny1 hq.na3 hq.na0 hq.nc3 hq.nb0 hq.nb3 yh hq.tc3
    hq.ta3 hq.ta0 hq.tb0 hq.tb3 I3
  have C := e0 y1 ((a1 + b1) / 2) ((a2 + b2) / 2) ((a3 + b3) / 2) ((a0 + b0) / 2) 1 ⟨yl, yh⟩ hq.z1 hq.z2 hq.z3
    hq.z0 ⟨le_refl _, le_refl _⟩
  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5] at C
  rw [hq.g0, hq.g1, hq.g2, hq.g3]
  linarith [hq.hsum]

/-- The record 6: entries 380 (combination), 426, 472, 518, 564 (the cells). -/
theorem oxRec6 (e0 : Entry0380) (e1 : Entry0426) (e2 : Entry0472) (e3 : Entry0518) (e4 : Entry0564)
    {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ} (hq : Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3)
    (yl : ((2 : ℝ) * hminus) ≤ y1) (yh : y1 ≤ ((2 : ℝ) * (1.26 : ℝ)))
    (u0 : ((2 : ℝ) * hminus) ≤ c0) (v0 : c0 ≤ ((2 : ℝ) * (1.26 : ℝ)))
    (u1 : (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) ≤ c1) (v1 : c1 ≤ ((2 : ℝ) * hminus))
    (u2 : (2 : ℝ) ≤ c2) (v2 : c2 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)))
    (u3 : (2 : ℝ) ≤ c3) (v3 : c3 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3 := by
  have bY : ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) := ⟨xlo_hm yl, xhi_252 hq.ny1 yh⟩
  have bc0 : ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) ≤ c0 ^ 2 ∧ c0 ^ 2 ≤ ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) :=
    ⟨xlo_hm u0, xhi_252 hq.nc0 v0⟩
  have bc1 : ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) ≤ c1 ^ 2 ∧ c1 ^ 2 ≤ ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) :=
    ⟨xlo_dy (by norm_num [hminus]) u1, xhi_hm hq.nc1 v1⟩
  have bc2 : (4 : ℝ) ≤ c2 ^ 2 ∧ c2 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u2, xhi_dy hq.nc2 v2⟩
  have bc3 : (4 : ℝ) ≤ c3 ^ 2 ∧ c3 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u3, xhi_dy hq.nc3 v3⟩
  have I0 := e1 (y1 ^ 2) (a0 ^ 2) (a1 ^ 2) (c0 ^ 2) (b1 ^ 2) (b0 ^ 2) bY hq.sa0 hq.sa1 bc0 hq.sb1 hq.sb0
  have C0 := oxB_LL (P := (-(0.065103 : ℝ))) (Q := (0.008732 : ℝ)) (R2 := (-(0.025458 : ℝ))) (R3 := (-(0.025458 : ℝ))) (R5 := (-(0.025458 : ℝ))) (R6 := (-(0.025458 : ℝ))) (S := (0.30558 : ℝ))
    hq.ny1 hq.na0 hq.na1 hq.nc0 hq.nb1 hq.nb0 yh v0
    hq.ta0 hq.ta1 hq.tb1 hq.tb0 I0
  have I1 := e2 (y1 ^ 2) (a1 ^ 2) (a2 ^ 2) (c1 ^ 2) (b2 ^ 2) (b1 ^ 2) bY hq.sa1 hq.sa2 bc1 hq.sb2 hq.sb1
  have C1 := oxQ_L (P := (-(0.065103 : ℝ))) (Q := (-(0.055356 : ℝ))) (R2 := (0.025458 : ℝ)) (R3 := (0.025458 : ℝ)) (R5 := (0.025458 : ℝ)) (R6 := (0.025458 : ℝ)) (S := (0.055371 : ℝ))
    hq.ny1 hq.na1 hq.na2 hq.nc1 hq.nb2 hq.nb1 yh hq.tc1
    hq.ta1 hq.ta2 hq.tb2 hq.tb1 I1
  have I2 := e3 (y1 ^ 2) (a2 ^ 2) (a3 ^ 2) (c2 ^ 2) (b3 ^ 2) (b2 ^ 2) bY hq.sa2 hq.sa3 bc2 hq.sb3 hq.sb2
  have C2 := oxQ_L (P := (-(0.065103 : ℝ))) (Q := (-(0.072591 : ℝ))) (R2 := (-(0.025458 : ℝ))) (R3 := (-(0.025458 : ℝ))) (R5 := (-(0.025458 : ℝ))) (R6 := (-(0.025458 : ℝ))) (S := (0.469389 : ℝ))
    hq.ny1 hq.na2 hq.na3 hq.nc2 hq.nb3 hq.nb2 yh hq.tc2
    hq.ta2 hq.ta3 hq.tb3 hq.tb2 I2
  have I3 := e4 (y1 ^ 2) (a3 ^ 2) (a0 ^ 2) (c3 ^ 2) (b0 ^ 2) (b3 ^ 2) bY hq.sa3 hq.sa0 bc3 hq.sb0 hq.sb3
  have C3 := oxQ_L (P := (-(0.065103 : ℝ))) (Q := (-(0.037947 : ℝ))) (R2 := (0.025458 : ℝ)) (R3 := (0.025458 : ℝ)) (R5 := (0.025458 : ℝ)) (R6 := (0.025458 : ℝ)) (S := (-(0.025236 : ℝ)))
    hq.ny1 hq.na3 hq.na0 hq.nc3 hq.nb0 hq.nb3 yh hq.tc3
    hq.ta3 hq.ta0 hq.tb0 hq.tb3 I3
  have C := e0 y1 ((a1 + b1) / 2) ((a2 + b2) / 2) ((a3 + b3) / 2) ((a0 + b0) / 2) 1 ⟨yl, yh⟩ hq.z1 hq.z2 hq.z3
    hq.z0 ⟨le_refl _, le_refl _⟩
  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5] at C
  rw [hq.g0, hq.g1, hq.g2, hq.g3]
  linarith [hq.hsum]

/-- The record 7: entries 381 (combination), 427, 473, 519, 565 (the cells). -/
theorem oxRec7 (e0 : Entry0381) (e1 : Entry0427) (e2 : Entry0473) (e3 : Entry0519) (e4 : Entry0565)
    {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ} (hq : Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3)
    (yl : ((2 : ℝ) * hminus) ≤ y1) (yh : y1 ≤ ((2 : ℝ) * (1.26 : ℝ)))
    (u0 : ((2 : ℝ) * hminus) ≤ c0) (v0 : c0 ≤ ((2 : ℝ) * (1.26 : ℝ)))
    (u1 : (2 : ℝ) ≤ c1) (v1 : c1 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)))
    (u2 : (2 : ℝ) ≤ c2) (v2 : c2 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)))
    (u3 : (2 : ℝ) ≤ c3) (v3 : c3 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3 := by
  have bY : ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) := ⟨xlo_hm yl, xhi_252 hq.ny1 yh⟩
  have bc0 : ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) ≤ c0 ^ 2 ∧ c0 ^ 2 ≤ ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) :=
    ⟨xlo_hm u0, xhi_252 hq.nc0 v0⟩
  have bc1 : (4 : ℝ) ≤ c1 ^ 2 ∧ c1 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u1, xhi_dy hq.nc1 v1⟩
  have bc2 : (4 : ℝ) ≤ c2 ^ 2 ∧ c2 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u2, xhi_dy hq.nc2 v2⟩
  have bc3 : (4 : ℝ) ≤ c3 ^ 2 ∧ c3 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u3, xhi_dy hq.nc3 v3⟩
  have I0 := e1 (y1 ^ 2) (a0 ^ 2) (a1 ^ 2) (c0 ^ 2) (b1 ^ 2) (b0 ^ 2) bY hq.sa0 hq.sa1 bc0 hq.sb1 hq.sb0
  have C0 := oxB_LL (P := (0.114872 : ℝ)) (Q := (-(0.116669 : ℝ))) (R2 := (-(0.080919 : ℝ))) (R3 := (-(0.080919 : ℝ))) (R5 := (-(0.080919 : ℝ))) (R6 := (-(0.080919 : ℝ))) (S := (0.7251449999999999 : ℝ))
    hq.ny1 hq.na0 hq.na1 hq.nc0 hq.nb1 hq.nb0 yh v0
    hq.ta0 hq.ta1 hq.tb1 hq.tb0 I0
  have I1 := e2 (y1 ^ 2) (a1 ^ 2) (a2 ^ 2) (c1 ^ 2) (b2 ^ 2) (b1 ^ 2) bY hq.sa1 hq.sa2 bc1 hq.sb2 hq.sb1
  have C1 := oxQ_L (P := (0.114872 : ℝ)) (Q := (-(0.08743 : ℝ))) (R2 := (0.080919 : ℝ)) (R3 := (0.080919 : ℝ)) (R5 := (0.080919 : ℝ)) (R6 := (0.080919 : ℝ)) (S := (-(0.595546 : ℝ)))
    hq.ny1 hq.na1 hq.na2 hq.nc1 hq.nb2 hq.nb1 yh hq.tc1
    hq.ta1 hq.ta2 hq.tb2 hq.tb1 I1
  have I2 := e3 (y1 ^ 2) (a2 ^ 2) (a3 ^ 2) (c2 ^ 2) (b3 ^ 2) (b2 ^ 2) bY hq.sa2 hq.sa3 bc2 hq.sb3 hq.sb2
  have C2 := oxQ_L (P := (0.114872 : ℝ)) (Q := (-(0.148605 : ℝ))) (R2 := (-(0.080919 : ℝ))) (R3 := (-(0.080919 : ℝ))) (R5 := (-(0.080919 : ℝ))) (R6 := (-(0.080919 : ℝ))) (S := (0.853324 : ℝ))
    hq.ny1 hq.na2 hq.na3 hq.nc2 hq.nb3 hq.nb2 yh hq.tc2
    hq.ta2 hq.ta3 hq.tb3 hq.tb2 I2
  have I3 := e4 (y1 ^ 2) (a3 ^ 2) (a0 ^ 2) (c3 ^ 2) (b0 ^ 2) (b3 ^ 2) bY hq.sa3 hq.sa0 bc3 hq.sb0 hq.sb3
  have C3 := oxQ_L (P := (0.114872 : ℝ)) (Q := (-(0.08743 : ℝ))) (R2 := (0.080919 : ℝ)) (R3 := (0.080919 : ℝ)) (R5 := (0.080919 : ℝ)) (R6 := (0.080919 : ℝ)) (S := (-(0.595546 : ℝ)))
    hq.ny1 hq.na3 hq.na0 hq.nc3 hq.nb0 hq.nb3 yh hq.tc3
    hq.ta3 hq.ta0 hq.tb0 hq.tb3 I3
  have C := e0 y1 ((a1 + b1) / 2) ((a2 + b2) / 2) ((a3 + b3) / 2) ((a0 + b0) / 2) 1 ⟨yl, yh⟩ hq.z1 hq.z2 hq.z3
    hq.z0 ⟨le_refl _, le_refl _⟩
  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5] at C
  rw [hq.g0, hq.g1, hq.g2, hq.g3]
  linarith [hq.hsum]

/-- The record 8: entries 382 (combination), 428, 474, 520, 566 (the cells). -/
theorem oxRec8 (e0 : Entry0382) (e1 : Entry0428) (e2 : Entry0474) (e3 : Entry0520) (e4 : Entry0566)
    {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ} (hq : Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3)
    (yl : ((2 : ℝ) * (1.26 : ℝ)) ≤ y1) (yh : y1 ≤ ((2 : ℝ) * (1.3254 : ℝ)))
    (u0 : ((2 : ℝ) * (1.26 : ℝ)) ≤ c0) (v0 : c0 ≤ ((2 : ℝ) * (1.3254 : ℝ)))
    (u1 : (2 : ℝ) ≤ c1) (v1 : c1 ≤ ((2 : ℝ) * hminus))
    (u2 : (2 : ℝ) ≤ c2) (v2 : c2 ≤ ((2 : ℝ) * hminus))
    (u3 : (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) ≤ c3) (v3 : c3 ≤ ((2 : ℝ) * hminus)) :
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3 := by
  have bY : ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ ((((2 : ℝ) * (1.3254 : ℝ)) * (2 : ℝ)) * (1.3254 : ℝ)) := ⟨xlo_252 yl, xhi_hp hq.ny1 yh⟩
  have bc0 : ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) ≤ c0 ^ 2 ∧ c0 ^ 2 ≤ ((((2 : ℝ) * (1.3254 : ℝ)) * (2 : ℝ)) * (1.3254 : ℝ)) :=
    ⟨xlo_252 u0, xhi_hp hq.nc0 v0⟩
  have bc1 : (4 : ℝ) ≤ c1 ^ 2 ∧ c1 ^ 2 ≤ ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) :=
    ⟨xlo_2 u1, xhi_hm hq.nc1 v1⟩
  have bc2 : (4 : ℝ) ≤ c2 ^ 2 ∧ c2 ^ 2 ≤ ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) :=
    ⟨xlo_2 u2, xhi_hm hq.nc2 v2⟩
  have bc3 : ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) ≤ c3 ^ 2 ∧ c3 ^ 2 ≤ ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) :=
    ⟨xlo_dy (by norm_num [hminus]) u3, xhi_hm hq.nc3 v3⟩
  have I0 := e1 (y1 ^ 2) (a0 ^ 2) (a1 ^ 2) (c0 ^ 2) (b1 ^ 2) (b0 ^ 2) bY hq.sa0 hq.sa1 bc0 hq.sb1 hq.sb0
  have C0 := oxB_HH (P := (-(0.129913 : ℝ))) (Q := (0.09152 : ℝ)) (R2 := (-(0.002372 : ℝ))) (R3 := (-(0.002372 : ℝ))) (R5 := (-(0.002372 : ℝ))) (R6 := (-(0.002372 : ℝ))) (S := (0.034749 : ℝ))
    hq.ny1 hq.na0 hq.na1 hq.nc0 hq.nb1 hq.nb0 yl u0
    hq.ta0 hq.ta1 hq.tb1 hq.tb0 I0
  have I1 := e2 (y1 ^ 2) (a1 ^ 2) (a2 ^ 2) (c1 ^ 2) (b2 ^ 2) (b1 ^ 2) bY hq.sa1 hq.sa2 bc1 hq.sb2 hq.sb1
  have C1 := oxQ_H (P := (-(0.129913 : ℝ))) (Q := (-(0.347659 : ℝ))) (R2 := (0.002372 : ℝ)) (R3 := (0.002372 : ℝ)) (R5 := (0.002372 : ℝ)) (R6 := (0.002372 : ℝ)) (S := (1.030425 : ℝ))
    hq.ny1 hq.na1 hq.na2 hq.nc1 hq.nb2 hq.nb1 yl hq.tc1
    hq.ta1 hq.ta2 hq.tb2 hq.tb1 I1
  have I2 := e3 (y1 ^ 2) (a2 ^ 2) (a3 ^ 2) (c2 ^ 2) (b3 ^ 2) (b2 ^ 2) bY hq.sa2 hq.sa3 bc2 hq.sb3 hq.sb2
  have C2 := oxQ_H (P := (-(0.129913 : ℝ))) (Q := (0.105208 : ℝ)) (R2 := (-(0.002372 : ℝ))) (R3 := (-(0.002372 : ℝ))) (R5 := (-(0.002372 : ℝ))) (R6 := (-(0.002372 : ℝ))) (S := (-(0.072849 : ℝ)))
    hq.ny1 hq.na2 hq.na3 hq.nc2 hq.nb3 hq.nb2 yl hq.tc2
    hq.ta2 hq.ta3 hq.tb3 hq.tb2 I2
  have I3 := e4 (y1 ^ 2) (a3 ^ 2) (a0 ^ 2) (c3 ^ 2) (b0 ^ 2) (b3 ^ 2) bY hq.sa3 hq.sa0 bc3 hq.sb0 hq.sb3
  have C3 := oxQ_H (P := (-(0.129913 : ℝ))) (Q := (0.150931 : ℝ)) (R2 := (0.002372 : ℝ)) (R3 := (0.002372 : ℝ)) (R5 := (0.002372 : ℝ)) (R6 := (0.002372 : ℝ)) (S := (-(0.176057 : ℝ)))
    hq.ny1 hq.na3 hq.na0 hq.nc3 hq.nb0 hq.nb3 yl hq.tc3
    hq.ta3 hq.ta0 hq.tb0 hq.tb3 I3
  have C := e0 y1 ((a1 + b1) / 2) ((a2 + b2) / 2) ((a3 + b3) / 2) ((a0 + b0) / 2) 1 ⟨yl, yh⟩ hq.z1 hq.z2 hq.z3
    hq.z0 ⟨le_refl _, le_refl _⟩
  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5] at C
  rw [hq.g0, hq.g1, hq.g2, hq.g3]
  linarith [hq.hsum]

/-- The record 9: entries 383 (combination), 429, 475, 521, 567 (the cells). -/
theorem oxRec9 (e0 : Entry0383) (e1 : Entry0429) (e2 : Entry0475) (e3 : Entry0521) (e4 : Entry0567)
    {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ} (hq : Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3)
    (yl : ((2 : ℝ) * (1.26 : ℝ)) ≤ y1) (yh : y1 ≤ ((2 : ℝ) * (1.3254 : ℝ)))
    (u0 : ((2 : ℝ) * (1.26 : ℝ)) ≤ c0) (v0 : c0 ≤ ((2 : ℝ) * (1.3254 : ℝ)))
    (u1 : (2 : ℝ) ≤ c1) (v1 : c1 ≤ ((2 : ℝ) * hminus))
    (u2 : (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) ≤ c2) (v2 : c2 ≤ ((2 : ℝ) * hminus))
    (u3 : (2 : ℝ) ≤ c3) (v3 : c3 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3 := by
  have bY : ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ ((((2 : ℝ) * (1.3254 : ℝ)) * (2 : ℝ)) * (1.3254 : ℝ)) := ⟨xlo_252 yl, xhi_hp hq.ny1 yh⟩
  have bc0 : ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) ≤ c0 ^ 2 ∧ c0 ^ 2 ≤ ((((2 : ℝ) * (1.3254 : ℝ)) * (2 : ℝ)) * (1.3254 : ℝ)) :=
    ⟨xlo_252 u0, xhi_hp hq.nc0 v0⟩
  have bc1 : (4 : ℝ) ≤ c1 ^ 2 ∧ c1 ^ 2 ≤ ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) :=
    ⟨xlo_2 u1, xhi_hm hq.nc1 v1⟩
  have bc2 : ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) ≤ c2 ^ 2 ∧ c2 ^ 2 ≤ ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) :=
    ⟨xlo_dy (by norm_num [hminus]) u2, xhi_hm hq.nc2 v2⟩
  have bc3 : (4 : ℝ) ≤ c3 ^ 2 ∧ c3 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u3, xhi_dy hq.nc3 v3⟩
  have I0 := e1 (y1 ^ 2) (a0 ^ 2) (a1 ^ 2) (c0 ^ 2) (b1 ^ 2) (b0 ^ 2) bY hq.sa0 hq.sa1 bc0 hq.sb1 hq.sb0
  have C0 := oxB_HH (P := (-(0.129913 : ℝ))) (Q := (-(0.340765 : ℝ))) (R2 := (-(0.002372 : ℝ))) (R3 := (-(0.002372 : ℝ))) (R5 := (-(0.002372 : ℝ))) (R6 := (-(0.002372 : ℝ))) (S := (1.124108 : ℝ))
    hq.ny1 hq.na0 hq.na1 hq.nc0 hq.nb1 hq.nb0 yl u0
    hq.ta0 hq.ta1 hq.tb1 hq.tb0 I0
  have I1 := e2 (y1 ^ 2) (a1 ^ 2) (a2 ^ 2) (c1 ^ 2) (b2 ^ 2) (b1 ^ 2) bY hq.sa1 hq.sa2 bc1 hq.sb2 hq.sb1
  have C1 := oxQ_H (P := (-(0.129913 : ℝ))) (Q := (0.094917 : ℝ)) (R2 := (0.002372 : ℝ)) (R3 := (0.002372 : ℝ)) (R5 := (0.002372 : ℝ)) (R6 := (0.002372 : ℝ)) (S := (-(0.084866 : ℝ)))
    hq.ny1 hq.na1 hq.na2 hq.nc1 hq.nb2 hq.nb1 yl hq.tc1
    hq.ta1 hq.ta2 hq.tb2 hq.tb1 I1
  have I2 := e3 (y1 ^ 2) (a2 ^ 2) (a3 ^ 2) (c2 ^ 2) (b3 ^ 2) (b2 ^ 2) bY hq.sa2 hq.sa3 bc2 hq.sb3 hq.sb2
  have C2 := oxQ_H (P := (-(0.129913 : ℝ))) (Q := (0.150931 : ℝ)) (R2 := (-(0.002372 : ℝ))) (R3 := (-(0.002372 : ℝ))) (R5 := (-(0.002372 : ℝ))) (R6 := (-(0.002372 : ℝ))) (S := (-(0.138108 : ℝ)))
    hq.ny1 hq.na2 hq.na3 hq.nc2 hq.nb3 hq.nb2 yl hq.tc2
    hq.ta2 hq.ta3 hq.tb3 hq.tb2 I2
  have I3 := e4 (y1 ^ 2) (a3 ^ 2) (a0 ^ 2) (c3 ^ 2) (b0 ^ 2) (b3 ^ 2) bY hq.sa3 hq.sa0 bc3 hq.sb0 hq.sb3
  have C3 := oxQ_H (P := (-(0.129913 : ℝ))) (Q := (0.094917 : ℝ)) (R2 := (0.002372 : ℝ)) (R3 := (0.002372 : ℝ)) (R5 := (0.002372 : ℝ)) (R6 := (0.002372 : ℝ)) (S := (-(0.084866 : ℝ)))
    hq.ny1 hq.na3 hq.na0 hq.nc3 hq.nb0 hq.nb3 yl hq.tc3
    hq.ta3 hq.ta0 hq.tb0 hq.tb3 I3
  have C := e0 y1 ((a1 + b1) / 2) ((a2 + b2) / 2) ((a3 + b3) / 2) ((a0 + b0) / 2) 1 ⟨yl, yh⟩ hq.z1 hq.z2 hq.z3
    hq.z0 ⟨le_refl _, le_refl _⟩
  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5] at C
  rw [hq.g0, hq.g1, hq.g2, hq.g3]
  linarith [hq.hsum]

/-- The record 10: entries 340 (combination), 386, 432, 478, 524 (the cells). -/
theorem oxRec10 (e0 : Entry0340) (e1 : Entry0386) (e2 : Entry0432) (e3 : Entry0478) (e4 : Entry0524)
    {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ} (hq : Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3)
    (yl : ((2 : ℝ) * (1.26 : ℝ)) ≤ y1) (yh : y1 ≤ ((2 : ℝ) * (1.3254 : ℝ)))
    (u0 : ((2 : ℝ) * (1.26 : ℝ)) ≤ c0) (v0 : c0 ≤ ((2 : ℝ) * (1.3254 : ℝ)))
    (u1 : (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) ≤ c1) (v1 : c1 ≤ ((2 : ℝ) * hminus))
    (u2 : (2 : ℝ) ≤ c2) (v2 : c2 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)))
    (u3 : (2 : ℝ) ≤ c3) (v3 : c3 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3 := by
  have bY : ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ ((((2 : ℝ) * (1.3254 : ℝ)) * (2 : ℝ)) * (1.3254 : ℝ)) := ⟨xlo_252 yl, xhi_hp hq.ny1 yh⟩
  have bc0 : ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) ≤ c0 ^ 2 ∧ c0 ^ 2 ≤ ((((2 : ℝ) * (1.3254 : ℝ)) * (2 : ℝ)) * (1.3254 : ℝ)) :=
    ⟨xlo_252 u0, xhi_hp hq.nc0 v0⟩
  have bc1 : ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) ≤ c1 ^ 2 ∧ c1 ^ 2 ≤ ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) :=
    ⟨xlo_dy (by norm_num [hminus]) u1, xhi_hm hq.nc1 v1⟩
  have bc2 : (4 : ℝ) ≤ c2 ^ 2 ∧ c2 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u2, xhi_dy hq.nc2 v2⟩
  have bc3 : (4 : ℝ) ≤ c3 ^ 2 ∧ c3 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u3, xhi_dy hq.nc3 v3⟩
  have I0 := e1 (y1 ^ 2) (a0 ^ 2) (a1 ^ 2) (c0 ^ 2) (b1 ^ 2) (b0 ^ 2) bY hq.sa0 hq.sa1 bc0 hq.sb1 hq.sb0
  have C0 := oxB_HH (P := (-(0.129913 : ℝ))) (Q := (0.09152 : ℝ)) (R2 := (-(0.002372 : ℝ))) (R3 := (-(0.002372 : ℝ))) (R5 := (-(0.002372 : ℝ))) (R6 := (-(0.002372 : ℝ))) (S := (0.034749 : ℝ))
    hq.ny1 hq.na0 hq.na1 hq.nc0 hq.nb1 hq.nb0 yl u0
    hq.ta0 hq.ta1 hq.tb1 hq.tb0 I0
  have I1 := e2 (y1 ^ 2) (a1 ^ 2) (a2 ^ 2) (c1 ^ 2) (b2 ^ 2) (b1 ^ 2) bY hq.sa1 hq.sa2 bc1 hq.sb2 hq.sb1
  have C1 := oxQ_H (P := (-(0.129913 : ℝ))) (Q := (-(0.291645 : ℝ))) (R2 := (0.002372 : ℝ)) (R3 := (0.002372 : ℝ)) (R5 := (0.002372 : ℝ)) (R6 := (0.002372 : ℝ)) (S := (0.939234 : ℝ))
    hq.ny1 hq.na1 hq.na2 hq.nc1 hq.nb2 hq.nb1 yl hq.tc1
    hq.ta1 hq.ta2 hq.tb2 hq.tb1 I1
  have I2 := e3 (y1 ^ 2) (a2 ^ 2) (a3 ^ 2) (c2 ^ 2) (b3 ^ 2) (b2 ^ 2) bY hq.sa2 hq.sa3 bc2 hq.sb3 hq.sb2
  have C2 := oxQ_H (P := (-(0.129913 : ℝ))) (Q := (0.105208 : ℝ)) (R2 := (-(0.002372 : ℝ))) (R3 := (-(0.002372 : ℝ))) (R5 := (-(0.002372 : ℝ))) (R6 := (-(0.002372 : ℝ))) (S := (-(0.072849 : ℝ)))
    hq.ny1 hq.na2 hq.na3 hq.nc2 hq.nb3 hq.nb2 yl hq.tc2
    hq.ta2 hq.ta3 hq.tb3 hq.tb2 I2
  have I3 := e4 (y1 ^ 2) (a3 ^ 2) (a0 ^ 2) (c3 ^ 2) (b0 ^ 2) (b3 ^ 2) bY hq.sa3 hq.sa0 bc3 hq.sb0 hq.sb3
  have C3 := oxQ_H (P := (-(0.129913 : ℝ))) (Q := (0.094917 : ℝ)) (R2 := (0.002372 : ℝ)) (R3 := (0.002372 : ℝ)) (R5 := (0.002372 : ℝ)) (R6 := (0.002372 : ℝ)) (S := (-(0.084866 : ℝ)))
    hq.ny1 hq.na3 hq.na0 hq.nc3 hq.nb0 hq.nb3 yl hq.tc3
    hq.ta3 hq.ta0 hq.tb0 hq.tb3 I3
  have C := e0 y1 ((a1 + b1) / 2) ((a2 + b2) / 2) ((a3 + b3) / 2) ((a0 + b0) / 2) 1 ⟨yl, yh⟩ hq.z1 hq.z2 hq.z3
    hq.z0 ⟨le_refl _, le_refl _⟩
  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5] at C
  rw [hq.g0, hq.g1, hq.g2, hq.g3]
  linarith [hq.hsum]

/-- The record 11: entries 341 (combination), 387, 433, 479, 525 (the cells). -/
theorem oxRec11 (e0 : Entry0341) (e1 : Entry0387) (e2 : Entry0433) (e3 : Entry0479) (e4 : Entry0525)
    {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ} (hq : Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3)
    (yl : ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) ≤ y1) (yh : y1 ≤ ((2 : ℝ) * (1.3254 : ℝ)))
    (u0 : ((2 : ℝ) * (1.26 : ℝ)) ≤ c0) (v0 : c0 ≤ ((2 : ℝ) * (1.3254 : ℝ)))
    (u1 : (2 : ℝ) ≤ c1) (v1 : c1 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)))
    (u2 : (2 : ℝ) ≤ c2) (v2 : c2 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)))
    (u3 : (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) ≤ c3) (v3 : c3 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3 := by
  have bY : (((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) * ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ ((((2 : ℝ) * (1.3254 : ℝ)) * (2 : ℝ)) * (1.3254 : ℝ)) := ⟨xlo_dy (by norm_num [hminus]) yl, xhi_hp hq.ny1 yh⟩
  have bc0 : ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) ≤ c0 ^ 2 ∧ c0 ^ 2 ≤ ((((2 : ℝ) * (1.3254 : ℝ)) * (2 : ℝ)) * (1.3254 : ℝ)) :=
    ⟨xlo_252 u0, xhi_hp hq.nc0 v0⟩
  have bc1 : (4 : ℝ) ≤ c1 ^ 2 ∧ c1 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u1, xhi_dy hq.nc1 v1⟩
  have bc2 : (4 : ℝ) ≤ c2 ^ 2 ∧ c2 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u2, xhi_dy hq.nc2 v2⟩
  have bc3 : ((((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) ≤ c3 ^ 2 ∧ c3 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_dy (by norm_num [hminus]) u3, xhi_dy hq.nc3 v3⟩
  have I0 := e1 (y1 ^ 2) (a0 ^ 2) (a1 ^ 2) (c0 ^ 2) (b1 ^ 2) (b0 ^ 2) bY hq.sa0 hq.sa1 bc0 hq.sb1 hq.sb0
  have C0 := oxB_HH (P := (-(0.128506 : ℝ))) (Q := (-(0.290371 : ℝ))) (R2 := (-(0.003287 : ℝ))) (R3 := (-(0.003287 : ℝ))) (R5 := (-(0.003287 : ℝ))) (R6 := (-(0.003287 : ℝ))) (S := (1.026581 : ℝ))
    hq.ny1 hq.na0 hq.na1 hq.nc0 hq.nb1 hq.nb0 (le_trans (by norm_num) yl) u0
    hq.ta0 hq.ta1 hq.tb1 hq.tb0 I0
  have I1 := e2 (y1 ^ 2) (a1 ^ 2) (a2 ^ 2) (c1 ^ 2) (b2 ^ 2) (b1 ^ 2) bY hq.sa1 hq.sa2 bc1 hq.sb2 hq.sb1
  have C1 := oxQ_H (P := (-(0.128506 : ℝ))) (Q := (0.070878 : ℝ)) (R2 := (0.003287 : ℝ)) (R3 := (0.003287 : ℝ)) (R5 := (0.003287 : ℝ)) (R6 := (0.003287 : ℝ)) (S := (-(0.033394 : ℝ)))
    hq.ny1 hq.na1 hq.na2 hq.nc1 hq.nb2 hq.nb1 (le_trans (by norm_num) yl) hq.tc1
    hq.ta1 hq.ta2 hq.tb2 hq.tb1 I1
  have I2 := e3 (y1 ^ 2) (a2 ^ 2) (a3 ^ 2) (c2 ^ 2) (b3 ^ 2) (b2 ^ 2) bY hq.sa2 hq.sa3 bc2 hq.sb3 hq.sb2
  have C2 := oxQ_H (P := (-(0.128506 : ℝ))) (Q := (0.097658 : ℝ)) (R2 := (-(0.003287 : ℝ))) (R3 := (-(0.003287 : ℝ))) (R5 := (-(0.003287 : ℝ))) (R6 := (-(0.003287 : ℝ))) (S := (-(0.050047 : ℝ)))
    hq.ny1 hq.na2 hq.na3 hq.nc2 hq.nb3 hq.nb2 (le_trans (by norm_num) yl) hq.tc2
    hq.ta2 hq.ta3 hq.tb3 hq.tb2 I2
  have I3 := e4 (y1 ^ 2) (a3 ^ 2) (a0 ^ 2) (c3 ^ 2) (b0 ^ 2) (b3 ^ 2) bY hq.sa3 hq.sa0 bc3 hq.sb0 hq.sb3
  have C3 := oxQ_H (P := (-(0.128506 : ℝ))) (Q := (0.121835 : ℝ)) (R2 := (0.003287 : ℝ)) (R3 := (0.003287 : ℝ)) (R5 := (0.003287 : ℝ)) (R6 := (0.003287 : ℝ)) (S := (-(0.13571 : ℝ)))
    hq.ny1 hq.na3 hq.na0 hq.nc3 hq.nb0 hq.nb3 (le_trans (by norm_num) yl) hq.tc3
    hq.ta3 hq.ta0 hq.tb0 hq.tb3 I3
  have C := e0 y1 ((a1 + b1) / 2) ((a2 + b2) / 2) ((a3 + b3) / 2) ((a0 + b0) / 2) 1 ⟨yl, yh⟩ hq.z1 hq.z2 hq.z3
    hq.z0 ⟨le_refl _, le_refl _⟩
  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5] at C
  rw [hq.g0, hq.g1, hq.g2, hq.g3]
  linarith [hq.hsum]

end Cells

end Kepler
