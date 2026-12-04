import Kepler.Analytic.Cells.OpenQ13R2

/-!
# (Q13): the records 35 to 45 of `OXLZLEZ 6346351218 i n`

Written by `gen/gen_q13.py`. On the box of a record (the spine `y₁`, the edge `c₀` of the `β`-cell opposite the
spine and the edges `c₁, c₂, c₃` of the quarters opposite the spine), the four cell entries give
`gⱼ > -(p αⱼ + qⱼ y₁ + rⱼ σⱼ + sⱼ)` and the combination entry, at `z = (a + b)/2` for the four leaves, gives
`2π p + Σ qⱼ y₁ + Σ rⱼ σⱼ + Σ sⱼ < 0`; with `Σ αⱼ = 2π`, `Σ gⱼ > 0`.
-/

namespace Kepler

open scoped Real

namespace Cells

open Ineq Kepler.Nonlinear

/-- The record 35: entries 367 (combination), 413, 459, 505, 551 (the cells). -/
theorem oxRec35 (e0 : Entry0367) (e1 : Entry0413) (e2 : Entry0459) (e3 : Entry0505) (e4 : Entry0551)
    {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ} (hq : Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3)
    (yl : ((2 : ℝ) * (1.26 : ℝ)) ≤ y1) (yh : y1 ≤ ((2 : ℝ) * (1.3254 : ℝ)))
    (u0 : ((2 : ℝ) * hminus) ≤ c0) (v0 : c0 ≤ ((2 : ℝ) * (1.26 : ℝ)))
    (u1 : (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) ≤ c1) (v1 : c1 ≤ ((2 : ℝ) * hminus))
    (u2 : (2 : ℝ) ≤ c2) (v2 : c2 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)))
    (u3 : (2 : ℝ) ≤ c3) (v3 : c3 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3 := by
  have bY : ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ ((((2 : ℝ) * (1.3254 : ℝ)) * (2 : ℝ)) * (1.3254 : ℝ)) := ⟨xlo_252 yl, xhi_hp hq.ny1 yh⟩
  have bc0 : ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) ≤ c0 ^ 2 ∧ c0 ^ 2 ≤ ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) :=
    ⟨xlo_hm u0, xhi_252 hq.nc0 v0⟩
  have bc1 : ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) ≤ c1 ^ 2 ∧ c1 ^ 2 ≤ ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) :=
    ⟨xlo_dy (by norm_num [hminus]) u1, xhi_hm hq.nc1 v1⟩
  have bc2 : (4 : ℝ) ≤ c2 ^ 2 ∧ c2 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u2, xhi_dy hq.nc2 v2⟩
  have bc3 : (4 : ℝ) ≤ c3 ^ 2 ∧ c3 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u3, xhi_dy hq.nc3 v3⟩
  have I0 := e1 (y1 ^ 2) (a0 ^ 2) (a1 ^ 2) (c0 ^ 2) (b1 ^ 2) (b0 ^ 2) bY hq.sa0 hq.sa1 bc0 hq.sb1 hq.sb0
  have C0 := oxB_HL (P := (-(0.065103 : ℝ))) (Q := (0.052337 : ℝ)) (R2 := (-(0.02292 : ℝ))) (R3 := (-(0.02292 : ℝ))) (R5 := (-(0.02292 : ℝ))) (R6 := (-(0.02292 : ℝ))) (S := (0.175391 : ℝ))
    hq.ny1 hq.na0 hq.na1 hq.nc0 hq.nb1 hq.nb0 yl v0
    hq.ta0 hq.ta1 hq.tb1 hq.tb0 I0
  have I1 := e2 (y1 ^ 2) (a1 ^ 2) (a2 ^ 2) (c1 ^ 2) (b2 ^ 2) (b1 ^ 2) bY hq.sa1 hq.sa2 bc1 hq.sb2 hq.sb1
  have C1 := oxQ_H (P := (-(0.065103 : ℝ))) (Q := (0.11227 : ℝ)) (R2 := (0.02292 : ℝ)) (R3 := (0.02292 : ℝ)) (R5 := (0.02292 : ℝ)) (R6 := (0.02292 : ℝ)) (S := (-(0.346743 : ℝ)))
    hq.ny1 hq.na1 hq.na2 hq.nc1 hq.nb2 hq.nb1 yl hq.tc1
    hq.ta1 hq.ta2 hq.tb2 hq.tb1 I1
  have I2 := e3 (y1 ^ 2) (a2 ^ 2) (a3 ^ 2) (c2 ^ 2) (b3 ^ 2) (b2 ^ 2) bY hq.sa2 hq.sa3 bc2 hq.sb3 hq.sb2
  have C2 := oxQ_H (P := (-(0.065103 : ℝ))) (Q := (-(0.23854 : ℝ))) (R2 := (-(0.02292 : ℝ))) (R3 := (-(0.02292 : ℝ))) (R5 := (-(0.02292 : ℝ))) (R6 := (-(0.02292 : ℝ))) (S := (0.867278 : ℝ))
    hq.ny1 hq.na2 hq.na3 hq.nc2 hq.nb3 hq.nb2 yl hq.tc2
    hq.ta2 hq.ta3 hq.tb3 hq.tb2 I2
  have I3 := e4 (y1 ^ 2) (a3 ^ 2) (a0 ^ 2) (c3 ^ 2) (b0 ^ 2) (b3 ^ 2) bY hq.sa3 hq.sa0 bc3 hq.sb0 hq.sb3
  have C3 := oxQ_H (P := (-(0.065103 : ℝ))) (Q := (0.073933 : ℝ)) (R2 := (0.02292 : ℝ)) (R3 := (0.02292 : ℝ)) (R5 := (0.02292 : ℝ)) (R6 := (0.02292 : ℝ)) (S := (-(0.286871 : ℝ)))
    hq.ny1 hq.na3 hq.na0 hq.nc3 hq.nb0 hq.nb3 yl hq.tc3
    hq.ta3 hq.ta0 hq.tb0 hq.tb3 I3
  have C := e0 y1 ((a1 + b1) / 2) ((a2 + b2) / 2) ((a3 + b3) / 2) ((a0 + b0) / 2) 1 ⟨yl, yh⟩ hq.z1 hq.z2 hq.z3
    hq.z0 ⟨le_refl _, le_refl _⟩
  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5] at C
  rw [hq.g0, hq.g1, hq.g2, hq.g3]
  linarith [hq.hsum]

/-- The record 36: entries 368 (combination), 414, 460, 506, 552 (the cells). -/
theorem oxRec36 (e0 : Entry0368) (e1 : Entry0414) (e2 : Entry0460) (e3 : Entry0506) (e4 : Entry0552)
    {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ} (hq : Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3)
    (yl : ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) ≤ y1) (yh : y1 ≤ ((2 : ℝ) * (1.3254 : ℝ)))
    (u0 : ((2 : ℝ) * hminus) ≤ c0) (v0 : c0 ≤ ((2 : ℝ) * (1.26 : ℝ)))
    (u1 : (2 : ℝ) ≤ c1) (v1 : c1 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)))
    (u2 : (2 : ℝ) ≤ c2) (v2 : c2 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)))
    (u3 : (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) ≤ c3) (v3 : c3 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3 := by
  have bY : (((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) * ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ ((((2 : ℝ) * (1.3254 : ℝ)) * (2 : ℝ)) * (1.3254 : ℝ)) := ⟨xlo_dy (by norm_num [hminus]) yl, xhi_hp hq.ny1 yh⟩
  have bc0 : ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) ≤ c0 ^ 2 ∧ c0 ^ 2 ≤ ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) :=
    ⟨xlo_hm u0, xhi_252 hq.nc0 v0⟩
  have bc1 : (4 : ℝ) ≤ c1 ^ 2 ∧ c1 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u1, xhi_dy hq.nc1 v1⟩
  have bc2 : (4 : ℝ) ≤ c2 ^ 2 ∧ c2 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u2, xhi_dy hq.nc2 v2⟩
  have bc3 : ((((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) ≤ c3 ^ 2 ∧ c3 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_dy (by norm_num [hminus]) u3, xhi_dy hq.nc3 v3⟩
  have I0 := e1 (y1 ^ 2) (a0 ^ 2) (a1 ^ 2) (c0 ^ 2) (b1 ^ 2) (b0 ^ 2) bY hq.sa0 hq.sa1 bc0 hq.sb1 hq.sb0
  have C0 := oxB_HL (P := (-(0.062681 : ℝ))) (Q := (0.026929 : ℝ)) (R2 := (-(0.023742 : ℝ))) (R3 := (-(0.023742 : ℝ))) (R5 := (-(0.023742 : ℝ))) (R6 := (-(0.023742 : ℝ))) (S := (0.242815 : ℝ))
    hq.ny1 hq.na0 hq.na1 hq.nc0 hq.nb1 hq.nb0 (le_trans (by norm_num) yl) v0
    hq.ta0 hq.ta1 hq.tb1 hq.tb0 I0
  have I1 := e2 (y1 ^ 2) (a1 ^ 2) (a2 ^ 2) (c1 ^ 2) (b2 ^ 2) (b1 ^ 2) bY hq.sa1 hq.sa2 bc1 hq.sb2 hq.sb1
  have C1 := oxQ_H (P := (-(0.062681 : ℝ))) (Q := (0.06441 : ℝ)) (R2 := (0.023742 : ℝ)) (R3 := (0.023742 : ℝ)) (R5 := (0.023742 : ℝ)) (R6 := (0.023742 : ℝ)) (S := (-(0.273568 : ℝ)))
    hq.ny1 hq.na1 hq.na2 hq.nc1 hq.nb2 hq.nb1 (le_trans (by norm_num) yl) hq.tc1
    hq.ta1 hq.ta2 hq.tb2 hq.tb1 I1
  have I2 := e3 (y1 ^ 2) (a2 ^ 2) (a3 ^ 2) (c2 ^ 2) (b3 ^ 2) (b2 ^ 2) bY hq.sa2 hq.sa3 bc2 hq.sb3 hq.sb2
  have C2 := oxQ_H (P := (-(0.062681 : ℝ))) (Q := (-(0.176245 : ℝ))) (R2 := (-(0.023742 : ℝ))) (R3 := (-(0.023742 : ℝ))) (R5 := (-(0.023742 : ℝ))) (R6 := (-(0.023742 : ℝ))) (S := (0.72849 : ℝ))
    hq.ny1 hq.na2 hq.na3 hq.nc2 hq.nb3 hq.nb2 (le_trans (by norm_num) yl) hq.tc2
    hq.ta2 hq.ta3 hq.tb3 hq.tb2 I2
  have I3 := e4 (y1 ^ 2) (a3 ^ 2) (a0 ^ 2) (c3 ^ 2) (b0 ^ 2) (b3 ^ 2) bY hq.sa3 hq.sa0 bc3 hq.sb0 hq.sb3
  have C3 := oxQ_H (P := (-(0.062681 : ℝ))) (Q := (0.084906 : ℝ)) (R2 := (0.023742 : ℝ)) (R3 := (0.023742 : ℝ)) (R5 := (0.023742 : ℝ)) (R6 := (0.023742 : ℝ)) (S := (-(0.3039 : ℝ)))
    hq.ny1 hq.na3 hq.na0 hq.nc3 hq.nb0 hq.nb3 (le_trans (by norm_num) yl) hq.tc3
    hq.ta3 hq.ta0 hq.tb0 hq.tb3 I3
  have C := e0 y1 ((a1 + b1) / 2) ((a2 + b2) / 2) ((a3 + b3) / 2) ((a0 + b0) / 2) 1 ⟨yl, yh⟩ hq.z1 hq.z2 hq.z3
    hq.z0 ⟨le_refl _, le_refl _⟩
  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5] at C
  rw [hq.g0, hq.g1, hq.g2, hq.g3]
  linarith [hq.hsum]

/-- The record 37: entries 369 (combination), 415, 461, 507, 553 (the cells). -/
theorem oxRec37 (e0 : Entry0369) (e1 : Entry0415) (e2 : Entry0461) (e3 : Entry0507) (e4 : Entry0553)
    {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ} (hq : Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3)
    (yl : ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) ≤ y1) (yh : y1 ≤ ((2 : ℝ) * (1.3254 : ℝ)))
    (u0 : ((2 : ℝ) * hminus) ≤ c0) (v0 : c0 ≤ ((2 : ℝ) * (1.26 : ℝ)))
    (u1 : (2 : ℝ) ≤ c1) (v1 : c1 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)))
    (u2 : (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) ≤ c2) (v2 : c2 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)))
    (u3 : (2 : ℝ) ≤ c3) (v3 : c3 ≤ (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) :
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3 := by
  have bY : (((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) * ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ ((((2 : ℝ) * (1.3254 : ℝ)) * (2 : ℝ)) * (1.3254 : ℝ)) := ⟨xlo_dy (by norm_num [hminus]) yl, xhi_hp hq.ny1 yh⟩
  have bc0 : ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) ≤ c0 ^ 2 ∧ c0 ^ 2 ≤ ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) :=
    ⟨xlo_hm u0, xhi_252 hq.nc0 v0⟩
  have bc1 : (4 : ℝ) ≤ c1 ^ 2 ∧ c1 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u1, xhi_dy hq.nc1 v1⟩
  have bc2 : ((((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) ≤ c2 ^ 2 ∧ c2 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_dy (by norm_num [hminus]) u2, xhi_dy hq.nc2 v2⟩
  have bc3 : (4 : ℝ) ≤ c3 ^ 2 ∧ c3 ^ 2 ≤ ((((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) :=
    ⟨xlo_2 u3, xhi_dy hq.nc3 v3⟩
  have I0 := e1 (y1 ^ 2) (a0 ^ 2) (a1 ^ 2) (c0 ^ 2) (b1 ^ 2) (b0 ^ 2) bY hq.sa0 hq.sa1 bc0 hq.sb1 hq.sb0
  have C0 := oxB_HL (P := (-(0.062681 : ℝ))) (Q := (0.026929 : ℝ)) (R2 := (-(0.023742 : ℝ))) (R3 := (-(0.023742 : ℝ))) (R5 := (-(0.023742 : ℝ))) (R6 := (-(0.023742 : ℝ))) (S := (0.242815 : ℝ))
    hq.ny1 hq.na0 hq.na1 hq.nc0 hq.nb1 hq.nb0 (le_trans (by norm_num) yl) v0
    hq.ta0 hq.ta1 hq.tb1 hq.tb0 I0
  have I1 := e2 (y1 ^ 2) (a1 ^ 2) (a2 ^ 2) (c1 ^ 2) (b2 ^ 2) (b1 ^ 2) bY hq.sa1 hq.sa2 bc1 hq.sb2 hq.sb1
  have C1 := oxQ_H (P := (-(0.062681 : ℝ))) (Q := (-(0.176245 : ℝ))) (R2 := (0.023742 : ℝ)) (R3 := (0.023742 : ℝ)) (R5 := (0.023742 : ℝ)) (R6 := (0.023742 : ℝ)) (S := (0.348621 : ℝ))
    hq.ny1 hq.na1 hq.na2 hq.nc1 hq.nb2 hq.nb1 (le_trans (by norm_num) yl) hq.tc1
    hq.ta1 hq.ta2 hq.tb2 hq.tb1 I1
  have I2 := e3 (y1 ^ 2) (a2 ^ 2) (a3 ^ 2) (c2 ^ 2) (b3 ^ 2) (b2 ^ 2) bY hq.sa2 hq.sa3 bc2 hq.sb3 hq.sb2
  have C2 := oxQ_H (P := (-(0.062681 : ℝ))) (Q := (0.084906 : ℝ)) (R2 := (-(0.023742 : ℝ))) (R3 := (-(0.023742 : ℝ))) (R5 := (-(0.023742 : ℝ))) (R6 := (-(0.023742 : ℝ))) (S := (0.075969 : ℝ))
    hq.ny1 hq.na2 hq.na3 hq.nc2 hq.nb3 hq.nb2 (le_trans (by norm_num) yl) hq.tc2
    hq.ta2 hq.ta3 hq.tb3 hq.tb2 I2
  have I3 := e4 (y1 ^ 2) (a3 ^ 2) (a0 ^ 2) (c3 ^ 2) (b0 ^ 2) (b3 ^ 2) bY hq.sa3 hq.sa0 bc3 hq.sb0 hq.sb3
  have C3 := oxQ_H (P := (-(0.062681 : ℝ))) (Q := (0.06441 : ℝ)) (R2 := (0.023742 : ℝ)) (R3 := (0.023742 : ℝ)) (R5 := (0.023742 : ℝ)) (R6 := (0.023742 : ℝ)) (S := (-(0.273568 : ℝ)))
    hq.ny1 hq.na3 hq.na0 hq.nc3 hq.nb0 hq.nb3 (le_trans (by norm_num) yl) hq.tc3
    hq.ta3 hq.ta0 hq.tb0 hq.tb3 I3
  have C := e0 y1 ((a1 + b1) / 2) ((a2 + b2) / 2) ((a3 + b3) / 2) ((a0 + b0) / 2) 1 ⟨yl, yh⟩ hq.z1 hq.z2 hq.z3
    hq.z0 ⟨le_refl _, le_refl _⟩
  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5] at C
  rw [hq.g0, hq.g1, hq.g2, hq.g3]
  linarith [hq.hsum]

/-- The record 38: entries 370 (combination), 416, 462, 508, 554 (the cells). -/
theorem oxRec38 (e0 : Entry0370) (e1 : Entry0416) (e2 : Entry0462) (e3 : Entry0508) (e4 : Entry0554)
    {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ} (hq : Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3)
    (yl : ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) ≤ y1) (yh : y1 ≤ ((2 : ℝ) * (1.3254 : ℝ)))
    (u0 : ((2 : ℝ) * hminus) ≤ c0) (v0 : c0 ≤ ((2 : ℝ) * (1.26 : ℝ)))
    (u1 : (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) ≤ c1) (v1 : c1 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)))
    (u2 : (2 : ℝ) ≤ c2) (v2 : c2 ≤ (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)))
    (u3 : (2 : ℝ) ≤ c3) (v3 : c3 ≤ (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) :
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3 := by
  have bY : (((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) * ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ ((((2 : ℝ) * (1.3254 : ℝ)) * (2 : ℝ)) * (1.3254 : ℝ)) := ⟨xlo_dy (by norm_num [hminus]) yl, xhi_hp hq.ny1 yh⟩
  have bc0 : ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) ≤ c0 ^ 2 ∧ c0 ^ 2 ≤ ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) :=
    ⟨xlo_hm u0, xhi_252 hq.nc0 v0⟩
  have bc1 : ((((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) ≤ c1 ^ 2 ∧ c1 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_dy (by norm_num [hminus]) u1, xhi_dy hq.nc1 v1⟩
  have bc2 : (4 : ℝ) ≤ c2 ^ 2 ∧ c2 ^ 2 ≤ ((((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) :=
    ⟨xlo_2 u2, xhi_dy hq.nc2 v2⟩
  have bc3 : (4 : ℝ) ≤ c3 ^ 2 ∧ c3 ^ 2 ≤ ((((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) :=
    ⟨xlo_2 u3, xhi_dy hq.nc3 v3⟩
  have I0 := e1 (y1 ^ 2) (a0 ^ 2) (a1 ^ 2) (c0 ^ 2) (b1 ^ 2) (b0 ^ 2) bY hq.sa0 hq.sa1 bc0 hq.sb1 hq.sb0
  have C0 := oxB_HL (P := (-(0.062681 : ℝ))) (Q := (0.026929 : ℝ)) (R2 := (-(0.023742 : ℝ))) (R3 := (-(0.023742 : ℝ))) (R5 := (-(0.023742 : ℝ))) (R6 := (-(0.023742 : ℝ))) (S := (0.242815 : ℝ))
    hq.ny1 hq.na0 hq.na1 hq.nc0 hq.nb1 hq.nb0 (le_trans (by norm_num) yl) v0
    hq.ta0 hq.ta1 hq.tb1 hq.tb0 I0
  have I1 := e2 (y1 ^ 2) (a1 ^ 2) (a2 ^ 2) (c1 ^ 2) (b2 ^ 2) (b1 ^ 2) bY hq.sa1 hq.sa2 bc1 hq.sb2 hq.sb1
  have C1 := oxQ_H (P := (-(0.062681 : ℝ))) (Q := (0.084906 : ℝ)) (R2 := (0.023742 : ℝ)) (R3 := (0.023742 : ℝ)) (R5 := (0.023742 : ℝ)) (R6 := (0.023742 : ℝ)) (S := (-(0.3039 : ℝ)))
    hq.ny1 hq.na1 hq.na2 hq.nc1 hq.nb2 hq.nb1 (le_trans (by norm_num) yl) hq.tc1
    hq.ta1 hq.ta2 hq.tb2 hq.tb1 I1
  have I2 := e3 (y1 ^ 2) (a2 ^ 2) (a3 ^ 2) (c2 ^ 2) (b3 ^ 2) (b2 ^ 2) bY hq.sa2 hq.sa3 bc2 hq.sb3 hq.sb2
  have C2 := oxQ_H (P := (-(0.062681 : ℝ))) (Q := (-(0.176245 : ℝ))) (R2 := (-(0.023742 : ℝ))) (R3 := (-(0.023742 : ℝ))) (R5 := (-(0.023742 : ℝ))) (R6 := (-(0.023742 : ℝ))) (S := (0.72849 : ℝ))
    hq.ny1 hq.na2 hq.na3 hq.nc2 hq.nb3 hq.nb2 (le_trans (by norm_num) yl) hq.tc2
    hq.ta2 hq.ta3 hq.tb3 hq.tb2 I2
  have I3 := e4 (y1 ^ 2) (a3 ^ 2) (a0 ^ 2) (c3 ^ 2) (b0 ^ 2) (b3 ^ 2) bY hq.sa3 hq.sa0 bc3 hq.sb0 hq.sb3
  have C3 := oxQ_H (P := (-(0.062681 : ℝ))) (Q := (0.06441 : ℝ)) (R2 := (0.023742 : ℝ)) (R3 := (0.023742 : ℝ)) (R5 := (0.023742 : ℝ)) (R6 := (0.023742 : ℝ)) (S := (-(0.273568 : ℝ)))
    hq.ny1 hq.na3 hq.na0 hq.nc3 hq.nb0 hq.nb3 (le_trans (by norm_num) yl) hq.tc3
    hq.ta3 hq.ta0 hq.tb0 hq.tb3 I3
  have C := e0 y1 ((a1 + b1) / 2) ((a2 + b2) / 2) ((a3 + b3) / 2) ((a0 + b0) / 2) 1 ⟨yl, yh⟩ hq.z1 hq.z2 hq.z3
    hq.z0 ⟨le_refl _, le_refl _⟩
  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5] at C
  rw [hq.g0, hq.g1, hq.g2, hq.g3]
  linarith [hq.hsum]

/-- The record 39: entries 371 (combination), 417, 463, 509, 555 (the cells). -/
theorem oxRec39 (e0 : Entry0371) (e1 : Entry0417) (e2 : Entry0463) (e3 : Entry0509) (e4 : Entry0555)
    {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ} (hq : Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3)
    (yl : ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) ≤ y1) (yh : y1 ≤ ((2 : ℝ) * (1.3254 : ℝ)))
    (u0 : ((2 : ℝ) * hminus) ≤ c0) (v0 : c0 ≤ ((2 : ℝ) * (1.26 : ℝ)))
    (u1 : (2 : ℝ) ≤ c1) (v1 : c1 ≤ (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)))
    (u2 : (2 : ℝ) ≤ c2) (v2 : c2 ≤ (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)))
    (u3 : (2 : ℝ) ≤ c3) (v3 : c3 ≤ (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) :
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3 := by
  have bY : (((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) * ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ ((((2 : ℝ) * (1.3254 : ℝ)) * (2 : ℝ)) * (1.3254 : ℝ)) := ⟨xlo_dy (by norm_num [hminus]) yl, xhi_hp hq.ny1 yh⟩
  have bc0 : ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) ≤ c0 ^ 2 ∧ c0 ^ 2 ≤ ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) :=
    ⟨xlo_hm u0, xhi_252 hq.nc0 v0⟩
  have bc1 : (4 : ℝ) ≤ c1 ^ 2 ∧ c1 ^ 2 ≤ ((((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) :=
    ⟨xlo_2 u1, xhi_dy hq.nc1 v1⟩
  have bc2 : (4 : ℝ) ≤ c2 ^ 2 ∧ c2 ^ 2 ≤ ((((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) :=
    ⟨xlo_2 u2, xhi_dy hq.nc2 v2⟩
  have bc3 : (4 : ℝ) ≤ c3 ^ 2 ∧ c3 ^ 2 ≤ ((((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) :=
    ⟨xlo_2 u3, xhi_dy hq.nc3 v3⟩
  have I0 := e1 (y1 ^ 2) (a0 ^ 2) (a1 ^ 2) (c0 ^ 2) (b1 ^ 2) (b0 ^ 2) bY hq.sa0 hq.sa1 bc0 hq.sb1 hq.sb0
  have C0 := oxB_HL (P := (-(0.061714 : ℝ))) (Q := (0.014502 : ℝ)) (R2 := (0.02407 : ℝ)) (R3 := (0.02407 : ℝ)) (R5 := (0.02407 : ℝ)) (R6 := (0.02407 : ℝ)) (S := (-(0.104941 : ℝ)))
    hq.ny1 hq.na0 hq.na1 hq.nc0 hq.nb1 hq.nb0 (le_trans (by norm_num) yl) v0
    hq.ta0 hq.ta1 hq.tb1 hq.tb0 I0
  have I1 := e2 (y1 ^ 2) (a1 ^ 2) (a2 ^ 2) (c1 ^ 2) (b2 ^ 2) (b1 ^ 2) bY hq.sa1 hq.sa2 bc1 hq.sb2 hq.sb1
  have C1 := oxQ_H (P := (-(0.061714 : ℝ))) (Q := (-(0.134266 : ℝ))) (R2 := (-(0.02407 : ℝ))) (R3 := (-(0.02407 : ℝ))) (R5 := (-(0.02407 : ℝ))) (R6 := (-(0.02407 : ℝ))) (S := (0.631477 : ℝ))
    hq.ny1 hq.na1 hq.na2 hq.nc1 hq.nb2 hq.nb1 (le_trans (by norm_num) yl) hq.tc1
    hq.ta1 hq.ta2 hq.tb2 hq.tb1 I1
  have I2 := e3 (y1 ^ 2) (a2 ^ 2) (a3 ^ 2) (c2 ^ 2) (b3 ^ 2) (b2 ^ 2) bY hq.sa2 hq.sa3 bc2 hq.sb3 hq.sb2
  have C2 := oxQ_H (P := (-(0.061714 : ℝ))) (Q := (0.059882 : ℝ)) (R2 := (0.02407 : ℝ)) (R3 := (0.02407 : ℝ)) (R5 := (0.02407 : ℝ)) (R6 := (0.02407 : ℝ)) (S := (-(0.261947 : ℝ)))
    hq.ny1 hq.na2 hq.na3 hq.nc2 hq.nb3 hq.nb2 (le_trans (by norm_num) yl) hq.tc2
    hq.ta2 hq.ta3 hq.tb3 hq.tb2 I2
  have I3 := e4 (y1 ^ 2) (a3 ^ 2) (a0 ^ 2) (c3 ^ 2) (b0 ^ 2) (b3 ^ 2) bY hq.sa3 hq.sa0 bc3 hq.sb0 hq.sb3
  have C3 := oxQ_H (P := (-(0.061714 : ℝ))) (Q := (0.059882 : ℝ)) (R2 := (0.02407 : ℝ)) (R3 := (0.02407 : ℝ)) (R5 := (0.02407 : ℝ)) (R6 := (0.02407 : ℝ)) (S := (-(0.261947 : ℝ)))
    hq.ny1 hq.na3 hq.na0 hq.nc3 hq.nb0 hq.nb3 (le_trans (by norm_num) yl) hq.tc3
    hq.ta3 hq.ta0 hq.tb0 hq.tb3 I3
  have C := e0 y1 ((a1 + b1) / 2) ((a2 + b2) / 2) ((a3 + b3) / 2) ((a0 + b0) / 2) 1 ⟨yl, yh⟩ hq.z1 hq.z2 hq.z3
    hq.z0 ⟨le_refl _, le_refl _⟩
  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5] at C
  rw [hq.g0, hq.g1, hq.g2, hq.g3]
  linarith [hq.hsum]

/-- The record 40: entries 373 (combination), 419, 465, 511, 557 (the cells). -/
theorem oxRec40 (e0 : Entry0373) (e1 : Entry0419) (e2 : Entry0465) (e3 : Entry0511) (e4 : Entry0557)
    {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ} (hq : Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3)
    (yl : ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) ≤ y1) (yh : y1 ≤ ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)))
    (u0 : ((2 : ℝ) * hminus) ≤ c0) (v0 : c0 ≤ ((2 : ℝ) * (1.26 : ℝ)))
    (u1 : (2 : ℝ) ≤ c1) (v1 : c1 ≤ (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)))
    (u2 : (2 : ℝ) ≤ c2) (v2 : c2 ≤ (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)))
    (u3 : (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) ≤ c3) (v3 : c3 ≤ (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) :
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3 := by
  have bY : (((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) * ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ (((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) * ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) := ⟨xlo_dy (by norm_num [hminus]) yl, xhi_dy hq.ny1 yh⟩
  have bc0 : ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) ≤ c0 ^ 2 ∧ c0 ^ 2 ≤ ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) :=
    ⟨xlo_hm u0, xhi_252 hq.nc0 v0⟩
  have bc1 : (4 : ℝ) ≤ c1 ^ 2 ∧ c1 ^ 2 ≤ ((((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) :=
    ⟨xlo_2 u1, xhi_dy hq.nc1 v1⟩
  have bc2 : (4 : ℝ) ≤ c2 ^ 2 ∧ c2 ^ 2 ≤ ((((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) :=
    ⟨xlo_2 u2, xhi_dy hq.nc2 v2⟩
  have bc3 : ((((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ))) ≤ c3 ^ 2 ∧ c3 ^ 2 ≤ ((((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) :=
    ⟨xlo_dy (by norm_num [hminus]) u3, xhi_dy hq.nc3 v3⟩
  have I0 := e1 (y1 ^ 2) (a0 ^ 2) (a1 ^ 2) (c0 ^ 2) (b1 ^ 2) (b0 ^ 2) bY hq.sa0 hq.sa1 bc0 hq.sb1 hq.sb0
  have C0 := oxB_HL (P := (0.0469 : ℝ)) (Q := (-(0.051237 : ℝ))) (R2 := (-(0.060747 : ℝ))) (R3 := (-(0.060747 : ℝ))) (R5 := (-(0.060747 : ℝ))) (R6 := (-(0.060747 : ℝ))) (S := (0.530637 : ℝ))
    hq.ny1 hq.na0 hq.na1 hq.nc0 hq.nb1 hq.nb0 (le_trans (by norm_num) yl) v0
    hq.ta0 hq.ta1 hq.tb1 hq.tb0 I0
  have I1 := e2 (y1 ^ 2) (a1 ^ 2) (a2 ^ 2) (c1 ^ 2) (b2 ^ 2) (b1 ^ 2) bY hq.sa1 hq.sa2 bc1 hq.sb2 hq.sb1
  have C1 := oxQ_H (P := (0.0469 : ℝ)) (Q := (0.014413 : ℝ)) (R2 := (0.060747 : ℝ)) (R3 := (0.060747 : ℝ)) (R5 := (0.060747 : ℝ)) (R6 := (0.060747 : ℝ)) (S := (-(0.594377 : ℝ)))
    hq.ny1 hq.na1 hq.na2 hq.nc1 hq.nb2 hq.nb1 (le_trans (by norm_num) yl) hq.tc1
    hq.ta1 hq.ta2 hq.tb2 hq.tb1 I1
  have I2 := e3 (y1 ^ 2) (a2 ^ 2) (a3 ^ 2) (c2 ^ 2) (b3 ^ 2) (b2 ^ 2) bY hq.sa2 hq.sa3 bc2 hq.sb3 hq.sb2
  have C2 := oxQ_H (P := (0.0469 : ℝ)) (Q := (0.014413 : ℝ)) (R2 := (-(0.060747 : ℝ))) (R3 := (-(0.060747 : ℝ))) (R5 := (-(0.060747 : ℝ))) (R6 := (-(0.060747 : ℝ))) (S := (0.377571 : ℝ))
    hq.ny1 hq.na2 hq.na3 hq.nc2 hq.nb3 hq.nb2 (le_trans (by norm_num) yl) hq.tc2
    hq.ta2 hq.ta3 hq.tb3 hq.tb2 I2
  have I3 := e4 (y1 ^ 2) (a3 ^ 2) (a0 ^ 2) (c3 ^ 2) (b0 ^ 2) (b3 ^ 2) bY hq.sa3 hq.sa0 bc3 hq.sb0 hq.sb3
  have C3 := oxQ_H (P := (0.0469 : ℝ)) (Q := (0.02241 : ℝ)) (R2 := (0.060747 : ℝ)) (R3 := (0.060747 : ℝ)) (R5 := (0.060747 : ℝ)) (R6 := (0.060747 : ℝ)) (S := (-(0.608509 : ℝ)))
    hq.ny1 hq.na3 hq.na0 hq.nc3 hq.nb0 hq.nb3 (le_trans (by norm_num) yl) hq.tc3
    hq.ta3 hq.ta0 hq.tb0 hq.tb3 I3
  have C := e0 y1 ((a1 + b1) / 2) ((a2 + b2) / 2) ((a3 + b3) / 2) ((a0 + b0) / 2) 1 ⟨yl, yh⟩ hq.z1 hq.z2 hq.z3
    hq.z0 ⟨le_refl _, le_refl _⟩
  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5] at C
  rw [hq.g0, hq.g1, hq.g2, hq.g3]
  linarith [hq.hsum]

/-- The record 41: entries 374 (combination), 420, 466, 512, 558 (the cells). -/
theorem oxRec41 (e0 : Entry0374) (e1 : Entry0420) (e2 : Entry0466) (e3 : Entry0512) (e4 : Entry0558)
    {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ} (hq : Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3)
    (yl : ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) ≤ y1) (yh : y1 ≤ ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)))
    (u0 : ((2 : ℝ) * hminus) ≤ c0) (v0 : c0 ≤ ((2 : ℝ) * (1.26 : ℝ)))
    (u1 : (2 : ℝ) ≤ c1) (v1 : c1 ≤ (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)))
    (u2 : (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) ≤ c2) (v2 : c2 ≤ (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)))
    (u3 : (2 : ℝ) ≤ c3) (v3 : c3 ≤ (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ))) :
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3 := by
  have bY : (((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) * ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ (((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) * ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) := ⟨xlo_dy (by norm_num [hminus]) yl, xhi_dy hq.ny1 yh⟩
  have bc0 : ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) ≤ c0 ^ 2 ∧ c0 ^ 2 ≤ ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) :=
    ⟨xlo_hm u0, xhi_252 hq.nc0 v0⟩
  have bc1 : (4 : ℝ) ≤ c1 ^ 2 ∧ c1 ^ 2 ≤ ((((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) :=
    ⟨xlo_2 u1, xhi_dy hq.nc1 v1⟩
  have bc2 : ((((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ))) ≤ c2 ^ 2 ∧ c2 ^ 2 ≤ ((((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) :=
    ⟨xlo_dy (by norm_num [hminus]) u2, xhi_dy hq.nc2 v2⟩
  have bc3 : (4 : ℝ) ≤ c3 ^ 2 ∧ c3 ^ 2 ≤ ((((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ))) :=
    ⟨xlo_2 u3, xhi_dy hq.nc3 v3⟩
  have I0 := e1 (y1 ^ 2) (a0 ^ 2) (a1 ^ 2) (c0 ^ 2) (b1 ^ 2) (b0 ^ 2) bY hq.sa0 hq.sa1 bc0 hq.sb1 hq.sb0
  have C0 := oxB_HL (P := (0.0469 : ℝ)) (Q := (-(0.051237 : ℝ))) (R2 := (0.073427 : ℝ)) (R3 := (0.073427 : ℝ)) (R5 := (0.073427 : ℝ)) (R6 := (0.073427 : ℝ)) (S := (-(0.542756 : ℝ)))
    hq.ny1 hq.na0 hq.na1 hq.nc0 hq.nb1 hq.nb0 (le_trans (by norm_num) yl) v0
    hq.ta0 hq.ta1 hq.tb1 hq.tb0 I0
  have I1 := e2 (y1 ^ 2) (a1 ^ 2) (a2 ^ 2) (c1 ^ 2) (b2 ^ 2) (b1 ^ 2) bY hq.sa1 hq.sa2 bc1 hq.sb2 hq.sb1
  have C1 := oxQ_H (P := (0.0469 : ℝ)) (Q := (0.014413 : ℝ)) (R2 := (-(0.073427 : ℝ))) (R3 := (-(0.073427 : ℝ))) (R5 := (-(0.073427 : ℝ))) (R6 := (-(0.073427 : ℝ))) (S := (0.479016 : ℝ))
    hq.ny1 hq.na1 hq.na2 hq.nc1 hq.nb2 hq.nb1 (le_trans (by norm_num) yl) hq.tc1
    hq.ta1 hq.ta2 hq.tb2 hq.tb1 I1
  have I2 := e3 (y1 ^ 2) (a2 ^ 2) (a3 ^ 2) (c2 ^ 2) (b3 ^ 2) (b2 ^ 2) bY hq.sa2 hq.sa3 bc2 hq.sb3 hq.sb2
  have C2 := oxQ_H (P := (0.0469 : ℝ)) (Q := (0.02241 : ℝ)) (R2 := (0.073427 : ℝ)) (R3 := (0.073427 : ℝ)) (R5 := (0.073427 : ℝ)) (R6 := (0.073427 : ℝ)) (S := (-(0.709954 : ℝ)))
    hq.ny1 hq.na2 hq.na3 hq.nc2 hq.nb3 hq.nb2 (le_trans (by norm_num) yl) hq.tc2
    hq.ta2 hq.ta3 hq.tb3 hq.tb2 I2
  have I3 := e4 (y1 ^ 2) (a3 ^ 2) (a0 ^ 2) (c3 ^ 2) (b0 ^ 2) (b3 ^ 2) bY hq.sa3 hq.sa0 bc3 hq.sb0 hq.sb3
  have C3 := oxQ_H (P := (0.0469 : ℝ)) (Q := (0.014413 : ℝ)) (R2 := (-(0.073427 : ℝ))) (R3 := (-(0.073427 : ℝ))) (R5 := (-(0.073427 : ℝ))) (R6 := (-(0.073427 : ℝ))) (S := (0.479016 : ℝ))
    hq.ny1 hq.na3 hq.na0 hq.nc3 hq.nb0 hq.nb3 (le_trans (by norm_num) yl) hq.tc3
    hq.ta3 hq.ta0 hq.tb0 hq.tb3 I3
  have C := e0 y1 ((a1 + b1) / 2) ((a2 + b2) / 2) ((a3 + b3) / 2) ((a0 + b0) / 2) 1 ⟨yl, yh⟩ hq.z1 hq.z2 hq.z3
    hq.z0 ⟨le_refl _, le_refl _⟩
  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5] at C
  rw [hq.g0, hq.g1, hq.g2, hq.g3]
  linarith [hq.hsum]

/-- The record 42: entries 375 (combination), 421, 467, 513, 559 (the cells). -/
theorem oxRec42 (e0 : Entry0375) (e1 : Entry0421) (e2 : Entry0467) (e3 : Entry0513) (e4 : Entry0559)
    {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ} (hq : Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3)
    (yl : ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) ≤ y1) (yh : y1 ≤ ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)))
    (u0 : ((2 : ℝ) * hminus) ≤ c0) (v0 : c0 ≤ ((2 : ℝ) * (1.26 : ℝ)))
    (u1 : (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) ≤ c1) (v1 : c1 ≤ (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)))
    (u2 : (2 : ℝ) ≤ c2) (v2 : c2 ≤ (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)))
    (u3 : (2 : ℝ) ≤ c3) (v3 : c3 ≤ (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ))) :
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3 := by
  have bY : (((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) * ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ (((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) * ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) := ⟨xlo_dy (by norm_num [hminus]) yl, xhi_dy hq.ny1 yh⟩
  have bc0 : ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) ≤ c0 ^ 2 ∧ c0 ^ 2 ≤ ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) :=
    ⟨xlo_hm u0, xhi_252 hq.nc0 v0⟩
  have bc1 : ((((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ))) ≤ c1 ^ 2 ∧ c1 ^ 2 ≤ ((((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) :=
    ⟨xlo_dy (by norm_num [hminus]) u1, xhi_dy hq.nc1 v1⟩
  have bc2 : (4 : ℝ) ≤ c2 ^ 2 ∧ c2 ^ 2 ≤ ((((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ))) :=
    ⟨xlo_2 u2, xhi_dy hq.nc2 v2⟩
  have bc3 : (4 : ℝ) ≤ c3 ^ 2 ∧ c3 ^ 2 ≤ ((((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ))) :=
    ⟨xlo_2 u3, xhi_dy hq.nc3 v3⟩
  have I0 := e1 (y1 ^ 2) (a0 ^ 2) (a1 ^ 2) (c0 ^ 2) (b1 ^ 2) (b0 ^ 2) bY hq.sa0 hq.sa1 bc0 hq.sb1 hq.sb0
  have C0 := oxB_HL (P := (0.0469 : ℝ)) (Q := (-(0.051237 : ℝ))) (R2 := (0.060747 : ℝ)) (R3 := (0.060747 : ℝ)) (R5 := (0.060747 : ℝ)) (R6 := (0.060747 : ℝ)) (S := (-(0.44131200000000004 : ℝ)))
    hq.ny1 hq.na0 hq.na1 hq.nc0 hq.nb1 hq.nb0 (le_trans (by norm_num) yl) v0
    hq.ta0 hq.ta1 hq.tb1 hq.tb0 I0
  have I1 := e2 (y1 ^ 2) (a1 ^ 2) (a2 ^ 2) (c1 ^ 2) (b2 ^ 2) (b1 ^ 2) bY hq.sa1 hq.sa2 bc1 hq.sb2 hq.sb1
  have C1 := oxQ_H (P := (0.0469 : ℝ)) (Q := (0.02241 : ℝ)) (R2 := (-(0.060747 : ℝ))) (R3 := (-(0.060747 : ℝ))) (R5 := (-(0.060747 : ℝ))) (R6 := (-(0.060747 : ℝ))) (S := (0.36344 : ℝ))
    hq.ny1 hq.na1 hq.na2 hq.nc1 hq.nb2 hq.nb1 (le_trans (by norm_num) yl) hq.tc1
    hq.ta1 hq.ta2 hq.tb2 hq.tb1 I1
  have I2 := e3 (y1 ^ 2) (a2 ^ 2) (a3 ^ 2) (c2 ^ 2) (b3 ^ 2) (b2 ^ 2) bY hq.sa2 hq.sa3 bc2 hq.sb3 hq.sb2
  have C2 := oxQ_H (P := (0.0469 : ℝ)) (Q := (0.014413 : ℝ)) (R2 := (0.060747 : ℝ)) (R3 := (0.060747 : ℝ)) (R5 := (0.060747 : ℝ)) (R6 := (0.060747 : ℝ)) (S := (-(0.594377 : ℝ)))
    hq.ny1 hq.na2 hq.na3 hq.nc2 hq.nb3 hq.nb2 (le_trans (by norm_num) yl) hq.tc2
    hq.ta2 hq.ta3 hq.tb3 hq.tb2 I2
  have I3 := e4 (y1 ^ 2) (a3 ^ 2) (a0 ^ 2) (c3 ^ 2) (b0 ^ 2) (b3 ^ 2) bY hq.sa3 hq.sa0 bc3 hq.sb0 hq.sb3
  have C3 := oxQ_H (P := (0.0469 : ℝ)) (Q := (0.014413 : ℝ)) (R2 := (-(0.060747 : ℝ))) (R3 := (-(0.060747 : ℝ))) (R5 := (-(0.060747 : ℝ))) (R6 := (-(0.060747 : ℝ))) (S := (0.377571 : ℝ))
    hq.ny1 hq.na3 hq.na0 hq.nc3 hq.nb0 hq.nb3 (le_trans (by norm_num) yl) hq.tc3
    hq.ta3 hq.ta0 hq.tb0 hq.tb3 I3
  have C := e0 y1 ((a1 + b1) / 2) ((a2 + b2) / 2) ((a3 + b3) / 2) ((a0 + b0) / 2) 1 ⟨yl, yh⟩ hq.z1 hq.z2 hq.z3
    hq.z0 ⟨le_refl _, le_refl _⟩
  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5] at C
  rw [hq.g0, hq.g1, hq.g2, hq.g3]
  linarith [hq.hsum]

/-- The record 43: entries 376 (combination), 422, 468, 514, 560 (the cells). -/
theorem oxRec43 (e0 : Entry0376) (e1 : Entry0422) (e2 : Entry0468) (e3 : Entry0514) (e4 : Entry0560)
    {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ} (hq : Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3)
    (yl : ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) ≤ y1) (yh : y1 ≤ ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)))
    (u0 : ((2 : ℝ) * hminus) ≤ c0) (v0 : c0 ≤ ((2 : ℝ) * (1.26 : ℝ)))
    (u1 : (2 : ℝ) ≤ c1) (v1 : c1 ≤ (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)))
    (u2 : (2 : ℝ) ≤ c2) (v2 : c2 ≤ (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)))
    (u3 : (2 : ℝ) ≤ c3) (v3 : c3 ≤ (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ))) :
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3 := by
  have bY : (((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) * ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) / (2 : ℝ))) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ (((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) * ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) := ⟨xlo_dy (by norm_num [hminus]) yl, xhi_dy hq.ny1 yh⟩
  have bc0 : ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) ≤ c0 ^ 2 ∧ c0 ^ 2 ≤ ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) :=
    ⟨xlo_hm u0, xhi_252 hq.nc0 v0⟩
  have bc1 : (4 : ℝ) ≤ c1 ^ 2 ∧ c1 ^ 2 ≤ ((((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ))) :=
    ⟨xlo_2 u1, xhi_dy hq.nc1 v1⟩
  have bc2 : (4 : ℝ) ≤ c2 ^ 2 ∧ c2 ^ 2 ≤ ((((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ))) :=
    ⟨xlo_2 u2, xhi_dy hq.nc2 v2⟩
  have bc3 : (4 : ℝ) ≤ c3 ^ 2 ∧ c3 ^ 2 ≤ ((((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ))) :=
    ⟨xlo_2 u3, xhi_dy hq.nc3 v3⟩
  have I0 := e1 (y1 ^ 2) (a0 ^ 2) (a1 ^ 2) (c0 ^ 2) (b1 ^ 2) (b0 ^ 2) bY hq.sa0 hq.sa1 bc0 hq.sb1 hq.sb0
  have C0 := oxB_HL (P := (0.036939 : ℝ)) (Q := (-(0.050064 : ℝ))) (R2 := (-(0.057593 : ℝ))) (R3 := (-(0.057593 : ℝ))) (R5 := (-(0.057593 : ℝ))) (R6 := (-(0.057593 : ℝ))) (S := (0.523604 : ℝ))
    hq.ny1 hq.na0 hq.na1 hq.nc0 hq.nb1 hq.nb0 (le_trans (by norm_num) yl) v0
    hq.ta0 hq.ta1 hq.tb1 hq.tb0 I0
  have I1 := e2 (y1 ^ 2) (a1 ^ 2) (a2 ^ 2) (c1 ^ 2) (b2 ^ 2) (b1 ^ 2) bY hq.sa1 hq.sa2 bc1 hq.sb2 hq.sb1
  have C1 := oxQ_H (P := (0.036939 : ℝ)) (Q := (0.016688 : ℝ)) (R2 := (0.057593 : ℝ)) (R3 := (0.057593 : ℝ)) (R5 := (0.057593 : ℝ)) (R6 := (0.057593 : ℝ)) (S := (-(0.559062 : ℝ)))
    hq.ny1 hq.na1 hq.na2 hq.nc1 hq.nb2 hq.nb1 (le_trans (by norm_num) yl) hq.tc1
    hq.ta1 hq.ta2 hq.tb2 hq.tb1 I1
  have I2 := e3 (y1 ^ 2) (a2 ^ 2) (a3 ^ 2) (c2 ^ 2) (b3 ^ 2) (b2 ^ 2) bY hq.sa2 hq.sa3 bc2 hq.sb3 hq.sb2
  have C2 := oxQ_H (P := (0.036939 : ℝ)) (Q := (0.016688 : ℝ)) (R2 := (-(0.057593 : ℝ))) (R3 := (-(0.057593 : ℝ))) (R5 := (-(0.057593 : ℝ))) (R6 := (-(0.057593 : ℝ))) (S := (0.362427 : ℝ))
    hq.ny1 hq.na2 hq.na3 hq.nc2 hq.nb3 hq.nb2 (le_trans (by norm_num) yl) hq.tc2
    hq.ta2 hq.ta3 hq.tb3 hq.tb2 I2
  have I3 := e4 (y1 ^ 2) (a3 ^ 2) (a0 ^ 2) (c3 ^ 2) (b0 ^ 2) (b3 ^ 2) bY hq.sa3 hq.sa0 bc3 hq.sb0 hq.sb3
  have C3 := oxQ_H (P := (0.036939 : ℝ)) (Q := (0.016688 : ℝ)) (R2 := (0.057593 : ℝ)) (R3 := (0.057593 : ℝ)) (R5 := (0.057593 : ℝ)) (R6 := (0.057593 : ℝ)) (S := (-(0.559062 : ℝ)))
    hq.ny1 hq.na3 hq.na0 hq.nc3 hq.nb0 hq.nb3 (le_trans (by norm_num) yl) hq.tc3
    hq.ta3 hq.ta0 hq.tb0 hq.tb3 I3
  have C := e0 y1 ((a1 + b1) / 2) ((a2 + b2) / 2) ((a3 + b3) / 2) ((a0 + b0) / 2) 1 ⟨yl, yh⟩ hq.z1 hq.z2 hq.z3
    hq.z0 ⟨le_refl _, le_refl _⟩
  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5] at C
  rw [hq.g0, hq.g1, hq.g2, hq.g3]
  linarith [hq.hsum]

/-- The record 44: entries 377 (combination), 423, 469, 515, 561 (the cells). -/
theorem oxRec44 (e0 : Entry0377) (e1 : Entry0423) (e2 : Entry0469) (e3 : Entry0515) (e4 : Entry0561)
    {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ} (hq : Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3)
    (yl : ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) ≤ y1) (yh : y1 ≤ ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) / (2 : ℝ)))
    (u0 : ((2 : ℝ) * hminus) ≤ c0) (v0 : c0 ≤ ((2 : ℝ) * (1.26 : ℝ)))
    (u1 : (2 : ℝ) ≤ c1) (v1 : c1 ≤ (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)))
    (u2 : (2 : ℝ) ≤ c2) (v2 : c2 ≤ (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)))
    (u3 : (2 : ℝ) ≤ c3) (v3 : c3 ≤ (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ))) :
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3 := by
  have bY : (((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) * ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ (((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) * ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) / (2 : ℝ))) := ⟨xlo_dy (by norm_num [hminus]) yl, xhi_dy hq.ny1 yh⟩
  have bc0 : ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) ≤ c0 ^ 2 ∧ c0 ^ 2 ≤ ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) :=
    ⟨xlo_hm u0, xhi_252 hq.nc0 v0⟩
  have bc1 : (4 : ℝ) ≤ c1 ^ 2 ∧ c1 ^ 2 ≤ ((((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ))) :=
    ⟨xlo_2 u1, xhi_dy hq.nc1 v1⟩
  have bc2 : (4 : ℝ) ≤ c2 ^ 2 ∧ c2 ^ 2 ≤ ((((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ))) :=
    ⟨xlo_2 u2, xhi_dy hq.nc2 v2⟩
  have bc3 : (4 : ℝ) ≤ c3 ^ 2 ∧ c3 ^ 2 ≤ ((((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) * (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ))) :=
    ⟨xlo_2 u3, xhi_dy hq.nc3 v3⟩
  have I0 := e1 (y1 ^ 2) (a0 ^ 2) (a1 ^ 2) (c0 ^ 2) (b1 ^ 2) (b0 ^ 2) bY hq.sa0 hq.sa1 bc0 hq.sb1 hq.sb0
  have C0 := oxB_HL (P := (0.177145 : ℝ)) (Q := (-(0.151334 : ℝ))) (R2 := (0.103308 : ℝ)) (R3 := (0.103308 : ℝ)) (R5 := (0.103308 : ℝ)) (R6 := (0.103308 : ℝ)) (S := (-(0.774954 : ℝ)))
    hq.ny1 hq.na0 hq.na1 hq.nc0 hq.nb1 hq.nb0 (le_trans (by norm_num) yl) v0
    hq.ta0 hq.ta1 hq.tb1 hq.tb0 I0
  have I1 := e2 (y1 ^ 2) (a1 ^ 2) (a2 ^ 2) (c1 ^ 2) (b2 ^ 2) (b1 ^ 2) bY hq.sa1 hq.sa2 bc1 hq.sb2 hq.sb1
  have C1 := oxQ_H (P := (0.177145 : ℝ)) (Q := (-(0.041584 : ℝ))) (R2 := (-(0.103308 : ℝ))) (R3 := (-(0.103308 : ℝ))) (R5 := (-(0.103308 : ℝ))) (R6 := (-(0.103308 : ℝ))) (S := (0.677721 : ℝ))
    hq.ny1 hq.na1 hq.na2 hq.nc1 hq.nb2 hq.nb1 (le_trans (by norm_num) yl) hq.tc1
    hq.ta1 hq.ta2 hq.tb2 hq.tb1 I1
  have I2 := e3 (y1 ^ 2) (a2 ^ 2) (a3 ^ 2) (c2 ^ 2) (b3 ^ 2) (b2 ^ 2) bY hq.sa2 hq.sa3 bc2 hq.sb3 hq.sb2
  have C2 := oxQ_H (P := (0.177145 : ℝ)) (Q := (-(0.00995 : ℝ))) (R2 := (0.103308 : ℝ)) (R3 := (0.103308 : ℝ)) (R5 := (0.103308 : ℝ)) (R6 := (0.103308 : ℝ)) (S := (-(1.057518 : ℝ)))
    hq.ny1 hq.na2 hq.na3 hq.nc2 hq.nb3 hq.nb2 (le_trans (by norm_num) yl) hq.tc2
    hq.ta2 hq.ta3 hq.tb3 hq.tb2 I2
  have I3 := e4 (y1 ^ 2) (a3 ^ 2) (a0 ^ 2) (c3 ^ 2) (b0 ^ 2) (b3 ^ 2) bY hq.sa3 hq.sa0 bc3 hq.sb0 hq.sb3
  have C3 := oxQ_H (P := (0.177145 : ℝ)) (Q := (-(0.041584 : ℝ))) (R2 := (-(0.103308 : ℝ))) (R3 := (-(0.103308 : ℝ))) (R5 := (-(0.103308 : ℝ))) (R6 := (-(0.103308 : ℝ))) (S := (0.677721 : ℝ))
    hq.ny1 hq.na3 hq.na0 hq.nc3 hq.nb0 hq.nb3 (le_trans (by norm_num) yl) hq.tc3
    hq.ta3 hq.ta0 hq.tb0 hq.tb3 I3
  have C := e0 y1 ((a1 + b1) / 2) ((a2 + b2) / 2) ((a3 + b3) / 2) ((a0 + b0) / 2) 1 ⟨yl, yh⟩ hq.z1 hq.z2 hq.z3
    hq.z0 ⟨le_refl _, le_refl _⟩
  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5] at C
  rw [hq.g0, hq.g1, hq.g2, hq.g3]
  linarith [hq.hsum]

/-- The record 45: entries 378 (combination), 424, 470, 516, 562 (the cells). -/
theorem oxRec45 (e0 : Entry0378) (e1 : Entry0424) (e2 : Entry0470) (e3 : Entry0516) (e4 : Entry0562)
    {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ} (hq : Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3)
    (yl : ((2 : ℝ) * (1.26 : ℝ)) ≤ y1) (yh : y1 ≤ ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)))
    (u0 : ((2 : ℝ) * hminus) ≤ c0) (v0 : c0 ≤ ((2 : ℝ) * (1.26 : ℝ)))
    (u1 : (2 : ℝ) ≤ c1) (v1 : c1 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)))
    (u2 : (2 : ℝ) ≤ c2) (v2 : c2 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)))
    (u3 : (2 : ℝ) ≤ c3) (v3 : c3 ≤ (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3 := by
  have bY : ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ (((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) * ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) := ⟨xlo_252 yl, xhi_dy hq.ny1 yh⟩
  have bc0 : ((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus) ≤ c0 ^ 2 ∧ c0 ^ 2 ≤ ((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ)) :=
    ⟨xlo_hm u0, xhi_252 hq.nc0 v0⟩
  have bc1 : (4 : ℝ) ≤ c1 ^ 2 ∧ c1 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u1, xhi_dy hq.nc1 v1⟩
  have bc2 : (4 : ℝ) ≤ c2 ^ 2 ∧ c2 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u2, xhi_dy hq.nc2 v2⟩
  have bc3 : (4 : ℝ) ≤ c3 ^ 2 ∧ c3 ^ 2 ≤ ((((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) * (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) :=
    ⟨xlo_2 u3, xhi_dy hq.nc3 v3⟩
  have I0 := e1 (y1 ^ 2) (a0 ^ 2) (a1 ^ 2) (c0 ^ 2) (b1 ^ 2) (b0 ^ 2) bY hq.sa0 hq.sa1 bc0 hq.sb1 hq.sb0
  have C0 := oxB_HL (P := (0.121189 : ℝ)) (Q := (-(0.06473 : ℝ))) (R2 := (0.084657 : ℝ)) (R3 := (0.084657 : ℝ)) (R5 := (0.084657 : ℝ)) (R6 := (0.084657 : ℝ)) (S := (-(0.741383 : ℝ)))
    hq.ny1 hq.na0 hq.na1 hq.nc0 hq.nb1 hq.nb0 yl v0
    hq.ta0 hq.ta1 hq.tb1 hq.tb0 I0
  have I1 := e2 (y1 ^ 2) (a1 ^ 2) (a2 ^ 2) (c1 ^ 2) (b2 ^ 2) (b1 ^ 2) bY hq.sa1 hq.sa2 bc1 hq.sb2 hq.sb1
  have C1 := oxQ_H (P := (0.121189 : ℝ)) (Q := (0.016252 : ℝ)) (R2 := (-(0.084657 : ℝ))) (R3 := (-(0.084657 : ℝ))) (R5 := (-(0.084657 : ℝ))) (R6 := (-(0.084657 : ℝ))) (S := (0.45858 : ℝ))
    hq.ny1 hq.na1 hq.na2 hq.nc1 hq.nb2 hq.nb1 yl hq.tc1
    hq.ta1 hq.ta2 hq.tb2 hq.tb1 I1
  have I2 := e3 (y1 ^ 2) (a2 ^ 2) (a3 ^ 2) (c2 ^ 2) (b3 ^ 2) (b2 ^ 2) bY hq.sa2 hq.sa3 bc2 hq.sb3 hq.sb2
  have C2 := oxQ_H (P := (0.121189 : ℝ)) (Q := (0.022099 : ℝ)) (R2 := (0.084657 : ℝ)) (R3 := (0.084657 : ℝ)) (R5 := (0.084657 : ℝ)) (R6 := (0.084657 : ℝ)) (S := (-(0.911046 : ℝ)))
    hq.ny1 hq.na2 hq.na3 hq.nc2 hq.nb3 hq.nb2 yl hq.tc2
    hq.ta2 hq.ta3 hq.tb3 hq.tb2 I2
  have I3 := e4 (y1 ^ 2) (a3 ^ 2) (a0 ^ 2) (c3 ^ 2) (b0 ^ 2) (b3 ^ 2) bY hq.sa3 hq.sa0 bc3 hq.sb0 hq.sb3
  have C3 := oxQ_H (P := (0.121189 : ℝ)) (Q := (0.016252 : ℝ)) (R2 := (-(0.084657 : ℝ))) (R3 := (-(0.084657 : ℝ))) (R5 := (-(0.084657 : ℝ))) (R6 := (-(0.084657 : ℝ))) (S := (0.45858 : ℝ))
    hq.ny1 hq.na3 hq.na0 hq.nc3 hq.nb0 hq.nb3 yl hq.tc3
    hq.ta3 hq.ta0 hq.tb0 hq.tb3 I3
  have C := e0 y1 ((a1 + b1) / 2) ((a2 + b2) / 2) ((a3 + b3) / 2) ((a0 + b0) / 2) 1 ⟨yl, yh⟩ hq.z1 hq.z2 hq.z3
    hq.z0 ⟨le_refl _, le_refl _⟩
  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5] at C
  rw [hq.g0, hq.g1, hq.g2, hq.g3]
  linarith [hq.hsum]

end Cells

end Kepler
