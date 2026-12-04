import Kepler.Analytic.Marchal.System
import Kepler.Analytic.Cells.Claims

/-!
# The measures of a tetrahedron in terms of its edge lengths

For a nondegenerate tetrahedron `T = tetra v₀ v₁ v₂ v₃` with the squared edge lengths
`x = (|v₁v₀|², |v₂v₀|², |v₃v₀|², |v₃v₂|², |v₃v₁|², |v₂v₁|²)` (numbered as in Section 2):

* `dih_tetra01`, …, `dih_tetra12`: the dihedral angles of `T` along its six edges are `dihatn_x x`, …,
  `dih6atn_x x` (the edges `v₀v₁`, `v₀v₂`, `v₀v₃`, `v₂v₃`, `v₁v₃`, `v₁v₂`);
* `sol_tetra`: the solid angle at a vertex is the sum of the three dihedral angles there minus `π` (Girard);
* `vol_tetra_eq`: `vol T = vol_x x`; `delta_pos_of`: `Δ(x) > 0`;
* `r4_sq_eq`: the squared circumradius is `rad2_x x`; `eta_eq_r3`: the circumradius of a triangle is `η`.
-/

namespace Kepler.Marchal

open scoped Real RealInnerProductSpace
open MeasureTheory Metric

theorem sx_sub (v0 v1 v2 v3 : R3) : sx (v1 - v0) (v2 - v0) (v3 - v0) =
    ⟨dist v1 v0 ^ 2, dist v2 v0 ^ 2, dist v3 v0 ^ 2, dist v3 v2 ^ 2, dist v3 v1 ^ 2, dist v2 v1 ^ 2⟩ := by
  simp only [sx, dist_eq_norm, sub_sub_sub_cancel_right]

theorem delta_x_eq (v0 v1 v2 v3 : R3) :
    Ineq.delta_x (dist v1 v0 ^ 2) (dist v2 v0 ^ 2) (dist v3 v0 ^ 2) (dist v3 v2 ^ 2) (dist v3 v1 ^ 2)
      (dist v2 v1 ^ 2) = 4 * det3 (v1 - v0) (v2 - v0) (v3 - v0) ^ 2 := by
  have h := delta_eq (v1 - v0) (v2 - v0) (v3 - v0)
  rw [sx_sub] at h
  exact h

theorem delta_pos_of {v0 v1 v2 v3 : R3} (hD : det3 (v1 - v0) (v2 - v0) (v3 - v0) ≠ 0) :
    0 < Ineq.delta_x (dist v1 v0 ^ 2) (dist v2 v0 ^ 2) (dist v3 v0 ^ 2) (dist v3 v2 ^ 2) (dist v3 v1 ^ 2)
      (dist v2 v1 ^ 2) := by
  rw [delta_x_eq]
  have := pow_pos (abs_pos.mpr hD) 2
  rw [sq_abs] at this
  linarith

/-! ## Tetrahedra with permuted vertices -/

theorem tetraP2 (v0 v1 v2 v3 : R3) : tetra v0 v1 v2 v3 = tetra v0 v2 v3 v1 := by
  rw [tetra_swap23 v0 v1 v2 v3, tetra_swap34 v0 v2 v1 v3]

theorem tetraP3 (v0 v1 v2 v3 : R3) : tetra v0 v1 v2 v3 = tetra v0 v3 v1 v2 := by
  rw [tetra_swap34 v0 v1 v2 v3, tetra_swap23 v0 v1 v3 v2]

theorem tetraP4 (v0 v1 v2 v3 : R3) : tetra v0 v1 v2 v3 = tetra v2 v3 v0 v1 := by
  rw [tetra_swap23 v0 v1 v2 v3, tetra_swap12 v0 v2 v1 v3, tetra_swap34 v2 v0 v1 v3, tetra_swap23 v2 v0 v3 v1]

theorem tetraP5 (v0 v1 v2 v3 : R3) : tetra v0 v1 v2 v3 = tetra v3 v1 v0 v2 := by
  rw [tetra_swap12 v0 v1 v2 v3, tetra_swap34 v1 v0 v2 v3, tetra_swap23 v1 v0 v3 v2, tetra_swap12 v1 v3 v0 v2]

theorem tetraP6 (v0 v1 v2 v3 : R3) : tetra v0 v1 v2 v3 = tetra v1 v2 v0 v3 := by
  rw [tetra_swap12 v0 v1 v2 v3, tetra_swap23 v1 v0 v2 v3]

theorem tetraS2 (v0 v1 v2 v3 : R3) : tetra v0 v1 v2 v3 = tetra v2 v0 v1 v3 := by
  rw [tetra_swap23 v0 v1 v2 v3, tetra_swap12 v0 v2 v1 v3]

theorem tetraS3 (v0 v1 v2 v3 : R3) : tetra v0 v1 v2 v3 = tetra v3 v0 v1 v2 := by
  rw [tetra_swap34 v0 v1 v2 v3, tetra_swap23 v0 v1 v3 v2, tetra_swap12 v0 v3 v1 v2]

/-- Affine independence does not depend on the base point and the order. -/
theorem det_ne_of {v0 v1 v2 v3 a b c d : R3} (hD : det3 (v1 - v0) (v2 - v0) (v3 - v0) ≠ 0)
    (h : det3 (b - a) (c - a) (d - a) = det3 (v1 - v0) (v2 - v0) (v3 - v0) ∨
      det3 (b - a) (c - a) (d - a) = -det3 (v1 - v0) (v2 - v0) (v3 - v0)) :
    det3 (b - a) (c - a) (d - a) ≠ 0 := by
  rcases h with h | h <;> rw [h] <;> simpa using hD

/-! ## Dihedral and solid angles -/

theorem dih_tetra_V {v0 v1 v2 v3 : R3} (hD : det3 (v1 - v0) (v2 - v0) (v3 - v0) ≠ 0) :
    dih (tetra v0 v1 v2 v3) v0 v1 = dihV (v1 - v0) (v2 - v0) (v3 - v0) := by
  unfold dih
  rw [tcone_tetra_mid hD, solid_wedgeA _ _ _ hD]
  ring

theorem dih_tetra {v0 v1 v2 v3 : R3} (hD : det3 (v1 - v0) (v2 - v0) (v3 - v0) ≠ 0) :
    dih (tetra v0 v1 v2 v3) v0 v1 = Ineq.dihatn_x (dist v1 v0 ^ 2) (dist v2 v0 ^ 2) (dist v3 v0 ^ 2)
      (dist v3 v2 ^ 2) (dist v3 v1 ^ 2) (dist v2 v1 ^ 2) := by
  have hpos : 0 < (sx (v1 - v0) (v2 - v0) (v3 - v0)).delta := by
    have := delta_pos_of hD
    rw [sx_sub]
    exact this
  rw [dih_tetra_V hD, dihV_eq_dihatn _ _ _ hpos, sx_sub]

theorem dih_tetra01 {v0 v1 v2 v3 : R3} (hD : det3 (v1 - v0) (v2 - v0) (v3 - v0) ≠ 0) :
    dih (tetra v0 v1 v2 v3) v0 v1 = Ineq.dihatn_x (dist v1 v0 ^ 2) (dist v2 v0 ^ 2) (dist v3 v0 ^ 2)
      (dist v3 v2 ^ 2) (dist v3 v1 ^ 2) (dist v2 v1 ^ 2) := dih_tetra hD

theorem dih_tetra02 {v0 v1 v2 v3 : R3} (hD : det3 (v1 - v0) (v2 - v0) (v3 - v0) ≠ 0) :
    dih (tetra v0 v1 v2 v3) v0 v2 = Ineq.dih2atn_x (dist v1 v0 ^ 2) (dist v2 v0 ^ 2) (dist v3 v0 ^ 2)
      (dist v3 v2 ^ 2) (dist v3 v1 ^ 2) (dist v2 v1 ^ 2) := by
  have h : det3 (v2 - v0) (v3 - v0) (v1 - v0) ≠ 0 :=
    det_ne_of hD (Or.inl (by simp only [det3, PiLp.sub_apply]; ring))
  rw [tetraP2, dih_tetra h, Ineq.dih2atn_x, dist_comm v1 v3, dist_comm v1 v2]

theorem dih_tetra03 {v0 v1 v2 v3 : R3} (hD : det3 (v1 - v0) (v2 - v0) (v3 - v0) ≠ 0) :
    dih (tetra v0 v1 v2 v3) v0 v3 = Ineq.dih3atn_x (dist v1 v0 ^ 2) (dist v2 v0 ^ 2) (dist v3 v0 ^ 2)
      (dist v3 v2 ^ 2) (dist v3 v1 ^ 2) (dist v2 v1 ^ 2) := by
  have h : det3 (v3 - v0) (v1 - v0) (v2 - v0) ≠ 0 :=
    det_ne_of hD (Or.inl (by simp only [det3, PiLp.sub_apply]; ring))
  rw [tetraP3, dih_tetra h, Ineq.dih3atn_x, dist_comm v2 v3, dist_comm v1 v3]

theorem dih_tetra23 {v0 v1 v2 v3 : R3} (hD : det3 (v1 - v0) (v2 - v0) (v3 - v0) ≠ 0) :
    dih (tetra v0 v1 v2 v3) v2 v3 = Ineq.dih4atn_x (dist v1 v0 ^ 2) (dist v2 v0 ^ 2) (dist v3 v0 ^ 2)
      (dist v3 v2 ^ 2) (dist v3 v1 ^ 2) (dist v2 v1 ^ 2) := by
  have h : det3 (v3 - v2) (v0 - v2) (v1 - v2) ≠ 0 :=
    det_ne_of hD (Or.inl (by simp only [det3, PiLp.sub_apply]; ring))
  rw [tetraP4, dih_tetra h, Ineq.dih4atn_x, dist_comm v0 v2, dist_comm v1 v2, dist_comm v1 v3, dist_comm v0 v3]

theorem dih_tetra13 {v0 v1 v2 v3 : R3} (hD : det3 (v1 - v0) (v2 - v0) (v3 - v0) ≠ 0) :
    dih (tetra v0 v1 v2 v3) v1 v3 = Ineq.dih5atn_x (dist v1 v0 ^ 2) (dist v2 v0 ^ 2) (dist v3 v0 ^ 2)
      (dist v3 v2 ^ 2) (dist v3 v1 ^ 2) (dist v2 v1 ^ 2) := by
  have h : det3 (v1 - v3) (v0 - v3) (v2 - v3) ≠ 0 :=
    det_ne_of hD (Or.inl (by simp only [det3, PiLp.sub_apply]; ring))
  rw [dih_symm, tetraP5, dih_tetra h, Ineq.dih5atn_x, dist_comm v1 v3, dist_comm v0 v3, dist_comm v2 v3,
    dist_comm v0 v1]

theorem dih_tetra12 {v0 v1 v2 v3 : R3} (hD : det3 (v1 - v0) (v2 - v0) (v3 - v0) ≠ 0) :
    dih (tetra v0 v1 v2 v3) v1 v2 = Ineq.dih6atn_x (dist v1 v0 ^ 2) (dist v2 v0 ^ 2) (dist v3 v0 ^ 2)
      (dist v3 v2 ^ 2) (dist v3 v1 ^ 2) (dist v2 v1 ^ 2) := by
  have h : det3 (v2 - v1) (v0 - v1) (v3 - v1) ≠ 0 :=
    det_ne_of hD (Or.inl (by simp only [det3, PiLp.sub_apply]; ring))
  rw [tetraP6, dih_tetra h, Ineq.dih6atn_x, dist_comm v0 v1, dist_comm v0 v2]

/-- **The solid angle of a tetrahedron at a vertex** is the sum of its dihedral angles there minus `π`. -/
theorem sol_tetra {v0 v1 v2 v3 : R3} (hD : det3 (v1 - v0) (v2 - v0) (v3 - v0) ≠ 0) :
    sol (tetra v0 v1 v2 v3) v0 = dih (tetra v0 v1 v2 v3) v0 v1 + dih (tetra v0 v1 v2 v3) v0 v2 +
      dih (tetra v0 v1 v2 v3) v0 v3 - π := by
  have h2 : det3 (v2 - v0) (v3 - v0) (v1 - v0) ≠ 0 :=
    det_ne_of hD (Or.inl (by simp only [det3, PiLp.sub_apply]; ring))
  have h3 : det3 (v3 - v0) (v1 - v0) (v2 - v0) ≠ 0 :=
    det_ne_of hD (Or.inl (by simp only [det3, PiLp.sub_apply]; ring))
  have e2 : dih (tetra v0 v1 v2 v3) v0 v2 = dihV (v2 - v0) (v3 - v0) (v1 - v0) := by
    rw [tetraP2, dih_tetra_V h2]
  have e3 : dih (tetra v0 v1 v2 v3) v0 v3 = dihV (v3 - v0) (v1 - v0) (v2 - v0) := by
    rw [tetraP3, dih_tetra_V h3]
  unfold sol
  rw [tcone_tetra hD, solid_triCone _ _ _ hD, dih_tetra_V hD, e2, e3]

theorem sol_tetra1 {v0 v1 v2 v3 : R3} (hD : det3 (v1 - v0) (v2 - v0) (v3 - v0) ≠ 0) :
    sol (tetra v0 v1 v2 v3) v1 = dih (tetra v0 v1 v2 v3) v0 v1 + dih (tetra v0 v1 v2 v3) v1 v2 +
      dih (tetra v0 v1 v2 v3) v1 v3 - π := by
  have h : det3 (v0 - v1) (v2 - v1) (v3 - v1) ≠ 0 :=
    det_ne_of hD (Or.inr (by simp only [det3, PiLp.sub_apply]; ring))
  rw [tetra_swap12 v0 v1 v2 v3, sol_tetra h, dih_symm _ v1 v0]

theorem sol_tetra2 {v0 v1 v2 v3 : R3} (hD : det3 (v1 - v0) (v2 - v0) (v3 - v0) ≠ 0) :
    sol (tetra v0 v1 v2 v3) v2 = dih (tetra v0 v1 v2 v3) v0 v2 + dih (tetra v0 v1 v2 v3) v1 v2 +
      dih (tetra v0 v1 v2 v3) v2 v3 - π := by
  have h : det3 (v0 - v2) (v1 - v2) (v3 - v2) ≠ 0 :=
    det_ne_of hD (Or.inl (by simp only [det3, PiLp.sub_apply]; ring))
  rw [tetraS2 v0 v1 v2 v3, sol_tetra h, dih_symm _ v2 v0, dih_symm _ v2 v1]

theorem sol_tetra3 {v0 v1 v2 v3 : R3} (hD : det3 (v1 - v0) (v2 - v0) (v3 - v0) ≠ 0) :
    sol (tetra v0 v1 v2 v3) v3 = dih (tetra v0 v1 v2 v3) v0 v3 + dih (tetra v0 v1 v2 v3) v1 v3 +
      dih (tetra v0 v1 v2 v3) v2 v3 - π := by
  have h : det3 (v0 - v3) (v1 - v3) (v2 - v3) ≠ 0 :=
    det_ne_of hD (Or.inr (by simp only [det3, PiLp.sub_apply]; ring))
  rw [tetraS3 v0 v1 v2 v3, sol_tetra h, dih_symm _ v3 v0, dih_symm _ v3 v1, dih_symm _ v3 v2]

/-! ## Volume and circumradius -/

/-- **The volume of a tetrahedron is `vol_x` of its squared edge lengths.** -/
theorem vol_tetra_eq (v0 v1 v2 v3 : R3) :
    (volume (tetra v0 v1 v2 v3)).toReal = Ineq.vol_x (dist v1 v0 ^ 2) (dist v2 v0 ^ 2) (dist v3 v0 ^ 2)
      (dist v3 v2 ^ 2) (dist v3 v1 ^ 2) (dist v2 v1 ^ 2) := by
  rw [volume_tetra_toReal, Ineq.vol_x, delta_x_eq]
  rw [show (4 : ℝ) * det3 (v1 - v0) (v2 - v0) (v3 - v0) ^ 2 = (2 * |det3 (v1 - v0) (v2 - v0) (v3 - v0)|) ^ 2 by
    rw [mul_pow, sq_abs]; norm_num, Real.sqrt_sq (by positivity)]
  ring

/-- **The squared circumradius of a tetrahedron is `rad2_x` of its squared edge lengths.** -/
theorem r4_sq_eq {v0 v1 v2 v3 : R3} (hD : det3 (v1 - v0) (v2 - v0) (v3 - v0) ≠ 0) :
    r4 v0 v1 v2 v3 ^ 2 = Ineq.rad2_x (dist v1 v0 ^ 2) (dist v2 v0 ^ 2) (dist v3 v0 ^ 2)
      (dist v3 v2 ^ 2) (dist v3 v1 ^ 2) (dist v2 v1 ^ 2) := by
  have hpos := delta_pos_of hD
  have iA := inner_cc4 hD (x := v1) (Or.inl rfl)
  have iB := inner_cc4 hD (x := v2) (Or.inr (Or.inl rfl))
  have iC := inner_cc4 hD (x := v3) (Or.inr (Or.inr rfl))
  obtain ⟨l1, l2, l3, hl⟩ : ∃ l1 l2 l3 : ℝ,
      cc4 v0 v1 v2 v3 - v0 = l1 • (v1 - v0) + l2 • (v2 - v0) + l3 • (v3 - v0) := ⟨_, _, _, cramer' hD _⟩
  have d4 : dist v3 v2 ^ 2 = ‖v3 - v0‖ ^ 2 - 2 * ⟪v2 - v0, v3 - v0⟫ + ‖v2 - v0‖ ^ 2 := by
    rw [dist_eq_norm, ← sub_sub_sub_cancel_right v3 v2 v0, norm_sub_sq_real,
      real_inner_comm (v2 - v0) (v3 - v0)]
  have d5 : dist v3 v1 ^ 2 = ‖v3 - v0‖ ^ 2 - 2 * ⟪v1 - v0, v3 - v0⟫ + ‖v1 - v0‖ ^ 2 := by
    rw [dist_eq_norm, ← sub_sub_sub_cancel_right v3 v1 v0, norm_sub_sq_real,
      real_inner_comm (v1 - v0) (v3 - v0)]
  have d6 : dist v2 v1 ^ 2 = ‖v2 - v0‖ ^ 2 - 2 * ⟪v1 - v0, v2 - v0⟫ + ‖v1 - v0‖ ^ 2 := by
    rw [dist_eq_norm, ← sub_sub_sub_cancel_right v2 v1 v0, norm_sub_sq_real,
      real_inner_comm (v1 - v0) (v2 - v0)]
  rw [r4, dist_eq_norm (cc4 v0 v1 v2 v3) v0, d4, d5, d6, dist_eq_norm v1 v0, dist_eq_norm v2 v0,
    dist_eq_norm v3 v0]
  rw [d4, d5, d6, dist_eq_norm v1 v0, dist_eq_norm v2 v0, dist_eq_norm v3 v0] at hpos
  set o := cc4 v0 v1 v2 v3 - v0 with ho
  set A := v1 - v0 with hA
  set B := v2 - v0 with hB
  set C := v3 - v0 with hC
  have key : ∀ y : R3, ⟪o, y⟫ = l1 * ⟪A, y⟫ + l2 * ⟪B, y⟫ + l3 * ⟪C, y⟫ := fun y => by
    rw [hl, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  have E1 := key A
  have E2 := key B
  have E3 := key C
  have EO := key o
  rw [iA, real_inner_self_eq_norm_sq, real_inner_comm A B, real_inner_comm A C] at E1
  rw [iB, real_inner_self_eq_norm_sq, real_inner_comm B C] at E2
  rw [iC, real_inner_self_eq_norm_sq] at E3
  rw [real_inner_self_eq_norm_sq, real_inner_comm o A, real_inner_comm o B, real_inner_comm o C, iA, iB,
    iC] at EO
  unfold Ineq.rad2_x
  rw [eq_div_iff (mul_pos hpos (by norm_num)).ne']
  unfold Ineq.rho_x Ineq.delta_x
  set p := ‖A‖ ^ 2
  set q := ‖B‖ ^ 2
  set s := ‖C‖ ^ 2
  set α := ⟪A, B⟫
  set β := ⟪A, C⟫
  set γ := ⟪B, C⟫
  linear_combination (16 * (p * q * s + 2 * α * β * γ - p * γ ^ 2 - q * β ^ 2 - s * α ^ 2)) * EO -
    (8 * (p * (q * s - γ ^ 2) + q * (β * γ - α * s) + s * (α * γ - β * q))) * E1 -
    (8 * (p * (β * γ - α * s) + q * (p * s - β ^ 2) + s * (α * β - p * γ))) * E2 -
    (8 * (p * (α * γ - β * q) + q * (α * β - p * γ) + s * (p * q - α ^ 2))) * E3

/-- **The circumradius of a triangle is `η` of its sides.** -/
theorem eta_eq_r3 {u v w : R3} (hG : gram (v - u) (w - u) ≠ 0) :
    Cells.eta (dist v w) (dist u w) (dist u v) = r3 u v w := by
  have h1 := r3_sq hG
  have h2 := ups_eq (v - u) (w - u) 0
  simp only [sx] at h2
  rw [sub_sub_sub_cancel_right] at h2
  have hg : 0 < gram (v - u) (w - u) := lt_of_le_of_ne (gram_nonneg' _ _) (Ne.symm hG)
  unfold Cells.eta Ineq.eta_x
  have h0 : 0 ≤ r3 u v w := dist_nonneg
  rw [← Real.sqrt_sq h0, h1]
  congr 1
  rw [← ups_eq_list] at *
  have e : ups (dist v w ^ 2) (dist u w ^ 2) (dist u v ^ 2) = ups (‖v - u‖ ^ 2) (‖w - u‖ ^ 2) (‖w - v‖ ^ 2) := by
    rw [dist_comm u w, dist_comm u v, dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev v w]
    unfold ups
    ring
  rw [e, h2, dist_comm u w, dist_comm u v, dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev v w, gram]
  ring

end Kepler.Marchal
