import Kepler.Analytic.Local.P6StrAdd

/-!
# Weakly convex hexagons (Section 7): `det(v 0, v 2, v 4) > 0`

For `v ∈ PG 6 loP hiP6 3.01` (straight vertices allowed), **`p6s_chord`**: `det(v 0, v 2, v 4) > 0` unless all
corner determinants vanish (the planar case, `ps_planar`). Hence **`p6s_split6'`**: the slicing of `6T1`
(`p6s_split6`) holds for every non-planar configuration.

* `p6s_plk`: Plücker's relation `det(a,b,d) det(a,c,e) = det(a,b,c) det(a,d,e) + det(a,b,e) det(a,c,d)`;
* `p6s_two_step`: two steps from a straight vertex exceed `π/2`: if `S = α A + β B` (`α, β ≥ 0`) with the norms in
  `[2, 2h₀]` and `|S - A|, |S - B| ≥ 2`, then `⟨A, B⟩ < 0`;
* `p6s_cone_neg`: a vector in the cone of two vectors with which it has negative inner products is `0`;
* `p6s_chord_neg`: `det(v 0, v 2, v 4) < 0` is impossible (the relations at `v 0`, `v 2`, `v 4` make six
  determinants vanish, so `v 0 ∥ v 3`, `v 2 ∥ v 5`, `v 4 ∥ v 1` or all lie in a plane);
* `p6s_chord_zero`: if `det(v 0, v 2, v 4) = 0`, then `v 4 = c v 0 + d v 2`; mixed signs of `c, d` give three
  consecutive straight vertices and a contradiction with `p6s_two_step`, and `c, d < 0` the planar case.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- **Plücker's relation** for determinants with a common vector. -/
theorem p6s_plk (a b c d e : R3) :
    det3 a b d * det3 a c e = det3 a b c * det3 a d e + det3 a b e * det3 a c d := by
  simp only [det3]
  ring

/-- Three vectors in the plane of `p`, `q` have a vanishing determinant. -/
theorem p6s_det_plane (p q : R3) (a1 b1 a2 b2 a3 b3 : ℝ) :
    det3 (a1 • p + b1 • q) (a2 • p + b2 • q) (a3 • p + b3 • q) = 0 := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The arithmetic of `p6s_two_step`. -/
theorem p6s_two_num {a b s p q1 q2 α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha : 4 ≤ a ∧ a ≤ 6.3504)
    (hb : 4 ≤ b ∧ b ≤ 6.3504) (hs : 4 ≤ s ∧ s ≤ 6.3504) (E1 : q1 = α * a + β * p) (E2 : q2 = α * p + β * b)
    (E3 : s = α * q1 + β * q2) (C1 : 2 * q1 ≤ s + a - 4) (C2 : 2 * q2 ≤ s + b - 4) (hp : 0 ≤ p) : False := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hs1, hs2⟩ := hs
  have t1 := mul_nonneg hβ hp
  have t2 := mul_nonneg hα hp
  have L1 : 2 * α * a ≤ s + a - 4 := by linarith
  have L2 : 2 * β * b ≤ s + b - 4 := by linarith
  have St : 2 * s ≤ α * (s + a - 4) + β * (s + b - 4) := by
    have u1 := mul_le_mul_of_nonneg_left C1 hα
    have u2 := mul_le_mul_of_nonneg_left C2 hβ
    linarith
  have hX : 0 ≤ s + a - 4 := by linarith
  have hY : 0 ≤ s + b - 4 := by linarith
  have K1 := mul_le_mul_of_nonneg_right L1 hX
  have K2 := mul_le_mul_of_nonneg_right L2 hY
  have K3 := mul_le_mul_of_nonneg_left St (show 0 ≤ 4 * a * b by positivity)
  have K1' := mul_le_mul_of_nonneg_left K1 (show 0 ≤ 2 * b by linarith)
  have K2' := mul_le_mul_of_nonneg_left K2 (show 0 ≤ 2 * a by linarith)
  -- `4abs - b X² - a Y² ≥ 62` on the box
  have q1 := mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)
  have q2 := mul_nonneg (sub_nonneg.2 hb1) (mul_nonneg (sub_nonneg.2 hs2) (show (0 : ℝ) ≤ s - 1.6496 by linarith))
  have q3 := mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hb2)
  have q4 := mul_nonneg (sub_nonneg.2 ha1) (mul_nonneg (sub_nonneg.2 hs2) (show (0 : ℝ) ≤ s - 1.6496 by linarith))
  have q5 := mul_nonneg (sub_nonneg.2 ha1) (mul_nonneg (sub_nonneg.2 hb2) (show (0 : ℝ) ≤ b - 1.6496 by linarith))
  have q6 := mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 ha2)
  have q7 := mul_nonneg (sub_nonneg.2 hb1) (mul_nonneg (sub_nonneg.2 ha2) (show (0 : ℝ) ≤ a - 1.6496 by linarith))
  have hg : 0 < 4 * a * b * s - b * (s + a - 4) ^ 2 - a * (s + b - 4) ^ 2 := by linarith
  linarith

/-- **Two steps from a straight vertex exceed `π/2`**: `S = α A + β B` (`α, β ≥ 0`), norms in `[2, 2h₀]`,
`|S - A|, |S - B| ≥ 2` give `⟨A, B⟩ < 0`. -/
theorem p6s_two_step {A B S : R3} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hS : S = α • A + β • B)
    (nA : 2 ≤ ‖A‖ ∧ ‖A‖ ≤ 2 * h0) (nB : 2 ≤ ‖B‖ ∧ ‖B‖ ≤ 2 * h0) (nS : 2 ≤ ‖S‖ ∧ ‖S‖ ≤ 2 * h0)
    (eA : 2 ≤ dist S A) (eB : 2 ≤ dist S B) : ⟪A, B⟫ < 0 := by
  by_contra hp
  push Not at hp
  have E1 : ⟪S, A⟫ = α * ‖A‖ ^ 2 + β * ⟪A, B⟫ := by
    rw [hS, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm B A]
  have E2 : ⟪S, B⟫ = α * ⟪A, B⟫ + β * ‖B‖ ^ 2 := by
    rw [hS, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have E3 : ‖S‖ ^ 2 = α * ⟪S, A⟫ + β * ⟪S, B⟫ := by
    have h : ⟪S, S⟫ = ⟪S, α • A + β • B⟫ := by rw [← hS]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
    exact h
  have dA : dist S A ^ 2 = ‖S‖ ^ 2 - 2 * ⟪S, A⟫ + ‖A‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have dB : dist S B ^ 2 = ‖S‖ ^ 2 - 2 * ⟪S, B⟫ + ‖B‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have sA : 4 ≤ dist S A ^ 2 := by nlinarith [dist_nonneg (x := S) (y := A)]
  have sB : 4 ≤ dist S B ^ 2 := by nlinarith [dist_nonneg (x := S) (y := B)]
  exact p6s_two_num hα hβ (norm_sq_box nA.1 nA.2) (norm_sq_box nB.1 nB.2) (norm_sq_box nS.1 nS.2) E1 E2 E3
    (by linarith) (by linarith) hp

/-- A vector in the cone of two vectors with which it has negative inner products vanishes. -/
theorem p6s_cone_neg {A B C : R3} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : A = α • B + β • C) (hA0 : A ≠ 0)
    (h1 : ⟪A, B⟫ < 0) (h2 : ⟪A, C⟫ < 0) : False := by
  have h : ⟪A, A⟫ = ⟪A, α • B + β • C⟫ := by rw [← hA]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  have t1 := mul_nonpos_of_nonneg_of_nonpos hα h1.le
  have t2 := mul_nonpos_of_nonneg_of_nonpos hβ h2.le
  have : ‖A‖ ^ 2 ≤ 0 := by linarith
  have : ‖A‖ = 0 := by nlinarith [norm_nonneg A]
  exact hA0 (norm_eq_zero.mp this)

set_option maxHeartbeats 1000000 in
/-- **`det(v 0, v 2, v 4) < 0` is impossible.** -/
theorem p6s_chord_neg {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) (hD : det3 (v 0) (v 2) (v 4) < 0) : False := by
  have hp := hv.1
  have hn := hv.2.1
  have hd := hv.2.2.2.1
  have hdet := hv.2.2.2.2
  have v6 : v 6 = v 0 := by simpa using hp 0
  have v7 : v 7 = v 1 := by simpa using hp 1
  have v8 : v 8 = v 2 := by simpa using hp 2
  have v9 : v 9 = v 3 := by simpa using hp 3
  have e012 : 0 ≤ det3 (v 0) (v 1) (v 2) := hdet 0 2 le_rfl (by norm_num)
  have e013 : 0 ≤ det3 (v 0) (v 1) (v 3) := hdet 0 3 (by norm_num) (by norm_num)
  have e014 : 0 ≤ det3 (v 0) (v 1) (v 4) := hdet 0 4 (by norm_num) (by norm_num)
  have e034 : 0 ≤ det3 (v 0) (v 3) (v 4) := by
    have h := hdet 3 3 (by norm_num) (by norm_num)
    rw [show 3 + 1 = 4 from rfl, show 3 + 3 = 6 from rfl, v6] at h
    rwa [← det3_cyc]
  have e023 : 0 ≤ det3 (v 0) (v 2) (v 3) := by
    have h := hdet 2 4 (by norm_num) (by norm_num)
    rw [show 2 + 1 = 3 from rfl, show 2 + 4 = 6 from rfl, v6] at h
    rwa [← det3_cyc]
  have e035 : 0 ≤ det3 (v 0) (v 3) (v 5) := by
    have h := hdet 5 4 (by norm_num) (by norm_num)
    rw [show 5 + 1 = 6 from rfl, show 5 + 4 = 9 from rfl, v6, v9] at h
    rwa [det3_cyc]
  have e045 : 0 ≤ det3 (v 4) (v 5) (v 0) := by
    have h := hdet 4 2 le_rfl (by norm_num)
    rwa [show 4 + 1 = 5 from rfl, show 4 + 2 = 6 from rfl, v6] at h
  have e025 : 0 ≤ det3 (v 0) (v 2) (v 5) := by
    have h := hdet 5 3 (by norm_num) (by norm_num)
    rw [show 5 + 1 = 6 from rfl, show 5 + 3 = 8 from rfl, v6, v8] at h
    rwa [det3_cyc]
  have e235 : 0 ≤ det3 (v 2) (v 3) (v 5) := hdet 2 3 (by norm_num) (by norm_num)
  have e234 : 0 ≤ det3 (v 2) (v 3) (v 4) := hdet 2 2 le_rfl (by norm_num)
  have e452 : 0 ≤ det3 (v 4) (v 5) (v 2) := by
    have h := hdet 4 4 (by norm_num) (by norm_num)
    rwa [show 4 + 1 = 5 from rfl, show 4 + 4 = 8 from rfl, v8] at h
  have e125 : 0 ≤ det3 (v 1) (v 2) (v 5) := hdet 1 4 (by norm_num) (by norm_num)
  have e124 : 0 ≤ det3 (v 1) (v 2) (v 4) := hdet 1 3 (by norm_num) (by norm_num)
  have e451 : 0 ≤ det3 (v 4) (v 5) (v 1) := by
    have h := hdet 4 3 (by norm_num) (by norm_num)
    rwa [show 4 + 1 = 5 from rfl, show 4 + 3 = 7 from rfl, v7] at h
  have e134 : 0 ≤ det3 (v 1) (v 3) (v 4) := by
    have h := hdet 3 4 (by norm_num) (by norm_num)
    rw [show 3 + 1 = 4 from rfl, show 3 + 4 = 7 from rfl, v7] at h
    rwa [← det3_cyc]
  -- Plücker's relations at `v 0`, `v 2`, `v 4`
  have P1 : det3 (v 0) (v 1) (v 3) * det3 (v 0) (v 2) (v 4) =
      det3 (v 0) (v 1) (v 2) * det3 (v 0) (v 3) (v 4) + det3 (v 0) (v 1) (v 4) * det3 (v 0) (v 2) (v 3) :=
    p6s_plk _ _ _ _ _
  have P2 : det3 (v 0) (v 3) (v 5) * det3 (v 0) (v 2) (v 4) =
      det3 (v 0) (v 2) (v 3) * det3 (v 4) (v 5) (v 0) + det3 (v 0) (v 2) (v 5) * det3 (v 0) (v 3) (v 4) := by
    simp only [det3]; ring
  have P3 : det3 (v 2) (v 3) (v 5) * det3 (v 0) (v 2) (v 4) =
      det3 (v 2) (v 3) (v 4) * det3 (v 0) (v 2) (v 5) + det3 (v 0) (v 2) (v 3) * det3 (v 4) (v 5) (v 2) := by
    simp only [det3]; ring
  have P4 : det3 (v 1) (v 2) (v 5) * det3 (v 0) (v 2) (v 4) =
      det3 (v 4) (v 5) (v 2) * det3 (v 0) (v 1) (v 2) + det3 (v 1) (v 2) (v 4) * det3 (v 0) (v 2) (v 5) := by
    simp only [det3]; ring
  have P5 : det3 (v 4) (v 5) (v 1) * det3 (v 0) (v 2) (v 4) =
      det3 (v 4) (v 5) (v 0) * det3 (v 1) (v 2) (v 4) + det3 (v 4) (v 5) (v 2) * det3 (v 0) (v 1) (v 4) := by
    simp only [det3]; ring
  have P6 : det3 (v 1) (v 3) (v 4) * det3 (v 0) (v 2) (v 4) =
      det3 (v 0) (v 1) (v 4) * det3 (v 2) (v 3) (v 4) + det3 (v 0) (v 3) (v 4) * det3 (v 1) (v 2) (v 4) := by
    simp only [det3]; ring
  have zr : ∀ {x y w : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ w → x * det3 (v 0) (v 2) (v 4) = y + w → x = 0 := by
    intro x y w hx hy hw h
    by_contra hne
    have := mul_neg_of_pos_of_neg (lt_of_le_of_ne hx (Ne.symm hne)) hD
    linarith
  have z013 := zr e013 (mul_nonneg e012 e034) (mul_nonneg e014 e023) P1
  have z035 := zr e035 (mul_nonneg e023 e045) (mul_nonneg e025 e034) P2
  have z235 := zr e235 (mul_nonneg e234 e025) (mul_nonneg e023 e452) P3
  have z125 := zr e125 (mul_nonneg e452 e012) (mul_nonneg e124 e025) P4
  have z451 := zr e451 (mul_nonneg e045 e124) (mul_nonneg e452 e014) P5
  have z134 := zr e134 (mul_nonneg e014 e234) (mul_nonneg e034 e124) P6
  -- `v 0`, `v 2`, `v 4` in the planes of `v 1, v 3`, `v 3, v 5`, `v 1, v 5`
  have i13 : Indep2 (v 1) (v 3) := p6s_indep_diag hv 1
  have i35 : Indep2 (v 3) (v 5) := p6s_indep_diag hv 3
  have i15 : Indep2 (v 1) (v 5) := by
    have h := (p6s_indep_diag hv 5).symm
    rwa [show 5 + 2 = 7 from rfl, v7] at h
  obtain ⟨a1, b1, r0⟩ := qs_span (a := v 1) (b := v 0) (c := v 3) (by
    have e : det3 (v 1) (v 0) (v 3) = -det3 (v 0) (v 1) (v 3) := by simp only [det3]; ring
    rw [e, z013, neg_zero]) i13
  obtain ⟨a3, b3, r2⟩ := qs_span (a := v 3) (b := v 2) (c := v 5) (by
    have e : det3 (v 3) (v 2) (v 5) = -det3 (v 2) (v 3) (v 5) := by simp only [det3]; ring
    rw [e, z235, neg_zero]) i35
  obtain ⟨a5, b5, r4⟩ := qs_span (a := v 1) (b := v 4) (c := v 5) (by
    have e : det3 (v 1) (v 4) (v 5) = det3 (v 4) (v 5) (v 1) := by simp only [det3]; ring
    rw [e, z451]) i15
  have T0 : a1 * det3 (v 1) (v 3) (v 5) = 0 := by
    have e : det3 (v 0) (v 3) (v 5) = a1 * det3 (v 1) (v 3) (v 5) := by
      rw [r0]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [← e, z035]
  have T2 : a3 * det3 (v 1) (v 3) (v 5) = 0 := by
    have e : det3 (v 1) (v 2) (v 5) = a3 * det3 (v 1) (v 3) (v 5) := by
      rw [r2]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [← e, z125]
  have T4 : b5 * det3 (v 1) (v 3) (v 5) = 0 := by
    have e : det3 (v 1) (v 3) (v 4) = b5 * det3 (v 1) (v 3) (v 5) := by
      rw [r4]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [← e, z134]
  have hDT : det3 (v 0) (v 2) (v 4) = (a1 * a3 * b5 + b1 * b3 * a5) * det3 (v 1) (v 3) (v 5) := by
    rw [r0, r2, r4]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rcases eq_or_ne (det3 (v 1) (v 3) (v 5)) 0 with hT | hT
  · rw [hDT, hT, mul_zero] at hD
    exact lt_irrefl _ hD
  have ha1 : a1 = 0 := (mul_eq_zero.mp T0).resolve_right hT
  have ha3 : a3 = 0 := (mul_eq_zero.mp T2).resolve_right hT
  have hb5 : b5 = 0 := (mul_eq_zero.mp T4).resolve_right hT
  rw [ha1, zero_smul, zero_add] at r0
  rw [ha3, zero_smul, zero_add] at r2
  rw [hb5, zero_smul, add_zero] at r4
  have f1 : det3 (v 1) (v 2) (v 3) = -(b3 * det3 (v 1) (v 3) (v 5)) := by
    rw [r2]; simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
  have f2 : det3 (v 5) (v 0) (v 1) = -(b1 * det3 (v 1) (v 3) (v 5)) := by
    rw [r0]; simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
  have f3 : det3 (v 0) (v 1) (v 2) = -(b1 * b3 * det3 (v 1) (v 3) (v 5)) := by
    rw [r0, r2]; simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
  have g1 : 0 ≤ det3 (v 1) (v 2) (v 3) := hdet 1 2 le_rfl (by norm_num)
  have g2 : 0 ≤ det3 (v 5) (v 0) (v 1) := by
    have h := hdet 5 2 le_rfl (by norm_num)
    rwa [show 5 + 1 = 6 from rfl, show 5 + 2 = 7 from rfl, v6, v7] at h
  rcases lt_or_gt_of_ne hT with hT | hT
  · -- `v 0 = b₁ v 3` with `b₁ ≥ 0`: `|v 0 - v 3| ≤ 0.52`
    have hb1 : 0 ≤ b1 := by
      by_contra h
      push Not at h
      have := mul_pos_of_neg_of_neg h hT
      linarith
    have n0 : ‖v 0‖ = b1 * ‖v 3‖ := by rw [r0, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb1]
    have d03 : dist (v 0) (v 3) = |b1 - 1| * ‖v 3‖ := by
      rw [r0, dist_eq_norm, show b1 • v 3 - v 3 = (b1 - 1) • v 3 by module, norm_smul, Real.norm_eq_abs]
    have e3 : |b1 - 1| * ‖v 3‖ = |‖v 0‖ - ‖v 3‖| := by
      rw [n0, show b1 * ‖v 3‖ - ‖v 3‖ = (b1 - 1) * ‖v 3‖ by ring, abs_mul, abs_of_nonneg (norm_nonneg _)]
    have h3 : 3.01 ≤ dist (v 0) (v 3) := hd 0 3 (by norm_num) (by norm_num)
    rw [d03, e3] at h3
    have hh : h0 = 1.26 := rfl
    have hn0 := hn 0
    have hn3 := hn 3
    rw [hh] at hn0 hn3
    have : |‖v 0‖ - ‖v 3‖| ≤ 0.52 := abs_le.mpr ⟨by linarith [hn0.1, hn3.2], by linarith [hn0.2, hn3.1]⟩
    linarith
  · -- `b₁, b₃ ≤ 0` and `b₁ b₃ T ≤ 0`
    have hb3 : b3 ≤ 0 := by
      by_contra h
      push Not at h
      have := mul_pos h hT
      linarith
    have hb1 : b1 ≤ 0 := by
      by_contra h
      push Not at h
      have := mul_pos h hT
      linarith
    have hbb : 0 ≤ b1 * b3 := mul_nonneg_of_nonpos_of_nonpos hb1 hb3
    have h1 : b1 * b3 = 0 := by
      by_contra h
      have := mul_pos (lt_of_le_of_ne hbb (Ne.symm h)) hT
      linarith
    rcases mul_eq_zero.mp h1 with h | h
    · have : ‖v 0‖ = 0 := by rw [r0, h, zero_smul, norm_zero]
      linarith [(hn 0).1]
    · have : ‖v 2‖ = 0 := by rw [r2, h, zero_smul, norm_zero]
      linarith [(hn 2).1]

set_option maxHeartbeats 1000000 in
/-- **`det(v 0, v 2, v 4) = 0` only in the planar case.** -/
theorem p6s_chord_zero {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) (hD : det3 (v 0) (v 2) (v 4) = 0) :
    ∀ s, det3 (v s) (v (s + 1)) (v (s + 2)) = 0 := by
  have hp := hv.1
  have hn := hv.2.1
  have hdet := hv.2.2.2.2
  have v6 : v 6 = v 0 := by simpa using hp 0
  have v7 : v 7 = v 1 := by simpa using hp 1
  have v8 : v 8 = v 2 := by simpa using hp 2
  have i02 : Indep2 (v 0) (v 2) := p6s_indep_diag hv 0
  obtain ⟨c, d, r4⟩ := qs_span (a := v 0) (b := v 4) (c := v 2) (by rw [det3_swap23, hD, neg_zero]) i02
  have eP : 0 ≤ det3 (v 0) (v 1) (v 2) := hdet 0 2 le_rfl (by norm_num)
  have eQ : 0 ≤ det3 (v 2) (v 3) (v 0) := by
    have h := hdet 2 4 (by norm_num) (by norm_num)
    rwa [show 2 + 1 = 3 from rfl, show 2 + 4 = 6 from rfl, v6] at h
  have eR : 0 ≤ det3 (v 5) (v 0) (v 2) := by
    have h := hdet 5 3 (by norm_num) (by norm_num)
    rwa [show 5 + 1 = 6 from rfl, show 5 + 3 = 8 from rfl, v6, v8] at h
  have q1 : det3 (v 0) (v 1) (v 4) = d * det3 (v 0) (v 1) (v 2) := by
    rw [r4]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have q2 : det3 (v 1) (v 2) (v 4) = c * det3 (v 0) (v 1) (v 2) := by
    rw [r4]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have q3 : det3 (v 2) (v 3) (v 4) = c * det3 (v 2) (v 3) (v 0) := by
    rw [r4]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have q4 : det3 (v 3) (v 4) (v 0) = -(d * det3 (v 2) (v 3) (v 0)) := by
    rw [r4]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have q5 : det3 (v 4) (v 5) (v 0) = d * det3 (v 5) (v 0) (v 2) := by
    rw [r4]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have q6 : det3 (v 4) (v 5) (v 2) = -(c * det3 (v 5) (v 0) (v 2)) := by
    rw [r4]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have F1 : 0 ≤ d * det3 (v 0) (v 1) (v 2) := by
    have h : 0 ≤ det3 (v 0) (v 1) (v 4) := hdet 0 4 (by norm_num) (by norm_num)
    linarith
  have F2 : 0 ≤ c * det3 (v 0) (v 1) (v 2) := by
    have h : 0 ≤ det3 (v 1) (v 2) (v 4) := hdet 1 3 (by norm_num) (by norm_num)
    linarith
  have F3 : 0 ≤ c * det3 (v 2) (v 3) (v 0) := by
    have h : 0 ≤ det3 (v 2) (v 3) (v 4) := hdet 2 2 le_rfl (by norm_num)
    linarith
  have F4 : 0 ≤ -(d * det3 (v 2) (v 3) (v 0)) := by
    have h := hdet 3 3 (by norm_num) (by norm_num)
    rw [show 3 + 1 = 4 from rfl, show 3 + 3 = 6 from rfl, v6] at h
    linarith
  have F5 : 0 ≤ d * det3 (v 5) (v 0) (v 2) := by
    have h := hdet 4 2 le_rfl (by norm_num)
    rw [show 4 + 1 = 5 from rfl, show 4 + 2 = 6 from rfl, v6] at h
    linarith
  have F6 : 0 ≤ -(c * det3 (v 5) (v 0) (v 2)) := by
    have h := hdet 4 4 (by norm_num) (by norm_num)
    rw [show 4 + 1 = 5 from rfl, show 4 + 4 = 8 from rfl, v8] at h
    linarith
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_smul, zero_add] at r4
    have i24 : Indep2 (v 2) (v 4) := p6s_indep_diag hv 2
    rw [r4] at i24
    exact ps_not_indep_smul d (v 2) i24.symm
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, zero_smul, add_zero] at r4
    have i40 := p6s_indep_diag hv 4
    rw [show 4 + 2 = 6 from rfl, v6, r4] at i40
    exact ps_not_indep_smul c (v 0) i40
  -- straight vertices and two steps
  have hcone : ∀ {s : ℕ}, det3 (v s) (v (s + 1)) (v (s + 2)) = 0 →
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ v (s + 1) = α • v s + β • v (s + 2) := fun h =>
    ps_cone (by norm_num) (fun _ => le_refl (2 : ℝ)) p6s_hi301 (fun _ => Or.inl le_rfl) (le_refl (3.01 : ℝ)) hv h
  have two : ∀ {A S B : R3}, (∃ α β : ℝ, 0 < α ∧ 0 < β ∧ S = α • A + β • B) → (2 ≤ ‖A‖ ∧ ‖A‖ ≤ 2 * h0) →
      (2 ≤ ‖B‖ ∧ ‖B‖ ≤ 2 * h0) → (2 ≤ ‖S‖ ∧ ‖S‖ ≤ 2 * h0) → 2 ≤ dist S A → 2 ≤ dist S B → ⟪A, B⟫ < 0 :=
    fun ⟨_, _, hα, hβ, h⟩ nA nB nS eA eB => p6s_two_step hα.le hβ.le h nA nB nS eA eB
  have E10 : 2 ≤ dist (v 1) (v 0) := by rw [dist_comm]; exact (p6s_edge hv 0).1
  have E12 : 2 ≤ dist (v 1) (v 2) := (p6s_edge hv 1).1
  have E32 : 2 ≤ dist (v 3) (v 2) := by rw [dist_comm]; exact (p6s_edge hv 2).1
  have E34 : 2 ≤ dist (v 3) (v 4) := (p6s_edge hv 3).1
  have E54 : 2 ≤ dist (v 5) (v 4) := by rw [dist_comm]; exact (p6s_edge hv 4).1
  have E50 : 2 ≤ dist (v 5) (v 0) := by
    have h := (p6s_edge hv 5).1
    rwa [show 5 + 1 = 6 from rfl, v6] at h
  have st1 : det3 (v 0) (v 1) (v 2) = 0 → ⟪v 0, v 2⟫ < 0 := fun h =>
    two (hcone (s := 0) h) (hn 0) (hn 2) (hn 1) E10 E12
  have st3 : det3 (v 2) (v 3) (v 4) = 0 → ⟪v 2, v 4⟫ < 0 := fun h =>
    two (hcone (s := 2) h) (hn 2) (hn 4) (hn 3) E32 E34
  have st5 : det3 (v 4) (v 5) (v 0) = 0 → ⟪v 4, v 0⟫ < 0 := by
    intro h
    have h' : det3 (v 4) (v (4 + 1)) (v (4 + 2)) = 0 := by
      rw [show 4 + 1 = 5 from rfl, show 4 + 2 = 6 from rfl, v6]; exact h
    obtain ⟨α, β, hα, hβ, e⟩ := hcone h'
    rw [show 4 + 1 = 5 from rfl, show 4 + 2 = 6 from rfl, v6] at e
    exact two ⟨α, β, hα, hβ, e⟩ (hn 4) (hn 0) (hn 5) E54 E50
  have zneg : ∀ {k x : ℝ}, k < 0 → 0 ≤ k * x → 0 ≤ x → x = 0 := by
    intro k x hk h hx
    by_contra hne
    have := mul_neg_of_neg_of_pos hk (lt_of_le_of_ne hx (Ne.symm hne))
    linarith
  have zpos : ∀ {k x : ℝ}, 0 < k → 0 ≤ -(k * x) → 0 ≤ x → x = 0 := by
    intro k x hk h hx
    by_contra hne
    have := mul_pos hk (lt_of_le_of_ne hx (Ne.symm hne))
    linarith
  have nz : ∀ n, v n ≠ 0 := fun n h => by
    have := (hn n).1
    rw [h, norm_zero] at this
    norm_num at this
  rcases lt_or_gt_of_ne hc0 with hc | hc <;> rcases lt_or_gt_of_ne hd0 with hd | hd
  · -- `c, d < 0`: all six vertices in the plane of `v 0`, `v 2`
    have zP := zneg hc F2 eP
    have zQ := zneg hc F3 eQ
    have zR := zneg hd F5 eR
    obtain ⟨a1, b1, r1⟩ := qs_span zP i02
    obtain ⟨a3, b3, r3⟩ := qs_span (a := v 0) (b := v 3) (c := v 2) (by
      have e : det3 (v 0) (v 3) (v 2) = -det3 (v 2) (v 3) (v 0) := by simp only [det3]; ring
      rw [e, zQ, neg_zero]) i02
    obtain ⟨a5, b5, r5⟩ := qs_span (a := v 0) (b := v 5) (c := v 2) (by
      have e : det3 (v 0) (v 5) (v 2) = -det3 (v 5) (v 0) (v 2) := by simp only [det3]; ring
      rw [e, zR, neg_zero]) i02
    have rep : ∀ n, n < 6 → ∃ x y : ℝ, v n = x • v 0 + y • v 2 := by
      intro n hn6
      interval_cases n
      · exact ⟨1, 0, by simp⟩
      · exact ⟨a1, b1, r1⟩
      · exact ⟨0, 1, by simp⟩
      · exact ⟨a3, b3, r3⟩
      · exact ⟨c, d, r4⟩
      · exact ⟨a5, b5, r5⟩
    have pl : ∀ i j k, i < 6 → j < 6 → k < 6 → det3 (v i) (v j) (v k) = 0 := by
      intro i j k hi hj hk
      obtain ⟨x1, y1, ei⟩ := rep i hi
      obtain ⟨x2, y2, ej⟩ := rep j hj
      obtain ⟨x3, y3, ek⟩ := rep k hk
      rw [ei, ej, ek]
      exact p6s_det_plane _ _ _ _ _ _ _ _
    intro s
    have e0 : v s = v (s % 6) := by simpa using pg_rep_mod hp s 0
    have e1 : v (s + 1) = v (s % 6 + 1) := pg_rep_mod hp s 1
    have e2 : v (s + 2) = v (s % 6 + 2) := pg_rep_mod hp s 2
    rw [e0, e1, e2]
    have hs6 : s % 6 < 6 := Nat.mod_lt _ (by norm_num)
    interval_cases h : s % 6
    · exact pl 0 1 2 (by norm_num) (by norm_num) (by norm_num)
    · exact pl 1 2 3 (by norm_num) (by norm_num) (by norm_num)
    · exact pl 2 3 4 (by norm_num) (by norm_num) (by norm_num)
    · exact pl 3 4 5 (by norm_num) (by norm_num) (by norm_num)
    · rw [show 4 + 2 = 6 from rfl, v6]
      exact pl 4 5 0 (by norm_num) (by norm_num) (by norm_num)
    · rw [show 5 + 1 = 6 from rfl, show 5 + 2 = 7 from rfl, v6, v7]
      exact pl 5 0 1 (by norm_num) (by norm_num) (by norm_num)
  · -- `c < 0 < d`: `v 2` in the cone of `v 4`, `v 0`
    exfalso
    have zP := zneg hc F2 eP
    have zQ := zneg hc F3 eQ
    have h02 := st1 zP
    have h24 := st3 (by rw [q3, zQ, mul_zero])
    have hA : v 2 = (1 / d) • v 4 + (-c / d) • v 0 := by
      rw [r4]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      ring
    exact p6s_cone_neg (by positivity) (div_nonneg (by linarith) hd.le) hA (nz 2) h24
      (by rw [real_inner_comm]; exact h02)
  · -- `d < 0 < c`: `v 0` in the cone of `v 4`, `v 2`
    exfalso
    have zP := zneg hd F1 eP
    have zR := zneg hd F5 eR
    have h02 := st1 zP
    have h40 := st5 (by rw [q5, zR, mul_zero])
    have hA : v 0 = (1 / c) • v 4 + (-d / c) • v 2 := by
      rw [r4]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      ring
    exact p6s_cone_neg (by positivity) (div_nonneg (by linarith) hc.le) hA (nz 0)
      (by rw [real_inner_comm]; exact h40) h02
  · -- `c, d > 0`: `v 4` in the cone of `v 0`, `v 2`
    exfalso
    have zQ := zpos hd F4 eQ
    have zR := zpos hc F6 eR
    have h24 := st3 (by rw [q3, zQ, mul_zero])
    have h40 := st5 (by rw [q5, zR, mul_zero])
    exact p6s_cone_neg hc.le hd.le r4 (nz 4) h40 (by rw [real_inner_comm]; exact h24)

/-- **`det(v 0, v 2, v 4) > 0`** for a non-planar configuration of the closed hexagon system. -/
theorem p6s_chord {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (hnp : ¬ ∀ s, det3 (v s) (v (s + 1)) (v (s + 2)) = 0) : 0 < det3 (v 0) (v 2) (v 4) := by
  rcases lt_trichotomy (det3 (v 0) (v 2) (v 4)) 0 with h | h | h
  · exact (p6s_chord_neg hv h).elim
  · exact (hnp (p6s_chord_zero hv h)).elim
  · exact h

/-- **The slicing of `6T1`** for a non-planar configuration of the closed hexagon system. -/
theorem p6s_split6' {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (hnp : ¬ ∀ s, det3 (v s) (v (s + 1)) (v (s + 2)) = 0) :
    tauD v 6 = w6G (v 1) (v 0) (v 2) + w6G (v 3) (v 2) (v 4) + w6G (v 5) (v 4) (v 0) + w6G (v 0) (v 2) (v 4) :=
  p6s_split6 hv (p6s_chord hv hnp)

end Kepler

#print axioms Kepler.p6s_chord
#print axioms Kepler.p6s_split6'
#print axioms Kepler.p6s_plk
#print axioms Kepler.p6s_two_step
#print axioms Kepler.p6s_cone_neg
