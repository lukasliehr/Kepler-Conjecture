import Kepler.Analytic.Local.T5Entries

/-!
# Lemma `6T1` (Section 7): the regimes of an outer simplex

An outer simplex of the hexagon has the apex `v` (norm `z ∈ [2, 2h₀]`) at distance `2` from the base vertices `u, w`;
with `a = |u|²`, `b = |w|²` and `t = |u - w|² ∈ [3.01², 3.915²]` its squared edge lengths are `(z², a, b, t, 4, 4)`
(`τ_d` as a function of `z` is `tdf a b t`, `Local/Outer5T.lean`). Let `D₀ = Δ` at `z = 2` (`h6D0`), `Δ` at
`z = 2h₀` (`h6DH`) and `μ₂ = μ` at `z = 2` (`h6mu`). The five regimes of the text (`h6RegC`, with the lower bounds
`h6RegB`):

* `0`: `D₀ ≥ 0` and `Δ ≤ 0` at `z = 2h₀`; `β₀ = φ(z₀)`, `z₀` the larger root of `Δ = 0` (`edge2_flatD_x1 0 …`);
* `1`: `β₁ = 0`;
* `2`: `D₀ ≥ 100`; `β₂ = μ₂ √D₀ - σ₀`;
* `3`: `16 ≤ D₀ ≤ 100`; `β₃ = μ₂ ((D₀ - 16)/14 + 4) - σ₀` (the secant of `√` on `[16, 100]`);
* `4`: `0 ≤ D₀ ≤ 16`; `β₄ = -σ₀`.

**`h6_outer`** (step (c) of the text): every outer simplex with `Δ > 0` has `τ ≥ β` for a regime whose condition
holds. If `τ < 0`, then `τ > τ_d(z)` (`outer_taud_lt`) and `τ_d(z) ≥ τ_d(z₁)` for a minimizer `z₁` of `τ_d` on
`{z ∈ [2, 2h₀] : Δ ≥ 0}` (`h6_taud_min`, the proof of `taud_min` with the entries `9692636487` and `6877738680`):
an interior critical point has `τ_d > 0` and `τ_d ≥ 0` at `z = 2h₀`, both impossible; at `z₁ = 2`,
`τ_d = μ₂ √D₀ - σ₀ ≥ β₂, β₃, β₄`; at a point with `Δ = 0`, `τ_d = φ(z₁) = β₀`.

The text does not say why `D₀ ≥ 0`, which regimes `2`, `3`, `4` need, and why a point with `Δ = 0` is the larger
root (regime `0`): **`h6_D0_pos`**: on the box, `D₀ > 0` as soon as `Δ > 0` for some apex norm `z ≥ 2`. Indeed
`D₀ = (a - 4)(b - 4)(16 - t) + 4 (a + b - t)(16 - a - b) + 4 (t - 4)(16 - t)` (`h6_D0_id`), so `D₀ ≤ 0` forces
`t > a + b`, and then `Δ(z) - D₀ = (z² - 4) t (a + b + 4 - t - z²) ≤ 0` (`h6_Dz_id`).
-/

namespace Kepler

open Set Filter Topology Real
open scoped RealInnerProductSpace

/-! ## The regimes -/

/-- `Δ` of the outer simplex at the apex norm `2`. -/
noncomputable def h6D0 (a b t : ℝ) : ℝ := Ineq.delta_x 4 a b t 4 4

/-- `Δ` of the outer simplex at the apex norm `2h₀`. -/
noncomputable def h6DH (a b t : ℝ) : ℝ := Ineq.delta_x 6.3504 a b t 4 4

/-- `μ` at the apex norm `2`. -/
noncomputable def h6mu (a b : ℝ) : ℝ := Ineq.mu_y 2 (√a) (√b)

/-- The conditions of the regimes `0, …, 4`. -/
def h6RegC : ℕ → ℝ → ℝ → ℝ → Prop
  | 0, a, b, t => 0 ≤ h6D0 a b t ∧ h6DH a b t ≤ 0
  | 1, _, _, _ => True
  | 2, a, b, t => 100 ≤ h6D0 a b t
  | 3, a, b, t => 16 ≤ h6D0 a b t ∧ h6D0 a b t ≤ 100
  | _ + 4, a, b, t => 0 ≤ h6D0 a b t ∧ h6D0 a b t ≤ 16

/-- The lower bounds `β₀, …, β₄` of the regimes. -/
noncomputable def h6RegB : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, a, b, t => Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 a b t 4 4)
  | 1, _, _, _ => 0
  | 2, a, b, t => h6mu a b * √(h6D0 a b t) - Ineq.sol0
  | 3, a, b, t => h6mu a b * ((h6D0 a b t - 16) / 14 + 4) - Ineq.sol0
  | _ + 4, _, _, _ => -Ineq.sol0

theorem h6D0_eq (a b t : ℝ) : h6D0 a b t = tdD a b t 2 := by
  unfold h6D0 tdD
  norm_num

theorem h6DH_eq (a b t : ℝ) : h6DH a b t = tdD a b t 2.52 := by
  unfold h6DH tdD
  norm_num

theorem h6mu_eq (a b : ℝ) : h6mu a b = tdmu a b 2 := by
  unfold h6mu tdmu tdc Ineq.mu_y
  ring

/-! ## The symmetry in the base -/

theorem h6D0_comm (a b t : ℝ) : h6D0 a b t = h6D0 b a t := by
  unfold h6D0 Ineq.delta_x
  ring

theorem h6DH_comm (a b t : ℝ) : h6DH a b t = h6DH b a t := by
  unfold h6DH Ineq.delta_x
  ring

theorem h6mu_comm (a b : ℝ) : h6mu a b = h6mu b a := by
  unfold h6mu Ineq.mu_y
  ring

theorem h6_edge_comm (a b t : ℝ) : Ineq.edge2_flatD_x1 0 a b t 4 4 = Ineq.edge2_flatD_x1 0 b a t 4 4 := by
  have e1 : Ineq.delta_x1 0 a b t 4 4 = Ineq.delta_x1 0 b a t 4 4 := by
    unfold Ineq.delta_x1
    ring
  have e2 : Ineq.delta_x 0 a b t 4 4 = Ineq.delta_x 0 b a t 4 4 := by
    unfold Ineq.delta_x
    ring
  unfold Ineq.edge2_flatD_x1
  rw [e1, e2]

theorem h6RegC_comm (r : ℕ) (a b t : ℝ) : h6RegC r a b t ↔ h6RegC r b a t := by
  match r with
  | 0 => simp only [h6RegC, h6D0_comm a b t, h6DH_comm a b t]
  | 1 => exact Iff.rfl
  | 2 => simp only [h6RegC, h6D0_comm a b t]
  | 3 => simp only [h6RegC, h6D0_comm a b t]
  | n + 4 => simp only [h6RegC, h6D0_comm a b t]

theorem h6RegB_comm (r : ℕ) (a b t : ℝ) : h6RegB r a b t = h6RegB r b a t := by
  match r with
  | 0 => simp only [h6RegB, h6_edge_comm a b t]
  | 1 => rfl
  | 2 => simp only [h6RegB, h6D0_comm a b t, h6mu_comm a b]
  | 3 => simp only [h6RegB, h6D0_comm a b t, h6mu_comm a b]
  | n + 4 => rfl

/-! ## `D₀ > 0` -/

theorem h6_D0_id (a b t : ℝ) : tdD a b t 2 =
    (a - 4) * (b - 4) * (16 - t) + 4 * (a + b - t) * (16 - a - b) + 4 * (t - 4) * (16 - t) := by
  unfold tdD Ineq.delta_x
  ring

theorem h6_Dz_id (a b t z : ℝ) : tdD a b t z - tdD a b t 2 = (z ^ 2 - 4) * t * (a + b + 4 - t - z ^ 2) := by
  unfold tdD Ineq.delta_x
  ring

/-- **`D₀ > 0`** for an outer simplex (`Δ > 0` at some apex norm `z ≥ 2`). -/
theorem h6_D0_pos {a b t z : ℝ} (ha : 4 ≤ a ∧ a ≤ 6.3504) (hb : 4 ≤ b ∧ b ≤ 6.3504)
    (ht : 3.01 * 3.01 ≤ t ∧ t ≤ 3.915 * 3.915) (hz : 2 ≤ z) (hD : 0 < tdD a b t z) : 0 < tdD a b t 2 := by
  by_contra hc
  push Not at hc
  have e0 := h6_D0_id a b t
  have e1 := h6_Dz_id a b t z
  have p1 : 0 ≤ (a - 4) * (b - 4) * (16 - t) :=
    mul_nonneg (mul_nonneg (by linarith [ha.1]) (by linarith [hb.1])) (by linarith [ht.2])
  have p2 : 0 < 4 * (t - 4) * (16 - t) :=
    mul_pos (mul_pos (by norm_num) (by linarith [ht.1])) (by linarith [ht.2])
  have hst : a + b - t < 0 := by
    by_contra h
    push Not at h
    have : 0 ≤ 4 * (a + b - t) * (16 - a - b) :=
      mul_nonneg (mul_nonneg (by norm_num) h) (by linarith [ha.2, hb.2])
    linarith
  have hz2 : 4 ≤ z ^ 2 := by nlinarith
  have p3 : (z ^ 2 - 4) * t * (a + b + 4 - t - z ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith [ht.1])) (by linarith)
  linarith

/-! ## Lemma `taud-min` with `d = 0` on the range of `6T1` -/

/-- **Lemma `taud-min`** (`d = 0`, `t ≤ 3.915²`): the minimum of `τ_d` on `{z ∈ [2, 2h₀] : Δ ≥ 0}` is attained at
`z = 2`, `z = 2h₀`, a point with `Δ = 0`, or a point with `τ_d > 0` (entries `9692636487`, `6877738680`). -/
theorem h6_taud_min (h224 : Ineq.Entry0224) (h135 : Ineq.Entry0135) {a b t z : ℝ}
    (ha : 4 ≤ a ∧ a ≤ 6.3504) (hb : 4 ≤ b ∧ b ≤ 6.3504) (ht : 3.01 * 3.01 ≤ t ∧ t ≤ 3.915 * 3.915)
    (hz : 2 ≤ z ∧ z ≤ 2.52) (hzd : 0 ≤ tdD a b t z) :
    ∃ z1, (2 ≤ z1 ∧ z1 ≤ 2.52) ∧ 0 ≤ tdD a b t z1 ∧ tdf a b t z1 ≤ tdf a b t z ∧
      (z1 = 2 ∨ z1 = 2.52 ∨ tdD a b t z1 = 0 ∨ 0 < tdf a b t z1) := by
  set Z : Set ℝ := Icc 2 2.52 ∩ (tdD a b t) ⁻¹' Ici 0 with hZ
  have hZc : IsCompact Z :=
    isCompact_Icc.inter_right (isClosed_Ici.preimage (tdD_continuous a b t))
  have hzZ : z ∈ Z := ⟨hz, hzd⟩
  obtain ⟨z1, hz1, hmin⟩ := hZc.exists_isMinOn ⟨z, hzZ⟩ (tdf_continuous a b t).continuousOn
  refine ⟨z1, hz1.1, hz1.2, hmin hzZ, ?_⟩
  by_cases e2 : z1 = 2
  · exact Or.inl e2
  by_cases e3 : z1 = 2.52
  · exact Or.inr (Or.inl e3)
  by_cases e4 : tdD a b t z1 = 0
  · exact Or.inr (Or.inr (Or.inl e4))
  right; right; right
  have h1 : 2 < z1 := lt_of_le_of_ne hz1.1.1 (Ne.symm e2)
  have h2 : z1 < 2.52 := lt_of_le_of_ne hz1.1.2 e3
  have hD : 0 < tdD a b t z1 := lt_of_le_of_ne hz1.2 (Ne.symm e4)
  -- `z1` is a local minimum
  have hnhds : Z ∈ 𝓝 z1 := by
    have hopen : IsOpen (Ioo 2 2.52 ∩ (tdD a b t) ⁻¹' Ioi 0) :=
      isOpen_Ioo.inter (isOpen_Ioi.preimage (tdD_continuous a b t))
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨⟨h1, h2⟩, hD⟩) ?_
    intro y hy
    exact ⟨⟨hy.1.1.le, hy.1.2.le⟩, show 0 ≤ tdD a b t y from le_of_lt hy.2⟩
  have hlm : IsLocalMin (tdf a b t) z1 := hmin.isLocalMin hnhds
  have hz0 : 0 < z1 := by linarith
  have hs : 0 < √(tdD a b t z1) := Real.sqrt_pos.mpr hD
  have hN1 : tdN1 a b t z1 = 0 := by
    have h := hlm.hasDerivAt_eq_zero (tdf_hasDerivAt a b t hD)
    rcases div_eq_zero_iff.mp h with h | h
    · exact h
    · linarith
  have hN2 : 0 ≤ tdN2 a b t z1 := by
    by_contra hc
    push Not at hc
    exact td_not_min a b t hD hN1 hc hlm
  -- the entries `9692636487` and `6877738680`
  have bx : 4 ≤ z1 ^ 2 ∧ z1 ^ 2 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  have e4' : (4 : ℝ) ≤ 4 ∧ (4 : ℝ) ≤ 4 := ⟨le_rfl, le_rfl⟩
  have E1 := h224 (z1 ^ 2) a b t 4 4 bx ha hb ht e4' e4'
  have E2 := h135 (z1 ^ 2) a b t 4 4 bx ha hb ht e4' e4'
  rw [D2_eq_tdN2 a b t hz0] at E1 E2
  rw [D1_eq_tdN1 a b t hz0, taud_eq_tdf a b t hz0] at E2
  simp only [Ineq.unit6] at E1 E2
  have hDe : Ineq.delta_x (z1 ^ 2) a b t 4 4 = tdD a b t z1 := rfl
  rw [hDe] at E1 E2
  have h15 : 15 < tdD a b t z1 := by
    rcases E1 with E1 | E1 | E1 <;> linarith
  rcases E2 with E2 | E2 | E2 | E2 | E2 <;> linarith

/-! ## The regimes of an outer simplex -/

theorem h6mu_nonneg {a b : ℝ} (ha : 4 ≤ a ∧ a ≤ 6.3504) (hb : 4 ≤ b ∧ b ≤ 6.3504) : 0 ≤ h6mu a b := by
  have hsa : √a ≤ 2.52 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [ha.2]
  have hsb : √b ≤ 2.52 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [hb.2]
  unfold h6mu Ineq.mu_y
  linarith

/-- `√` lies above its secant on `[16, 100]`. -/
theorem h6_secant {D : ℝ} (h1 : 16 ≤ D) (h2 : D ≤ 100) : (D - 16) / 14 + 4 ≤ √D := by
  have hs1 : 4 ≤ √D := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hs2 : √D ≤ 10 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have hsq : √D ^ 2 = D := Real.sq_sqrt (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hs2)]

/-- **The regimes** (step (c) of `6T1`): an outer simplex with `Δ > 0` has `τ ≥ β_r` for a regime `r ≤ 4` whose
condition holds. -/
theorem h6_outer (h030 : Ineq.Entry0030) (h185 : Ineq.Entry0185) (h820 : Ineq.Entry0820)
    (h821 : Ineq.Entry0821) (h822 : Ineq.Entry0822) (h224 : Ineq.Entry0224) (h135 : Ineq.Entry0135)
    {a b t z : ℝ} (ha : 4 ≤ a ∧ a ≤ 6.3504) (hb : 4 ≤ b ∧ b ≤ 6.3504)
    (ht : 3.01 * 3.01 ≤ t ∧ t ≤ 3.915 * 3.915) (hz : 2 ≤ z ∧ z ≤ 2.52)
    (hΔ : 0 < Ineq.delta_x (z ^ 2) a b t 4 4) :
    ∃ r, r ≤ 4 ∧ h6RegC r a b t ∧ h6RegB r a b t ≤ tauTri ⟨z ^ 2, a, b, t, 4, 4⟩ := by
  by_cases h0 : 0 ≤ tauTri ⟨z ^ 2, a, b, t, 4, 4⟩
  · exact ⟨1, by norm_num, trivial, h0⟩
  push Not at h0
  have hz0 : 0 < z := by linarith [hz.1]
  have bz : 4 ≤ z ^ 2 ∧ z ^ 2 ≤ 6.3504 := ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
  have hlt := outer_taud_lt h030 h185 h820 h821 h822 bz ha hb ht hΔ
  rw [taud_eq_tdf a b t hz0] at hlt
  have hD : 0 < tdD a b t z := hΔ
  have hD0 : 0 < tdD a b t 2 := h6_D0_pos ha hb ht hz.1 hD
  have ht0 : 0 < t := by linarith [ht.1]
  obtain ⟨z1, hz1, hz1D, hz1le, hcase⟩ := h6_taud_min h224 h135 ha hb ht hz hD.le
  have hmu : 0 ≤ h6mu a b := h6mu_nonneg ha hb
  rcases hcase with e | e | e | e
  · -- `z₁ = 2`: the regimes `2`, `3`, `4`
    subst e
    have hf : tdf a b t 2 = h6mu a b * √(h6D0 a b t) - Ineq.sol0 := by
      rw [tdf_two, h6mu_eq, h6D0_eq]
    rw [hf] at hz1le
    rcases le_or_gt 100 (h6D0 a b t) with h100 | h100
    · refine ⟨2, by norm_num, h100, ?_⟩
      show h6mu a b * √(h6D0 a b t) - Ineq.sol0 ≤ _
      linarith
    rcases le_or_gt 16 (h6D0 a b t) with h16 | h16
    · refine ⟨3, by norm_num, ⟨h16, h100.le⟩, ?_⟩
      show h6mu a b * ((h6D0 a b t - 16) / 14 + 4) - Ineq.sol0 ≤ _
      have hs := mul_le_mul_of_nonneg_left (h6_secant h16 h100.le) hmu
      linarith
    · refine ⟨4, le_rfl, ⟨by rw [h6D0_eq]; exact hD0.le, h16.le⟩, ?_⟩
      show -Ineq.sol0 ≤ _
      have := mul_nonneg hmu (Real.sqrt_nonneg (h6D0 a b t))
      linarith
  · -- `z₁ = 2h₀`: `τ_d ≥ 0`
    subst e
    have := (tdf_252_nonneg (t := t) ha hb).1
    linarith
  · -- `Δ = 0` at `z₁`: the regime `0`
    have hr := td_root ht0 hD0 hz1.1 e
    have hf := tdf_root0 ht0 hD0 hz1.1 e
    refine ⟨0, by norm_num, ⟨by rw [h6D0_eq]; exact hD0.le, ?_⟩, ?_⟩
    · rw [h6DH_eq]
      rcases lt_or_eq_of_le hz1.2 with h | h
      · exact (hr.2 h).le
      · rw [← h]
        exact e.le
    · show Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 a b t 4 4) ≤ _
      linarith
  · -- `τ_d > 0` at an interior critical point
    linarith

end Kepler

#print axioms Kepler.h6_outer
