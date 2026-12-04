import Kepler.Analytic.Graph.Rot

/-!
# Lemma `empty-triangle` of the text

For an admissible graph `G`, a node `v`, an edge `[v, u]` and a node `w` with `det(v, u, w) > 0` such that

* no edge at `v` leaves `v` strictly between `u` and `w` (`sec`), and
* the arc `[v, w]` behaves like an edge: no node lies in its open cone, and no edge other than `[v, w]`
  meets that open cone (`vw_node`, `vw_edge`),

the triangle `T = cone(v, u, w)` is empty (`ETHyp.empty_triangle`): no node lies in `T°` (the points with
coordinates `λ ≥ 0, μ > 0, ν > 0`), no edge meets the interior of `T`, and if `[u, w]` is not an edge, no edge
meets the open arc `(u, w)`. The text states this for an edge `[v, w]` with `w` the neighbour of `v` that follows
`u`; the form here is the one the induction over the fan of a facial walk needs (there `[v, w]` is a diagonal).

Coordinates: `det(v,u,w) • x = det(x,u,w) • v + det(v,x,w) • u + det(v,u,x) • w` (Cramer's rule).
-/

namespace Kepler

open Set Classical GGraph
open scoped Real RealInnerProductSpace

/-! ## Linear algebra -/

theorem det3_lin1 (a b y z : R3) (α β : ℝ) :
    det3 (α • a + β • b) y z = α * det3 a y z + β * det3 b y z := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem det3_lin2 (x a b z : R3) (α β : ℝ) :
    det3 x (α • a + β • b) z = α * det3 x a z + β * det3 x b z := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem det3_lin3 (x y a b : R3) (α β : ℝ) :
    det3 x y (α • a + β • b) = α * det3 x y a + β * det3 x y b := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem det3_self12 (a c : R3) : det3 a a c = 0 := by simp only [det3]; ring
theorem det3_self13 (a b : R3) : det3 a b a = 0 := by simp only [det3]; ring
theorem det3_swap23 (a b c : R3) : det3 a c b = -det3 a b c := by simp only [det3]; ring
theorem det3_swap12 (a b c : R3) : det3 b a c = -det3 a b c := by simp only [det3]; ring
theorem det3_zero1 (b c : R3) : det3 0 b c = 0 := by simp [det3]

theorem cross_comb (u w : R3) (p q r s : ℝ) :
    cross (p • u + q • w) (r • u + s • w) = (p * s - q * r) • cross u w := by
  ext i
  fin_cases i <;> simp <;> ring

theorem cross_smul_smul (a b : R3) (D : ℝ) : cross (D • a) (D • b) = (D * D) • cross a b := by
  ext i
  fin_cases i <;> simp <;> ring

theorem cross_ne_zero_of_indep {a b : R3} (h : Indep2 a b) : cross a b ≠ 0 := by
  intro h0
  apply h
  rw [← norm_cross_sq, h0, norm_zero]
  ring

theorem Indep2.symm {a b : R3} (h : Indep2 a b) : Indep2 b a := by
  unfold Indep2 at *
  rw [real_inner_comm, mul_comm]
  exact h

theorem indep_of_det12 {a b c : R3} (h : det3 a b c ≠ 0) : Indep2 a b := by
  intro h0
  apply h
  have h1 : ‖cross a b‖ ^ 2 = 0 := by rw [norm_cross_sq]; exact h0
  have h2 : cross a b = 0 := by simpa using h1
  rw [det3_eq_inner_cross, h2, inner_zero_right]

theorem indep_of_det23 {a b c : R3} (h : det3 a b c ≠ 0) : Indep2 b c :=
  indep_of_det12 (by rw [det3_cyc]; exact h)

theorem indep_of_det13 {a b c : R3} (h : det3 a b c ≠ 0) : Indep2 a c :=
  (indep_of_det12 (a := c) (b := a) (c := b) (by rw [det3_cyc, det3_cyc]; exact h)).symm

theorem cone2_comm {a b q : R3} (h : q ∈ cone2 a b) : q ∈ cone2 b a := by
  obtain ⟨s, t, hs, ht, rfl⟩ := h
  exact ⟨t, s, ht, hs, add_comm _ _⟩

theorem cone2_smul {a b q : R3} (h : q ∈ cone2 a b) {r : ℝ} (hr : 0 ≤ r) : r • q ∈ cone2 a b := by
  obtain ⟨s, t, hs, ht, rfl⟩ := h
  exact ⟨r * s, r * t, mul_nonneg hr hs, mul_nonneg hr ht, by rw [smul_add, smul_smul, smul_smul]⟩

/-! ## Real lemmas -/

theorem exists_small_pos {f g a b : ℝ} (hf : 0 < f) (hg : 0 < g) :
    ∃ t : ℝ, 0 < t ∧ 0 < f + t * a ∧ 0 < g + t * b := by
  have hK : 0 < |a| + |b| + 1 := by positivity
  have hm : 0 < min f g := lt_min hf hg
  have hmf := min_le_left f g
  have hmg := min_le_right f g
  have ht : 0 < min f g / (|a| + |b| + 1) := div_pos hm hK
  refine ⟨min f g / (|a| + |b| + 1), ht, ?_, ?_⟩
  · have h1 : min f g / (|a| + |b| + 1) * |a| < f := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hK]
      nlinarith [abs_nonneg a, abs_nonneg b, mul_le_mul_of_nonneg_right hmf (abs_nonneg a)]
    have h2 : 0 ≤ min f g / (|a| + |b| + 1) * (a + |a|) :=
      mul_nonneg ht.le (by linarith [neg_abs_le a])
    nlinarith
  · have h1 : min f g / (|a| + |b| + 1) * |b| < g := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hK]
      nlinarith [abs_nonneg a, abs_nonneg b, mul_le_mul_of_nonneg_right hmg (abs_nonneg b)]
    have h2 : 0 ≤ min f g / (|a| + |b| + 1) * (b + |b|) :=
      mul_nonneg ht.le (by linarith [neg_abs_le b])
    nlinarith

/-- Leaving a triangle from an interior point towards a vertex outside its interior. -/
theorem exit_point {α β A1 A2 A3 B1 B2 B3 : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h1 : 0 < α * A1 + β * B1) (h2 : 0 < α * A2 + β * B2) (h3 : 0 < α * A3 + β * B3)
    (hA : ¬ (0 < A1 ∧ 0 < A2 ∧ 0 < A3)) :
    ∃ γ, 0 ≤ γ ∧ γ < β ∧ 0 ≤ α * A1 + γ * B1 ∧ 0 ≤ α * A2 + γ * B2 ∧ 0 ≤ α * A3 + γ * B3 ∧
      (α * A1 + γ * B1 = 0 ∨ α * A2 + γ * B2 = 0 ∨ α * A3 + γ * B3 = 0) := by
  -- the parameter where a coordinate vanishes
  have key : ∀ A B : ℝ, 0 < α * A + β * B →
      ∃ g, 0 ≤ g ∧ g < β ∧ (A ≤ 0 → 0 < B ∧ α * A + g * B = 0) ∧ (0 < A → g = 0) ∧
        ∀ γ, 0 ≤ γ → γ < β → g ≤ γ → 0 ≤ α * A + γ * B := by
    intro A B hAB
    by_cases hA0 : A ≤ 0
    · have hB : 0 < B := by
        by_contra hB; push Not at hB
        nlinarith
      refine ⟨-α * A / B, div_nonneg (by nlinarith) hB.le, ?_, fun _ => ⟨hB, ?_⟩,
        fun h => absurd h (not_lt.mpr hA0), fun γ _ _ hg => ?_⟩
      · rw [div_lt_iff₀ hB]; linarith
      · field_simp; ring
      · have := mul_le_mul_of_nonneg_right hg hB.le
        rw [div_mul_cancel₀ _ hB.ne'] at this
        linarith
    · push Not at hA0
      refine ⟨0, le_rfl, hβ, fun h => absurd hA0 (not_lt.mpr h), fun _ => rfl, fun γ hγ hγβ _ => ?_⟩
      by_cases hB : 0 ≤ B
      · nlinarith
      · push Not at hB
        nlinarith
  obtain ⟨g1, g10, g1β, g1n, g1p, g1m⟩ := key A1 B1 h1
  obtain ⟨g2, g20, g2β, g2n, g2p, g2m⟩ := key A2 B2 h2
  obtain ⟨g3, g30, g3β, g3n, g3p, g3m⟩ := key A3 B3 h3
  set γ := max (max g1 g2) g3 with hγ
  have hγ0 : 0 ≤ γ := le_trans g10 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hγβ : γ < β := max_lt (max_lt g1β g2β) g3β
  have k1 : g1 ≤ γ := le_trans (le_max_left _ _) (le_max_left _ _)
  have k2 : g2 ≤ γ := le_trans (le_max_right _ _) (le_max_left _ _)
  have k3 : g3 ≤ γ := le_max_right _ _
  refine ⟨γ, hγ0, hγβ, g1m γ hγ0 hγβ k1, g2m γ hγ0 hγβ k2, g3m γ hγ0 hγβ k3, ?_⟩
  -- a coordinate vanishes at `γ`
  have hz : ∀ (A B g : ℝ), (A ≤ 0 → 0 < B ∧ α * A + g * B = 0) → (0 < A → g = 0) → g = γ →
      (A ≤ 0 → α * A + γ * B = 0) := by
    intro A B g hn _ hg hA0
    rw [← hg]; exact (hn hA0).2
  -- if the maximum is attained at a coordinate with `A > 0`, then `γ = 0` and some `A ≤ 0` has `g = 0`
  have hzero : γ = 0 → ∀ (A B g : ℝ), 0 ≤ g → g ≤ γ → (A ≤ 0 → 0 < B ∧ α * A + g * B = 0) → A ≤ 0 →
      α * A + γ * B = 0 := by
    intro h0 A B g hg0 hgγ hn hA0
    have : g = 0 := le_antisymm (h0 ▸ hgγ) hg0
    have e := (hn hA0).2
    rw [this] at e
    rw [h0]; exact e
  rcases max_choice (max g1 g2) g3 with hm | hm <;> [rcases max_choice g1 g2 with hm' | hm'; skip]
  · -- γ = g1
    have hg : g1 = γ := by rw [hγ, hm, hm']
    by_cases hA1 : A1 ≤ 0
    · exact Or.inl (hz A1 B1 g1 g1n g1p hg hA1)
    · push Not at hA1
      have h0 : γ = 0 := by rw [← hg]; exact g1p hA1
      by_cases hA2 : A2 ≤ 0
      · exact Or.inr (Or.inl (hzero h0 A2 B2 g2 g20 k2 g2n hA2))
      · by_cases hA3 : A3 ≤ 0
        · exact Or.inr (Or.inr (hzero h0 A3 B3 g3 g30 k3 g3n hA3))
        · push Not at hA2 hA3; exact absurd ⟨hA1, hA2, hA3⟩ hA
  · -- γ = g2
    have hg : g2 = γ := by rw [hγ, hm, hm']
    by_cases hA2 : A2 ≤ 0
    · exact Or.inr (Or.inl (hz A2 B2 g2 g2n g2p hg hA2))
    · push Not at hA2
      have h0 : γ = 0 := by rw [← hg]; exact g2p hA2
      by_cases hA1 : A1 ≤ 0
      · exact Or.inl (hzero h0 A1 B1 g1 g10 k1 g1n hA1)
      · by_cases hA3 : A3 ≤ 0
        · exact Or.inr (Or.inr (hzero h0 A3 B3 g3 g30 k3 g3n hA3))
        · push Not at hA1 hA3; exact absurd ⟨hA1, hA2, hA3⟩ hA
  · -- γ = g3
    have hg : g3 = γ := by rw [hγ, hm]
    by_cases hA3 : A3 ≤ 0
    · exact Or.inr (Or.inr (hz A3 B3 g3 g3n g3p hg hA3))
    · push Not at hA3
      have h0 : γ = 0 := by rw [← hg]; exact g3p hA3
      by_cases hA1 : A1 ≤ 0
      · exact Or.inl (hzero h0 A1 B1 g1 g10 k1 g1n hA1)
      · by_cases hA2 : A2 ≤ 0
        · exact Or.inr (Or.inl (hzero h0 A2 B2 g2 g20 k2 g2n hA2))
        · push Not at hA1 hA2; exact absurd ⟨hA1, hA2, hA3⟩ hA

/-- Leaving the open quadrant `μ, ν > 0` along a segment from a point inside. -/
theorem exit2 {μ ν Y2 Y3 : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (hY : ¬ (0 < Y2 ∧ 0 < Y3)) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 < β ∧ 0 ≤ α * μ + β * Y2 ∧ 0 ≤ α * ν + β * Y3 ∧
      (α * μ + β * Y2 = 0 ∨ α * ν + β * Y3 = 0) := by
  by_cases h2 : Y2 ≤ 0
  · by_cases h3 : 0 ≤ -Y2 * ν + μ * Y3
    · exact ⟨-Y2, μ, by linarith, hμ, by linarith [show -Y2 * μ + μ * Y2 = 0 by ring], h3,
        Or.inl (by ring)⟩
    · push Not at h3
      have hY3 : Y3 < 0 := by nlinarith
      exact ⟨-Y3, ν, by linarith, hν, by linarith, by linarith [show -Y3 * ν + ν * Y3 = 0 by ring],
        Or.inr (by ring)⟩
  · push Not at h2
    have hY3 : Y3 ≤ 0 := by
      by_contra hc; push Not at hc; exact hY ⟨h2, hc⟩
    exact ⟨-Y3, ν, by linarith, hν, by nlinarith, by linarith [show -Y3 * ν + ν * Y3 = 0 by ring],
      Or.inr (by ring)⟩

/-- In the plane of `u, w`: a cone of two vectors outside the open quadrant of `u, w` that meets the open quadrant
contains `u` and `w`. -/
theorem planar_cone {u w a b : R3} {D a2 a3 b2 b3 α β : ℝ} (hD : 0 < D)
    (ha : D • a = a2 • u + a3 • w) (hb : D • b = b2 • u + b3 • w)
    (hd : 0 < a2 * b3 - a3 * b2) (hα : 0 < α) (hβ : 0 < β)
    (hp2 : 0 < α * a2 + β * b2) (hp3 : 0 < α * a3 + β * b3)
    (hna : ¬ (0 < a2 ∧ 0 < a3)) (hnb : ¬ (0 < b2 ∧ 0 < b3)) :
    u ∈ cone2 a b ∧ w ∈ cone2 a b := by
  have e1 : a2 * (α * a3 + β * b3) - a3 * (α * a2 + β * b2) = β * (a2 * b3 - a3 * b2) := by ring
  have e2 : (α * a2 + β * b2) * b3 - (α * a3 + β * b3) * b2 = α * (a2 * b3 - a3 * b2) := by ring
  have f1 : 0 < a2 * (α * a3 + β * b3) - a3 * (α * a2 + β * b2) := by rw [e1]; exact mul_pos hβ hd
  have f2 : 0 < (α * a2 + β * b2) * b3 - (α * a3 + β * b3) * b2 := by rw [e2]; exact mul_pos hα hd
  have hA2 : 0 < a2 := by
    by_contra h; push Not at h
    have k1 : a2 * (α * a3 + β * b3) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hp3.le
    have ha3 : a3 < 0 := by
      by_contra hc; push Not at hc
      have := mul_nonneg hc hp2.le
      linarith
    have k2 : α * a2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα.le h
    have k3 : α * a3 < 0 := mul_neg_of_pos_of_neg hα ha3
    have hb2 : 0 < b2 := by
      by_contra hc; push Not at hc
      have := mul_nonpos_of_nonneg_of_nonpos hβ.le hc
      linarith
    have hb3 : 0 < b3 := by
      by_contra hc; push Not at hc
      have := mul_nonpos_of_nonneg_of_nonpos hβ.le hc
      linarith
    exact hnb ⟨hb2, hb3⟩
  have hA3 : a3 ≤ 0 := by
    by_contra h; push Not at h; exact hna ⟨hA2, h⟩
  have hB3 : 0 < b3 := by
    by_contra h; push Not at h
    have k1 : (α * a2 + β * b2) * b3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp2.le h
    have hb2 : b2 < 0 := by
      by_contra hc; push Not at hc
      have := mul_nonneg hp3.le hc
      linarith
    have k2 : β * b2 < 0 := mul_neg_of_pos_of_neg hβ hb2
    have k3 : β * b3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le h
    have ha2 : 0 < a2 := hA2
    have ha3 : 0 < a3 := by
      by_contra hc; push Not at hc
      have := mul_nonpos_of_nonneg_of_nonpos hα.le hc
      linarith
    exact hna ⟨ha2, ha3⟩
  have hB2 : b2 ≤ 0 := by
    by_contra h; push Not at h; exact hnb ⟨h, hB3⟩
  set d := a2 * b3 - a3 * b2 with hd_def
  have hdu : d • u = b3 • (D • a) - a3 • (D • b) := by rw [ha, hb, hd_def]; module
  have hdw : d • w = a2 • (D • b) - b2 • (D • a) := by rw [ha, hb, hd_def]; module
  have hdi : 0 ≤ d⁻¹ := inv_nonneg.mpr hd.le
  constructor
  · refine ⟨d⁻¹ * b3 * D, -(d⁻¹ * a3 * D), mul_nonneg (mul_nonneg hdi hB3.le) hD.le, ?_, ?_⟩
    · have := mul_nonneg (mul_nonneg hdi (neg_nonneg.mpr hA3)) hD.le
      linarith [show d⁻¹ * (-a3) * D = -(d⁻¹ * a3 * D) by ring]
    · calc u = d⁻¹ • (d • u) := (inv_smul_smul₀ hd.ne' u).symm
        _ = d⁻¹ • (b3 • (D • a) - a3 • (D • b)) := by rw [hdu]
        _ = _ := by module
  · refine ⟨-(d⁻¹ * b2 * D), d⁻¹ * a2 * D, ?_, mul_nonneg (mul_nonneg hdi hA2.le) hD.le, ?_⟩
    · have := mul_nonneg (mul_nonneg hdi (neg_nonneg.mpr hB2)) hD.le
      linarith [show d⁻¹ * (-b2) * D = -(d⁻¹ * b2 * D) by ring]
    · calc w = d⁻¹ • (d • w) := (inv_smul_smul₀ hd.ne' w).symm
        _ = d⁻¹ • (a2 • (D • b) - b2 • (D • a)) := by rw [hdw]
        _ = _ := by module

/-! ## The hypotheses of the lemma -/

/-- The hypotheses of Lemma `empty-triangle` for the triangle `cone(v, u, w)`. -/
structure ETHyp (G : GGraph) (v u w : R3) : Prop where
  adm : G.Adm
  vN : v ∈ G.N
  vu : G.E v u
  wN : w ∈ G.N
  D : 0 < det3 v u w
  sec : ∀ x, G.E v x → ¬ (0 < det3 v u x ∧ 0 < det3 v x w)
  vw_node : ∀ x ∈ G.N, x ∉ GGraph.ocone2 v w
  vw_edge : ∀ a b, G.E a b → ¬ (a = v ∧ b = w) → ¬ (a = w ∧ b = v) → ∀ p ∈ cone2 a b, p ∉ GGraph.ocone2 v w

variable {G : GGraph} {v u w : R3}

/-- An edge at `v` has no point strictly between the sides `[v, u]` and `[v, w]`. -/
theorem ETHyp.claimD (h : ETHyp G v u w) {b q : R3} (hvb : G.E v b) (hq : q ∈ cone2 v b)
    (h2 : 0 < det3 v q w) (h3 : 0 < det3 v u q) : False := by
  obtain ⟨s, t, hs, ht, rfl⟩ := hq
  rw [det3_lin2, det3_self12, mul_zero, zero_add] at h2
  rw [det3_lin3, det3_self13, mul_zero, zero_add] at h3
  exact h.sec b hvb ⟨pos_of_mul_pos_right h3 ht, pos_of_mul_pos_right h2 ht⟩

/-- A point of an edge not at `v` that lies on the boundary of `T` but off the line of `u, w` is impossible. -/
theorem ETHyp.claimC (h : ETHyp G v u w) {a b q : R3} (hab : G.E a b) (hav : a ≠ v) (hbv : b ≠ v)
    (hq : q ∈ cone2 a b) (h1 : 0 < det3 q u w) (h2 : 0 ≤ det3 v q w) (h3 : 0 ≤ det3 v u q)
    (h0 : det3 v q w = 0 ∨ det3 v u q = 0) : False := by
  have hD := h.D
  have hpre := h.adm.pre
  have hcr := cramer v u w q
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [det3_zero1] at h1
    exact lt_irrefl _ h1
  have hray : q ∉ GGraph.ray u := by
    rintro ⟨r, _, rfl⟩
    rw [det3_smul1, det3_self12, mul_zero] at h1
    exact lt_irrefl _ h1
  rcases h0 with h0 | h0
  · rw [h0, zero_smul, add_zero] at hcr
    rcases h3.lt_or_eq with h3 | h3
    · apply h.vw_edge a b hab (fun h' => hav h'.1) (fun h' => hbv h'.2) q hq
      refine ⟨det3 q u w / det3 v u w, det3 v u q / det3 v u w, div_pos h1 hD, div_pos h3 hD, ?_⟩
      calc q = (det3 v u w)⁻¹ • (det3 v u w • q) := (inv_smul_smul₀ hD.ne' q).symm
        _ = _ := by rw [hcr]; module
    · rw [← h3, zero_smul, add_zero] at hcr
      have hv : v ∈ cone2 a b := by
        have e : v = (det3 v u w / det3 q u w) • q := by
          calc v = (det3 q u w)⁻¹ • (det3 q u w • v) := (inv_smul_smul₀ h1.ne' v).symm
            _ = (det3 q u w)⁻¹ • (det3 v u w • q) := by rw [hcr]
            _ = _ := by rw [smul_smul]; congr 1; ring
        rw [e]
        exact cone2_smul hq (div_pos hD h1).le
      exact hpre.node_off_edge a b v hab h.vN (Ne.symm hav) (Ne.symm hbv) hv
  · rw [h0, zero_smul, add_zero] at hcr
    have hq' : q ∈ cone2 u v := by
      refine cone2_comm ⟨det3 q u w / det3 v u w, det3 v q w / det3 v u w, (div_pos h1 hD).le,
        div_nonneg h2 hD.le, ?_⟩
      calc q = (det3 v u w)⁻¹ • (det3 v u w • q) := (inv_smul_smul₀ hD.ne' q).symm
        _ = _ := by rw [hcr]; module
    have huv : G.E u v := hpre.symm v u h.vu
    by_cases hau : a = u
    · rw [hau] at hab hq
      exact hray (hpre.edges_common u b v hab huv hbv ⟨hq, hq'⟩)
    by_cases hbu : b = u
    · rw [hbu] at hab hq
      exact hray (hpre.edges_common u a v (hpre.symm a u hab) huv hav ⟨cone2_comm hq, hq'⟩)
    have := hpre.edges_disjoint a b v u hab h.vu hav hau hbv hbu
    have hmem : q ∈ cone2 a b ∩ cone2 v u := ⟨hq, cone2_comm hq'⟩
    rw [this] at hmem
    exact hq0 hmem

/-- **No node lies in `T°`.** -/
theorem ETHyp.no_node (h : ETHyp G v u w) :
    ∀ x ∈ G.N, ¬ (0 ≤ det3 x u w ∧ 0 < det3 v x w ∧ 0 < det3 v u x) := by
  by_contra hcon
  push Not at hcon
  have hD := h.D
  have hpre := h.adm.pre
  set S := G.N.filter (fun x => 0 ≤ det3 x u w ∧ 0 < det3 v x w ∧ 0 < det3 v u x) with hS
  have hSne : S.Nonempty := by
    obtain ⟨x, hx, hx'⟩ := hcon
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hx'⟩⟩
  obtain ⟨x, hxS, hmin⟩ :=
    Finset.exists_min_image S (fun y => det3 v y w / (det3 y u w + det3 v y w)) hSne
  rw [Finset.mem_filter] at hxS
  obtain ⟨hxN, hl, hμ, hν⟩ := hxS
  have key : ∀ p, det3 v u w * det3 x w p = det3 v x w * det3 p u w - det3 x u w * det3 v p w := by
    intro p; simp only [det3]; ring
  have hxv : x ≠ v := by
    rintro rfl
    rw [det3_self12] at hμ
    exact lt_irrefl _ hμ
  obtain ⟨y, hxy, hy⟩ := exists_nbr_det_pos h.adm hxN (indep_of_det23 hμ.ne')
  have hyN := (hpre.edge_mem x y hxy).2.1
  have hℓ : 0 < det3 v x w * det3 y u w - det3 x u w * det3 v y w := by
    rw [← key]; exact mul_pos hD hy
  by_cases hA : 0 < det3 v y w ∧ 0 < det3 v u y
  · -- `y` lies in `T°` with a smaller parameter
    obtain ⟨hy2, hy3⟩ := hA
    have hy1 : 0 < det3 y u w := by
      by_contra hc; push Not at hc
      have := mul_nonneg hl hy2.le
      have := mul_nonpos_of_nonneg_of_nonpos hμ.le hc
      linarith
    have hyS : y ∈ S := Finset.mem_filter.mpr ⟨hyN, hy1.le, hy2, hy3⟩
    have hle := hmin y hyS
    have hlt : det3 v y w / (det3 y u w + det3 v y w) < det3 v x w / (det3 x u w + det3 v x w) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    exact absurd hle (not_le.mpr hlt)
  · -- the edge `[x, y]` leaves `T_x` through `[v, u]` or `[v, w]`
    have hy' : ¬ (0 < det3 v y w ∧ 0 < det3 v u y) := hA
    obtain ⟨α, β, hα, hβ, k2, k3, kz⟩ := exit2 hμ hν hy'
    set q := α • x + β • y with hq
    have hqc : q ∈ cone2 x y := ⟨α, β, hα, hβ.le, rfl⟩
    have c1 : det3 q u w = α * det3 x u w + β * det3 y u w := det3_lin1 _ _ _ _ _ _
    have c2 : det3 v q w = α * det3 v x w + β * det3 v y w := det3_lin2 _ _ _ _ _ _
    have c3 : det3 v u q = α * det3 v u x + β * det3 v u y := det3_lin3 _ _ _ _ _ _
    have hℓq : 0 < det3 v x w * det3 q u w - det3 x u w * det3 v q w := by
      rw [c1, c2]
      have : det3 v x w * (α * det3 x u w + β * det3 y u w) - det3 x u w * (α * det3 v x w + β * det3 v y w)
          = β * (det3 v x w * det3 y u w - det3 x u w * det3 v y w) := by ring
      rw [this]; exact mul_pos hβ hℓ
    have hq2 : 0 ≤ det3 v q w := by rw [c2]; exact k2
    have hq3 : 0 ≤ det3 v u q := by rw [c3]; exact k3
    have hq1 : 0 < det3 q u w := by
      by_contra hc; push Not at hc
      have := mul_nonneg hl hq2
      have := mul_nonpos_of_nonneg_of_nonpos hμ.le hc
      linarith
    by_cases hyv : y = v
    · rw [hyv] at hxy
      exact h.sec x (hpre.symm x v hxy) ⟨hν, hμ⟩
    exact h.claimC hxy hxv hyv hqc hq1 hq2 hq3
      (by rcases kz with kz | kz; · left; rw [c2]; exact kz
          · right; rw [c3]; exact kz)

/-- **No edge meets the interior of `T`.** -/
theorem ETHyp.no_edge_int (h : ETHyp G v u w) {a b p : R3} (hab : G.E a b) (hp : p ∈ cone2 a b) :
    ¬ (0 < det3 p u w ∧ 0 < det3 v p w ∧ 0 < det3 v u p) := by
  rintro ⟨h1, h2, h3⟩
  have hpre := h.adm.pre
  by_cases hav : a = v
  · rw [hav] at hab hp
    exact h.claimD hab hp h2 h3
  by_cases hbv : b = v
  · rw [hbv] at hab hp
    exact h.claimD (hpre.symm a v hab) (cone2_comm hp) h2 h3
  have hno := h.no_node
  have haN := (hpre.edge_mem a b hab).1
  have hbN := (hpre.edge_mem a b hab).2.1
  obtain ⟨α, β, hα, hβ, rfl⟩ := hp
  rw [det3_lin1] at h1
  rw [det3_lin2] at h2
  rw [det3_lin3] at h3
  have hα' : 0 < α := by
    rcases hα.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      rw [← h'] at h1 h2 h3
      simp only [zero_mul, zero_add] at h1 h2 h3
      exact hno b hbN ⟨(pos_of_mul_pos_right h1 hβ).le, pos_of_mul_pos_right h2 hβ,
        pos_of_mul_pos_right h3 hβ⟩
  have hβ' : 0 < β := by
    rcases hβ.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      rw [← h'] at h1 h2 h3
      simp only [zero_mul, add_zero] at h1 h2 h3
      exact hno a haN ⟨(pos_of_mul_pos_right h1 hα).le, pos_of_mul_pos_right h2 hα,
        pos_of_mul_pos_right h3 hα⟩
  have hA : ¬ (0 < det3 a u w ∧ 0 < det3 v a w ∧ 0 < det3 v u a) := fun ⟨x1, x2, x3⟩ =>
    hno a haN ⟨x1.le, x2, x3⟩
  have hB : ¬ (0 < det3 b u w ∧ 0 < det3 v b w ∧ 0 < det3 v u b) := fun ⟨x1, x2, x3⟩ =>
    hno b hbN ⟨x1.le, x2, x3⟩
  -- the exit point towards `a`
  obtain ⟨γ, hγ0, hγβ, e1, e2, e3, ez⟩ := exit_point hα' hβ' h1 h2 h3 hA
  have c1 : α * det3 a u w + γ * det3 b u w = 0 := by
    by_contra hne
    have hpos : 0 < α * det3 a u w + γ * det3 b u w := lt_of_le_of_ne e1 (Ne.symm hne)
    apply h.claimC hab hav hbv ⟨α, γ, hα, hγ0, rfl⟩ (by rw [det3_lin1]; exact hpos)
      (by rw [det3_lin2]; exact e2) (by rw [det3_lin3]; exact e3)
    rcases ez with ez | ez | ez
    · exact absurd ez hne
    · left; rw [det3_lin2]; exact ez
    · right; rw [det3_lin3]; exact ez
  -- the exit point towards `b`
  obtain ⟨δ, hδ0, hδα, f1, f2, f3, fz⟩ :=
    exit_point (A1 := det3 b u w) (A2 := det3 v b w) (A3 := det3 v u b) (B1 := det3 a u w)
      (B2 := det3 v a w) (B3 := det3 v u a) hβ' hα' (by linarith) (by linarith) (by linarith) hB
  have c2 : δ * det3 a u w + β * det3 b u w = 0 := by
    by_contra hne
    have hpos : 0 < δ * det3 a u w + β * det3 b u w := by
      rcases (show 0 ≤ δ * det3 a u w + β * det3 b u w by linarith).lt_or_eq with h' | h'
      · exact h'
      · exact absurd h'.symm hne
    apply h.claimC hab hav hbv ⟨δ, β, hδ0, hβ, rfl⟩ (by rw [det3_lin1]; exact hpos)
      (by rw [det3_lin2]; linarith) (by rw [det3_lin3]; linarith)
    rcases fz with fz | fz | fz
    · exact absurd (by linarith) hne
    · left; rw [det3_lin2]; linarith
    · right; rw [det3_lin3]; linarith
  -- both exit points lie on the line of `u, w`, and so does the point between them
  have hk : (α * β - γ * δ) * det3 a u w = 0 := by linear_combination β * c1 - γ * c2
  have hpos : 0 < α * β - γ * δ := by
    nlinarith [mul_pos (sub_pos.mpr hδα) hβ', mul_nonneg hδ0 (sub_pos.mpr hγβ).le]
  have hA1 : det3 a u w = 0 := by
    rcases mul_eq_zero.mp hk with h' | h'
    · linarith
    · exact h'
  rw [hA1, mul_zero, zero_add] at c2
  have hB1 : det3 b u w = 0 := by
    rcases mul_eq_zero.mp c2 with h' | h'
    · linarith
    · exact h'
  rw [hA1, hB1] at h1
  simp at h1

/-- **No edge meets the open arc `(u, w)`**, unless `[u, w]` is an edge. -/
theorem ETHyp.no_edge_arc (h : ETHyp G v u w) (huw : ¬ G.E u w) {a b p : R3} (hab : G.E a b)
    (hp : p ∈ cone2 a b) : ¬ (det3 p u w = 0 ∧ 0 < det3 v p w ∧ 0 < det3 v u p) := by
  rintro ⟨h1, h2, h3⟩
  have hD := h.D
  have hpre := h.adm.pre
  have hno := h.no_node
  have haN := (hpre.edge_mem a b hab).1
  have hbN := (hpre.edge_mem a b hab).2.1
  obtain ⟨α, β, hα, hβ, rfl⟩ := hp
  rw [det3_lin1] at h1
  rw [det3_lin2] at h2
  rw [det3_lin3] at h3
  have hα' : 0 < α := by
    rcases hα.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      rw [← h'] at h1 h2 h3
      simp only [zero_mul, zero_add] at h1 h2 h3
      have hb2 := pos_of_mul_pos_right h2 hβ
      have hb3 := pos_of_mul_pos_right h3 hβ
      have hβ0 : β ≠ 0 := by rintro rfl; simp at h2
      have hb1 : det3 b u w = 0 := by
        rcases mul_eq_zero.mp h1 with h'' | h''
        · exact absurd h'' hβ0
        · exact h''
      exact hno b hbN ⟨hb1.ge, hb2, hb3⟩
  have hβ' : 0 < β := by
    rcases hβ.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      rw [← h'] at h1 h2 h3
      simp only [zero_mul, add_zero] at h1 h2 h3
      have ha2 := pos_of_mul_pos_right h2 hα
      have ha3 := pos_of_mul_pos_right h3 hα
      have ha1 : det3 a u w = 0 := by
        rcases mul_eq_zero.mp h1 with h'' | h''
        · linarith
        · exact h''
      exact hno a haN ⟨ha1.ge, ha2, ha3⟩
  by_cases hA1 : 0 < det3 a u w
  · obtain ⟨t, ht, k2, k3⟩ := exists_small_pos h2 h3 (a := det3 v a w) (b := det3 v u a)
    apply h.no_edge_int hab ⟨α + t, β, by linarith, hβ, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [det3_lin1]
      have e : (α + t) * det3 a u w + β * det3 b u w = (α * det3 a u w + β * det3 b u w) + t * det3 a u w := by
        ring
      rw [e, h1, zero_add]; exact mul_pos ht hA1
    · rw [det3_lin2]
      have e : (α + t) * det3 v a w + β * det3 v b w = (α * det3 v a w + β * det3 v b w) + t * det3 v a w := by
        ring
      rw [e]; exact k2
    · rw [det3_lin3]
      have e : (α + t) * det3 v u a + β * det3 v u b = (α * det3 v u a + β * det3 v u b) + t * det3 v u a := by
        ring
      rw [e]; exact k3
  by_cases hB1 : 0 < det3 b u w
  · obtain ⟨t, ht, k2, k3⟩ := exists_small_pos h2 h3 (a := det3 v b w) (b := det3 v u b)
    apply h.no_edge_int hab ⟨α, β + t, hα, by linarith, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [det3_lin1]
      have e : α * det3 a u w + (β + t) * det3 b u w = (α * det3 a u w + β * det3 b u w) + t * det3 b u w := by
        ring
      rw [e, h1, zero_add]; exact mul_pos ht hB1
    · rw [det3_lin2]
      have e : α * det3 v a w + (β + t) * det3 v b w = (α * det3 v a w + β * det3 v b w) + t * det3 v b w := by
        ring
      rw [e]; exact k2
    · rw [det3_lin3]
      have e : α * det3 v u a + (β + t) * det3 v u b = (α * det3 v u a + β * det3 v u b) + t * det3 v u b := by
        ring
      rw [e]; exact k3
  -- the edge lies in the plane of `u, w`
  push Not at hA1 hB1
  have hA0 : det3 a u w = 0 := by
    have := mul_nonpos_of_nonneg_of_nonpos hα hA1
    have := mul_nonpos_of_nonneg_of_nonpos hβ hB1
    have : α * det3 a u w = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · exact h'
  have hB0 : det3 b u w = 0 := by
    rw [hA0, mul_zero, zero_add] at h1
    rcases mul_eq_zero.mp h1 with h' | h'
    · linarith
    · exact h'
  have ha' : det3 v u w • a = det3 v a w • u + det3 v u a • w := by
    have := cramer v u w a
    rw [hA0, zero_smul, zero_add] at this
    exact this
  have hb' : det3 v u w • b = det3 v b w • u + det3 v u b • w := by
    have := cramer v u w b
    rw [hB0, zero_smul, zero_add] at this
    exact this
  have hna : ¬ (0 < det3 v a w ∧ 0 < det3 v u a) := fun ⟨x2, x3⟩ => hno a haN ⟨hA0.ge, x2, x3⟩
  have hnb : ¬ (0 < det3 v b w ∧ 0 < det3 v u b) := fun ⟨x2, x3⟩ => hno b hbN ⟨hB0.ge, x2, x3⟩
  -- `a, b` are independent, so the determinant of their coordinates is not zero
  have hd0 : det3 v a w * det3 v u b - det3 v u a * det3 v b w ≠ 0 := by
    intro hd0
    have hc := cross_smul_smul a b (det3 v u w)
    rw [ha', hb', cross_comb, hd0, zero_smul] at hc
    have : cross a b = 0 := by
      have hDD : det3 v u w * det3 v u w ≠ 0 := (mul_pos hD hD).ne'
      exact (smul_eq_zero.mp hc.symm).resolve_left hDD
    exact cross_ne_zero_of_indep (hpre.edge_indep a b hab) this
  have huN := (hpre.edge_mem v u h.vu).2.1
  have huw' : u ≠ w := by
    rintro rfl
    rw [det3_self23] at hD
    exact lt_irrefl _ hD
  have hcone : u ∈ cone2 a b ∧ w ∈ cone2 a b := by
    rcases lt_or_gt_of_ne hd0 with hd | hd
    · have := planar_cone hD hb' ha' (by linarith) hβ' hα' (by linarith) (by linarith) hnb hna
      exact ⟨cone2_comm this.1, cone2_comm this.2⟩
    · exact planar_cone hD ha' hb' hd hα' hβ' h2 h3 hna hnb
  have hu : u = a ∨ u = b := by
    by_contra hc; push Not at hc
    exact hpre.node_off_edge a b u hab huN hc.1 hc.2 hcone.1
  have hw : w = a ∨ w = b := by
    by_contra hc; push Not at hc
    exact hpre.node_off_edge a b w hab h.wN hc.1 hc.2 hcone.2
  rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
  · exact huw' rfl
  · exact huw hab
  · exact huw (hpre.symm _ _ hab)
  · exact huw' rfl

/-- **Lemma `empty-triangle`.** -/
theorem ETHyp.empty_triangle (h : ETHyp G v u w) :
    (∀ x ∈ G.N, ¬ (0 ≤ det3 x u w ∧ 0 < det3 v x w ∧ 0 < det3 v u x)) ∧
    (∀ a b, G.E a b → ∀ p ∈ cone2 a b, ¬ (0 < det3 p u w ∧ 0 < det3 v p w ∧ 0 < det3 v u p)) ∧
    (¬ G.E u w → ∀ a b, G.E a b → ∀ p ∈ cone2 a b, ¬ (det3 p u w = 0 ∧ 0 < det3 v p w ∧ 0 < det3 v u p)) :=
  ⟨h.no_node, fun _ _ hab _ hp => h.no_edge_int hab hp, fun huw _ _ hab _ hp => h.no_edge_arc huw hab hp⟩

end Kepler
