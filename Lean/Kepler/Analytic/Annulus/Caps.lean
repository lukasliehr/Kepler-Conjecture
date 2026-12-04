import Kepler.Analytic.Annulus.Disks
import Kepler.Analytic.Geom.PolyArea
import Kepler.Analytic.Annulus.Contra
import Kepler.Ineq.Statements
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Caps of a packing in the annulus (for Lemma `13-15`)

* Computation `alin` of the text from the entries of (C1): `alin1` (entries `1965189142 34`, `1965189142 a`),
  `alin2` (`8055810915`), `alin3` (`6096597438 a`, `6096597438 b`). The list functions `asnFnhk`, `asn797k`,
  `acs_sqrt_x1_d4`, `arclength_x_123'` are `k arcsin(cos g(h) sin(π/k))`, `k arcsin(cos 0.797 sin(π/k))`, `g(h) + π/6`
  and `arc(2h, 2, 2h0)`.
* `cap_strict`, `cap_contain`: the inequalities behind the facets of the polytope of Lemma `13-15` (with
  `q = u / cos a`: the point `q` is strictly exposed, and the cone of directions within `a` of `u` lies in the
  normal cone of `q`).
* `exists_saturated`: a packing in `𝔹` extends to one that leaves no room for another point (with an extra
  condition on the new points).
-/

namespace Kepler

open Set Classical
open scoped Real RealInnerProductSpace

/-! ## Computation `alin` -/

theorem asn_eq {x : ℝ} (h1 : -1 < x) (h2 : x < 1) : Ineq.asn x = Real.arcsin x := by
  unfold Ineq.asn
  rw [Real.arcsin_eq_arctan ⟨h1, h2⟩, sq]

theorem acs_eq {x : ℝ} (h1 : -1 < x) (h2 : x < 1) : Ineq.acs x = Real.arccos x := by
  unfold Ineq.acs
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_eq_arctan ⟨h1, h2⟩, sq]

theorem gdisk_bounds {h : ℝ} (h1 : 1 ≤ h) (h2 : h ≤ h0) : 0 < gdisk h ∧ gdisk h ≤ π / 6 := by
  have hh0 : h0 = 1.26 := rfl
  have hs3 : (1.26 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold gdisk
  constructor
  · have hc : Real.cos (π / 6) = √3 / 2 := Real.cos_pi_div_six
    have := Real.arccos_lt_arccos (x := h / 2) (y := √3 / 2) (by linarith) (by linarith) (by
      have : √3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith)
    rw [← hc, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at this
    linarith
  · have := Real.arccos_le_arccos (x := 1 / 2) (y := h / 2) (by linarith)
    rw [arccos_half] at this
    linarith

theorem cos_gdisk {h : ℝ} (h1 : 1 ≤ h) (h2 : h ≤ h0) :
    Real.cos (gdisk h) = h * Ineq.sqrt3 / 4 + √(1 - (h / 2) ^ 2) / 2 := by
  have hh0 : h0 = 1.26 := rfl
  unfold gdisk Ineq.sqrt3
  rw [Real.cos_sub, Real.cos_arccos (by linarith) (by nlinarith), Real.sin_arccos, Real.cos_pi_div_six,
    Real.sin_pi_div_six]
  ring

theorem reg_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < π / 2) {k : ℕ} (hk : 3 ≤ k) : 0 < reg a k := by
  have hπ := Real.pi_pos
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hb : 0 < π / k := div_pos hπ hkpos
  have hb2 : π / k ≤ π / 2 := div_le_div_of_nonneg_left hπ.le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ k))
  have hs : 0 < Real.sin (π / k) := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have hc1 : Real.cos a < 1 := by
    rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) ha0
  have hc0 : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha1⟩
  have hlt : Real.arcsin (Real.cos a * Real.sin (π / k)) < π / k := by
    have := Real.arcsin_lt_arcsin (x := Real.cos a * Real.sin (π / k)) (y := Real.sin (π / k))
      (by nlinarith) (by nlinarith) (Real.sin_le_one _)
    rwa [Real.arcsin_sin (by linarith) hb2] at this
  unfold reg
  have : (k : ℝ) * Real.arcsin (Real.cos a * Real.sin (π / k)) < k * (π / k) :=
    mul_lt_mul_of_pos_left hlt hkpos
  rw [mul_div_cancel₀ _ hkpos.ne'] at this
  linarith

theorem lfun_eq {h : ℝ} (h2 : h ≤ h0) : Ineq.lfun h = Lfun h := by
  rw [Lfun_of_le h2]; unfold Ineq.lfun; rfl

/-- **Computation `alin` (1).** -/
theorem alin1 (h23 : Ineq.Entry0023) (h24 : Ineq.Entry0024) {h : ℝ} (h1 : 1 ≤ h) (h2 : h ≤ h0) {k : ℕ}
    (hk : 3 ≤ k) : 0.591 - 0.0331 * k + 0.506 * Lfun h ≤ reg (gdisk h) k := by
  have h2' : h ≤ 1.26 := h2
  obtain ⟨g0, g1⟩ := gdisk_bounds h1 h2
  by_cases hk34 : k ≤ 34
  · have e := h24 h k 1 1 1 1 ⟨h1, h2'⟩ ⟨by exact_mod_cast hk, by exact_mod_cast hk34⟩ ⟨le_rfl, le_rfl⟩
      ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    simp only [Ineq.unit6, Ineq.proj_x2, Ineq.lfun_y1, Ineq.asnFnhk] at e
    rw [← cos_gdisk h1 h2, lfun_eq h2] at e
    have hx1 : Real.cos (gdisk h) * Real.sin (π / k) < 1 := by
      have : Real.cos (gdisk h) < 1 := by
        rw [← Real.cos_zero]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) g0
      nlinarith [Real.sin_le_one (π / k), Real.cos_nonneg_of_mem_Icc
        (show gdisk h ∈ Icc (-(π / 2)) (π / 2) by constructor <;> linarith [Real.pi_pos]),
        Real.neg_one_le_sin (π / k)]
    have hx0 : -1 < Real.cos (gdisk h) * Real.sin (π / k) := by
      have : 0 ≤ Real.sin (π / k) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ k)))
      have : 0 ≤ Real.cos (gdisk h) := Real.cos_nonneg_of_mem_Icc
        (show gdisk h ∈ Icc (-(π / 2)) (π / 2) by constructor <;> linarith [Real.pi_pos])
      nlinarith
    rw [asn_eq hx0 hx1] at e
    unfold reg
    linarith
  · push Not at hk34
    have e := h23 h 1 1 1 1 1 ⟨h1, h2'⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
      ⟨le_rfl, le_rfl⟩
    simp only [Ineq.unit6, Ineq.lfun_y1] at e
    rw [lfun_eq h2] at e
    have := reg_pos g0 (by linarith [Real.pi_pos]) hk
    have hk' : (34 : ℝ) ≤ k := by exact_mod_cast hk34.le
    linarith

/-- **Computation `alin` (2).** -/
theorem alin2 (h193 : Ineq.Entry0193) {h : ℝ} (h1 : 1 ≤ h) (h2 : h ≤ h0) :
    gdisk h + 0.797 < Real.arccos ((4 * h ^ 2 + 4 - (2 * h0) ^ 2) / (8 * h)) := by
  have h2' : h ≤ 1.26 := h2
  have hh0 : h0 = 1.26 := rfl
  have e := h193 (4 * h ^ 2) 4 (2 * 1.26 * 2 * 1.26) 1 1 1 ⟨by nlinarith, by nlinarith⟩ ⟨le_rfl, le_rfl⟩
    ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  simp only [Ineq.unit6, Ineq.acs_sqrt_x1_d4, Ineq.arclength_x_123'] at e
  have hs1 : √(4 * h ^ 2) = 2 * h := by
    rw [show 4 * h ^ 2 = (2 * h) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have hs2 : √(4 * h ^ 2 * 4 * 4) = 8 * h := by
    rw [show 4 * h ^ 2 * 4 * 4 = (8 * h) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  rw [hs1, hs2, acs_eq (by linarith) (by linarith)] at e
  rw [acs_eq (by
      rw [lt_div_iff₀ (by linarith)]; nlinarith) (by
      rw [div_lt_one (by linarith)]; nlinarith)] at e
  unfold gdisk
  rw [hh0]
  have e2 : 2 * h / 4 = h / 2 := by ring
  rw [e2] at e
  have e3 : (4 * h ^ 2 + 4 - 2 * 1.26 * 2 * 1.26) / (8 * h) = (4 * h ^ 2 + 4 - (2 * 1.26) ^ 2) / (8 * h) := by
    ring
  rw [e3] at e
  linarith

/-- **Computation `alin` (3).** -/
theorem alin3 (h117 : Ineq.Entry0117) (h118 : Ineq.Entry0118) {k : ℕ} (hk : 3 ≤ k) :
    0.591 - 0.0331 * k + 0.506 + 1 ≤ reg 0.797 k := by
  have hπ := Real.pi_gt_three
  have ha1 : (0.797 : ℝ) < π / 2 := by linarith
  by_cases hk64 : k ≤ 64
  · have e := h118 k 1 1 1 1 1 ⟨by exact_mod_cast hk, by exact_mod_cast hk64⟩ ⟨le_rfl, le_rfl⟩
      ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    simp only [Ineq.unit6, Ineq.proj_x1, Ineq.asn797k] at e
    have hc : 0 < Real.cos 0.797 := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha1⟩
    have hc1 : Real.cos 0.797 < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by norm_num)
    have hs0 : 0 ≤ Real.sin (π / k) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (div_le_self (by linarith) (by exact_mod_cast (by omega : 1 ≤ k)))
    have hs1 := Real.sin_le_one (π / k)
    rw [asn_eq (by nlinarith) (by nlinarith)] at e
    unfold reg
    norm_num at e ⊢
    linarith
  · push Not at hk64
    have e := h117 1 1 1 1 1 1 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
      ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    simp only [Ineq.unit6] at e
    have := reg_pos (by norm_num) ha1 hk
    have hk' : (64 : ℝ) ≤ k := by exact_mod_cast hk64.le
    norm_num at e
    linarith

/-! ## Caps -/

theorem cap_identity (α β φ : ℝ) :
    Real.cos β * Real.cos φ - Real.cos α * Real.cos (α + β - φ) = Real.sin (α + β) * Real.sin (α - φ) := by
  have h := Real.cos_sub (α + β) α
  rw [show α + β - α = β by ring] at h
  rw [Real.cos_sub (α + β) φ, Real.sin_sub]
  linear_combination (Real.cos φ) * h

/-- Two caps with disjoint interiors: the strictly exposed points `u / cos α`. -/
theorem cap_strict {α β θ : ℝ} (hα0 : 0 < α) (hα1 : α < π / 2) (hβ0 : 0 < β) (hαβ : α + β < π)
    (hθ : α + β ≤ θ) (hθπ : θ ≤ π) : Real.cos α * Real.cos θ < Real.cos β := by
  have hca : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα1⟩
  have h1 : Real.cos θ ≤ Real.cos (α + β) := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hθπ hθ
  have h2 := cap_identity α β 0
  rw [Real.cos_zero, sub_zero, sub_zero, mul_one] at h2
  have h3 : 0 < Real.sin (α + β) * Real.sin α :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) hαβ) (Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith))
  nlinarith

/-- **The cap lies in the normal cone**: if the direction of `x` is within `α` of `u`, and the caps of radii
`α, β` about `u, u'` have disjoint interiors, then `⟨x, u'/cos β⟩ ≤ ⟨x, u/cos α⟩`. -/
theorem cap_contain {u u' x : R3} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) {α β : ℝ} (hα0 : 0 < α)
    (hα1 : α < π / 2) (hβ0 : 0 < β) (hβ1 : β < π / 2)
    (hsep : α + β ≤ InnerProductGeometry.angle u u') (hx : Real.cos α * ‖x‖ ≤ ⟪x, u⟫) :
    ⟪x, u'⟫ * Real.cos α ≤ ⟪x, u⟫ * Real.cos β := by
  have hπ := Real.pi_pos
  have hca : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα1⟩
  have hcb : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, hβ1⟩
  by_cases hx0 : x = 0
  · rw [hx0, inner_zero_left, inner_zero_left]; simp
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  set φ := InnerProductGeometry.angle x u with hφ
  set ψ := InnerProductGeometry.angle x u' with hψ
  have e1 : ⟪x, u⟫ = ‖x‖ * Real.cos φ := by
    rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm x u, hu]; ring
  have e2 : ⟪x, u'⟫ = ‖x‖ * Real.cos ψ := by
    rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm x u', hu']; ring
  have hφ0 := InnerProductGeometry.angle_nonneg x u
  have hφπ := InnerProductGeometry.angle_le_pi x u
  have hψπ := InnerProductGeometry.angle_le_pi x u'
  -- `φ ≤ α`
  have hφα : φ ≤ α := by
    rw [e1] at hx
    have hc : Real.cos α ≤ Real.cos φ := by
      have := le_of_mul_le_mul_right (by linarith : Real.cos α * ‖x‖ ≤ Real.cos φ * ‖x‖) hnx
      exact this
    by_contra h
    push Not at h
    exact absurd hc (not_le.mpr (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hφπ h))
  -- `ψ ≥ α + β - φ`
  have htri := InnerProductGeometry.angle_le_angle_add_angle u x u'
  rw [InnerProductGeometry.angle_comm u x] at htri
  have hψ1 : α + β - φ ≤ ψ := by linarith
  have h1 : Real.cos ψ ≤ Real.cos (α + β - φ) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hψπ hψ1
  have h2 := cap_identity α β φ
  have h3 : 0 ≤ Real.sin (α + β) * Real.sin (α - φ) :=
    mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  rw [e1, e2]
  have : Real.cos ψ * Real.cos α ≤ Real.cos φ * Real.cos β := by nlinarith
  nlinarith

/-! ## Saturation -/

/-- A packing in `𝔹` extends to one that leaves no room for another point satisfying `P`. -/
theorem exists_saturatedB {W : Finset R3} (hW : PackB W) (P : R3 → Prop) (hPW : ∀ w ∈ W, P w) :
    ∃ W' : Finset R3, W ⊆ W' ∧ PackB W' ∧ (∀ w ∈ W', P w) ∧
      ∀ p : R3, 2 ≤ ‖p‖ → ‖p‖ ≤ 2 * h0 → P p → ∃ w ∈ W', dist p w < 2 := by
  set Q : ℕ → Prop := fun n => ∃ W' : Finset R3, W ⊆ W' ∧ PackB W' ∧ (∀ w ∈ W', P w) ∧ W'.card = n with hQ
  have hQW : Q W.card := ⟨W, subset_rfl, hW, hPW, rfl⟩
  have hbound : ∀ n, Q n → n ≤ 43 := by
    rintro n ⟨W', -, hW', -, rfl⟩
    have := card_le_43 hW'
    omega
  set n := Nat.findGreatest Q 43 with hn
  have hQn : Q n := Nat.findGreatest_spec (hbound _ hQW) hQW
  obtain ⟨W', hsub, hW', hPW', hcard⟩ := hQn
  refine ⟨W', hsub, hW', hPW', fun p hp1 hp2 hPp => ?_⟩
  by_contra hfar
  push Not at hfar
  have hpW : p ∉ W' := fun h => by have := hfar p h; rw [dist_self] at this; norm_num at this
  have hnew : PackB (insert p W') := by
    refine ⟨fun w hw => ?_, fun w hw => ?_, fun v hv w hw hvw => ?_⟩
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hp1
      · exact hW'.norm_ge w hw
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hp2
      · exact hW'.norm_le w hw
    · rcases Finset.mem_insert.mp hv with hv' | hv' <;> rcases Finset.mem_insert.mp hw with hw' | hw'
      · exact absurd (hv'.trans hw'.symm) hvw
      · rw [hv']; exact hfar w hw'
      · rw [hw', dist_comm]; exact hfar v hv'
      · exact hW'.sep v hv' w hw' hvw
  have hQ' : Q (n + 1) := ⟨insert p W', hsub.trans (Finset.subset_insert _ _), hnew, fun w hw => by
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hPp
    · exact hPW' w hw, by rw [Finset.card_insert_of_notMem hpW, hcard]⟩
  have := Nat.le_findGreatest (hbound _ hQ') hQ'
  omega

end Kepler

#print axioms Kepler.alin1
#print axioms Kepler.alin2
#print axioms Kepler.alin3
#print axioms Kepler.cap_contain
#print axioms Kepler.exists_saturatedB
