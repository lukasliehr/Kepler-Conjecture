import Kepler.Analytic.Local.P6StrRot

/-!
# Straight vertices of hexagons (Section 7): replacing a straight vertex

For a configuration `v` of the closed hexagon system with the straight vertex `v 1 = α v 0 + β v 2`:

* `p6s_replS`: replacing `v 1` by `y = α' v 0 + β' v 2` (`α', β' > 0`, the bounds of a vertex) gives a configuration
  (`p6s_prep_mem`), and `τ` changes by `(ρ(|y|) - ρ(|v 1|)) π` (`ps_tau_remove` for both);
* **`p6s_Srad`** (radial contraction): if `|v 1| > 2`, both edges at `v 1` exceed `2` and the diagonals at `v 1`
  exceed `3.01`, the configuration with `v 1` replaced by `(1 - t) v 1` (small `t > 0`) has smaller `τ`
  (`ρ` is increasing, `p6s_rho_lt`; the edges at `v 1` decrease, `p6s_rad_edge`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

theorem p6s_nonneg_of_mul {a x : ℝ} (ha : 0 < a) (h : 0 ≤ a * x) : 0 ≤ x := by
  by_contra hx
  push Not at hx
  have := mul_neg_of_pos_of_neg ha hx
  linarith

/-- `ρ` is strictly increasing. -/
theorem p6s_rho_lt {a b : ℝ} (h : a < b) : rho a < rho b := by
  unfold rho
  have hs : 0 < Ineq.sol0 := by linarith [sol0_bounds.1]
  have h1 : 0 < Ineq.sol0 / π := div_pos hs Real.pi_pos
  have h2 : (a - 2) / (2 * h0 - 2) < (b - 2) / (2 * h0 - 2) :=
    (div_lt_div_iff_of_pos_right (by rw [h0_val]; norm_num)).mpr (by linarith)
  nlinarith [mul_lt_mul_of_pos_left h2 h1]

set_option maxHeartbeats 1000000 in
/-- **Replacing a straight vertex** by another point of the open cone of its neighbours. -/
theorem p6s_replS {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hS : v 1 = α • v 0 + β • v 2) {y : R3} {α' β' : ℝ} (hα' : 0 < α') (hβ' : 0 < β')
    (hy : y = α' • v 0 + β' • v 2) (ny : 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * h0) (e0 : 2 ≤ dist (v 0) y ∧ dist (v 0) y ≤ 2 * h0)
    (e2 : 2 ≤ dist y (v 2) ∧ dist y (v 2) ≤ 2 * h0) (g3 : 3.01 ≤ dist y (v 3)) (g4 : 3.01 ≤ dist y (v 4))
    (g5 : 3.01 ≤ dist (v 5) y) :
    prep 6 v y ∈ PG 6 loP hiP6 3.01 ∧ tauD (prep 6 v y) 6 = tauD v 6 + (rho ‖y‖ - rho ‖v 1‖) * π := by
  have hp := hv.1
  have hn := hv.2.1
  have hdet := hv.2.2.2.2
  have v6 : v 6 = v 0 := by simpa using hp 0
  have v7 : v 7 = v 1 := by simpa using hp 1
  have v8 : v 8 = v 2 := by simpa using hp 2
  have hh : h0 = 1.26 := rfl
  -- the determinants of `v` in the plane of `v 0`, `v 2`
  have f023 : 0 ≤ det3 (v 0) (v 2) (v 3) := by
    have h : 0 ≤ det3 (v 1) (v 2) (v 3) := hdet 1 2 le_rfl (by norm_num)
    have e : det3 (v 1) (v 2) (v 3) = α * det3 (v 0) (v 2) (v 3) := by
      rw [hS]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e] at h; exact p6s_nonneg_of_mul hα h
  have f024 : 0 ≤ det3 (v 0) (v 2) (v 4) := by
    have h : 0 ≤ det3 (v 1) (v 2) (v 4) := hdet 1 3 (by norm_num) (by norm_num)
    have e : det3 (v 1) (v 2) (v 4) = α * det3 (v 0) (v 2) (v 4) := by
      rw [hS]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e] at h; exact p6s_nonneg_of_mul hα h
  have f025 : 0 ≤ det3 (v 0) (v 2) (v 5) := by
    have h : 0 ≤ det3 (v 1) (v 2) (v 5) := hdet 1 4 (by norm_num) (by norm_num)
    have e : det3 (v 1) (v 2) (v 5) = α * det3 (v 0) (v 2) (v 5) := by
      rw [hS]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e] at h; exact p6s_nonneg_of_mul hα h
  have f502 : 0 ≤ det3 (v 5) (v 0) (v 2) := by
    have h := hdet 5 2 le_rfl (by norm_num)
    rw [show 5 + 1 = 6 from rfl, show 5 + 2 = 7 from rfl, v6, v7] at h
    have e : det3 (v 5) (v 0) (v 1) = β * det3 (v 5) (v 0) (v 2) := by
      rw [hS]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e] at h; exact p6s_nonneg_of_mul hβ h
  have g450 : 0 ≤ det3 (v 4) (v 5) (v 0) := by
    have h := hdet 4 2 le_rfl (by norm_num)
    rwa [show 4 + 1 = 5 from rfl, show 4 + 2 = 6 from rfl, v6] at h
  have g452 : 0 ≤ det3 (v 4) (v 5) (v 2) := by
    have h := hdet 4 4 (by norm_num) (by norm_num)
    rwa [show 4 + 1 = 5 from rfl, show 4 + 4 = 8 from rfl, v8] at h
  have g340 : 0 ≤ det3 (v 3) (v 4) (v 0) := by
    have h := hdet 3 3 (by norm_num) (by norm_num)
    rwa [show 3 + 1 = 4 from rfl, show 3 + 3 = 6 from rfl, v6] at h
  have g342 : 0 ≤ det3 (v 3) (v 4) (v 2) := by
    have h := hdet 3 5 (by norm_num) (by norm_num)
    rwa [show 3 + 1 = 4 from rfl, show 3 + 5 = 8 from rfl, v8] at h
  have lin : ∀ (X Y : R3) (p q : ℝ), det3 X Y (p • v 0 + q • v 2) = p * det3 X Y (v 0) + q * det3 X Y (v 2) := by
    intro X Y p q; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have D1 : 0 ≤ det3 y (v 2) (v 3) := by
    have e : det3 y (v 2) (v 3) = α' * det3 (v 0) (v 2) (v 3) := by
      rw [hy]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e]; exact mul_nonneg hα'.le f023
  have D2 : 0 ≤ det3 y (v 2) (v 4) := by
    have e : det3 y (v 2) (v 4) = α' * det3 (v 0) (v 2) (v 4) := by
      rw [hy]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e]; exact mul_nonneg hα'.le f024
  have D3 : 0 ≤ det3 y (v 2) (v 5) := by
    have e : det3 y (v 2) (v 5) = α' * det3 (v 0) (v 2) (v 5) := by
      rw [hy]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e]; exact mul_nonneg hα'.le f025
  have D5 : 0 ≤ det3 (v 0) y (v 2) := by
    have e : det3 (v 0) y (v 2) = 0 := by
      rw [hy]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e]
  have D6 : 0 ≤ det3 (v 0) y (v 3) := by
    have e : det3 (v 0) y (v 3) = β' * det3 (v 0) (v 2) (v 3) := by
      rw [hy]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e]; exact mul_nonneg hβ'.le f023
  have D7 : 0 ≤ det3 (v 0) y (v 4) := by
    have e : det3 (v 0) y (v 4) = β' * det3 (v 0) (v 2) (v 4) := by
      rw [hy]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e]; exact mul_nonneg hβ'.le f024
  have D9 : 0 ≤ det3 (v 5) (v 0) y := by
    rw [hy, lin]
    have e : det3 (v 5) (v 0) (v 0) = 0 := by simp only [det3]; ring
    rw [e, mul_zero, zero_add]; exact mul_nonneg hβ'.le f502
  have D10 : 0 ≤ det3 (v 4) (v 5) y := by
    rw [hy, lin]; exact add_nonneg (mul_nonneg hα'.le g450) (mul_nonneg hβ'.le g452)
  have D11 : 0 ≤ det3 (v 3) (v 4) y := by
    rw [hy, lin]; exact add_nonneg (mul_nonneg hα'.le g340) (mul_nonneg hβ'.le g342)
  have hw := p6s_prep_mem hv ny e0 e2 g3 g4 g5 D1 D2 D3 D5 D6 D7 D9 D10 D11
  refine ⟨hw, ?_⟩
  -- `τ` by removing the straight vertex from both
  set w := prep 6 v y with hwdef
  have hpw : ∀ n, w (n + 6) = w n := prep_per hp y
  have w0 : w 0 = v 0 := prep_ne (by norm_num)
  have w1 : w 1 = y := prep_one (by norm_num) v y
  have w2 : w 2 = v 2 := prep_ne (by norm_num)
  have w6 : w 6 = v 0 := by rw [← w0]; simpa using hpw 0
  have hdel : delP (fun n => w (n + 1)) 6 = delP (fun n => v (n + 1)) 6 := by
    funext n
    simp only [delP]
    rw [hwdef]
    apply prep_ne
    have : n % (6 - 1) < 5 := Nat.mod_lt _ (by norm_num)
    omega
  have i10 : Indep2 (v 1) (v 0) := (p6s_indep_edge hv 0).symm
  have iy0 : Indep2 y (v 0) :=
    SCS.indep_of_dist ny.1 ny.2 (hn 0).1 (hn 0).2 (by rw [dist_comm]; exact e0.1)
      (by rw [dist_comm]; rw [hh] at e0; linarith [e0.2])
  have hv2 : v 2 ≠ 0 := (p6s_indep_edge hv 1).symm.ne_zero
  have tv := ps_tau_remove (k := 6) (v := fun n => v (n + 1)) (by norm_num) (fun n => by
      show v (n + 6 + 1) = v (n + 1)
      rw [show n + 6 + 1 = n + 1 + 6 by ring, hp]) hα hβ
    (show v (0 + 1) = α • v (6 - 1 + 1) + β • v (1 + 1) by rw [show 6 - 1 + 1 = 6 from rfl, v6]; exact hS)
    (show Indep2 (v (0 + 1)) (v (6 - 1 + 1)) by rw [show 6 - 1 + 1 = 6 from rfl, v6]; exact i10)
    (show v (1 + 1) ≠ 0 from hv2)
  have tw := ps_tau_remove (k := 6) (v := fun n => w (n + 1)) (by norm_num) (fun n => by
      show w (n + 6 + 1) = w (n + 1)
      rw [show n + 6 + 1 = n + 1 + 6 by ring, hpw]) hα' hβ'
    (show w (0 + 1) = α' • w (6 - 1 + 1) + β' • w (1 + 1) by
      rw [show 6 - 1 + 1 = 6 from rfl, w6, show 1 + 1 = 2 from rfl, w2, show 0 + 1 = 1 from rfl, w1]; exact hy)
    (show Indep2 (w (0 + 1)) (w (6 - 1 + 1)) by
      rw [show 6 - 1 + 1 = 6 from rfl, w6, show 0 + 1 = 1 from rfl, w1]; exact iy0)
    (show w (1 + 1) ≠ 0 by rw [show 1 + 1 = 2 from rfl, w2]; exact hv2)
  rw [ps_tauD_shift hp 1] at tv
  rw [ps_tauD_shift hpw 1, hdel] at tw
  have e1 : ‖(fun n => w (n + 1)) 0‖ = ‖y‖ := by show ‖w (0 + 1)‖ = ‖y‖; rw [show 0 + 1 = 1 from rfl, w1]
  have e2' : ‖(fun n => v (n + 1)) 0‖ = ‖v 1‖ := rfl
  rw [e1] at tw
  rw [e2'] at tv
  rw [tw, tv]
  ring

/-- Of two points of the same norm, the one with the smaller inner product with `A` is farther from `A`. -/
theorem p6s_dist_lt {A x y : R3} (hn : ‖x‖ = ‖y‖) (h : ⟪y, A⟫ < ⟪x, A⟫) : dist A x < dist A y := by
  have e : ∀ z : R3, dist A z ^ 2 = ‖A‖ ^ 2 - 2 * ⟪z, A⟫ + ‖z‖ ^ 2 := by
    intro z
    rw [dist_eq_norm, norm_sub_sq_real, real_inner_comm]
  have hsq : dist A x ^ 2 < dist A y ^ 2 := by rw [e, e, hn]; linarith
  exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg hsq

/-- Contracting a vertex `x` (`|x| ≥ 2`) radially decreases its distance `≥ 2` to a vertex `a` (`|a| ≤ 2h₀`). -/
theorem p6s_rad_edge {a x : R3} (na : ‖a‖ ≤ 2 * h0) (nx : 2 ≤ ‖x‖) (e : 2 ≤ dist a x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), dist a ((1 - t) • x) < dist a x := by
  have hh : h0 = 1.26 := rfl
  have hneg : ⟪a - x, x⟫ < 0 := by
    have d2 : dist a x ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, x⟫ + ‖x‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
    have e1 : ⟪a - x, x⟫ = ⟪a, x⟫ - ‖x‖ ^ 2 := by rw [inner_sub_left, real_inner_self_eq_norm_sq]
    have ha2 : ‖a‖ ^ 2 ≤ 6.3504 := by
      have := norm_nonneg a
      rw [hh] at na
      nlinarith
    have hx2 : 4 ≤ ‖x‖ ^ 2 := by nlinarith
    have he2 : 4 ≤ dist a x ^ 2 := by nlinarith
    rw [e1]
    linarith
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < -(2 * ⟪a - x, x⟫ + t * ‖x‖ ^ 2) :=
    q4_ev (f := fun t => -(2 * ⟪a - x, x⟫ + t * ‖x‖ ^ 2)) (by fun_prop)
      (by simp only [zero_mul, add_zero, neg_pos]; linarith)
  filter_upwards [hev, self_mem_nhdsWithin] with t h1 h2
  have ht : 0 < t := h2
  have key : dist a ((1 - t) • x) ^ 2 = dist a x ^ 2 + t * (2 * ⟪a - x, x⟫ + t * ‖x‖ ^ 2) := by
    have : a - (1 - t) • x = (a - x) + t • x := by rw [sub_smul, one_smul]; abel
    rw [dist_eq_norm, dist_eq_norm, this, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  have hsq : dist a ((1 - t) • x) ^ 2 < dist a x ^ 2 := by
    rw [key]
    have : t * (2 * ⟪a - x, x⟫ + t * ‖x‖ ^ 2) < 0 := mul_neg_of_pos_of_neg ht (by linarith)
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg hsq

set_option maxHeartbeats 1000000 in
/-- **Radial contraction** of a straight vertex `v 1` with `|v 1| > 2`, both edges `> 2` and the diagonals `> 3.01`:
`τ` decreases. -/
theorem p6s_Srad {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hS : v 1 = α • v 0 + β • v 2) (hn1 : 2 < ‖v 1‖) (e0 : 2 < dist (v 0) (v 1)) (e1 : 2 < dist (v 1) (v 2))
    (g3 : 3.01 < dist (v 1) (v 3)) (g4 : 3.01 < dist (v 1) (v 4)) (g5 : 3.01 < dist (v 5) (v 1)) :
    ∃ w ∈ PG 6 loP hiP6 3.01, tauD w 6 < tauD v 6 := by
  have hn := hv.2.1
  have hE0 : 2 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 2 * h0 := p6s_edge hv 0
  have hE1 : 2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 2 * h0 := p6s_edge hv 1
  have c1 : Continuous fun t : ℝ => (1 - t) • v 1 := by fun_prop
  have ev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 < ‖(1 - t) • v 1‖ := q4_ev c1.norm (by simpa using hn1)
  have ev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    q4_evF' nhdsWithin_le_nhds (f := fun t => t) continuous_id (by norm_num)
  have ev3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 < dist (v 0) ((1 - t) • v 1) :=
    q4_ev (continuous_const.dist c1) (by simpa using e0)
  have ev4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 < dist ((1 - t) • v 1) (v 2) :=
    q4_ev (c1.dist continuous_const) (by simpa using e1)
  have ev5 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 3.01 < dist ((1 - t) • v 1) (v 3) :=
    q4_ev (c1.dist continuous_const) (by simpa using g3)
  have ev6 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 3.01 < dist ((1 - t) • v 1) (v 4) :=
    q4_ev (c1.dist continuous_const) (by simpa using g4)
  have ev7 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 3.01 < dist (v 5) ((1 - t) • v 1) :=
    q4_ev (continuous_const.dist c1) (by simpa using g5)
  have ev8 := p6s_rad_edge (hn 0).2 (hn 1).1 hE0.1
  have ev9 := p6s_rad_edge (hn 2).2 (hn 1).1 (by rw [dist_comm]; exact hE1.1)
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ w ∈ PG 6 loP hiP6 3.01, tauD w 6 < tauD v 6 := by
    filter_upwards [ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9, self_mem_nhdsWithin]
      with t h1 h2 h3 h4 h5 h6 h7 h8 h9 ht
    have ht0 : 0 < t := ht
    have hs1 : 0 < 1 - t := by linarith
    have hy : (1 - t) • v 1 = ((1 - t) * α) • v 0 + ((1 - t) * β) • v 2 := by
      rw [hS, smul_add, smul_smul, smul_smul]
    have hny : ‖(1 - t) • v 1‖ = (1 - t) * ‖v 1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs1]
    have hle : (1 - t) * ‖v 1‖ < ‖v 1‖ := by nlinarith [norm_nonneg (v 1)]
    obtain ⟨hw, htau⟩ := p6s_replS hv hα hβ hS (mul_pos hs1 hα) (mul_pos hs1 hβ) hy
      ⟨h1.le, by rw [hny]; linarith [(hn 1).2]⟩ ⟨h3.le, by linarith [hE0.2]⟩
      ⟨h4.le, by rw [dist_comm]; linarith [hE1.2, dist_comm (v 2) (v 1)]⟩ h5.le h6.le h7.le
    refine ⟨_, hw, ?_⟩
    rw [htau]
    have hr := p6s_rho_lt (show ‖(1 - t) • v 1‖ < ‖v 1‖ by rw [hny]; exact hle)
    have := mul_pos (sub_pos.mpr hr) Real.pi_pos
    linarith
  obtain ⟨_, h⟩ := hall.exists
  exact h

end Kepler

#print axioms Kepler.p6s_replS
#print axioms Kepler.p6s_Srad
