import Kepler.Analytic.Local.QuadBasic
import Kepler.Analytic.Local.QuadMono

/-!
# The lateral motions of `4I2` (Section 7, Lemma `lateral motions` (1) for quadrilaterals)

Let `v ∈ QK` (a strictly convex quadrilateral with norms and edges in `[2, 2h₀]` and diagonals `≥ 3`) with
`|v 1 - v 3| > 3`. Turning `v 1` about the axis `ℝ v 0` (`|v 1|` and `|v 1 - v 0|` fixed) changes, in the slicing
along `v 0 v 2`, only the edge `|v 1 - v 2|` of the triangle `v 0, v 1, v 2` (`q4_curve`: a rational
parametrization of the circle). By `q4_mono` (entry `4828966562`) `τ` decreases strictly with that edge. For small
motions the configuration stays in `QK` (the diagonal `v 1 v 3` stays `> 3`, the determinants stay positive), so:

* `q4_lat1`: if `|v 1 - v 2| > 2`, some `w ∈ QK` has `τ(w) < τ(v)`; `q4_lat2`: likewise if `|v 0 - v 1| > 2` (turning
  about `ℝ v 2`).
* **`q4_min_edges`**: at a minimizer of `τ` on `QK` with `|v 1 - v 3| > 3`, both edges at `v 1` have length `2`.
-/

namespace Kepler

open Set Filter Topology
open scoped Real RealInnerProductSpace

/-- The rational parametrization of a circle about an axis: `x + (-2s²/(1+s²)) q + (2s/(1+s²)) r`. -/
noncomputable def latU (x q r : R3) (s : ℝ) : R3 :=
  x + (-(2 * s ^ 2) / (1 + s ^ 2)) • q + (2 * s / (1 + s ^ 2)) • r

theorem q4_ev {f : ℝ → ℝ} {c : ℝ} (hf : Continuous f) (h : c < f 0) : ∀ᶠ s in 𝓝[>] (0 : ℝ), c < f s :=
  (hf.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds

/-- **The lateral motion**: `x` turns about the axis `ℝ a` with `|x|` and `|x - a|` fixed, and `|x - b|` decreases
at the start (if `b` is not in the plane of `0, a, x`). -/
theorem q4_curve {a x b : R3} (ha : a ≠ 0) (hd : det3 a x b ≠ 0) :
    ∃ u : ℝ → R3, Continuous u ∧ u 0 = x ∧ (∀ s, ‖u s‖ = ‖x‖) ∧ (∀ s, dist (u s) a = dist x a) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), dist (u s) b < dist x b := by
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  obtain ⟨σ, hσ2, hσd⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 < σ * det3 a x b := by
    rcases lt_or_gt_of_ne hd with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  set q := perpTo a x with hq
  set r : R3 := (σ / ‖a‖) • cross a x with hr
  have haq : ⟪a, q⟫ = 0 := inner_perpTo_self a x ha
  have hqa : ⟪q, a⟫ = 0 := by rw [real_inner_comm]; exact haq
  have har : ⟪a, r⟫ = 0 := by rw [hr, real_inner_smul_right, inner_cross_left, mul_zero]
  have hra : ⟪r, a⟫ = 0 := by rw [real_inner_comm]; exact har
  have hxr : ⟪x, r⟫ = 0 := by rw [hr, real_inner_smul_right, inner_cross_right, mul_zero]
  have hrx : ⟪r, x⟫ = 0 := by rw [real_inner_comm]; exact hxr
  have hqr : ⟪q, r⟫ = 0 := by
    rw [hq, perpTo, inner_sub_left, real_inner_smul_left, hxr, har, mul_zero, sub_zero]
  have hrq' : ⟪r, q⟫ = 0 := by rw [real_inner_comm]; exact hqr
  have hxq : ⟪x, q⟫ = ‖q‖ ^ 2 := by
    have e : x = q + (⟪a, x⟫ / ‖a‖ ^ 2) • a := by rw [hq, perpTo, sub_add_cancel]
    have : ⟪x, q⟫ = ⟪q, q⟫ + (⟪a, x⟫ / ‖a‖ ^ 2) * ⟪a, q⟫ := by
      conv_lhs => rw [e]
      rw [inner_add_left, real_inner_smul_left]
    rw [this, haq, real_inner_self_eq_norm_sq, mul_zero, add_zero]
  have hqx : ⟪q, x⟫ = ‖q‖ ^ 2 := by rw [real_inner_comm]; exact hxq
  have hrr : ‖r‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [hr, norm_smul, mul_pow, norm_cross_sq, hq, norm_perpTo_sq a x ha, Real.norm_eq_abs, sq_abs, div_pow,
      hσ2]
    ring
  have hrb : 0 < ⟪r, b⟫ := by
    rw [hr, real_inner_smul_left, real_inner_comm, ← det3_eq_inner_cross, div_mul_eq_mul_div]
    exact div_pos hσd hna
  -- `|u s| = |x|` and `⟨u s, c⟩`
  have hnorm : ∀ s, ‖latU x q r s‖ ^ 2 = ‖x‖ ^ 2 := by
    intro s
    have h1 : (1 + s ^ 2) ≠ 0 := by positivity
    rw [← real_inner_self_eq_norm_sq (latU x q r s), latU]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hxq, hqx, hxr, hrx,
      hqr, hrq', real_inner_self_eq_norm_sq x, real_inner_self_eq_norm_sq q, real_inner_self_eq_norm_sq r, hrr]
    field_simp
    ring
  have hinner : ∀ s (c : R3), ⟪latU x q r s, c⟫ =
      ⟪x, c⟫ + (-(2 * s ^ 2) / (1 + s ^ 2)) * ⟪q, c⟫ + (2 * s / (1 + s ^ 2)) * ⟪r, c⟫ := by
    intro s c
    rw [latU, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hsq : ∀ {y z : R3}, ‖y‖ ^ 2 = ‖z‖ ^ 2 → ‖y‖ = ‖z‖ := by
    intro y z h
    rw [← Real.sqrt_sq (norm_nonneg y), h, Real.sqrt_sq (norm_nonneg z)]
  refine ⟨latU x q r, ?_, ?_, fun s => hsq (hnorm s), fun s => ?_, ?_⟩
  · have h1 : Continuous fun s : ℝ => -(2 * s ^ 2) / (1 + s ^ 2) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun s => by positivity)
    have h2 : Continuous fun s : ℝ => 2 * s / (1 + s ^ 2) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun s => by positivity)
    exact (continuous_const.add (h1.smul continuous_const)).add (h2.smul continuous_const)
  · simp [latU]
  · rw [dist_eq_norm, dist_eq_norm]
    apply hsq
    rw [norm_sub_sq_real, norm_sub_sq_real, hnorm s, hinner s a, hqa, hra, mul_zero, mul_zero, add_zero, add_zero]
  · have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < ⟪r, b⟫ - s * ⟪q, b⟫ :=
      q4_ev (f := fun s => ⟪r, b⟫ - s * ⟪q, b⟫) (by fun_prop) (by simpa using hrb)
    filter_upwards [hev, self_mem_nhdsWithin] with s hs1 hs2
    have hs : 0 < s := hs2
    have h1 : (1 + s ^ 2) ≠ 0 := by positivity
    have hpos : 0 < (-(2 * s ^ 2) / (1 + s ^ 2)) * ⟪q, b⟫ + (2 * s / (1 + s ^ 2)) * ⟪r, b⟫ := by
      have e : (-(2 * s ^ 2) / (1 + s ^ 2)) * ⟪q, b⟫ + (2 * s / (1 + s ^ 2)) * ⟪r, b⟫ =
          (2 * s / (1 + s ^ 2)) * (⟪r, b⟫ - s * ⟪q, b⟫) := by
        field_simp
        ring
      rw [e]
      exact mul_pos (by positivity) hs1
    have h2 : dist (latU x q r s) b ^ 2 < dist x b ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, hnorm s, hinner s b]
      linarith
    nlinarith [dist_nonneg (x := latU x q r s) (y := b), dist_nonneg (x := x) (y := b)]

/-! ## Moving the vertex `v 1` -/

/-- `v` with the vertex `v 1` (and its periodic copies) replaced by `y`. -/
def q4rep (v : ℕ → R3) (y : R3) : ℕ → R3 := fun n => if n % 4 = 1 then y else v n

/-- **A motion of `v 1` that keeps `|v 1|`, decreases `τ_tri` of the triangle `v 1, v 0, v 2` and keeps the edges at
`v 1` standard leaves `QK` only after `τ` has decreased.** -/
theorem q4_move (h036 : Ineq.Entry0036) {v : ℕ → R3} (hv : v ∈ QK) (h13 : 3 < dist (v 1) (v 3))
    {u : ℝ → R3} (hu : Continuous u) (hu0 : u 0 = v 1) (hun : ∀ s, ‖u s‖ = ‖v 1‖)
    (hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), (2 ≤ dist (v 0) (u s) ∧ dist (v 0) (u s) ≤ 2 * h0) ∧
      (2 ≤ dist (u s) (v 2) ∧ dist (u s) (v 2) ≤ 2 * h0) ∧
      (0 < det3 (v 0) (u s) (v 2) → tauTri (sx (u s) (v 0) (v 2)) < tauTri (sx (v 1) (v 0) (v 2)))) :
    ∃ w ∈ QK, tauP w 4 < tauP v 4 := by
  have hc := q4_conv h036 hv
  obtain ⟨hp, hn, he, hd, hdet⟩ := hv
  have v4 : v 4 = v 0 := hp 0
  have v5 : v 5 = v 1 := hp 1
  have d0 : 0 < det3 (v 0) (v 1) (v 2) := hc.convex 0 2 le_rfl (by norm_num)
  have d1 : 0 < det3 (v 1) (v 2) (v 3) := hc.convex 1 2 le_rfl (by norm_num)
  have d3 : 0 < det3 (v 3) (v 0) (v 1) := by
    have h : 0 < det3 (v 3) (v 4) (v 5) := hc.convex 3 2 le_rfl (by norm_num)
    rwa [v4, v5] at h
  have e0 := q4_ev (f := fun s => det3 (v 0) (u s) (v 2)) ((continuous_det3_2 (v 0) (v 2)).comp hu)
    (by simp only [hu0]; exact d0)
  have e1 := q4_ev (f := fun s => det3 (u s) (v 2) (v 3)) ((continuous_det3_1 (v 2) (v 3)).comp hu)
    (by simp only [hu0]; exact d1)
  have e3 := q4_ev (f := fun s => det3 (v 3) (v 0) (u s)) ((continuous_det3_3 (v 3) (v 0)).comp hu)
    (by simp only [hu0]; exact d3)
  have e13 := q4_ev (f := fun s => dist (u s) (v 3)) (hu.dist continuous_const) (by simp only [hu0]; exact h13)
  obtain ⟨s, hs0, hs1, hs3, hs13, hse01, hse12, hsτ⟩ := (e0.and (e1.and (e3.and (e13.and hev)))).exists
  have hs0' : 0 < det3 (v 0) (u s) (v 2) := hs0
  have hs1' : 0 < det3 (u s) (v 2) (v 3) := hs1
  have hs3' : 0 < det3 (v 3) (v 0) (u s) := hs3
  have hs13' : 3 < dist (u s) (v 3) := hs13
  have w0 : q4rep v (u s) 0 = v 0 := by simp [q4rep]
  have w1 : q4rep v (u s) 1 = u s := by simp [q4rep]
  have w2 : q4rep v (u s) 2 = v 2 := by simp [q4rep]
  have w3 : q4rep v (u s) 3 = v 3 := by simp [q4rep]
  have w4 : q4rep v (u s) 4 = v 0 := by simp [q4rep, v4]
  have w5 : q4rep v (u s) 5 = u s := by simp [q4rep]
  have hwp : ∀ n, q4rep v (u s) (n + 4) = q4rep v (u s) n := by
    intro n
    simp only [q4rep, Nat.add_mod_right, hp]
  have n2 : 2 ≤ ‖v 2‖ ∧ ‖v 2‖ ≤ 2 * h0 := hn 2
  have n3 : 2 ≤ ‖v 3‖ ∧ ‖v 3‖ ≤ 2 * h0 := hn 3
  have e23 : 2 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤ 2 * h0 := he 2
  have e30 : 2 ≤ dist (v 3) (v 0) ∧ dist (v 3) (v 0) ≤ 2 * h0 := by
    have h : 2 ≤ dist (v 3) (v 4) ∧ dist (v 3) (v 4) ≤ 2 * h0 := he 3
    rwa [v4] at h
  have d02 : 3 ≤ dist (v 0) (v 2) := hd 0
  have d20 : 3 ≤ dist (v 2) (v 0) := by rw [dist_comm]; exact d02
  have g2 : 0 ≤ det3 (v 2) (v 3) (v 0) := by
    have h : 0 ≤ det3 (v 2) (v 3) (v 4) := hdet 2
    rwa [v4] at h
  have hwQ : q4rep v (u s) ∈ QK := by
    refine q4_mem_of hwp ?_ ?_ ?_ ?_
    · rw [w0, w1, w2]
      exact ⟨hn 0, hse01, d02, hs0'.le⟩
    · rw [w1, w2, w3, hun s]
      exact ⟨hn 1, hse12, hs13'.le, hs1'.le⟩
    · rw [w2, w3, w4]
      exact ⟨n2, e23, d20, g2⟩
    · rw [w3, w4, w5, dist_comm (v 3) (u s)]
      exact ⟨n3, e30, hs13'.le, hs3'.le⟩
  have hwc := q4_conv h036 hwQ
  refine ⟨q4rep v (u s), hwQ, ?_⟩
  rw [q4_split hwc, q4_split hc, w0, w1, w2, w3]
  linarith [hsτ hs0']

/-- **Lateral motion of `v 1` about `ℝ v 0`**: if `|v 1 - v 3| > 3` and `|v 1 - v 2| > 2`, `τ` is not minimal at `v`. -/
theorem q4_lat1 (h036 : Ineq.Entry0036) (h087 : Ineq.Entry0087) {v : ℕ → R3} (hv : v ∈ QK)
    (h13 : 3 < dist (v 1) (v 3)) (h12 : 2 < dist (v 1) (v 2)) : ∃ w ∈ QK, tauP w 4 < tauP v 4 := by
  have hc := q4_conv h036 hv
  have hn := hv.2.1
  have he01 : 2 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 2 * h0 := hv.2.2.1 0
  have he12 : 2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 2 * h0 := hv.2.2.1 1
  have hd02 : 3 ≤ dist (v 0) (v 2) := hv.2.2.2.1 0
  have d0 : 0 < det3 (v 0) (v 1) (v 2) := hc.convex 0 2 le_rfl (by norm_num)
  have ha : v 0 ≠ 0 := by
    intro h
    have := (hn 0).1
    rw [h, norm_zero] at this
    norm_num at this
  obtain ⟨u, hu, hu0, hun, hua, hub⟩ := q4_curve ha d0.ne'
  refine q4_move h036 hv h13 hu hu0 hun ?_
  have hcd := q4_ev (f := fun s => dist (u s) (v 2)) (hu.dist continuous_const) (by simp only [hu0]; exact h12)
  filter_upwards [hub, hcd] with s hs1 hs2
  have hs2' : 2 < dist (u s) (v 2) := hs2
  refine ⟨?_, ⟨hs2'.le, by linarith [he12.2]⟩, fun hdet' => ?_⟩
  · rw [dist_comm, hua s, dist_comm]
    exact he01
  · -- the edge `|v 1 - v 2|` decreases, the rest of the simplex is unchanged
    rw [q4_tauTri_cyc (u s), q4_tauTri_cyc (v 1)]
    have hus0 : ‖u s - v 0‖ = ‖v 1 - v 0‖ := by rw [← dist_eq_norm, ← dist_eq_norm, hua s]
    have hD : 0 < (sx (v 0) (v 2) (u s)).delta := by
      rw [delta_eq, det3_swap23, neg_sq]
      have : det3 (v 0) (u s) (v 2) ≠ 0 := hdet'.ne'
      positivity
    have hD' : 0 < (sx (v 0) (v 2) (v 1)).delta := by
      rw [delta_eq, det3_swap23, neg_sq]
      have : det3 (v 0) (v 1) (v 2) ≠ 0 := d0.ne'
      positivity
    simp only [SX.delta, sx, hun s, hus0] at hD hD' ⊢
    have h44 : ‖u s - v 2‖ ^ 2 < ‖v 1 - v 2‖ ^ 2 := by
      have h := hs1
      rw [dist_eq_norm, dist_eq_norm] at h
      rw [sq, sq]
      exact mul_self_lt_mul_self (norm_nonneg _) h
    have hb4 : 4 ≤ ‖u s - v 2‖ ^ 2 :=
      (sq_box (a := v 2) (b := u s) (by rw [dist_comm]; exact hs2'.le)
        (by rw [dist_comm]; linarith [he12.2])).1
    have b4' : ‖v 1 - v 2‖ ^ 2 ≤ 6.3504 := by
      rw [norm_sub_rev]
      exact (sq_box he12.1 he12.2).2
    have b6 : 9 ≤ ‖v 2 - v 0‖ ^ 2 := by
      have h : 3 ≤ ‖v 2 - v 0‖ := by rw [← dist_eq_norm, dist_comm]; exact hd02
      nlinarith
    have b6' : ‖v 2 - v 0‖ ^ 2 ≤ (√(‖v 0‖ ^ 2) + √(‖v 2‖ ^ 2)) ^ 2 := by
      rw [sqrt_norm_sq, sqrt_norm_sq]
      have h := norm_sub_le (v 2) (v 0)
      nlinarith [mul_le_mul h h (norm_nonneg _) (add_nonneg (norm_nonneg (v 2)) (norm_nonneg (v 0)))]
    exact q4_mono h087 (norm_sq_box (hn 0).1 (hn 0).2) (norm_sq_box (hn 2).1 (hn 2).2)
      (norm_sq_box (hn 1).1 (hn 1).2) hb4 h44 b4' (sq_box he01.1 he01.2) b6 b6' hD hD'

/-- **Lateral motion of `v 1` about `ℝ v 2`**: if `|v 1 - v 3| > 3` and `|v 0 - v 1| > 2`, `τ` is not minimal at `v`. -/
theorem q4_lat2 (h036 : Ineq.Entry0036) (h087 : Ineq.Entry0087) {v : ℕ → R3} (hv : v ∈ QK)
    (h13 : 3 < dist (v 1) (v 3)) (h01 : 2 < dist (v 0) (v 1)) : ∃ w ∈ QK, tauP w 4 < tauP v 4 := by
  have hc := q4_conv h036 hv
  have hn := hv.2.1
  have he01 : 2 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 2 * h0 := hv.2.2.1 0
  have he12 : 2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 2 * h0 := hv.2.2.1 1
  have hd02 : 3 ≤ dist (v 0) (v 2) := hv.2.2.2.1 0
  have d0 : 0 < det3 (v 0) (v 1) (v 2) := hc.convex 0 2 le_rfl (by norm_num)
  have e210 : det3 (v 2) (v 1) (v 0) = -det3 (v 0) (v 1) (v 2) := by simp only [det3]; ring
  have d0' : det3 (v 2) (v 1) (v 0) ≠ 0 := by rw [e210]; exact neg_ne_zero.mpr d0.ne'
  have ha : v 2 ≠ 0 := by
    intro h
    have := (hn 2).1
    rw [h, norm_zero] at this
    norm_num at this
  obtain ⟨u, hu, hu0, hun, hua, hub⟩ := q4_curve ha d0'
  refine q4_move h036 hv h13 hu hu0 hun ?_
  have hcd := q4_ev (f := fun s => dist (u s) (v 0)) (hu.dist continuous_const)
    (by simp only [hu0]; rw [dist_comm]; exact h01)
  filter_upwards [hub, hcd] with s hs1 hs2
  have hs2' : 2 < dist (u s) (v 0) := hs2
  have e10 : dist (v 1) (v 0) ≤ 2 * h0 := by rw [dist_comm]; exact he01.2
  refine ⟨⟨by rw [dist_comm]; exact hs2'.le, by rw [dist_comm]; linarith⟩, by rw [hua s]; exact he12,
    fun hdet' => ?_⟩
  -- the edge `|v 1 - v 0|` decreases, the rest of the simplex is unchanged
  rw [tauTri_swap (u s) (v 2) (v 0), tauTri_swap (v 1) (v 2) (v 0), q4_tauTri_cyc (u s), q4_tauTri_cyc (v 1)]
  have hus2 : ‖u s - v 2‖ = ‖v 1 - v 2‖ := by rw [← dist_eq_norm, ← dist_eq_norm, hua s]
  have hD : 0 < (sx (v 2) (v 0) (u s)).delta := by
    have e : det3 (v 2) (v 0) (u s) = det3 (v 0) (u s) (v 2) := by simp only [det3]; ring
    rw [delta_eq, e]
    have : det3 (v 0) (u s) (v 2) ≠ 0 := hdet'.ne'
    positivity
  have hD' : 0 < (sx (v 2) (v 0) (v 1)).delta := by
    have e : det3 (v 2) (v 0) (v 1) = det3 (v 0) (v 1) (v 2) := by simp only [det3]; ring
    rw [delta_eq, e]
    have : det3 (v 0) (v 1) (v 2) ≠ 0 := d0.ne'
    positivity
  simp only [SX.delta, sx, hun s, hus2] at hD hD' ⊢
  have h44 : ‖u s - v 0‖ ^ 2 < ‖v 1 - v 0‖ ^ 2 := by
    have h := hs1
    rw [dist_eq_norm, dist_eq_norm] at h
    rw [sq, sq]
    exact mul_self_lt_mul_self (norm_nonneg _) h
  have hb4 : 4 ≤ ‖u s - v 0‖ ^ 2 :=
    (sq_box (a := v 0) (b := u s) (by rw [dist_comm]; exact hs2'.le) (by rw [dist_comm]; linarith)).1
  have b4' : ‖v 1 - v 0‖ ^ 2 ≤ 6.3504 := (sq_box he01.1 he01.2).2
  have b5 : 4 ≤ ‖v 1 - v 2‖ ^ 2 ∧ ‖v 1 - v 2‖ ^ 2 ≤ 6.3504 := by
    rw [norm_sub_rev]
    exact sq_box he12.1 he12.2
  have b6 : 9 ≤ ‖v 0 - v 2‖ ^ 2 := by
    have h : 3 ≤ ‖v 0 - v 2‖ := by rw [← dist_eq_norm]; exact hd02
    nlinarith
  have b6' : ‖v 0 - v 2‖ ^ 2 ≤ (√(‖v 2‖ ^ 2) + √(‖v 0‖ ^ 2)) ^ 2 := by
    rw [sqrt_norm_sq, sqrt_norm_sq]
    have h := norm_sub_le (v 0) (v 2)
    nlinarith [mul_le_mul h h (norm_nonneg _) (add_nonneg (norm_nonneg (v 0)) (norm_nonneg (v 2)))]
  exact q4_mono h087 (norm_sq_box (hn 2).1 (hn 2).2) (norm_sq_box (hn 0).1 (hn 0).2)
    (norm_sq_box (hn 1).1 (hn 1).2) hb4 h44 b4' b5 b6 b6' hD hD'

/-- **At a minimizer of `τ` on `QK` with `|v 1 - v 3| > 3`, both edges at `v 1` have length `2`** (Lemma `lateral
motions` (1)). -/
theorem q4_min_edges (h036 : Ineq.Entry0036) (h087 : Ineq.Entry0087) {v : ℕ → R3} (hv : v ∈ QK)
    (hmin : ∀ w ∈ QK, tauP v 4 ≤ tauP w 4) (h13 : 3 < dist (v 1) (v 3)) :
    dist (v 0) (v 1) = 2 ∧ dist (v 1) (v 2) = 2 := by
  have he01 : 2 ≤ dist (v 0) (v 1) := (hv.2.2.1 0).1
  have he12 : 2 ≤ dist (v 1) (v 2) := (hv.2.2.1 1).1
  constructor
  · by_contra hne
    obtain ⟨w, hw, hlt⟩ := q4_lat2 h036 h087 hv h13 (lt_of_le_of_ne he01 (Ne.symm hne))
    linarith [hmin w hw]
  · by_contra hne
    obtain ⟨w, hw, hlt⟩ := q4_lat1 h036 h087 hv h13 (lt_of_le_of_ne he12 (Ne.symm hne))
    linarith [hmin w hw]

end Kepler

#print axioms Kepler.q4_curve
#print axioms Kepler.q4_move
#print axioms Kepler.q4_min_edges
