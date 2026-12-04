import Kepler.Ineq.Statements
import Kepler.Analytic.Constants
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Lateral motion (Section 7: the paragraph before Computation `deform`)

Moving a vertex `v` of a triangle `{v₁, v₂, v₃}` with the other two vertices and the norm of `v` fixed changes one
edge of the simplex `{0, v₁, v₂, v₃}`. This file has the analytic facts behind the lateral motion of the text.

* **No interior minimum** (`lat_ge_min`): if `g' = φ n` with `φ > 0` and `n' < 0` at every zero of `n`, then
  `g ≥ min (g a) (g b)` on `[a, b]` (a minimum in the interior would be a zero of `n` where `n` decreases, so `g`
  would decrease just after it).
* **Scale invariance** (`lat_dihatn_scale`, `lat_delta_scale`): the dihedral angles of `{0, v₁, v₂, v₃}` are those
  of the simplex of the projections `2 vᵢ / |vᵢ|`, whose squared edges are `latPr xᵢ xⱼ xᵢⱼ` (`xᵢ = |vᵢ|²`,
  `xᵢⱼ = |vᵢ - vⱼ|²`); `latPr` is affine and increasing in `xᵢⱼ`.
* **The derivative** (`latG_hasDerivAt`): for the simplex with the edges `2` from the origin and the opposite
  squared edges `t, x₅, x₆`, the weighted sum `latG r₁ r₂ r₃ x₅ x₆ t` of its three dihedral angles has the
  derivative `num1 r₁ r₂ r₃ t x₅ x₆ / (2 √Δ (16 - t) t)` in `t` where `Δ > 0` (`num1`, `dnum1` of the list;
  `∂ num1 / ∂ t = 4 dnum1`, `lat_hasDerivAt_num1`).
* **Lateral motion** (`lat_min_ends`, with the entry `1834976363` of Computation `deform`): along an affine
  increasing reparametrization `p` of the moving edge, `latG ∘ p` is at least its minimum at the two ends, for
  weights `rᵢ ∈ [1, 1 + σ₀/π]` (`lat_rho_box`), `t ∈ [(2/h₀)², 15.53]`, `x₅, x₆ ∈ [(2/h₀)², 16]` and `Δ > 0`.
-/

namespace Kepler

open Set Filter
open scoped Real Topology

/-! ## No interior minimum -/

/-- **No interior minimum.** If `g' = φ n` on `(a, b)` with `φ > 0`, and `n' < 0` at every zero of `n` in `(a, b)`
(so `n` changes its sign at most once, from `+` to `-`), then `g ≥ min (g a) (g b)` on `[a, b]`. -/
theorem lat_ge_min {g φ n n' : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (Icc a b))
    (hφ : ∀ t ∈ Ioo a b, 0 < φ t) (hgd : ∀ t ∈ Ioo a b, HasDerivAt g (φ t * n t) t)
    (hnd : ∀ t ∈ Ioo a b, HasDerivAt n (n' t) t) (hcrit : ∀ t ∈ Ioo a b, n t = 0 → n' t < 0) :
    ∀ t ∈ Icc a b, min (g a) (g b) ≤ g t := by
  intro t ht
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t, ht⟩ hg
  have hmin' : ∀ y ∈ Icc a b, g c ≤ g y := isMinOn_iff.mp hmin
  have hct : g c ≤ g t := hmin' t ht
  have hca : a < c := by
    rcases eq_or_lt_of_le hc.1 with h | h
    · rw [← h] at hct
      linarith [min_le_left (g a) (g b)]
    · exact h
  have hcb : c < b := by
    rcases eq_or_lt_of_le hc.2 with h | h
    · rw [h] at hct
      linarith [min_le_right (g a) (g b)]
    · exact h
  have hc' : c ∈ Ioo a b := ⟨hca, hcb⟩
  have h0 : φ c * n c = 0 :=
    (hmin.isLocalMin (Icc_mem_nhds hca hcb)).hasDerivAt_eq_zero (hgd c hc')
  have hn0 : n c = 0 := (mul_eq_zero.mp h0).resolve_left (hφ c hc').ne'
  have hn' : n' c < 0 := hcrit c hc' hn0
  -- `n < 0` on an interval `(c, u)`
  have hsub' : Ioi c ⊆ {c}ᶜ := fun s hs => by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact (Set.mem_Ioi.mp hs).ne'
  have hsl : ∀ᶠ s in 𝓝[>] c, slope n c s < 0 :=
    ((hasDerivAt_iff_tendsto_slope.mp (hnd c hc')).mono_left (nhdsWithin_mono c hsub')).eventually
      (eventually_lt_nhds hn')
  have hneg : ∀ᶠ s in 𝓝[>] c, n s < 0 := by
    filter_upwards [hsl, self_mem_nhdsWithin] with s hs hcs
    have hcs' : c < s := hcs
    rw [slope_def_field, hn0, sub_zero] at hs
    by_contra hns
    push Not at hns
    have := div_nonneg hns (sub_pos.mpr hcs').le
    linarith
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hneg
  have hu' : c < u := hu
  have hm := lt_min hu' hcb
  obtain ⟨s, hcs, hsu, hsb⟩ : ∃ s, c < s ∧ s < u ∧ s < b :=
    ⟨(c + min u b) / 2, by linarith, by linarith [min_le_left u b], by linarith [min_le_right u b]⟩
  -- the mean value theorem on `[c, s]`
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope g (fun y => φ y * n y) hcs
    (hg.mono (Icc_subset_Icc hc.1 hsb.le)) (fun y hy => hgd y ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hξe' : φ ξ * n ξ = (g s - g c) / (s - c) := hξe
  have hnξ : n ξ < 0 := hsub ⟨hξ.1, by linarith [hξ.2]⟩
  have hφξ : 0 < φ ξ := hφ ξ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hgs : g c ≤ g s := hmin' s ⟨by linarith, hsb.le⟩
  have h1 : φ ξ * n ξ < 0 := mul_neg_of_pos_of_neg hφξ hnξ
  have h2 : 0 ≤ (g s - g c) / (s - c) := div_nonneg (by linarith) (by linarith)
  linarith

/-! ## Derivatives -/

theorem lat_hasDerivAt_lin {f : ℝ → ℝ} {d : ℝ} (b c t : ℝ) (hf : ∀ s, f s = b * s + c) (hd : b = d) :
    HasDerivAt f d t := by
  have e : f = fun s => b * s + c := funext hf
  subst e
  exact (((hasDerivAt_id' t).const_mul b).add_const c).congr_deriv (by rw [← hd]; ring)

theorem lat_hasDerivAt_quad {f : ℝ → ℝ} {d : ℝ} (a b c t : ℝ) (hf : ∀ s, f s = a * s ^ 2 + b * s + c)
    (hd : 2 * a * t + b = d) : HasDerivAt f d t := by
  have e : f = fun s => a * (s * s) + b * s + c := funext fun s => by rw [hf]; ring
  subst e
  exact (((((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).const_mul a).fun_add
    ((hasDerivAt_id' t).const_mul b)).add_const c).congr_deriv (by rw [← hd]; ring)

/-- The derivative of `π/2 + arctan(-A / √(16 D))` (this is `dihatn_x 4 x₂ x₃ …` with `A = Δ₄`, `D = Δ`). -/
theorem lat_hasDerivAt_atn {A D : ℝ → ℝ} {A' D' t : ℝ} (hA : HasDerivAt A A' t) (hD : HasDerivAt D D' t)
    (hD0 : 0 < D t) :
    HasDerivAt (fun s => π / 2 + Real.arctan (-A s / √(4 * 4 * D s)))
      (-2 * (2 * A' * D t - A t * D') / (√(D t) * (16 * D t + A t ^ 2))) t := by
  have hB0 : 0 < 4 * 4 * D t := mul_pos (by norm_num) hD0
  have hS0 : √(4 * 4 * D t) ≠ 0 := (Real.sqrt_pos.mpr hB0).ne'
  have h := ((hA.fun_neg.fun_div ((hD.const_mul (4 * 4)).sqrt hB0.ne') hS0).arctan).const_add (π / 2)
  refine h.congr_deriv ?_
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 * 4), Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 4)]
  have hs : 0 < √(D t) := Real.sqrt_pos.mpr hD0
  have hs2 : √(D t) ^ 2 = D t := Real.sq_sqrt hD0.le
  set S := √(D t) with hSdef
  rw [← hs2]
  have hS : S ≠ 0 := hs.ne'
  have hP : 16 * S ^ 2 + A t ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- `Δ` of the simplex with the three edges `2` from the origin. -/
theorem lat_delta_444 (a b c : ℝ) : Ineq.delta_x 4 4 4 a b c =
    -4 * a ^ 2 - 4 * b ^ 2 - 4 * c ^ 2 + 8 * a * b + 8 * a * c + 8 * b * c - a * b * c := by
  unfold Ineq.delta_x
  ring

/-- `Δ > 0` forces `(16 - t) t ≠ 0` (`16 Δ + Δ₄² = υ(4, 4, t) υ(4, 4, x₆)`). -/
theorem lat_t_ne {t y5 y6 : ℝ} (hD : 0 < Ineq.delta_x 4 4 4 t y5 y6) : (16 - t) * t ≠ 0 := by
  have e : (16 - t) * t * (y6 * (16 - y6)) =
      16 * Ineq.delta_x 4 4 4 t y5 y6 + Ineq.delta_x4 4 4 4 y5 y6 t ^ 2 := by
    unfold Ineq.delta_x Ineq.delta_x4
    ring
  have h : 0 < (16 - t) * t * (y6 * (16 - y6)) := by
    rw [e]
    exact add_pos_of_pos_of_nonneg (by linarith) (sq_nonneg _)
  exact left_ne_zero_of_mul h.ne'

theorem lat_den_ne {t y5 y6 : ℝ} (hD : 0 < Ineq.delta_x 4 4 4 t y5 y6) :
    2 * √(Ineq.delta_x 4 4 4 t y5 y6) * (16 - t) * t ≠ 0 := by
  have ht := lat_t_ne hD
  have hs : 0 < √(Ineq.delta_x 4 4 4 t y5 y6) := Real.sqrt_pos.mpr hD
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hs.ne') (left_ne_zero_of_mul ht))
    (right_ne_zero_of_mul ht)

/-- The dihedral angle along the edge opposite to `t`. -/
theorem lat_hasDerivAt_dih1 (y5 y6 : ℝ) {t : ℝ} (hD : 0 < Ineq.delta_x 4 4 4 t y5 y6) :
    HasDerivAt (fun s => Ineq.dihatn_x 4 4 4 s y5 y6)
      (4 * t * (16 - t) / (2 * √(Ineq.delta_x 4 4 4 t y5 y6) * (16 - t) * t)) t := by
  have hA : HasDerivAt (fun s => Ineq.delta_x4 4 4 4 s y5 y6) (-8) t :=
    lat_hasDerivAt_lin (-8) (8 * y5 + 8 * y6 - y5 * y6) t (fun s => by unfold Ineq.delta_x4; ring) rfl
  have hD' : HasDerivAt (fun s => Ineq.delta_x 4 4 4 s y5 y6) (Ineq.delta_x4 4 4 4 t y5 y6) t :=
    lat_hasDerivAt_quad (-4) (8 * y5 + 8 * y6 - y5 * y6) (-4 * y5 ^ 2 - 4 * y6 ^ 2 + 8 * y5 * y6) t
      (fun s => by unfold Ineq.delta_x; ring) (by unfold Ineq.delta_x4; ring)
  refine (lat_hasDerivAt_atn hA hD' hD).congr_deriv ?_
  have hs : 0 < √(Ineq.delta_x 4 4 4 t y5 y6) := Real.sqrt_pos.mpr hD
  have h1 : √(Ineq.delta_x 4 4 4 t y5 y6) *
      (16 * Ineq.delta_x 4 4 4 t y5 y6 + Ineq.delta_x4 4 4 4 t y5 y6 ^ 2) ≠ 0 :=
    mul_ne_zero hs.ne' (add_pos_of_pos_of_nonneg (by linarith) (sq_nonneg _)).ne'
  rw [div_eq_div_iff h1 (lat_den_ne hD)]
  ring

/-- The dihedral angle along the edge opposite to `x₅`. -/
theorem lat_hasDerivAt_dih2 (y5 y6 : ℝ) {t : ℝ} (hD : 0 < Ineq.delta_x 4 4 4 t y5 y6) :
    HasDerivAt (fun s => Ineq.dihatn_x 4 4 4 y5 y6 s)
      (-4 * (8 * (y5 - y6) - t * (y5 - 8)) / (2 * √(Ineq.delta_x 4 4 4 t y5 y6) * (16 - t) * t)) t := by
  have e : Ineq.delta_x 4 4 4 y5 y6 t = Ineq.delta_x 4 4 4 t y5 y6 := by
    unfold Ineq.delta_x
    ring
  have hA : HasDerivAt (fun s => Ineq.delta_x4 4 4 4 y5 y6 s) (8 - y6) t :=
    lat_hasDerivAt_lin (8 - y6) (-8 * y5 + 8 * y6) t (fun s => by unfold Ineq.delta_x4; ring) rfl
  have hD' : HasDerivAt (fun s => Ineq.delta_x 4 4 4 y5 y6 s) (Ineq.delta_x4 4 4 4 t y5 y6) t :=
    lat_hasDerivAt_quad (-4) (8 * y5 + 8 * y6 - y5 * y6) (-4 * y5 ^ 2 - 4 * y6 ^ 2 + 8 * y5 * y6) t
      (fun s => by unfold Ineq.delta_x; ring) (by unfold Ineq.delta_x4; ring)
  have hD2 : 0 < Ineq.delta_x 4 4 4 y5 y6 t := by rw [e]; exact hD
  refine (lat_hasDerivAt_atn hA hD' hD2).congr_deriv ?_
  rw [e]
  have hs : 0 < √(Ineq.delta_x 4 4 4 t y5 y6) := Real.sqrt_pos.mpr hD
  have h1 : √(Ineq.delta_x 4 4 4 t y5 y6) *
      (16 * Ineq.delta_x 4 4 4 t y5 y6 + Ineq.delta_x4 4 4 4 y5 y6 t ^ 2) ≠ 0 :=
    mul_ne_zero hs.ne' (add_pos_of_pos_of_nonneg (by linarith) (sq_nonneg _)).ne'
  rw [div_eq_div_iff h1 (lat_den_ne hD)]
  generalize √(Ineq.delta_x 4 4 4 t y5 y6) = S
  unfold Ineq.delta_x Ineq.delta_x4
  ring

/-- The dihedral angle along the edge opposite to `x₆`. -/
theorem lat_hasDerivAt_dih3 (y5 y6 : ℝ) {t : ℝ} (hD : 0 < Ineq.delta_x 4 4 4 t y5 y6) :
    HasDerivAt (fun s => Ineq.dihatn_x 4 4 4 y6 s y5)
      (-4 * (8 * (y6 - y5) - t * (y6 - 8)) / (2 * √(Ineq.delta_x 4 4 4 t y5 y6) * (16 - t) * t)) t := by
  have e : Ineq.delta_x 4 4 4 y6 t y5 = Ineq.delta_x 4 4 4 t y5 y6 := by
    unfold Ineq.delta_x
    ring
  have hA : HasDerivAt (fun s => Ineq.delta_x4 4 4 4 y6 s y5) (8 - y5) t :=
    lat_hasDerivAt_lin (8 - y5) (8 * y5 - 8 * y6) t (fun s => by unfold Ineq.delta_x4; ring) rfl
  have hD' : HasDerivAt (fun s => Ineq.delta_x 4 4 4 y6 s y5) (Ineq.delta_x4 4 4 4 t y5 y6) t :=
    lat_hasDerivAt_quad (-4) (8 * y5 + 8 * y6 - y5 * y6) (-4 * y5 ^ 2 - 4 * y6 ^ 2 + 8 * y5 * y6) t
      (fun s => by unfold Ineq.delta_x; ring) (by unfold Ineq.delta_x4; ring)
  have hD2 : 0 < Ineq.delta_x 4 4 4 y6 t y5 := by rw [e]; exact hD
  refine (lat_hasDerivAt_atn hA hD' hD2).congr_deriv ?_
  rw [e]
  have hs : 0 < √(Ineq.delta_x 4 4 4 t y5 y6) := Real.sqrt_pos.mpr hD
  have h1 : √(Ineq.delta_x 4 4 4 t y5 y6) *
      (16 * Ineq.delta_x 4 4 4 t y5 y6 + Ineq.delta_x4 4 4 4 y6 t y5 ^ 2) ≠ 0 :=
    mul_ne_zero hs.ne' (add_pos_of_pos_of_nonneg (by linarith) (sq_nonneg _)).ne'
  rw [div_eq_div_iff h1 (lat_den_ne hD)]
  generalize √(Ineq.delta_x 4 4 4 t y5 y6) = S
  unfold Ineq.delta_x Ineq.delta_x4
  ring

/-- The weighted sum of the dihedral angles of the simplex with the three edges `2` from the origin and the
opposite squared edges `t, x₅, x₆` (the angles along the edges opposite to `t`, `x₅`, `x₆`, weighted by `r₁`,
`r₂`, `r₃`). -/
noncomputable def latG (r1 r2 r3 y5 y6 t : ℝ) : ℝ :=
  r1 * Ineq.dihatn_x 4 4 4 t y5 y6 + r2 * Ineq.dihatn_x 4 4 4 y5 y6 t + r3 * Ineq.dihatn_x 4 4 4 y6 t y5

/-- **The derivative along a lateral motion**: `∂ latG / ∂ t = num1 r₁ r₂ r₃ t x₅ x₆ / (2 √Δ (16 - t) t)`. -/
theorem latG_hasDerivAt (r1 r2 r3 y5 y6 : ℝ) {t : ℝ} (hD : 0 < Ineq.delta_x 4 4 4 t y5 y6) :
    HasDerivAt (latG r1 r2 r3 y5 y6)
      (Ineq.num1 r1 r2 r3 t y5 y6 / (2 * √(Ineq.delta_x 4 4 4 t y5 y6) * (16 - t) * t)) t := by
  have h := (((lat_hasDerivAt_dih1 y5 y6 hD).const_mul r1).fun_add
    ((lat_hasDerivAt_dih2 y5 y6 hD).const_mul r2)).fun_add ((lat_hasDerivAt_dih3 y5 y6 hD).const_mul r3)
  refine h.congr_deriv ?_
  unfold Ineq.num1
  ring

/-- `∂ num1 / ∂ x₄ = 4 dnum1`. -/
theorem lat_hasDerivAt_num1 (r1 r2 r3 y5 y6 t : ℝ) :
    HasDerivAt (fun s => Ineq.num1 r1 r2 r3 s y5 y6) (4 * Ineq.dnum1 r1 r2 r3 t y5 y6) t :=
  lat_hasDerivAt_quad (-4 * r1) (4 * (16 * r1 + (y5 - 8) * r2 + (y6 - 8) * r3)) (-32 * (y5 - y6) * (r2 - r3)) t
    (fun s => by unfold Ineq.num1; ring) (by unfold Ineq.dnum1; ring)

/-! ## Scale invariance -/

/-- The squared distance of `2 v / |v|` and `2 w / |w|` for `|v|² = a`, `|w|² = b`, `|v - w|² = c`. -/
noncomputable def latPr (a b c : ℝ) : ℝ := 8 - 4 * ((a + b - c) / (√a * √b))

theorem latPr_comm (a b c : ℝ) : latPr a b c = latPr b a c := by
  unfold latPr
  ring

/-- `latPr a b` is affine and increasing (for `a, b > 0`). -/
theorem latPr_hasDerivAt (a b c : ℝ) : HasDerivAt (latPr a b) (4 / (√a * √b)) c :=
  lat_hasDerivAt_lin (4 / (√a * √b)) (8 - 4 * ((a + b) / (√a * √b))) c (fun s => by unfold latPr; ring) rfl

theorem lat_back {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    √a ^ 2 + √b ^ 2 - √a * √b * ((a + b - c) / (√a * √b)) = c := by
  have hab : √a * √b ≠ 0 := (mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)).ne'
  rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, mul_div_cancel₀ _ hab]
  ring

theorem lat_delta_scale_q (s1 s2 s3 q4 q5 q6 : ℝ) :
    Ineq.delta_x 4 4 4 (8 - 4 * q4) (8 - 4 * q5) (8 - 4 * q6) * (s1 ^ 2 * s2 ^ 2 * s3 ^ 2) =
      64 * Ineq.delta_x (s1 ^ 2) (s2 ^ 2) (s3 ^ 2) (s2 ^ 2 + s3 ^ 2 - s2 * s3 * q4)
        (s1 ^ 2 + s3 ^ 2 - s1 * s3 * q5) (s1 ^ 2 + s2 ^ 2 - s1 * s2 * q6) := by
  unfold Ineq.delta_x
  ring

theorem lat_delta4_scale_q (s1 s2 s3 q4 q5 q6 : ℝ) :
    Ineq.delta_x4 4 4 4 (8 - 4 * q4) (8 - 4 * q5) (8 - 4 * q6) * (s1 ^ 2 * s2 * s3) =
      16 * Ineq.delta_x4 (s1 ^ 2) (s2 ^ 2) (s3 ^ 2) (s2 ^ 2 + s3 ^ 2 - s2 * s3 * q4)
        (s1 ^ 2 + s3 ^ 2 - s1 * s3 * q5) (s1 ^ 2 + s2 ^ 2 - s1 * s2 * q6) := by
  unfold Ineq.delta_x4
  ring

theorem lat_atn_arg_scale {s1 s2 s3 D D' A A' : ℝ} (h1 : 0 < s1) (h2 : 0 < s2) (h3 : 0 < s3)
    (hD : D = D' * (s1 ^ 2 * s2 ^ 2 * s3 ^ 2) / 64) (hA : A = A' * (s1 ^ 2 * s2 * s3) / 16) :
    -A / √(4 * s1 ^ 2 * D) = -A' / √(4 * 4 * D') := by
  subst hD hA
  have hK : 0 < s1 ^ 2 * s2 * s3 / 4 := by positivity
  have e1 : √(4 * s1 ^ 2 * (D' * (s1 ^ 2 * s2 ^ 2 * s3 ^ 2) / 64)) = s1 ^ 2 * s2 * s3 / 4 * √D' := by
    rw [show 4 * s1 ^ 2 * (D' * (s1 ^ 2 * s2 ^ 2 * s3 ^ 2) / 64) = (s1 ^ 2 * s2 * s3 / 4) ^ 2 * D' by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK.le]
  have e2 : √(4 * 4 * D') = 4 * √D' := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 * 4), Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 4)]
  rw [e1, e2]
  rcases eq_or_ne (√D') 0 with h | h
  · rw [h]
    simp
  · rw [div_eq_div_iff (mul_ne_zero hK.ne' h) (mul_ne_zero (by norm_num) h)]
    ring

theorem lat_dihatn_scale_q {s1 s2 s3 : ℝ} (h1 : 0 < s1) (h2 : 0 < s2) (h3 : 0 < s3) (q4 q5 q6 : ℝ) :
    Ineq.dihatn_x (s1 ^ 2) (s2 ^ 2) (s3 ^ 2) (s2 ^ 2 + s3 ^ 2 - s2 * s3 * q4) (s1 ^ 2 + s3 ^ 2 - s1 * s3 * q5)
        (s1 ^ 2 + s2 ^ 2 - s1 * s2 * q6) = Ineq.dihatn_x 4 4 4 (8 - 4 * q4) (8 - 4 * q5) (8 - 4 * q6) := by
  have hD : Ineq.delta_x (s1 ^ 2) (s2 ^ 2) (s3 ^ 2) (s2 ^ 2 + s3 ^ 2 - s2 * s3 * q4)
      (s1 ^ 2 + s3 ^ 2 - s1 * s3 * q5) (s1 ^ 2 + s2 ^ 2 - s1 * s2 * q6) =
      Ineq.delta_x 4 4 4 (8 - 4 * q4) (8 - 4 * q5) (8 - 4 * q6) * (s1 ^ 2 * s2 ^ 2 * s3 ^ 2) / 64 := by
    linear_combination (-1 / 64 : ℝ) * lat_delta_scale_q s1 s2 s3 q4 q5 q6
  have hA : Ineq.delta_x4 (s1 ^ 2) (s2 ^ 2) (s3 ^ 2) (s2 ^ 2 + s3 ^ 2 - s2 * s3 * q4)
      (s1 ^ 2 + s3 ^ 2 - s1 * s3 * q5) (s1 ^ 2 + s2 ^ 2 - s1 * s2 * q6) =
      Ineq.delta_x4 4 4 4 (8 - 4 * q4) (8 - 4 * q5) (8 - 4 * q6) * (s1 ^ 2 * s2 * s3) / 16 := by
    linear_combination (-1 / 16 : ℝ) * lat_delta4_scale_q s1 s2 s3 q4 q5 q6
  unfold Ineq.dihatn_x
  rw [lat_atn_arg_scale h1 h2 h3 hD hA]

/-- **Scale invariance of the dihedral angle**: `dih(x) = dih` of the simplex of the projections `2 vᵢ / |vᵢ|`. -/
theorem lat_dihatn_scale {x1 x2 x3 : ℝ} (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (x4 x5 x6 : ℝ) :
    Ineq.dihatn_x x1 x2 x3 x4 x5 x6 =
      Ineq.dihatn_x 4 4 4 (latPr x2 x3 x4) (latPr x1 x3 x5) (latPr x1 x2 x6) := by
  have h := lat_dihatn_scale_q (Real.sqrt_pos.mpr h1) (Real.sqrt_pos.mpr h2) (Real.sqrt_pos.mpr h3)
    ((x2 + x3 - x4) / (√x2 * √x3)) ((x1 + x3 - x5) / (√x1 * √x3)) ((x1 + x2 - x6) / (√x1 * √x2))
  rw [lat_back h2 h3 x4, lat_back h1 h3 x5, lat_back h1 h2 x6, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le,
    Real.sq_sqrt h3.le] at h
  exact h

/-- **Scale invariance of `Δ`**: `Δ` of the projected simplex is `64 Δ / (x₁ x₂ x₃)`. -/
theorem lat_delta_scale {x1 x2 x3 : ℝ} (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (x4 x5 x6 : ℝ) :
    Ineq.delta_x 4 4 4 (latPr x2 x3 x4) (latPr x1 x3 x5) (latPr x1 x2 x6) * (x1 * x2 * x3) =
      64 * Ineq.delta_x x1 x2 x3 x4 x5 x6 := by
  have h := lat_delta_scale_q (√x1) (√x2) (√x3)
    ((x2 + x3 - x4) / (√x2 * √x3)) ((x1 + x3 - x5) / (√x1 * √x3)) ((x1 + x2 - x6) / (√x1 * √x2))
  rw [lat_back h2 h3 x4, lat_back h1 h3 x5, lat_back h1 h2 x6, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le,
    Real.sq_sqrt h3.le] at h
  exact h

/-! ## Bounds -/

theorem lat_sqrt_box {x : ℝ} (hx : 4 ≤ x ∧ x ≤ 6.3504) : 2 ≤ √x ∧ √x ≤ 2.52 ∧ √x ^ 2 = x := by
  have h0 := Real.sqrt_nonneg x
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ x by linarith [hx.1])
  refine ⟨?_, ?_, h2⟩
  · nlinarith [hx.1]
  · nlinarith [hx.2]

/-- The projected squared lengths of edges in `[2, 2h₀]` between points of norms in `[2, 2h₀]` lie in
`[(2/h₀)², 8]`. -/
theorem latPr_bounds {a b c : ℝ} (ha : 4 ≤ a ∧ a ≤ 6.3504) (hb : 4 ≤ b ∧ b ≤ 6.3504)
    (hc : 4 ≤ c ∧ c ≤ 6.3504) : 2 / 1.26 * (2 / 1.26) ≤ latPr a b c ∧ latPr a b c ≤ 8 := by
  obtain ⟨hu1, hu2, hu3⟩ := lat_sqrt_box ha
  obtain ⟨hv1, hv2, hv3⟩ := lat_sqrt_box hb
  have huv : 0 < √a * √b := mul_pos (by linarith) (by linarith)
  unfold latPr
  constructor
  · have key : (a + b - c) / (√a * √b) ≤ 5438 / 3969 := by
      rw [div_le_iff₀ huv]
      nlinarith [mul_nonneg (sub_nonneg.2 hu2) (sub_nonneg.2 hu1),
        mul_nonneg (sub_nonneg.2 hv2) (sub_nonneg.2 hv1), mul_nonneg (sub_nonneg.2 hu2) (sub_nonneg.2 hv2)]
    have e : (2 / 1.26 * (2 / 1.26) : ℝ) = 8 - 4 * (5438 / 3969) := by norm_num
    linarith
  · have : 0 ≤ (a + b - c) / (√a * √b) := div_nonneg (by linarith) huv.le
    linarith

theorem lat_const1_pos : 0 < Ineq.const1 := by
  unfold Ineq.const1
  exact div_pos (by linarith [sol0_bounds.1]) Real.pi_pos

/-- The weights `ρ(|v|)` of norms in `[2, 2h₀]` lie in `[1, 1 + σ₀/π]`. -/
theorem lat_rho_box {x : ℝ} (hx : 4 ≤ x ∧ x ≤ 6.3504) :
    1 ≤ Ineq.rho_fun √x ∧ Ineq.rho_fun √x ≤ 1 + Ineq.const1 := by
  obtain ⟨h1, h2, -⟩ := lat_sqrt_box hx
  have hc := lat_const1_pos
  unfold Ineq.rho_fun
  constructor
  · have : 0 ≤ Ineq.const1 * (√x - 2) / 0.52 :=
      div_nonneg (mul_nonneg hc.le (by linarith)) (by norm_num)
    linarith
  · have : Ineq.const1 * (√x - 2) / 0.52 ≤ Ineq.const1 := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 0.52)]
      nlinarith
    linarith

/-! ## Lateral motion -/

/-- **Lateral motion** (entry `1834976363`): along an affine increasing reparametrization `p` of the moving edge
`t`, `latG` is at least its minimum at the two ends, if `Δ > 0` along the motion. -/
theorem lat_min_ends (h019 : Ineq.Entry0019) {r1 r2 r3 y5 y6 k a b : ℝ} {p : ℝ → ℝ}
    (hr1 : 1 ≤ r1 ∧ r1 ≤ 1 + Ineq.const1) (hr2 : 1 ≤ r2 ∧ r2 ≤ 1 + Ineq.const1)
    (hr3 : 1 ≤ r3 ∧ r3 ≤ 1 + Ineq.const1)
    (hy5 : 2 / 1.26 * (2 / 1.26) ≤ y5 ∧ y5 ≤ 4 * 4) (hy6 : 2 / 1.26 * (2 / 1.26) ≤ y6 ∧ y6 ≤ 4 * 4)
    (hk : 0 < k) (hp : ∀ s, HasDerivAt p k s)
    (hpb : ∀ s ∈ Icc a b, 2 / 1.26 * (2 / 1.26) ≤ p s ∧ p s ≤ 15.53)
    (hD : ∀ s ∈ Icc a b, 0 < Ineq.delta_x 4 4 4 (p s) y5 y6) :
    ∀ s ∈ Icc a b,
      min (latG r1 r2 r3 y5 y6 (p a)) (latG r1 r2 r3 y5 y6 (p b)) ≤ latG r1 r2 r3 y5 y6 (p s) := by
  have hc : π * Ineq.const1 / π = Ineq.const1 := mul_div_cancel_left₀ Ineq.const1 Real.pi_ne_zero
  have hbr : ∀ r : ℝ, 1 ≤ r ∧ r ≤ 1 + Ineq.const1 → 1 ≤ r ∧ r ≤ 1 + π * Ineq.const1 / π := by
    intro r hr
    rw [hc]
    exact hr
  have hgd : ∀ u ∈ Icc a b, HasDerivAt (fun u => latG r1 r2 r3 y5 y6 (p u))
      (k / (2 * √(Ineq.delta_x 4 4 4 (p u) y5 y6) * (16 - p u) * p u) * Ineq.num1 r1 r2 r3 (p u) y5 y6) u := by
    intro u hu
    exact ((latG_hasDerivAt r1 r2 r3 y5 y6 (hD u hu)).comp u (hp u)).congr_deriv (by ring)
  refine lat_ge_min (g := fun u => latG r1 r2 r3 y5 y6 (p u))
    (φ := fun u => k / (2 * √(Ineq.delta_x 4 4 4 (p u) y5 y6) * (16 - p u) * p u))
    (n := fun u => Ineq.num1 r1 r2 r3 (p u) y5 y6) (n' := fun u => 4 * Ineq.dnum1 r1 r2 r3 (p u) y5 y6 * k)
    (fun u hu => (hgd u hu).continuousAt.continuousWithinAt) ?_
    (fun u hu => hgd u (Ioo_subset_Icc_self hu)) ?_ ?_
  · intro u hu
    have hu' := Ioo_subset_Icc_self hu
    obtain ⟨hp1, hp2⟩ := hpb u hu'
    have hS := Real.sqrt_pos.mpr (hD u hu')
    have h0 : (0 : ℝ) < 2 / 1.26 * (2 / 1.26) := by norm_num
    show 0 < k / (2 * √(Ineq.delta_x 4 4 4 (p u) y5 y6) * (16 - p u) * p u)
    exact div_pos hk (mul_pos (mul_pos (mul_pos two_pos hS) (by linarith)) (by linarith))
  · intro u _
    exact (lat_hasDerivAt_num1 r1 r2 r3 y5 y6 (p u)).comp u (hp u)
  · intro u hu hn
    have hn' : Ineq.num1 r1 r2 r3 (p u) y5 y6 = 0 := hn
    have hu' := Ioo_subset_Icc_self hu
    show 4 * Ineq.dnum1 r1 r2 r3 (p u) y5 y6 * k < 0
    rcases h019 r1 r2 r3 (p u) y5 y6 (hbr r1 hr1) (hbr r2 hr2) (hbr r3 hr3) (hpb u hu') hy5 hy6 with
      h | h | h
    · linarith
    · linarith
    · exact mul_neg_of_neg_of_pos (by linarith) hk

end Kepler

#print axioms Kepler.lat_ge_min
#print axioms Kepler.latG_hasDerivAt
#print axioms Kepler.lat_dihatn_scale
#print axioms Kepler.lat_delta_scale
#print axioms Kepler.latPr_bounds
#print axioms Kepler.lat_min_ends
