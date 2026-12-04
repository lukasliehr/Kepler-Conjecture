import Kepler.Analytic.Main
import Kepler.Analytic.Geom.Azim

/-!
# Section 6 of the text: finite packings in the annulus (first part)

* `PackB W`: a finite packing in the annulus `𝔹 = {2 ≤ |x| ≤ 2h₀}`; `calLW W = Σ L(|w|/2)`.
* `main_of_annulus` (Lemma `reduce-annulus`): the main estimate follows from `calLW W ≤ 12` for all finite
  packings in `𝔹`.
* `min_dist_sq_le` and `segment_inter_triangle` (Lemma `segment-triangle`).
* Lemma `planar`: `not_pos_parallel`, `not_mem_cone2`, `cone2_inter_cone2`.
-/

namespace Kepler

open MeasureTheory Metric Set
open scoped Real RealInnerProductSpace

/-! ## Packings in the annulus -/

/-- A finite packing in the annulus `𝔹`. -/
structure PackB (W : Finset R3) : Prop where
  norm_ge : ∀ w ∈ W, 2 ≤ ‖w‖
  norm_le : ∀ w ∈ W, ‖w‖ ≤ 2 * h0
  sep : ∀ v ∈ W, ∀ w ∈ W, v ≠ w → 2 ≤ dist v w

/-- `𝓛(W) = Σ_{w ∈ W} L(|w| / 2)`. -/
noncomputable def calLW (W : Finset R3) : ℝ := ∑ w ∈ W, Lfun (‖w‖ / 2)

/-- **The annulus bound**: every finite packing in `𝔹` has `𝓛 ≤ 12`. -/
def AnnulusBound : Prop := ∀ W : Finset R3, PackB W → calLW W ≤ 12

theorem h0_val : h0 = 1.26 := rfl

/-- **Lemma `reduce-annulus`.** -/
theorem main_of_annulus (h : AnnulusBound) : MainEstimate := by
  intro V hV v hv
  have hfin : (V ∩ closedBall v (2 * h0)).Finite := finite_inter_closedBall hV v (2 * h0)
  set S : Finset R3 := (hfin.toFinset).filter (fun w => w ≠ v) with hS
  have hmemS : ∀ w, w ∈ S ↔ w ∈ V ∧ dist w v ≤ 2 * h0 ∧ w ≠ v := by
    intro w
    simp only [hS, Finset.mem_filter, Set.Finite.mem_toFinset, mem_inter_iff, mem_closedBall]
    tauto
  -- the sum over `V \ {v}` is the sum over `S`
  have hsum : calL V v = ∑ w ∈ S, Lfun (dist w v / 2) := by
    unfold calL
    apply finsum_mem_eq_sum_of_subset
    · rintro w ⟨⟨hwV, hwv⟩, hw⟩
      rw [Function.mem_support] at hw
      rw [Finset.mem_coe, hmemS]
      refine ⟨hwV, ?_, hwv⟩
      by_contra hd
      push Not at hd
      exact hw (Lfun_of_ge (by linarith))
    · intro w hw
      rw [Finset.mem_coe, hmemS] at hw
      exact ⟨hw.1, hw.2.2⟩
  -- the translated set is a packing in `𝔹`
  set W : Finset R3 := S.image (fun w => w - v) with hW
  have hinj : Set.InjOn (fun w : R3 => w - v) S := fun a _ b _ hab => by simpa using hab
  have hpack : PackB W := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hx
      rw [hmemS] at hwS
      rw [← dist_eq_norm]
      exact hV w hwS.1 v hv hwS.2.2
    · intro x hx
      obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hx
      rw [hmemS] at hwS
      rw [← dist_eq_norm]
      exact hwS.2.1
    · intro x hx y hy hxy
      obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w', hwS', rfl⟩ := Finset.mem_image.mp hy
      rw [hmemS] at hwS hwS'
      rw [dist_sub_right]
      exact hV w hwS.1 w' hwS'.1 (fun h => hxy (by rw [h]))
  have hval : calLW W = calL V v := by
    rw [hsum, calLW, hW, Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro w _
    rw [dist_eq_norm]
  rw [← hval]
  exact h W hpack

/-! ## Lemma `segment-triangle` -/

/-- **A point of a triangle with sides at most `s` is within `s / √3` of a vertex**: with barycentric coordinates
`λᵢ`, `Σ λᵢ |p - uᵢ|² = Σ_{i<j} λᵢ λⱼ |uᵢ - uⱼ|² ≤ s²/3`. -/
theorem min_dist_sq_le (u1 u2 u3 : R3) (l1 l2 l3 s : ℝ) (h1 : 0 ≤ l1) (h2 : 0 ≤ l2) (h3 : 0 ≤ l3)
    (hl : l1 + l2 + l3 = 1) (d12 : dist u1 u2 ≤ s) (d13 : dist u1 u3 ≤ s) (d23 : dist u2 u3 ≤ s) :
    ∃ i : Fin 3, dist (l1 • u1 + l2 • u2 + l3 • u3) (![u1, u2, u3] i) ^ 2 ≤ s ^ 2 / 3 := by
  set p := l1 • u1 + l2 • u2 + l3 • u3 with hp
  have hs0 : 0 ≤ s := le_trans dist_nonneg d12
  have key : l1 * dist p u1 ^ 2 + l2 * dist p u2 ^ 2 + l3 * dist p u3 ^ 2 =
      l1 * l2 * dist u1 u2 ^ 2 + l1 * l3 * dist u1 u3 ^ 2 + l2 * l3 * dist u2 u3 ^ 2 := by
    simp only [dist_sq_eq, hp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hl3 : l3 = 1 - l1 - l2 := by linarith
    subst hl3
    ring
  have hb : l1 * l2 * dist u1 u2 ^ 2 + l1 * l3 * dist u1 u3 ^ 2 + l2 * l3 * dist u2 u3 ^ 2 ≤ s ^ 2 / 3 := by
    have e1 : dist u1 u2 ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ dist_nonneg d12 2
    have e2 : dist u1 u3 ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ dist_nonneg d13 2
    have e3 : dist u2 u3 ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ dist_nonneg d23 2
    have hprod : l1 * l2 + l1 * l3 + l2 * l3 ≤ 1 / 3 := by
      nlinarith [sq_nonneg (l1 - l2), sq_nonneg (l1 - l3), sq_nonneg (l2 - l3)]
    calc l1 * l2 * dist u1 u2 ^ 2 + l1 * l3 * dist u1 u3 ^ 2 + l2 * l3 * dist u2 u3 ^ 2
        ≤ l1 * l2 * s ^ 2 + l1 * l3 * s ^ 2 + l2 * l3 * s ^ 2 := by
          have := mul_le_mul_of_nonneg_left e1 (mul_nonneg h1 h2)
          have := mul_le_mul_of_nonneg_left e2 (mul_nonneg h1 h3)
          have := mul_le_mul_of_nonneg_left e3 (mul_nonneg h2 h3)
          linarith
      _ = (l1 * l2 + l1 * l3 + l2 * l3) * s ^ 2 := by ring
      _ ≤ 1 / 3 * s ^ 2 := mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = s ^ 2 / 3 := by ring
  by_contra hcon
  push Not at hcon
  have c1 := hcon 0
  have c2 := hcon 1
  have c3 := hcon 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at c1 c2 c3
  have t1 : 0 ≤ l1 * (dist p u1 ^ 2 - s ^ 2 / 3) := mul_nonneg h1 (by linarith)
  have t2 : 0 ≤ l2 * (dist p u2 ^ 2 - s ^ 2 / 3) := mul_nonneg h2 (by linarith)
  have t3 : 0 ≤ l3 * (dist p u3 ^ 2 - s ^ 2 / 3) := mul_nonneg h3 (by linarith)
  have hpos : 0 < l1 * (dist p u1 ^ 2 - s ^ 2 / 3) + l2 * (dist p u2 ^ 2 - s ^ 2 / 3) +
      l3 * (dist p u3 ^ 2 - s ^ 2 / 3) := by
    rcases (show 0 < l1 ∨ 0 < l2 ∨ 0 < l3 by
      by_contra h
      push Not at h
      linarith [h.1, h.2.1, h.2.2]) with h | h | h
    · have := mul_pos h (sub_pos.mpr c1)
      linarith
    · have := mul_pos h (sub_pos.mpr c2)
      linarith
    · have := mul_pos h (sub_pos.mpr c3)
      linarith
  have hl' : l1 * (s ^ 2 / 3) + l2 * (s ^ 2 / 3) + l3 * (s ^ 2 / 3) = s ^ 2 / 3 := by
    rw [← add_mul, ← add_mul, hl, one_mul]
  nlinarith [key, hb, hpos, hl']

/-- Stewart's identity: `|λa + (1-λ)b - u|² = λ|a-u|² + (1-λ)|b-u|² - λ(1-λ)|a-b|²`. -/
theorem stewart (a b u : R3) (l : ℝ) :
    dist (l • a + (1 - l) • b) u ^ 2 = l * dist a u ^ 2 + (1 - l) * dist b u ^ 2 - l * (1 - l) * dist a b ^ 2 := by
  simp only [dist_sq_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Lemma `segment-triangle`**: a segment of length at most `s` whose end points are at distance at least `2`
from the vertices of a (possibly degenerate) triangle with sides at most `s` does not meet the triangle, if
`s² < 48/7`. -/
theorem segment_inter_triangle (u1 u2 u3 a b : R3) {s l l1 l2 l3 : ℝ} (hs : s ^ 2 < 48 / 7)
    (d12 : dist u1 u2 ≤ s) (d13 : dist u1 u3 ≤ s) (d23 : dist u2 u3 ≤ s) (hab : dist a b ≤ s)
    (ha1 : 2 ≤ dist a u1) (ha2 : 2 ≤ dist a u2) (ha3 : 2 ≤ dist a u3)
    (hb1 : 2 ≤ dist b u1) (hb2 : 2 ≤ dist b u2) (hb3 : 2 ≤ dist b u3)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (h1 : 0 ≤ l1) (h2 : 0 ≤ l2) (h3 : 0 ≤ l3) (hsum : l1 + l2 + l3 = 1) :
    l • a + (1 - l) • b ≠ l1 • u1 + l2 • u2 + l3 • u3 := by
  intro heq
  obtain ⟨i, hi⟩ := min_dist_sq_le u1 u2 u3 l1 l2 l3 s h1 h2 h3 hsum d12 d13 d23
  rw [← heq] at hi
  have hab2 : dist a b ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ dist_nonneg hab 2
  have hll : l * (1 - l) ≤ 1 / 4 := by nlinarith [sq_nonneg (l - 1 / 2)]
  have hll0 : 0 ≤ l * (1 - l) := mul_nonneg hl0 (by linarith)
  have lower : ∀ u : R3, 2 ≤ dist a u → 2 ≤ dist b u → 4 - s ^ 2 / 4 ≤ dist (l • a + (1 - l) • b) u ^ 2 := by
    intro u hau hbu
    rw [stewart]
    have e1 : 4 ≤ dist a u ^ 2 := by nlinarith
    have e2 : 4 ≤ dist b u ^ 2 := by nlinarith
    have e3 : l * (1 - l) * dist a b ^ 2 ≤ s ^ 2 / 4 := by
      calc l * (1 - l) * dist a b ^ 2 ≤ 1 / 4 * s ^ 2 := by
            apply mul_le_mul hll hab2 (by positivity) (by norm_num)
        _ = s ^ 2 / 4 := by ring
    nlinarith
  fin_cases i
  · have := lower u1 ha1 hb1
    change dist _ u1 ^ 2 ≤ _ at hi
    nlinarith
  · have := lower u2 ha2 hb2
    change dist _ u2 ^ 2 ≤ _ at hi
    nlinarith
  · have := lower u3 ha3 hb3
    change dist _ u3 ^ 2 ≤ _ at hi
    nlinarith

/-! ## Lemma `planar` -/

theorem two_h0_sq : (2 * h0) ^ 2 < 48 / 7 := by norm_num [h0]

theorem two_h0_lt : 2 * h0 - 2 < 2 := by norm_num [h0]

/-- The cone `C{v, w} = {s v + t w : s, t ≥ 0}`. -/
def cone2 (v w : R3) : Set R3 := {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • v + t • w}

/-- **Lemma `planar` (1)**: distinct points of a packing in `𝔹` are not positive multiples of each other. -/
theorem not_pos_parallel {W : Finset R3} (hW : PackB W) {v w : R3} (hv : v ∈ W) (hw : w ∈ W) (hvw : v ≠ w)
    {c : ℝ} (hc : 0 < c) : w ≠ c • v := by
  intro h
  have hd := hW.sep v hv w hw hvw
  have h1 := hW.norm_ge v hv
  have h2 := hW.norm_le v hv
  have h3 := hW.norm_ge w hw
  have h4 := hW.norm_le w hw
  rw [h, dist_eq_norm] at hd
  rw [h, norm_smul, Real.norm_of_nonneg hc.le] at h3 h4
  have e : v - c • v = (1 - c) • v := by rw [sub_smul, one_smul]
  rw [e, norm_smul, Real.norm_eq_abs] at hd
  have hnv : 0 < ‖v‖ := by linarith
  -- `|1 - c| |v| = | |v| - c |v| | ≤ 2h₀ - 2`
  have : |1 - c| * ‖v‖ ≤ 2 * h0 - 2 := by
    rcases le_total c 1 with hc1 | hc1
    · rw [abs_of_nonneg (by linarith)]
      nlinarith
    · rw [abs_of_nonpos (by linarith)]
      nlinarith
  linarith [two_h0_lt]

/-- An edge (`|v - w| ≤ 2h₀`) of a packing in `𝔹` joins points that are not negative multiples of each other. -/
theorem not_neg_parallel {W : Finset R3} (hW : PackB W) {v w : R3} (hv : v ∈ W) (hw : w ∈ W)
    (hd : dist v w ≤ 2 * h0) {c : ℝ} (hc : c < 0) : w ≠ c • v := by
  intro h
  have h1 := hW.norm_ge v hv
  have h3 := hW.norm_ge w hw
  rw [h, dist_eq_norm] at hd
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_neg hc] at h3
  have e : v - c • v = (1 - c) • v := by rw [sub_smul, one_smul]
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)] at hd
  have : (1 - c) * ‖v‖ = ‖v‖ + (-c) * ‖v‖ := by ring
  rw [this] at hd
  linarith [show (2 * h0 : ℝ) < 4 by norm_num [h0]]

/-- The end points of an edge are independent. -/
theorem indep_of_edge {W : Finset R3} (hW : PackB W) {v w : R3} (hv : v ∈ W) (hw : w ∈ W) (hvw : v ≠ w)
    (hd : dist v w ≤ 2 * h0) : Indep2 v w := by
  intro h0'
  have hv0 : v ≠ 0 := by
    intro h
    have := hW.norm_ge v hv
    rw [h, norm_zero] at this
    linarith
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hnw : 0 < ‖w‖ := by linarith [hW.norm_ge w hw]
  have hi : |⟪v, w⟫ / (‖v‖ * ‖w‖)| = 1 := by
    have e : ⟪v, w⟫ ^ 2 = (‖v‖ * ‖w‖) ^ 2 := by linarith
    rw [abs_div, abs_of_pos (by positivity : 0 < ‖v‖ * ‖w‖), div_eq_one_iff_eq (by positivity)]
    rw [← sq_eq_sq₀ (abs_nonneg _) (by positivity), sq_abs]
    exact e
  obtain ⟨_, r, hr0, hr⟩ := (abs_real_inner_div_norm_mul_norm_eq_one_iff v w).mp hi
  rcases lt_or_gt_of_ne hr0 with hr' | hr'
  · exact not_neg_parallel hW hv hw hd hr' hr
  · exact not_pos_parallel hW hv hw hvw hr' hr

theorem dist_zero_left' (x : R3) : dist 0 x = ‖x‖ := by rw [dist_comm, dist_zero_right]

/-- **Lemma `planar` (2)**: no point of the packing lies in the cone over an edge, except its end points. -/
theorem not_mem_cone2 {W : Finset R3} (hW : PackB W) {v w u : R3} (hv : v ∈ W) (hw : w ∈ W) (hu : u ∈ W)
    (hvw : v ≠ w) (hd : dist v w ≤ 2 * h0) (huv : u ≠ v) (huw : u ≠ w) : u ∉ cone2 v w := by
  rintro ⟨s, t, hs, ht, rfl⟩
  have nv := hW.norm_ge v hv
  have nw := hW.norm_ge w hw
  have nv' := hW.norm_le v hv
  have nw' := hW.norm_le w hw
  have nu := hW.norm_ge _ hu
  have nu' := hW.norm_le _ hu
  have suv := hW.sep _ hu v hv huv
  have suw := hW.sep _ hu w hw huw
  by_cases hst : s + t ≤ 1
  · obtain ⟨i, hi⟩ := min_dist_sq_le 0 v w (1 - s - t) s t (2 * h0) (by linarith) hs ht (by ring)
      (by rw [dist_zero_left']; exact nv') (by rw [dist_zero_left']; exact nw') hd
    have e : (1 - s - t) • (0 : R3) + s • v + t • w = s • v + t • w := by simp
    rw [e] at hi
    have hb : (2 * h0) ^ 2 / 3 < 4 := by norm_num [h0]
    fin_cases i
    · change dist _ 0 ^ 2 ≤ _ at hi
      rw [dist_zero_right] at hi
      nlinarith
    · change dist _ v ^ 2 ≤ _ at hi
      nlinarith
    · change dist _ w ^ 2 ≤ _ at hi
      nlinarith
  · push Not at hst
    set σ := s + t with hσ
    have hσ0 : 0 < σ := by linarith
    apply segment_inter_triangle 0 (s • v + t • w) (s • v + t • w) v w two_h0_sq
      (by rw [dist_zero_left']; exact nu') (by rw [dist_zero_left']; exact nu') (by rw [dist_self]; norm_num [h0]) hd
      (by rw [dist_zero_right]; exact nv) (by rw [dist_comm]; exact suv) (by rw [dist_comm]; exact suv)
      (by rw [dist_zero_right]; exact nw) (by rw [dist_comm]; exact suw) (by rw [dist_comm]; exact suw)
      (div_nonneg hs hσ0.le) (by rw [div_le_one hσ0]; linarith) (by rw [sub_nonneg, div_le_one hσ0]; linarith)
      (by positivity) (le_refl 0) (show (1 - 1 / σ) + 1 / σ + 0 = 1 by ring)
    rw [zero_smul, add_zero, smul_zero, zero_add, smul_add, smul_smul, smul_smul]
    congr 1
    · congr 1
      field_simp
    · congr 1
      field_simp
      linarith

/-- **Lemma `planar` (3), disjoint edges**: the cones over two disjoint edges meet only in `0`. -/
theorem cone2_inter_disjoint {W : Finset R3} (hW : PackB W) {v w v' w' : R3} (hv : v ∈ W) (hw : w ∈ W)
    (hv' : v' ∈ W) (hw' : w' ∈ W) (hvw : v ≠ w) (hd : dist v w ≤ 2 * h0) (hvw' : v' ≠ w')
    (hd' : dist v' w' ≤ 2 * h0) (h1 : v ≠ v') (h2 : v ≠ w') (h3 : w ≠ v') (h4 : w ≠ w') :
    cone2 v w ∩ cone2 v' w' = {0} := by
  ext x
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, t, hs, ht, hx⟩, ⟨s', t', hs', ht', hx'⟩⟩
    by_contra hx0
    have hσ : 0 < s + t := by
      rcases (add_nonneg hs ht).lt_or_eq with h | h
      · exact h
      · have hs0 : s = 0 := by linarith
        have ht0 : t = 0 := by linarith
        rw [hs0, ht0] at hx
        simp at hx
        exact absurd hx hx0
    have hσ' : 0 < s' + t' := by
      rcases (add_nonneg hs' ht').lt_or_eq with h | h
      · exact h
      · have hs0 : s' = 0 := by linarith
        have ht0 : t' = 0 := by linarith
        rw [hs0, ht0] at hx'
        simp at hx'
        exact absurd hx' hx0
    -- the general step: if `σ' ≤ σ`, the point `x / σ` of the segment `[v, w]` lies in the triangle `0 v' w'`
    have step : ∀ (a b a' b' : R3) (sa sb sa' sb' : ℝ), a ∈ W → b ∈ W → a' ∈ W → b' ∈ W → a ≠ b →
        dist a b ≤ 2 * h0 → a' ≠ b' → dist a' b' ≤ 2 * h0 → a ≠ a' → a ≠ b' → b ≠ a' → b ≠ b' →
        0 ≤ sa → 0 ≤ sb → 0 ≤ sa' → 0 ≤ sb' → 0 < sa' + sb' → sa' + sb' ≤ sa + sb →
        sa • a + sb • b = sa' • a' + sb' • b' → False := by
      intro a b a' b' sa sb sa' sb' ha hb ha' hb' hab dab hab' dab' e1 e2 e3 e4 hsa hsb hsa' hsb' hpos hle heq
      have hσ1 : 0 < sa + sb := lt_of_lt_of_le hpos hle
      have na := hW.norm_ge a ha
      have nb := hW.norm_ge b hb
      apply segment_inter_triangle 0 a' b' a b (s := 2 * h0) (l := sa / (sa + sb))
        (l1 := 1 - (sa' + sb') / (sa + sb)) (l2 := sa' / (sa + sb)) (l3 := sb' / (sa + sb)) two_h0_sq
        (by rw [dist_zero_left']; exact hW.norm_le a' ha') (by rw [dist_zero_left']; exact hW.norm_le b' hb')
        dab' dab (by rw [dist_zero_right]; exact na) (hW.sep a ha a' ha' e1) (hW.sep a ha b' hb' e2)
        (by rw [dist_zero_right]; exact nb) (hW.sep b hb a' ha' e3) (hW.sep b hb b' hb' e4)
        (div_nonneg hsa hσ1.le) (by rw [div_le_one hσ1]; linarith)
        (by rw [sub_nonneg, div_le_one hσ1]; exact hle) (div_nonneg hsa' hσ1.le) (div_nonneg hsb' hσ1.le)
        (by field_simp; ring)
      have e : 1 - sa / (sa + sb) = sb / (sa + sb) := by field_simp; ring
      rw [e, smul_zero, zero_add]
      have h1' : (sa / (sa + sb)) • a + (sb / (sa + sb)) • b = (1 / (sa + sb)) • (sa • a + sb • b) := by
        rw [smul_add, smul_smul, smul_smul]
        congr 2 <;> field_simp
      have h2' : (sa' / (sa + sb)) • a' + (sb' / (sa + sb)) • b' = (1 / (sa + sb)) • (sa' • a' + sb' • b') := by
        rw [smul_add, smul_smul, smul_smul]
        congr 2 <;> field_simp
      rw [h1', h2', heq]
    rcases le_total (s' + t') (s + t) with hle | hle
    · exact step v w v' w' s t s' t' hv hw hv' hw' hvw hd hvw' hd' h1 h2 h3 h4 hs ht hs' ht' hσ' hle
        (hx.symm.trans hx')
    · exact step v' w' v w s' t' s t hv' hw' hv hw hvw' hd' hvw hd (Ne.symm h1) (Ne.symm h3) (Ne.symm h2)
        (Ne.symm h4) hs' ht' hs ht hσ hle (hx'.symm.trans hx)
  · rintro rfl
    exact ⟨⟨0, 0, le_refl 0, le_refl 0, by simp⟩, ⟨0, 0, le_refl 0, le_refl 0, by simp⟩⟩

/-- **Lemma `planar` (3), edges with a common end point**: the cones over two edges `vw`, `vw'` meet only in the
ray of `v`. -/
theorem cone2_inter_common {W : Finset R3} (hW : PackB W) {v w w' : R3} (hv : v ∈ W) (hw : w ∈ W)
    (hw' : w' ∈ W) (hvw : v ≠ w) (hd : dist v w ≤ 2 * h0) (hvw' : v ≠ w') (hd' : dist v w' ≤ 2 * h0)
    (hww' : w ≠ w') {x : R3} (hx : x ∈ cone2 v w) (hx' : x ∈ cone2 v w') : ∃ r : ℝ, 0 ≤ r ∧ x = r • v := by
  obtain ⟨s, t, hs, ht, rfl⟩ := hx
  obtain ⟨s', t', hs', ht', heq⟩ := hx'
  rcases ht.lt_or_eq with htp | ht0
  · rcases ht'.lt_or_eq with htp' | ht0'
    · exfalso
      have hw'eq : t' • w' = (s - s') • v + t • w := by
        have h1 : t' • w' = (s • v + t • w) - s' • v := by rw [heq]; abel
        rw [h1, sub_smul]
        abel
      have hweq : t • w = t' • w' + (s' - s) • v := by
        rw [hw'eq, sub_smul, sub_smul]
        abel
      by_cases hss : s' ≤ s
      · apply not_mem_cone2 hW hv hw hw' hvw hd (Ne.symm hvw') (Ne.symm hww')
        refine ⟨(s - s') / t', t / t', div_nonneg (by linarith) ht', div_nonneg ht ht', ?_⟩
        calc w' = (1 / t') • (t' • w') := by rw [smul_smul, one_div_mul_cancel htp'.ne', one_smul]
          _ = ((s - s') / t') • v + (t / t') • w := by
              rw [hw'eq, smul_add, smul_smul, smul_smul]
              congr 2 <;> ring
      · push Not at hss
        apply not_mem_cone2 hW hv hw' hw hvw' hd' (Ne.symm hvw) hww'
        refine ⟨(s' - s) / t, t' / t, div_nonneg (by linarith) ht, div_nonneg ht' ht, ?_⟩
        calc w = (1 / t) • (t • w) := by rw [smul_smul, one_div_mul_cancel htp.ne', one_smul]
          _ = ((s' - s) / t) • v + (t' / t) • w' := by
              rw [hweq, smul_add, smul_smul, smul_smul, add_comm]
              congr 2 <;> ring
    · refine ⟨s', hs', ?_⟩
      rw [heq, ← ht0', zero_smul, add_zero]
  · exact ⟨s, hs, by rw [← ht0, zero_smul, add_zero]⟩

end Kepler
