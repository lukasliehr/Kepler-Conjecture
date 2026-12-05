import Kepler.Analytic.Hales.Scale

/-!
# Hales's statement: the face-centred cubic lattice

* `fcc_isBallPacking`: `fcc R` is a packing of balls of radius `R` (a nonzero vector of `ℤ³` with even sum of
  coordinates has squared length `≥ 2`).
* The box `fccBox = [0, √2) × [0, √2) × [0, 2√2)`, of volume `4√2`: its translates by the points of `fcc 1` are
  disjoint (`fcc_cell_unique`) and cover space (`fcc_cover`); it lies in `B(0, 4)`.
* Hence the number `N(y, ρ)` of points of `fcc 1` in `B(y, ρ)` satisfies
  `vol B(y, ρ - 4) ≤ 4√2 · N(y, ρ) ≤ vol B(y, ρ + 4)` (`fccPts_card_lower`, `fccPts_card_upper`).
-/

namespace Kepler

open MeasureTheory Metric Filter
open scoped Real Topology

/-- The coordinates of `s • (a, b, c)`. -/
theorem fccVec_apply (s : ℝ) (a b c : ℤ) :
    (s • WithLp.toLp 2 ![(a : ℝ), b, c] : R3) 0 = s * a ∧
    (s • WithLp.toLp 2 ![(a : ℝ), b, c] : R3) 1 = s * b ∧
    (s • WithLp.toLp 2 ![(a : ℝ), b, c] : R3) 2 = s * c := by
  simp

/-- A nonzero integer vector with even sum of coordinates has squared length at least `2`. -/
theorem int_sq_sum_ge_two {n1 n2 n3 : ℤ} (he : Even (n1 + n2 + n3)) (hz : ¬ (n1 = 0 ∧ n2 = 0 ∧ n3 = 0)) :
    2 ≤ n1 ^ 2 + n2 ^ 2 + n3 ^ 2 := by
  by_contra h
  push Not at h
  have b1 : -1 ≤ n1 ∧ n1 ≤ 1 := by constructor <;> nlinarith [sq_nonneg n2, sq_nonneg n3]
  have b2 : -1 ≤ n2 ∧ n2 ≤ 1 := by constructor <;> nlinarith [sq_nonneg n1, sq_nonneg n3]
  have b3 : -1 ≤ n3 ∧ n3 ≤ 1 := by constructor <;> nlinarith [sq_nonneg n1, sq_nonneg n2]
  obtain ⟨k, hk⟩ := he
  obtain ⟨b1l, b1u⟩ := b1
  obtain ⟨b2l, b2u⟩ := b2
  obtain ⟨b3l, b3u⟩ := b3
  interval_cases n1 <;> interval_cases n2 <;> interval_cases n3 <;> omega

/-- **The face-centred cubic packing is a packing of balls of radius `R`.** -/
theorem fcc_isBallPacking {R : ℝ} (hR : 0 < R) : IsBallPacking R (fcc R) := by
  rintro _ ⟨a, b, c, he, rfl⟩ _ ⟨a', b', c', he', rfl⟩ hne
  have hz : ¬ (a - a' = 0 ∧ b - b' = 0 ∧ c - c' = 0) := by
    rintro ⟨h1, h2, h3⟩
    obtain rfl : a = a' := by omega
    obtain rfl : b = b' := by omega
    obtain rfl : c = c' := by omega
    exact hne rfl
  have hev : Even ((a - a') + (b - b') + (c - c')) := by
    obtain ⟨k, hk⟩ := he
    obtain ⟨k', hk'⟩ := he'
    exact ⟨k - k', by omega⟩
  have key : (2 : ℝ) ≤ ((a : ℝ) - a') ^ 2 + ((b : ℝ) - b') ^ 2 + ((c : ℝ) - c') ^ 2 := by
    exact_mod_cast int_sq_sum_ge_two hev hz
  obtain ⟨p0, p1, p2⟩ := fccVec_apply (R * √2) a b c
  obtain ⟨q0, q1, q2⟩ := fccVec_apply (R * √2) a' b' c'
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three, p0, p1, p2, q0, q1, q2, Real.dist_eq, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs, sq_abs]
  have h2 : (√2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have e : (R * √2 * a - R * √2 * a') ^ 2 + (R * √2 * b - R * √2 * b') ^ 2 + (R * √2 * c - R * √2 * c') ^ 2
      = 2 * R ^ 2 * (((a : ℝ) - a') ^ 2 + ((b : ℝ) - b') ^ 2 + ((c : ℝ) - c') ^ 2) := by
    linear_combination (R ^ 2 * (((a : ℝ) - a') ^ 2 + ((b : ℝ) - b') ^ 2 + ((c : ℝ) - c') ^ 2)) * h2
  rw [e]
  calc 2 * R = √((2 * R) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg R])

theorem fcc_one_isPacking : IsPacking (fcc 1) := isPacking_of_isBallPacking_one (fcc_isBallPacking one_pos)

/-! ## The box and its translates -/

/-- The box `[0, √2) × [0, √2) × [0, 2√2)`. -/
def fccBox : Set R3 :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
    Set.pi Set.univ (fun i => Set.Ico (0 : ℝ) (![√2, √2, 2 * √2] i))

theorem mem_fccBox {q : R3} : q ∈ fccBox ↔
    (0 ≤ q 0 ∧ q 0 < √2) ∧ (0 ≤ q 1 ∧ q 1 < √2) ∧ (0 ≤ q 2 ∧ q 2 < 2 * √2) := by
  simp only [fccBox, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ico, MeasurableEquiv.toLp_symm_apply]
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2

theorem measurableSet_fccBox : MeasurableSet fccBox :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage (MeasurableEquiv.measurable _)

theorem volume_fccBox : volume fccBox = ENNReal.ofReal (4 * √2) := by
  rw [fccBox, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage_equiv,
    Real.volume_pi_Ico, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  linear_combination (2 * √2) * h2

theorem norm_lt_of_mem_fccBox {q : R3} (h : q ∈ fccBox) : ‖q‖ < 4 := by
  rw [mem_fccBox] at h
  obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩⟩ := h
  have hs : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have e0 : q 0 ^ 2 < 2 := by nlinarith
  have e1 : q 1 ^ 2 < 2 := by nlinarith
  have e2 : q 2 ^ 2 < 8 := by nlinarith
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, sq_abs]
  calc √(q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) < √16 := Real.sqrt_lt_sqrt (by positivity) (by linarith)
    _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- An integer is determined by a window of length `s` that contains `x - s a`. -/
theorem int_eq_of_window {s x : ℝ} (hs : 0 < s) {a a' : ℤ} (h1 : 0 ≤ x - s * a) (h2 : x - s * a < s)
    (h3 : 0 ≤ x - s * a') (h4 : x - s * a' < s) : a = a' := by
  have e1 : (a : ℝ) < a' + 1 := by
    by_contra hc
    push Not at hc
    have : s * (a' + 1) ≤ s * a := mul_le_mul_of_nonneg_left hc hs.le
    linarith
  have e2 : (a' : ℝ) < a + 1 := by
    by_contra hc
    push Not at hc
    have : s * (a + 1) ≤ s * a' := mul_le_mul_of_nonneg_left hc hs.le
    linarith
  have e1' : a < a' + 1 := by exact_mod_cast e1
  have e2' : a' < a + 1 := by exact_mod_cast e2
  omega

/-- The same for a window of length `2s`, given the parity of `c - c'`. -/
theorem int_eq_of_window2 {s x : ℝ} (hs : 0 < s) {c c' : ℤ} (h1 : 0 ≤ x - s * c) (h2 : x - s * c < 2 * s)
    (h3 : 0 ≤ x - s * c') (h4 : x - s * c' < 2 * s) (hp : Even (c - c')) : c = c' := by
  have e1 : (c : ℝ) < c' + 2 := by
    by_contra hc
    push Not at hc
    have : s * (c' + 2) ≤ s * c := mul_le_mul_of_nonneg_left hc hs.le
    linarith
  have e2 : (c' : ℝ) < c + 2 := by
    by_contra hc
    push Not at hc
    have : s * (c + 2) ≤ s * c' := mul_le_mul_of_nonneg_left hc hs.le
    linarith
  have e1' : c < c' + 2 := by exact_mod_cast e1
  have e2' : c' < c + 2 := by exact_mod_cast e2
  obtain ⟨k, hk⟩ := hp
  omega

theorem fccDiff_apply (p : R3) (a b c : ℤ) :
    (p - (1 * √2) • WithLp.toLp 2 ![(a : ℝ), b, c] : R3) 0 = p 0 - √2 * a ∧
    (p - (1 * √2) • WithLp.toLp 2 ![(a : ℝ), b, c] : R3) 1 = p 1 - √2 * b ∧
    (p - (1 * √2) • WithLp.toLp 2 ![(a : ℝ), b, c] : R3) 2 = p 2 - √2 * c := by
  simp only [PiLp.sub_apply, one_mul]
  exact ⟨rfl, rfl, rfl⟩

/-- **The translates of the box by the points of `fcc 1` are disjoint.** -/
theorem fcc_cell_unique {ℓ ℓ' p : R3} (hℓ : ℓ ∈ fcc 1) (hℓ' : ℓ' ∈ fcc 1) (h : p - ℓ ∈ fccBox)
    (h' : p - ℓ' ∈ fccBox) : ℓ = ℓ' := by
  obtain ⟨a, b, c, he, rfl⟩ := hℓ
  obtain ⟨a', b', c', he', rfl⟩ := hℓ'
  rw [mem_fccBox] at h h'
  obtain ⟨d0, d1, d2⟩ := fccDiff_apply p a b c
  obtain ⟨d0', d1', d2'⟩ := fccDiff_apply p a' b' c'
  rw [d0, d1, d2] at h
  rw [d0', d1', d2'] at h'
  have hs : (0 : ℝ) < √2 := by positivity
  obtain rfl : a = a' := int_eq_of_window hs h.1.1 h.1.2 h'.1.1 h'.1.2
  obtain rfl : b = b' := int_eq_of_window hs h.2.1.1 h.2.1.2 h'.2.1.1 h'.2.1.2
  have hp : Even (c - c') := by
    obtain ⟨k, hk⟩ := he
    obtain ⟨k', hk'⟩ := he'
    exact ⟨k - k', by omega⟩
  obtain rfl : c = c' := int_eq_of_window2 hs h.2.2.1 h.2.2.2 h'.2.2.1 h'.2.2.2 hp
  rfl

/-- **The translates of the box by the points of `fcc 1` cover space.** -/
theorem fcc_cover (p : R3) : ∃ ℓ ∈ fcc 1, p - ℓ ∈ fccBox := by
  have hs : (0 : ℝ) < √2 := by positivity
  set a := ⌊p 0 / √2⌋ with ha
  set b := ⌊p 1 / √2⌋ with hb
  set m := ⌊p 2 / √2⌋ with hm
  obtain ⟨c, hc, hce⟩ : ∃ c : ℤ, (c = m ∨ c = m - 1) ∧ Even (a + b + c) := by
    rcases Int.even_or_odd (a + b + m) with h | h
    · exact ⟨m, Or.inl rfl, h⟩
    · refine ⟨m - 1, Or.inr rfl, ?_⟩
      obtain ⟨k, hk⟩ := h
      exact ⟨k, by omega⟩
  refine ⟨(1 * √2) • WithLp.toLp 2 ![(a : ℝ), b, c], ⟨a, b, c, hce, rfl⟩, ?_⟩
  rw [mem_fccBox]
  obtain ⟨d0, d1, d2⟩ := fccDiff_apply p a b c
  rw [d0, d1, d2]
  have fa := (le_div_iff₀ hs).1 (Int.floor_le (p 0 / √2))
  have fa' := (div_lt_iff₀ hs).1 (Int.lt_floor_add_one (p 0 / √2))
  have fb := (le_div_iff₀ hs).1 (Int.floor_le (p 1 / √2))
  have fb' := (div_lt_iff₀ hs).1 (Int.lt_floor_add_one (p 1 / √2))
  have fm := (le_div_iff₀ hs).1 (Int.floor_le (p 2 / √2))
  have fm' := (div_lt_iff₀ hs).1 (Int.lt_floor_add_one (p 2 / √2))
  rw [← ha] at fa fa'
  rw [← hb] at fb fb'
  rw [← hm] at fm fm'
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  rcases hc with rfl | rfl
  · exact ⟨by linarith, by linarith⟩
  · push_cast
    exact ⟨by linarith, by linarith⟩

/-- The translate `ℓ + fccBox`. -/
def fccCell (ℓ : R3) : Set R3 := (fun p => p + -ℓ) ⁻¹' fccBox

theorem mem_fccCell {ℓ p : R3} : p ∈ fccCell ℓ ↔ p - ℓ ∈ fccBox := by
  simp only [fccCell, Set.mem_preimage, sub_eq_add_neg]

theorem measurableSet_fccCell (ℓ : R3) : MeasurableSet (fccCell ℓ) :=
  measurableSet_fccBox.preimage (measurable_add_const _)

theorem volume_fccCell (ℓ : R3) : volume (fccCell ℓ) = ENNReal.ofReal (4 * √2) := by
  rw [fccCell, measure_preimage_add_right, volume_fccBox]

/-! ## Counting the points of `fcc 1` in a ball -/

theorem fcc_finite (y : R3) (ρ : ℝ) : (fcc 1 ∩ ball y ρ).Finite :=
  (finite_inter_closedBall fcc_one_isPacking y ρ).subset
    (Set.inter_subset_inter_right _ ball_subset_closedBall)

/-- The points of `fcc 1` in `B(y, ρ)`. -/
noncomputable def fccPts (y : R3) (ρ : ℝ) : Finset R3 := (fcc_finite y ρ).toFinset

theorem mem_fccPts {y p : R3} {ρ : ℝ} : p ∈ fccPts y ρ ↔ p ∈ fcc 1 ∧ dist p y < ρ := by
  simp [fccPts, mem_ball]

theorem fccPts_card_upper (y : R3) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((fccPts y ρ).card : ℝ) * (4 * √2) ≤ π * 4 / 3 * (ρ + 4) ^ 3 := by
  have hsub : (⋃ ℓ ∈ fccPts y ρ, fccCell ℓ) ⊆ ball y (ρ + 4) := by
    intro p hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨ℓ, hℓ, hp⟩ := hp
    rw [mem_fccPts] at hℓ
    have h1 := norm_lt_of_mem_fccBox (mem_fccCell.1 hp)
    rw [mem_ball]
    calc dist p y ≤ dist p ℓ + dist ℓ y := dist_triangle _ _ _
      _ < ρ + 4 := by rw [dist_eq_norm p ℓ]; linarith [hℓ.2]
  have hdisj : Set.PairwiseDisjoint (fccPts y ρ : Set R3) fccCell := by
    intro ℓ hℓ ℓ' hℓ' hne
    rw [Function.onFun, Set.disjoint_left]
    intro p hp hp'
    exact hne (fcc_cell_unique (mem_fccPts.1 hℓ).1 (mem_fccPts.1 hℓ').1 (mem_fccCell.1 hp)
      (mem_fccCell.1 hp'))
  have h1 : ∑ ℓ ∈ fccPts y ρ, volume (fccCell ℓ) ≤ volume (ball y (ρ + 4)) := by
    rw [← measure_biUnion_finset hdisj (fun ℓ _ => measurableSet_fccCell ℓ)]
    exact measure_mono hsub
  simp only [volume_fccCell, Finset.sum_const, nsmul_eq_mul, EuclideanSpace.volume_ball_fin_three] at h1
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    ENNReal.ofReal_ne_top) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h2
  linarith

theorem fccPts_card_lower (y : R3) {ρ : ℝ} (hρ : 4 ≤ ρ) :
    π * 4 / 3 * (ρ - 4) ^ 3 ≤ ((fccPts y ρ).card : ℝ) * (4 * √2) := by
  have hsub : ball y (ρ - 4) ⊆ ⋃ ℓ ∈ fccPts y ρ, fccCell ℓ := by
    intro p hp
    obtain ⟨ℓ, hℓ, hpℓ⟩ := fcc_cover p
    simp only [Set.mem_iUnion]
    refine ⟨ℓ, mem_fccPts.2 ⟨hℓ, ?_⟩, mem_fccCell.2 hpℓ⟩
    have h1 := norm_lt_of_mem_fccBox hpℓ
    rw [mem_ball] at hp
    calc dist ℓ y ≤ dist ℓ p + dist p y := dist_triangle _ _ _
      _ < ρ := by rw [dist_comm ℓ p, dist_eq_norm p ℓ]; linarith
  have h1 : volume (ball y (ρ - 4)) ≤ ∑ ℓ ∈ fccPts y ρ, volume (fccCell ℓ) :=
    (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
  simp only [volume_fccCell, Finset.sum_const, nsmul_eq_mul, EuclideanSpace.volume_ball_fin_three] at h1
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h2
  linarith

end Kepler
