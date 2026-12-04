import Kepler.Analytic.Annulus.Caps
import Kepler.Analytic.Annulus.Hull

/-!
# Lemma `13-15` of the text

**`cap_count`.** Let `V` be a finite set of nonzero vectors with caps of radii `a w < π/2` about the directions
`w / |w|` whose interiors are disjoint (`a w + a w' ≤ ∠(w, w')`), and suppose no closed half-space through `0`
contains `V` except on its boundary (`hcov`). The polytope `P = {x | ⟨x, w/|w|⟩ ≤ cos a_w}` of the text is the
polar dual of `Q = {q_w}`, `q_w = (cos a_w)⁻¹ w/|w|`: every `q_w` is a strictly exposed point of the hull of `Q`
(`cap_strict`), and the hull graph of `Q` is admissible (`hull_adm`). The normal cones of the hull add up to `4π`
(`sum_solid_ncone`), the normal cone at `q_w` contains the cap about `w` (`cap_contain`) and is cut out by the
`deg w` edges at `q_w` (`ncone_eq`), so Lemma `poly-area` bounds its area below by `reg(a_w, deg w)`; and
`Σ deg ≤ 6 |V| - 12` (Euler's formula, `sum_deg_le`).

**`lemma1315`.** With `a_w = g(h_w)` for a saturated extension of the packing (and `a_v = 0.797` for the second
part), Computation `alin` turns `4π ≥ Σ reg(a_w, deg w)` into `|W'| ≤ 15`, resp. `|W'| ≤ 12`.
-/

namespace Kepler

open Set Classical GGraph InnerProductGeometry
open scoped Real RealInnerProductSpace

/-! ## Unit vectors and exposed points -/

/-- The unit vector of `w`. -/
noncomputable def unitV (w : R3) : R3 := ‖w‖⁻¹ • w

theorem norm_unitV {w : R3} (hw : w ≠ 0) : ‖unitV w‖ = 1 := by
  unfold unitV
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

theorem angle_unitV {w w' : R3} (hw : w ≠ 0) (hw' : w' ≠ 0) : angle (unitV w) (unitV w') = angle w w' := by
  unfold unitV
  rw [angle_smul_left_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr hw)),
    angle_smul_right_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr hw'))]

theorem inner_unitV {w w' : R3} (hw : w ≠ 0) (hw' : w' ≠ 0) :
    ⟪unitV w, unitV w'⟫ = Real.cos (angle w w') := by
  rw [← cos_angle_mul_norm_mul_norm (unitV w) (unitV w'), norm_unitV hw, norm_unitV hw', angle_unitV hw hw']
  ring

/-- The exposed point `(cos a)⁻¹ w / |w|`. -/
noncomputable def expo (a : ℝ) (w : R3) : R3 := (Real.cos a)⁻¹ • unitV w

/-! ## Counting caps -/

/-- **Counting caps**: the area of the sphere bounds the sum of the areas `reg(a_w, deg w)` of the facets. -/
theorem cap_count {V : Finset R3} (hV0 : ∀ w ∈ V, w ≠ 0) (a : R3 → ℝ)
    (ha0 : ∀ w ∈ V, 0 < a w) (ha1 : ∀ w ∈ V, a w < π / 2)
    (hsep : ∀ w ∈ V, ∀ w' ∈ V, w ≠ w' → a w + a w' ≤ angle w w')
    (hcov : ∀ z : R3, z ≠ 0 → ∃ w ∈ V, 0 < ⟪z, w⟫) :
    ∃ deg : R3 → ℕ, (∀ w ∈ V, 3 ≤ deg w) ∧ (∑ w ∈ V, (deg w : ℝ)) ≤ 6 * V.card - 12 ∧
      ∑ w ∈ V, reg (a w) (deg w) ≤ 4 * π := by
  have hπ := Real.pi_pos
  have hcos : ∀ w ∈ V, 0 < Real.cos (a w) := fun w hw =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ha0 w hw], ha1 w hw⟩
  have hu0 : ∀ w ∈ V, unitV w ≠ 0 := fun w hw h => by
    have := norm_unitV (hV0 w hw); rw [h, norm_zero] at this; norm_num at this
  have hq0 : ∀ w ∈ V, expo (a w) w ≠ 0 := fun w hw =>
    smul_ne_zero (inv_ne_zero (hcos w hw).ne') (hu0 w hw)
  have hqangle : ∀ w ∈ V, ∀ w' ∈ V, angle (expo (a w) w) (expo (a w') w') = angle w w' := by
    intro w hw w' hw'
    unfold expo
    rw [angle_smul_left_of_pos _ _ (inv_pos.mpr (hcos w hw)),
      angle_smul_right_of_pos _ _ (inv_pos.mpr (hcos w' hw')), angle_unitV (hV0 w hw) (hV0 w' hw')]
  set q : R3 → R3 := fun w => expo (a w) w with hq
  have hinj : Set.InjOn q V := by
    intro w hw w' hw' h
    by_contra hne
    have h1 := hsep w hw w' hw' hne
    have h2 := hqangle w hw w' hw'
    have h3 : q w = q w' := h
    simp only [hq] at h3
    rw [h3, angle_self (hq0 w' hw')] at h2
    linarith [ha0 w hw, ha0 w' hw']
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset R3, Q = V.image q := ⟨_, rfl⟩
  have hmemQ : ∀ x, x ∈ Q ↔ ∃ w ∈ V, q w = x := by
    intro x; rw [hQ, Finset.mem_image]
  have hQcard : Q.card = V.card := by rw [hQ]; exact Finset.card_image_of_injOn hinj
  have hqQ : ∀ w ∈ V, q w ∈ Q := fun w hw => (hmemQ _).mpr ⟨w, hw, rfl⟩
  -- the points of `Q` are strictly exposed
  have hsupp : ∀ x ∈ Q, ∃ m : R3, ⟪m, x⟫ = 1 ∧ ∀ c ∈ Q, c ≠ x → ⟪m, c⟫ < 1 := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := (hmemQ x).mp hx
    refine ⟨Real.cos (a w) • unitV w, ?_, fun c hc hcx => ?_⟩
    · simp only [hq, expo]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_unitV (hV0 w hw)]
      field_simp [(hcos w hw).ne']
    · obtain ⟨w', hw', rfl⟩ := (hmemQ c).mp hc
      have hne : w ≠ w' := fun h => hcx (by rw [h])
      simp only [hq, expo]
      rw [real_inner_smul_left, real_inner_smul_right, inner_unitV (hV0 w hw) (hV0 w' hw')]
      have hcs := cap_strict (ha0 w hw) (ha1 w hw) (ha0 w' hw') (by linarith [ha1 w hw, ha1 w' hw'])
        (hsep w hw w' hw' hne) (angle_le_pi w w')
      have e : Real.cos (a w) * ((Real.cos (a w'))⁻¹ * Real.cos (angle w w')) =
          Real.cos (a w) * Real.cos (angle w w') / Real.cos (a w') := by ring
      rw [e, div_lt_one (hcos w' hw')]
      exact hcs
  -- no closed half-space contains `Q`
  have hcovQ : ∀ z : R3, z ≠ 0 → ∃ x ∈ Q, 0 < ⟪z, x⟫ := by
    intro z hz
    obtain ⟨w, hw, hpos⟩ := hcov z hz
    refine ⟨q w, hqQ w hw, ?_⟩
    simp only [hq, expo, unitV]
    rw [real_inner_smul_right, real_inner_smul_right]
    exact mul_pos (inv_pos.mpr (hcos w hw)) (mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hV0 w hw))) hpos)
  have hne : Q.Nonempty := hull_nonempty hcovQ
  have hA := hull_adm hsupp hcovQ
  have h3 := three_le_deg hsupp hcovQ
  have hdeg := sum_deg_le hsupp hcovQ hne
  have hsol := sum_solid_ncone hne
  refine ⟨fun w => ((hullGraph Q).nbrs (q w)).card, fun w hw => h3 _ (hqQ w hw), ?_, ?_⟩
  · have e : ∑ w ∈ V, ((((hullGraph Q).nbrs (q w)).card : ℕ) : ℝ) =
        ∑ x ∈ Q, ((((hullGraph Q).nbrs x).card : ℕ) : ℝ) := by
      rw [hQ, Finset.sum_image hinj]
    rw [e, ← hQcard]
    exact hdeg
  · have e : ∑ w ∈ V, solid (ncone Q (q w)) = 4 * π := by
      rw [← hsol, hQ, Finset.sum_image hinj]
    rw [← e]
    apply Finset.sum_le_sum
    intro w hw
    have hw0 := hV0 w hw
    set S := ((hullGraph Q).nbrs (q w)).image (fun c => q w - c) with hS
    have hcap : ∀ x : R3, Real.cos (a w) * ‖x‖ ≤ ⟪x, unitV w⟫ → ∀ m ∈ S, 0 ≤ ⟪x, m⟫ := by
      intro x hx m hm
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hm
      have hcE := ((hullGraph Q).mem_nbrs).mp hc
      obtain ⟨w', hw', rfl⟩ := (hmemQ _).mp hcE.1
      have hne : w ≠ w' := by
        intro h
        rw [h] at hcE
        exact (hull_E.mp hcE.2).2.2.1 rfl
      have hcc := cap_contain (norm_unitV hw0) (norm_unitV (hV0 w' hw')) (ha0 w hw) (ha1 w hw) (ha0 w' hw')
        (ha1 w' hw') (by rw [angle_unitV hw0 (hV0 w' hw')]; exact hsep w hw w' hw' hne) hx
      have h1 := hcos w hw
      have h2 := hcos w' hw'
      rw [inner_sub_right]
      simp only [hq, expo]
      rw [real_inner_smul_right, real_inner_smul_right, sub_nonneg]
      have e1 : (Real.cos (a w'))⁻¹ * ⟪x, unitV w'⟫ =
          ⟪x, unitV w'⟫ * Real.cos (a w) / (Real.cos (a w) * Real.cos (a w')) := by
        field_simp
      have e2 : (Real.cos (a w))⁻¹ * ⟪x, unitV w⟫ =
          ⟪x, unitV w⟫ * Real.cos (a w') / (Real.cos (a w) * Real.cos (a w')) := by
        field_simp
      rw [e1, e2]
      exact div_le_div_of_nonneg_right hcc (by positivity)
    have hreg := poly_area (norm_unitV hw0) (ha0 w hw) (ha1 w hw) (h3 _ (hqQ w hw)) S Finset.card_image_le hcap
    have hset : {x : R3 | ∀ m ∈ S, 0 ≤ ⟪x, m⟫} = ncone Q (q w) := by
      rw [ncone_eq hsupp hcovQ (q w) (hqQ w hw)]
      ext x
      simp only [Set.mem_setOf_eq]
      constructor
      · intro h c hc
        have hcN : c ∈ (hullGraph Q).nbrs (q w) := ((hullGraph Q).mem_nbrs).mpr ⟨(hull_E.mp hc).2.1, hc⟩
        have := h (q w - c) (Finset.mem_image.mpr ⟨c, hcN, rfl⟩)
        rw [inner_sub_right] at this
        linarith
      · intro h m hm
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hm
        rw [inner_sub_right]
        linarith [h c (((hullGraph Q).mem_nbrs).mp hc).2]
    rw [hset] at hreg
    exact hreg

/-! ## Saturated packings cover all directions -/

/-- In a saturated packing every direction makes an acute angle with some point of the packing. -/
theorem cover_of_saturated {W : Finset R3} (hW : PackB W)
    (hsat : ∀ p : R3, ‖p‖ = 2 * h0 → (∃ w ∈ W, ‖p - w‖ ^ 2 < 4) ∨ ∃ w ∈ W, 0 < ⟪p, w⟫) :
    ∀ z : R3, z ≠ 0 → ∃ w ∈ W, 0 < ⟪z, w⟫ := by
  intro z hz
  have hh0 : (0 : ℝ) < h0 := by norm_num [h0]
  have hnz := norm_pos_iff.mpr hz
  set p := (2 * h0 / ‖z‖) • z with hp
  have hpn : ‖p‖ = 2 * h0 := by
    rw [hp, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hnz.ne']
  have hpos : ∃ w ∈ W, 0 < ⟪p, w⟫ := by
    rcases hsat p hpn with ⟨w, hw, hd⟩ | h
    · refine ⟨w, hw, ?_⟩
      rw [norm_sub_sq_real, hpn] at hd
      have hw2 := hW.norm_ge w hw
      nlinarith
    · exact h
  obtain ⟨w, hw, hpw⟩ := hpos
  refine ⟨w, hw, ?_⟩
  rw [hp, real_inner_smul_left] at hpw
  by_contra hneg
  push Not at hneg
  have : 2 * h0 / ‖z‖ * ⟪z, w⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
  linarith

theorem sq_lt_of_dist_lt {p w : R3} (h : dist p w < 2) : ‖p - w‖ ^ 2 < 4 := by
  rw [← dist_eq_norm]
  nlinarith [dist_nonneg (x := p) (y := w)]

/-! ## Lemma `13-15` -/

theorem calLW_mono {W W' : Finset R3} (h : W ⊆ W') : calLW W ≤ calLW W' :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Lfun_nonneg _

theorem PackB.ne_zero {W : Finset R3} (hW : PackB W) {w : R3} (hw : w ∈ W) : w ≠ 0 := by
  intro h
  have := hW.norm_ge w hw
  rw [h, norm_zero] at this
  norm_num at this

/-- **Lemma `13-15`, first part.** -/
theorem card_le_15 (h23 : Ineq.Entry0023) (h24 : Ineq.Entry0024) {W : Finset R3} (hW : PackB W)
    (hL : 12 < calLW W) : W.card ≤ 15 := by
  obtain ⟨W', hsub, hW', -, hsat⟩ := exists_saturatedB hW (fun _ => True) (fun _ _ => trivial)
  have hL' : 12 < calLW W' := lt_of_lt_of_le hL (calLW_mono hsub)
  have hh1 : ∀ w ∈ W', 1 ≤ ‖w‖ / 2 := fun w hw => by linarith [hW'.norm_ge w hw]
  have hh2 : ∀ w ∈ W', ‖w‖ / 2 ≤ h0 := fun w hw => by linarith [hW'.norm_le w hw]
  have hh0 : h0 = 1.26 := rfl
  have hcov := cover_of_saturated hW' fun p hp => Or.inl (by
    obtain ⟨w, hw, hd⟩ := hsat p (by rw [hp]; norm_num [hh0]) (le_of_eq hp) trivial
    exact ⟨w, hw, sq_lt_of_dist_lt hd⟩)
  obtain ⟨deg, h3, hdeg, hreg⟩ := cap_count (fun w hw => hW'.ne_zero hw) (fun w => gdisk (‖w‖ / 2))
    (fun w hw => (gdisk_bounds (hh1 w hw) (hh2 w hw)).1)
    (fun w hw => by have := (gdisk_bounds (hh1 w hw) (hh2 w hw)).2; linarith [Real.pi_pos])
    (fun w hw w' hw' hne => angle_ge_gdisk (hW'.norm_ge w hw) (hW'.norm_le w hw) (hW'.norm_ge w' hw')
      (hW'.norm_le w' hw') (hW'.sep w hw w' hw' hne)) hcov
  have halin : ∀ w ∈ W', 0.591 - 0.0331 * (deg w : ℝ) + 0.506 * Lfun (‖w‖ / 2) ≤ reg (gdisk (‖w‖ / 2)) (deg w) :=
    fun w hw => alin1 h23 h24 (hh1 w hw) (hh2 w hw) (h3 w hw)
  have hsum := Finset.sum_le_sum halin
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  have hπ := Real.pi_lt_d4
  unfold calLW at hL'
  have hcard : (W'.card : ℝ) < 16 := by linarith
  have : W'.card < 16 := by exact_mod_cast hcard
  have := Finset.card_le_card hsub
  omega

/-- **Lemma `13-15`, second part.** -/
theorem near_of_norm_two (h23 : Ineq.Entry0023) (h24 : Ineq.Entry0024) (h193 : Ineq.Entry0193)
    (h117 : Ineq.Entry0117) (h118 : Ineq.Entry0118) {W : Finset R3} (hW : PackB W) (hL : 12 < calLW W)
    {v : R3} (hv : v ∈ W) (hv2 : ‖v‖ = 2) : ∃ w ∈ W, w ≠ v ∧ dist v w < 2 * h0 := by
  by_contra hno
  push Not at hno
  have hh0 : h0 = 1.26 := rfl
  obtain ⟨W', hsub, hW', hP, hsat⟩ := exists_saturatedB hW (fun p => p = v ∨ 2 * h0 ≤ dist p v) (fun w hw => by
    by_cases h : w = v
    · exact Or.inl h
    · exact Or.inr (by rw [dist_comm]; exact hno w hw h))
  have hvW : v ∈ W' := hsub hv
  have hL' : 12 < calLW W' := lt_of_lt_of_le hL (calLW_mono hsub)
  have hh1 : ∀ w ∈ W', 1 ≤ ‖w‖ / 2 := fun w hw => by linarith [hW'.norm_ge w hw]
  have hh2 : ∀ w ∈ W', ‖w‖ / 2 ≤ h0 := fun w hw => by linarith [hW'.norm_le w hw]
  have hπ3 := Real.pi_gt_three
  -- the points other than `v` are far from `v`
  have hfar : ∀ w ∈ W', w ≠ v → 0.797 + gdisk (‖w‖ / 2) ≤ angle v w := by
    intro w hw hwv
    have hd : 2 * h0 ≤ dist w v := (hP w hw).resolve_left hwv
    have hw0 := norm_pos_iff.mpr (hW'.ne_zero hw)
    have hxy : ⟪v, w⟫ / (‖v‖ * ‖w‖) ≤ (4 * (‖w‖ / 2) ^ 2 + 4 - (2 * h0) ^ 2) / (8 * (‖w‖ / 2)) := by
      rw [hv2, div_le_div_iff₀ (by positivity) (by positivity)]
      have hd2 : (2 * h0) ^ 2 ≤ ‖v - w‖ ^ 2 := by
        rw [dist_comm, dist_eq_norm] at hd
        exact pow_le_pow_left₀ (by norm_num [hh0]) hd 2
      rw [norm_sub_sq_real, hv2] at hd2
      nlinarith [mul_nonneg (norm_nonneg w) (sub_nonneg.mpr hd2)]
    have h1 := alin2 h193 (hh1 w hw) (hh2 w hw)
    have h2 := Real.arccos_le_arccos hxy
    have e : angle v w = Real.arccos (⟪v, w⟫ / (‖v‖ * ‖w‖)) := rfl
    linarith
  set a : R3 → ℝ := fun w => if w = v then 0.797 else gdisk (‖w‖ / 2) with ha
  have hcov := cover_of_saturated hW' fun p hp => by
    by_cases hpv : 2 * h0 ≤ dist p v
    · obtain ⟨w, hw, hd⟩ := hsat p (by rw [hp]; norm_num [hh0]) (le_of_eq hp) (Or.inr hpv)
      exact Or.inl ⟨w, hw, sq_lt_of_dist_lt hd⟩
    · push Not at hpv
      refine Or.inr ⟨v, hvW, ?_⟩
      have h1 : ‖p - v‖ ^ 2 < (2 * h0) ^ 2 := by
        rw [← dist_eq_norm]
        exact pow_lt_pow_left₀ hpv dist_nonneg (by norm_num)
      rw [norm_sub_sq_real, hp, hv2] at h1
      nlinarith
  obtain ⟨deg, h3, hdeg, hreg⟩ := cap_count (fun w hw => hW'.ne_zero hw) a
    (fun w hw => by
      simp only [ha]
      split_ifs
      · norm_num
      · exact (gdisk_bounds (hh1 w hw) (hh2 w hw)).1)
    (fun w hw => by
      simp only [ha]
      split_ifs
      · linarith
      · have := (gdisk_bounds (hh1 w hw) (hh2 w hw)).2; linarith [Real.pi_pos])
    (fun w hw w' hw' hne => by
      simp only [ha]
      by_cases hwv : w = v
      · have hw'v : w' ≠ v := fun h => hne (hwv.trans h.symm)
        rw [if_pos hwv, if_neg hw'v, hwv]
        exact hfar w' hw' hw'v
      · by_cases hw'v : w' = v
        · rw [if_neg hwv, if_pos hw'v, hw'v, angle_comm]
          linarith [hfar w hw hwv]
        · rw [if_neg hwv, if_neg hw'v]
          exact angle_ge_gdisk (hW'.norm_ge w hw) (hW'.norm_le w hw) (hW'.norm_ge w' hw')
            (hW'.norm_le w' hw') (hW'.sep w hw w' hw' hne))
    hcov
  have hL1 : Lfun (‖v‖ / 2) = 1 := by
    rw [hv2, show (2 : ℝ) / 2 = 1 by norm_num, Lfun_of_le (by norm_num [hh0])]
    exact div_self (by norm_num [hh0])
  have halin : ∀ w ∈ W', 0.591 - 0.0331 * (deg w : ℝ) + 0.506 * Lfun (‖w‖ / 2) + (if w = v then 1 else 0) ≤
      reg (a w) (deg w) := by
    intro w hw
    simp only [ha]
    by_cases hwv : w = v
    · rw [if_pos hwv, if_pos hwv, hwv, hL1]
      have := alin3 h117 h118 (h3 w hw)
      rw [hwv] at this
      linarith
    · rw [if_neg hwv, if_neg hwv, add_zero]
      exact alin1 h23 h24 (hh1 w hw) (hh2 w hw) (h3 w hw)
  have hsum := Finset.sum_le_sum halin
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq' W' v (fun _ => (1 : ℝ)), if_pos hvW] at hsum
  have hπ := Real.pi_lt_d4
  have hcardW := calLW_le_card hW'
  unfold calLW at hL' hcardW
  have hN : (12 : ℝ) < W'.card := by linarith
  have hN' : 12 < W'.card := by exact_mod_cast hN
  have hN'' : (13 : ℝ) ≤ W'.card := by exact_mod_cast hN'
  linarith

/-- **Lemma `13-15`.** -/
theorem lemma1315 (h23 : Ineq.Entry0023) (h24 : Ineq.Entry0024) (h193 : Ineq.Entry0193)
    (h117 : Ineq.Entry0117) (h118 : Ineq.Entry0118) : Lemma1315 := fun _W hW hL =>
  ⟨card_le_15 h23 h24 hW hL, fun _v hv hv2 => near_of_norm_two h23 h24 h193 h117 h118 hW hL hv hv2⟩

end Kepler

#print axioms Kepler.cap_count
#print axioms Kepler.lemma1315
