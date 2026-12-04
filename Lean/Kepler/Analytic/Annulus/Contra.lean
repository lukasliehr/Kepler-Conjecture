import Kepler.Analytic.Annulus.Graph

/-!
# Contravening packings (Lemma `contravening` of the text)

`Lemma1315` is the statement of Lemma `13-15`; here it is a hypothesis (it is proved in `Annulus/Count.lean`).

`exists_contravening`: if some packing in `𝔹` has `𝓛 > 12`, there is a *contravening* packing: `𝓛 > 12`,
`𝓛` is maximal among the packings in `𝔹`, every node of its plane graph is surrounded (so the plane graph is
admissible), and it has `13` to `15` points.

The proof differs from the text in the choice of the extremal packing: among the maximizers of `𝓛` with a fixed
number of points (a compact set) take one that minimizes `Φ = Σ_{i,j} max(0, 2 h0 - |v_i - v_j|)`. If a node is
neither isolated nor surrounded, rotating it on its sphere away from all its neighbours increases its distance to
each of them; so `Φ` decreases unless all its neighbours are at distance exactly `2 h0`, and then the rotated
packing is a maximizer in which the node is isolated. An isolated node has norm `2` (otherwise moving it inwards
increases `𝓛`), which Lemma `13-15` excludes.
-/

namespace Kepler

open Set Classical GGraph Filter Topology
open scoped Real RealInnerProductSpace

/-- **Lemma `13-15`** (the statement). -/
def Lemma1315 : Prop :=
  ∀ W : Finset R3, PackB W → 12 < calLW W →
    W.card ≤ 15 ∧ ∀ v ∈ W, ‖v‖ = 2 → ∃ w ∈ W, w ≠ v ∧ dist v w < 2 * h0

/-- **Contravening packings.** -/
structure Contravening (W : Finset R3) : Prop where
  pack : PackB W
  big : 12 < calLW W
  max : ∀ W' : Finset R3, PackB W' → calLW W' ≤ calLW W
  adm : (pgraph W).Adm
  card13 : 13 ≤ W.card
  card15 : W.card ≤ 15

/-! ## The function `L` -/

theorem Lfun_eq_max (h : ℝ) : Lfun h = max 0 ((h0 - h) / (h0 - 1)) := by
  have h01 : 0 < h0 - 1 := by norm_num [h0]
  by_cases hh : h ≤ h0
  · rw [Lfun_of_le hh, max_eq_right (div_nonneg (by linarith) h01.le)]
  · push Not at hh
    rw [Lfun_of_ge hh.le, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) h01.le)]

theorem continuous_Lfun : Continuous Lfun := by
  have : Lfun = fun h => max 0 ((h0 - h) / (h0 - 1)) := funext Lfun_eq_max
  rw [this]
  fun_prop

theorem Lfun_lt {h h' : ℝ} (hlt : h < h') (hh' : h' ≤ h0) : Lfun h' < Lfun h := by
  have h01 : 0 < h0 - 1 := by norm_num [h0]
  rw [Lfun_of_le hh', Lfun_of_le (by linarith)]
  exact div_lt_div_of_pos_right (by linarith) h01

/-! ## Configurations -/

/-- Configurations of `n` points forming a packing in `𝔹`. -/
def Conf (n : ℕ) : Set (Fin n → R3) :=
  {f | (∀ i, 2 ≤ ‖f i‖ ∧ ‖f i‖ ≤ 2 * h0) ∧ ∀ i j, i ≠ j → 2 ≤ dist (f i) (f j)}

theorem isCompact_conf (n : ℕ) : IsCompact (Conf n) := by
  have hsub : Conf n ⊆ Set.pi univ (fun _ => Metric.closedBall (0 : R3) (2 * h0)) := by
    intro f hf i _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hf.1 i).2
  refine (isCompact_univ_pi fun _ => isCompact_closedBall _ _).of_isClosed_subset ?_ hsub
  have h1 : IsClosed {f : Fin n → R3 | ∀ i, 2 ≤ ‖f i‖ ∧ ‖f i‖ ≤ 2 * h0} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (continuous_norm.comp (continuous_apply i))).inter
        (isClosed_le (continuous_norm.comp (continuous_apply i)) continuous_const)
  have h2 : IsClosed {f : Fin n → R3 | ∀ i j, i ≠ j → 2 ≤ dist (f i) (f j)} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j))
  exact h1.inter h2

/-- `𝓛` of a configuration. -/
noncomputable def Lc {n : ℕ} (f : Fin n → R3) : ℝ := ∑ i, Lfun (‖f i‖ / 2)

theorem continuous_Lc (n : ℕ) : Continuous (Lc (n := n)) := by
  unfold Lc
  exact continuous_finset_sum _ fun i _ =>
    continuous_Lfun.comp ((continuous_norm.comp (continuous_apply i)).div_const 2)

/-- The repulsion `Φ` of a configuration. -/
noncomputable def Phi {n : ℕ} (f : Fin n → R3) : ℝ := ∑ i, ∑ j, max 0 (2 * h0 - dist (f i) (f j))

theorem continuous_Phi (n : ℕ) : Continuous (Phi (n := n)) := by
  unfold Phi
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    continuous_const.max (continuous_const.sub ((continuous_apply i).dist (continuous_apply j)))

theorem conf_inj {n : ℕ} {f : Fin n → R3} (hf : f ∈ Conf n) : Function.Injective f := by
  intro i j h
  by_contra hne
  have := hf.2 i j hne
  rw [h, dist_self] at this
  norm_num at this

theorem packB_image {n : ℕ} {f : Fin n → R3} (hf : f ∈ Conf n) : PackB (Finset.univ.image f) where
  norm_ge w hw := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
    exact (hf.1 i).1
  norm_le w hw := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
    exact (hf.1 i).2
  sep v hv w hw hvw := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
    exact hf.2 i j fun h => hvw (by rw [h])

theorem calLW_image {n : ℕ} {f : Fin n → R3} (hf : f ∈ Conf n) : calLW (Finset.univ.image f) = Lc f := by
  rw [calLW, Finset.sum_image fun i _ j _ h => conf_inj hf h]
  rfl

/-- The configuration of a packing. -/
noncomputable def confOf (W : Finset R3) : Fin W.card → R3 := fun i => (W.equivFin.symm i : R3)

theorem confOf_mem {W : Finset R3} (hW : PackB W) : confOf W ∈ Conf W.card := by
  refine ⟨fun i => ⟨hW.norm_ge _ (W.equivFin.symm i).2, hW.norm_le _ (W.equivFin.symm i).2⟩, ?_⟩
  intro i j hij
  refine hW.sep _ (W.equivFin.symm i).2 _ (W.equivFin.symm j).2 fun h => hij ?_
  exact W.equivFin.symm.injective (Subtype.ext h)

theorem Lc_confOf (W : Finset R3) : Lc (confOf W) = calLW W := by
  rw [Lc, calLW, ← Finset.sum_coe_sort W]
  exact Equiv.sum_comp W.equivFin.symm (fun w : W => Lfun (‖(w : R3)‖ / 2))

theorem card_le_43 {W : Finset R3} (hW : PackB W) : W.card < 44 := by
  have hpack : IsPacking (W : Set R3) := fun u hu v hv huv => hW.sep u hu v hv huv
  have h := card_le_of_packing hpack 0 (by norm_num [h0] : (0 : ℝ) ≤ 2 * h0) W (by
    intro w hw
    exact ⟨hw, by rw [Metric.mem_closedBall, dist_zero_right]; exact hW.norm_le w hw⟩)
  have : ((W.card : ℕ) : ℝ) < 44 := by
    calc ((W.card : ℕ) : ℝ) ≤ (2 * h0 + 1) ^ 3 := h
      _ < 44 := by norm_num [h0]
  exact_mod_cast this

theorem calLW_le_card {W : Finset R3} (hW : PackB W) : calLW W ≤ W.card := by
  rw [calLW]
  calc ∑ w ∈ W, Lfun (‖w‖ / 2) ≤ ∑ _w ∈ W, (1 : ℝ) :=
        Finset.sum_le_sum fun w hw => Lfun_le_one (by linarith [hW.norm_ge w hw])
    _ = W.card := by simp

/-- A packing in `𝔹` with maximal `𝓛`. -/
theorem exists_max_L : ∃ n, ∃ f ∈ Conf n, ∀ W : Finset R3, PackB W → calLW W ≤ Lc f := by
  set T := ⋃ n ∈ Finset.range 44, Lc '' Conf n with hT
  have hTc : IsCompact T := (Finset.range 44).isCompact_biUnion fun n _ =>
    (isCompact_conf n).image (continuous_Lc n)
  have hTne : T.Nonempty := by
    refine ⟨Lc (n := 0) (fun i => i.elim0), ?_⟩
    simp only [hT, Set.mem_iUnion, Set.mem_image, Finset.mem_range]
    exact ⟨0, by norm_num, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, rfl⟩
  obtain ⟨y, hy, hmax⟩ := hTc.exists_isGreatest hTne
  simp only [hT, Set.mem_iUnion, Set.mem_image, Finset.mem_range] at hy
  obtain ⟨n, -, f, hf, rfl⟩ := hy
  refine ⟨n, f, hf, fun W hW => ?_⟩
  rw [← Lc_confOf]
  apply hmax
  simp only [hT, Set.mem_iUnion, Set.mem_image, Finset.mem_range]
  exact ⟨W.card, card_le_43 hW, confOf W, confOf_mem hW, rfl⟩

/-! ## Perturbations -/

/-- Moving an isolated point of norm `> 2` inwards increases `𝓛`. -/
theorem radial_up {n : ℕ} {f : Fin n → R3} (hf : f ∈ Conf n) {i : Fin n}
    (hiso : ∀ j, j ≠ i → 2 * h0 < dist (f i) (f j)) (hn : 2 < ‖f i‖) :
    ∃ g ∈ Conf n, Lc f < Lc g := by
  set ε := min (1 - 2 / ‖f i‖) (1 / 5) with hε
  have hfi := (hf.1 i).2
  have hpos : 0 < ‖f i‖ := by linarith
  have hε1 : 0 < 1 - 2 / ‖f i‖ := by rw [sub_pos, div_lt_one hpos]; exact hn
  have hε0 : 0 < ε := lt_min hε1 (by norm_num)
  have hεa : ε ≤ 1 - 2 / ‖f i‖ := min_le_left _ _
  have hεb : ε ≤ 1 / 5 := min_le_right _ _
  set g := Function.update f i ((1 - ε) • f i) with hg
  have hgi : g i = (1 - ε) • f i := Function.update_self _ _ _
  have hgj : ∀ j, j ≠ i → g j = f j := fun j hj => Function.update_of_ne hj _ _
  have hnorm : ‖g i‖ = (1 - ε) * ‖f i‖ := by
    rw [hgi, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hdist : ∀ j, j ≠ i → 2 < dist (g i) (f j) := by
    intro j hj
    have h1 := hiso j hj
    have h2 : dist (g i) (f i) = ε * ‖f i‖ := by
      rw [hgi, dist_eq_norm, show (1 - ε) • f i - f i = (-ε) • f i by module, norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_pos hε0]
    have h3 := dist_triangle (f i) (g i) (f j)
    rw [dist_comm] at h2
    have : ε * ‖f i‖ ≤ 1 / 5 * (2 * h0) := mul_le_mul hεb hfi hpos.le (by norm_num)
    have : 2 * h0 - 1 / 5 * (2 * h0) > 2 := by norm_num [h0]
    linarith
  refine ⟨g, ⟨fun j => ?_, fun j k hjk => ?_⟩, ?_⟩
  · by_cases hj : j = i
    · rw [hj, hnorm]
      constructor
      · have : 2 ≤ (1 - ε) * ‖f i‖ := by
          have := mul_le_mul_of_nonneg_right hεa hpos.le
          rw [sub_mul, div_mul_cancel₀ _ hpos.ne'] at this
          nlinarith
        exact this
      · nlinarith
    · rw [hgj j hj]; exact hf.1 j
  · by_cases hj : j = i
    · rw [hj, hgj k (by rw [← hj]; exact Ne.symm hjk)]
      exact (hdist k (by rw [← hj]; exact Ne.symm hjk)).le
    · by_cases hk : k = i
      · rw [hk, hgj j hj, dist_comm]
        exact (hdist j hj).le
      · rw [hgj j hj, hgj k hk]; exact hf.2 j k hjk
  · -- the term of `i` increases, the others are unchanged
    unfold Lc
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : j = i
      · rw [hj, hnorm]
        exact (Lfun_lt (by nlinarith) (by linarith)).le
      · rw [hgj j hj]
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      rw [hnorm]
      exact Lfun_lt (by nlinarith) (by linarith)

theorem rot_norm {a d : R3} (hd : ‖d‖ = 1) (had : ⟪a, d⟫ = 0) (t : ℝ) :
    ‖Real.cos t • a + Real.sin t • (‖a‖ • d)‖ = ‖a‖ := by
  have h : ‖Real.cos t • a + Real.sin t • (‖a‖ • d)‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [@norm_add_sq_real, norm_smul, norm_smul, norm_smul, hd, inner_smul_left, inner_smul_right,
      inner_smul_right, had]
    simp only [Real.norm_eq_abs, abs_norm, conj_trivial, mul_zero, mul_one]
    have := Real.sin_sq_add_cos_sq t
    rw [mul_pow, mul_pow, sq_abs, sq_abs]
    nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem rot_inner (a d c : R3) (t : ℝ) :
    ⟪Real.cos t • a + Real.sin t • (‖a‖ • d), c⟫ = Real.cos t * ⟪a, c⟫ + Real.sin t * ‖a‖ * ⟪d, c⟫ := by
  rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  ring

theorem dist_sq_inner (x c : R3) : dist x c ^ 2 = ‖x‖ ^ 2 + ‖c‖ ^ 2 - 2 * ⟪x, c⟫ := by
  rw [dist_eq_norm, @norm_sub_sq_real]
  ring

/-- Rotating a point on its sphere away from its neighbours. -/
theorem rotate {n : ℕ} {f : Fin n → R3} (hf : f ∈ Conf n) {i : Fin n} {d : R3} (hd : ‖d‖ = 1)
    (had : ⟪f i, d⟫ = 0) (hside : ∀ j, j ≠ i → dist (f i) (f j) ≤ 2 * h0 → ⟪d, f j⟫ ≤ 0) :
    ∃ g ∈ Conf n, Lc g = Lc f ∧ (∀ j, j ≠ i → g j = f j) ∧
      (∀ j, j ≠ i → dist (f i) (f j) ≤ 2 * h0 → dist (f i) (f j) < dist (g i) (f j)) ∧
      (∀ j, j ≠ i → 2 * h0 < dist (f i) (f j) → 2 * h0 < dist (g i) (f j)) := by
  set x : ℝ → R3 := fun t => Real.cos t • f i + Real.sin t • (‖f i‖ • d) with hx
  have hx0 : x 0 = f i := by simp [hx]
  have hxc : Continuous x := by
    simp only [hx]
    exact (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  -- the far points stay far for small rotations
  have hfar : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, j ≠ i → 2 * h0 < dist (f i) (f j) → 2 * h0 < dist (x t) (f j) := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : j ≠ i ∧ 2 * h0 < dist (f i) (f j)
    · have hc : Continuous fun t => dist (x t) (f j) := hxc.dist continuous_const
      have : ∀ᶠ t in 𝓝 (0 : ℝ), 2 * h0 < dist (x t) (f j) :=
        (hc.tendsto 0).eventually (lt_mem_nhds (by rw [hx0]; exact hj.2))
      exact (this.filter_mono nhdsWithin_le_nhds).mono fun t ht _ _ => ht
    · exact Filter.Eventually.of_forall fun t h1 h2 => absurd ⟨h1, h2⟩ hj
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < π / 2 :=
    (eventually_lt_nhds (by linarith [Real.pi_pos] : (0 : ℝ) < π / 2)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨h1, h2⟩, ht0⟩ := ((hfar.and hsmall).and self_mem_nhdsWithin).exists
  have ht0' : 0 < t := ht0
  have hcos : Real.cos t < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) ht0'
  have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0'.le (by linarith)
  have hnx : ‖x t‖ = ‖f i‖ := rot_norm hd had t
  -- the neighbours get farther
  have hnear : ∀ j, j ≠ i → dist (f i) (f j) ≤ 2 * h0 → dist (f i) (f j) < dist (x t) (f j) := by
    intro j hj hdj
    have hin : 0 < ⟪f i, f j⟫ := by
      have e := dist_sq_inner (f i) (f j)
      have n1 := (hf.1 i).1
      have n2 := (hf.1 j).1
      have : dist (f i) (f j) ^ 2 ≤ (2 * h0) ^ 2 := pow_le_pow_left₀ dist_nonneg hdj 2
      have : (2 : ℝ) ^ 2 ≤ ‖f i‖ ^ 2 := pow_le_pow_left₀ (by norm_num) n1 2
      have : (2 : ℝ) ^ 2 ≤ ‖f j‖ ^ 2 := pow_le_pow_left₀ (by norm_num) n2 2
      have : (2 * h0) ^ 2 < 8 := by norm_num [h0]
      linarith
    have hs := hside j hj hdj
    have e1 := dist_sq_inner (x t) (f j)
    have e2 := dist_sq_inner (f i) (f j)
    rw [hnx, rot_inner] at e1
    have : Real.cos t * ⟪f i, f j⟫ + Real.sin t * ‖f i‖ * ⟪d, f j⟫ < ⟪f i, f j⟫ := by
      have : Real.sin t * ‖f i‖ * ⟪d, f j⟫ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hsin (norm_nonneg _)) hs
      nlinarith
    have hsq : dist (f i) (f j) ^ 2 < dist (x t) (f j) ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg hsq
  set g := Function.update f i (x t) with hg
  have hgi : g i = x t := Function.update_self _ _ _
  have hgj : ∀ j, j ≠ i → g j = f j := fun j hj => Function.update_of_ne hj _ _
  refine ⟨g, ⟨fun j => ?_, fun j k hjk => ?_⟩, ?_, hgj, fun j hj hdj => ?_, fun j hj hdj => ?_⟩
  · by_cases hj : j = i
    · rw [hj, hgi, hnx]; exact hf.1 i
    · rw [hgj j hj]; exact hf.1 j
  · have key : ∀ j, j ≠ i → 2 ≤ dist (x t) (f j) := by
      intro j hj
      by_cases hdj : dist (f i) (f j) ≤ 2 * h0
      · exact le_trans (hf.2 i j (Ne.symm hj)) (hnear j hj hdj).le
      · push Not at hdj
        have := h1 j hj hdj
        have : (2 : ℝ) < 2 * h0 := by norm_num [h0]
        linarith
    by_cases hj : j = i
    · rw [hj, hgi, hgj k (by rw [← hj]; exact Ne.symm hjk)]
      exact key k (by rw [← hj]; exact Ne.symm hjk)
    · by_cases hk : k = i
      · rw [hk, hgi, hgj j hj, dist_comm]
        exact key j hj
      · rw [hgj j hj, hgj k hk]; exact hf.2 j k hjk
  · unfold Lc
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i
    · rw [hj, hgi, hnx]
    · rw [hgj j hj]
  · rw [hgi]; exact hnear j hj hdj
  · rw [hgi]; exact h1 j hj hdj

/-! ## The contravening packing -/

/-- **Lemma `contravening`**, given Lemma `13-15`. -/
theorem exists_contravening (h1315 : Lemma1315) {W0 : Finset R3} (hW0 : PackB W0) (hL : 12 < calLW W0) :
    ∃ W, Contravening W := by
  obtain ⟨n, f, hf, hmax⟩ := exists_max_L
  set M := {g ∈ Conf n | Lc g = Lc f} with hMdef
  have hMc : IsCompact M := (isCompact_conf n).inter_right (isClosed_eq (continuous_Lc n) continuous_const)
  obtain ⟨g, ⟨hg, hgL⟩, hgmin⟩ := hMc.exists_isMinOn ⟨f, hf, rfl⟩ (continuous_Phi n).continuousOn
  have hbig : 12 < Lc f := lt_of_lt_of_le hL (hmax W0 hW0)
  -- no point of a maximizer is isolated
  have noiso : ∀ g' ∈ Conf n, Lc g' = Lc f → ∀ i, ¬ ∀ j, j ≠ i → 2 * h0 < dist (g' i) (g' j) := by
    intro g' hg' hL' i hiso
    rcases (hg'.1 i).1.lt_or_eq with hn | hn
    · obtain ⟨g'', hg'', hlt⟩ := radial_up hg' hiso hn
      have := hmax _ (packB_image hg'')
      rw [calLW_image hg''] at this
      linarith
    · have hp := packB_image hg'
      have hcl : 12 < calLW (Finset.univ.image g') := by rw [calLW_image hg', hL']; exact hbig
      obtain ⟨w, hw, hwv, hdw⟩ := (h1315 _ hp hcl).2 (g' i) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        hn.symm
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
      have hji : j ≠ i := fun h => hwv (by rw [h])
      have := hiso j hji
      linarith
  set W := Finset.univ.image g with hWdef
  have hWp : PackB W := packB_image hg
  have hWL : calLW W = Lc f := by rw [calLW_image hg, hgL]
  have hpre := pgraph_pre hWp
  -- every node is surrounded
  have hsurr : ∀ a ∈ (pgraph W).N, (∃ b, (pgraph W).E a b) ∧
      ∀ b, (pgraph W).E a b → ∃ c, (pgraph W).E a c ∧ c ≠ b ∧ azim a b c < π := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    constructor
    · by_contra hno
      push Not at hno
      apply noiso g hg hgL i
      intro j hj
      by_contra hle
      push Not at hle
      exact hno (g j) ⟨ha, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        fun h => hj (conf_inj hg h.symm), hle⟩
    · intro b hb
      by_contra hno
      push Not at hno
      -- all neighbours lie on one side of the plane of `0, g i, b`
      have hi := hpre.edge_indep _ _ hb
      have hcr : cross (g i) b ≠ 0 := cross_ne_zero_of_indep hi
      have hcn : 0 < ‖cross (g i) b‖ := norm_pos_iff.mpr hcr
      set d := ‖cross (g i) b‖⁻¹ • cross (g i) b with hd
      have hdn : ‖d‖ = 1 := by rw [hd, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hcn.ne']
      have had : ⟪g i, d⟫ = 0 := by rw [hd, inner_smul_right, inner_cross_left, mul_zero]
      have hside : ∀ j, j ≠ i → dist (g i) (g j) ≤ 2 * h0 → ⟪d, g j⟫ ≤ 0 := by
        intro j hj hdj
        have hE : (pgraph W).E (g i) (g j) :=
          ⟨ha, Finset.mem_image_of_mem _ (Finset.mem_univ _), fun h => hj (conf_inj hg h.symm), hdj⟩
        have hdet : det3 (g i) b (g j) ≤ 0 := by
          by_cases hjb : g j = b
          · rw [hjb, det3_self23]
          · by_contra hpos
            push Not at hpos
            have := (azim_pos_lt_pi_iff hi (g j)).2 hpos
            exact absurd this.2 (not_lt.mpr (hno (g j) hE hjb))
        rw [hd, real_inner_smul_left, real_inner_comm, ← det3_eq_inner_cross]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hcn.le) hdet
      obtain ⟨g', hg', hL', hfix, hfar, hkeep⟩ := rotate hg hdn had hside
      have hg'M : g' ∈ M := ⟨hg', by rw [hL', hgL]⟩
      -- `Φ` does not decrease, so all neighbours are at distance exactly `2 h0`
      have hexact : ∀ j, j ≠ i → dist (g i) (g j) ≤ 2 * h0 → dist (g i) (g j) = 2 * h0 := by
        intro j hj hdj
        by_contra hne
        have hlt : dist (g i) (g j) < 2 * h0 := lt_of_le_of_ne hdj hne
        have hterm : ∀ a b : Fin n, max 0 (2 * h0 - dist (g' a) (g' b)) ≤ max 0 (2 * h0 - dist (g a) (g b)) := by
          intro a b
          have key : ∀ k, k ≠ i → max 0 (2 * h0 - dist (g' i) (g' k)) ≤ max 0 (2 * h0 - dist (g i) (g k)) := by
            intro k hk
            rw [hfix k hk]
            by_cases hdk : dist (g i) (g k) ≤ 2 * h0
            · exact max_le_max le_rfl (by linarith [hfar k hk hdk])
            · push Not at hdk
              have := hkeep k hk hdk
              rw [max_eq_left (by linarith), max_eq_left (by linarith)]
          by_cases ha' : a = i <;> by_cases hb' : b = i
          · rw [ha', hb', dist_self, dist_self]
          · rw [ha']; exact key b hb'
          · rw [hb', dist_comm, dist_comm (g a)]; exact key a ha'
          · rw [hfix a ha', hfix b hb']
        have hstrict : max 0 (2 * h0 - dist (g' i) (g' j)) < max 0 (2 * h0 - dist (g i) (g j)) := by
          rw [hfix j hj, max_eq_right (by linarith : 0 ≤ 2 * h0 - dist (g i) (g j))]
          exact max_lt (by linarith) (by linarith [hfar j hj hdj])
        have hlt' : Phi g' < Phi g := by
          unfold Phi
          apply Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum fun b _ => hterm a b)
          exact ⟨i, Finset.mem_univ _, Finset.sum_lt_sum (fun b _ => hterm i b) ⟨j, Finset.mem_univ _, hstrict⟩⟩
        exact absurd (hgmin hg'M) (not_le.mpr hlt')
      -- then the rotated point is isolated
      apply noiso g' hg' (by rw [hL', hgL]) i
      intro j hj
      rw [hfix j hj]
      by_cases hdj : dist (g i) (g j) ≤ 2 * h0
      · have := hfar j hj hdj
        rw [hexact j hj hdj] at this
        exact this
      · push Not at hdj
        exact hkeep j hj hdj
  refine ⟨W, hWp, by rw [hWL]; exact hbig, fun W' hW' => by rw [hWL]; exact hmax W' hW',
    ⟨hpre, hsurr⟩, ?_, (h1315 W hWp (by rw [hWL]; exact hbig)).1⟩
  have := calLW_le_card hWp
  rw [hWL] at this
  have : (12 : ℝ) < W.card := lt_of_lt_of_le hbig this
  exact_mod_cast this

/-! ## The structure of the rest of the proof -/

/-- There is no contravening packing (Sections 7 to 9 of the text, with the computer parts). -/
def NoContravening : Prop := ∀ W : Finset R3, ¬ Contravening W

theorem annulus_of (h1315 : Lemma1315) (hNC : NoContravening) : AnnulusBound := by
  intro W hW
  by_contra h
  push Not at h
  obtain ⟨W', hW'⟩ := exists_contravening h1315 hW h
  exact hNC W' hW'

/-- **The Kepler conjecture from the three remaining statements**: Lemma `13-15`, that there is no contravening
packing, and that `G` is negligible (Sections 4 and 5). -/
theorem kepler_of_parts (h1315 : Lemma1315) (hNC : NoContravening) (hN : NegligibleG) : KeplerConjecture :=
  kepler_of_main (main_of_annulus (annulus_of h1315 hNC)) hN

end Kepler

#print axioms Kepler.exists_contravening
#print axioms Kepler.kepler_of_parts
