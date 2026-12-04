import Kepler.Analytic.Graph.Walk

/-!
# The face of a facial walk (proof of Lemma `faces`: convexity and area)

For a facial walk `x 0, …, x (k-1)` of an admissible graph:

* `Walk.convex`, `Walk.det_pos`, `Walk.det_nonneg`: `det(x j, x (j+1), x l) > 0` for every `l ∉ {j, j+1}`
  (convexity);
* `wcone x k = ⋂ j {det(x j, x (j+1), ·) ≥ 0}` is the union of the triangles `cone(x 0, x j, x (j+1))`
  of the fan (`Walk.wcone_eq`), and it meets the plane of a side exactly in that side (`Walk.face_edge`);
* no edge meets the interior `wint x k` (`Walk.wint_misses`);
* **the area** (`Walk.solid_wcone`): the solid angle of `wcone x k` is the sum of the interior angles
  `azim(x (j+1), x (j+2), x j)` minus `(k - 2) π`.
-/

namespace Kepler

open Set Classical GGraph MeasureTheory
open scoped Real RealInnerProductSpace

theorem det3_lin3_3 (x y a b c : R3) (α β γ : ℝ) :
    det3 x y (α • a + β • b + γ • c) = α * det3 x y a + β * det3 x y b + γ * det3 x y c := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem smul_of_not_indep {a b : R3} (ha : a ≠ 0) (h : ¬ Indep2 a b) : b = (⟪a, b⟫ / ‖a‖ ^ 2) • a := by
  have h0 : ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 = 0 := by
    unfold Indep2 at h; push Not at h; exact h
  have h1 := norm_perpTo_sq a b ha
  rw [h0, zero_div] at h1
  have hp : perpTo a b = 0 := by simpa using h1
  rw [perpTo, sub_eq_zero] at hp
  exact hp

theorem det_nonneg_of_azim {v u w : R3} (hu : Indep2 v u) (hw : Indep2 v w) (h : azim v u w < π) :
    0 ≤ det3 v u w := by
  rcases (azim_mem v u w).1.lt_or_eq with h0 | h0
  · exact ((azim_pos_lt_pi_iff hu w).1 ⟨h0, h⟩).le
  · obtain ⟨α, β, _, he⟩ := eq_of_azim_zero hu hw h0.symm
    rw [he, det3_lin3, det3_self13, det3_self23]
    simp

theorem solid_union {A T : Set R3} (hT : MeasurableSet T) (h : volume (A ∩ T) = 0) :
    solid (A ∪ T) = solid A + solid T := by
  unfold solid
  have hB : volume (Metric.ball (0 : R3) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [union_inter_distrib_right,
    vol_union_of_null (hT.inter Metric.isOpen_ball.measurableSet)
      (measure_mono_null (show (A ∩ Metric.ball 0 1) ∩ (T ∩ Metric.ball 0 1) ⊆ A ∩ T from
        fun p hp => ⟨hp.1.1, hp.2.1⟩) h),
    ENNReal.toReal_add (ne_top_of_le_ne_top hB (measure_mono inter_subset_right))
      (ne_top_of_le_ne_top hB (measure_mono inter_subset_right))]
  ring

theorem measurableSet_triCone (a b c : R3) : MeasurableSet (triCone a b c) := by
  have m : ∀ f : R3 → ℝ, Continuous f → MeasurableSet {x | 0 ≤ f x} := fun f hf =>
    measurableSet_le continuous_const.measurable hf.measurable
  exact (m _ (continuous_const.mul (continuous_det3_1 b c))).inter
    ((m _ (continuous_const.mul (continuous_det3_2 a c))).inter
      (m _ (continuous_const.mul (continuous_det3_3 a b))))

namespace GGraph

variable {G : GGraph} {x : ℕ → R3} {k : ℕ}

/-- The cone of a facial walk. -/
def wcone (x : ℕ → R3) (k : ℕ) : Set R3 := {p | ∀ j < k, 0 ≤ det3 (x j) (x (j + 1)) p}

/-- The interior of the cone of a facial walk. -/
def wint (x : ℕ → R3) (k : ℕ) : Set R3 := {p | ∀ j < k, 0 < det3 (x j) (x (j + 1)) p}

/-! ## Convexity -/

theorem Walk.convex (hG : G.Adm) (hw : Walk G x k) (j : ℕ) {l : ℕ} (hl1 : 2 ≤ l) (hl2 : l + 1 ≤ k) :
    0 < det3 (x j) (x (j + 1)) (x (j + l)) := by
  have h := ((hw.shift j).fan hG).2.2.2 l hl1 hl2
  change 0 < det3 (x (0 + j)) (x (1 + j)) (x (l + j)) at h
  rwa [zero_add, add_comm 1 j, add_comm l j] at h

theorem Walk.det_nonneg (hG : G.Adm) (hw : Walk G x k) (i l : ℕ) : 0 ≤ det3 (x i) (x (i + 1)) (x l) := by
  have hk : 0 < k := by have := hw.three; omega
  rw [hw.mod i, ← hw.mod_succ i, hw.mod l]
  have hi : i % k < k := Nat.mod_lt _ hk
  have hl : l % k < k := Nat.mod_lt _ hk
  rcases lt_trichotomy (l % k) (i % k) with h | h | h
  · rcases (show l % k + k = i % k + 1 ∨ 2 ≤ l % k + k - i % k by omega) with h1 | h1
    · rw [← hw.per (l % k), h1, det3_self23]
    · have := hw.convex hG (i % k) h1 (by omega)
      rw [show i % k + (l % k + k - i % k) = l % k + k by omega, hw.per] at this
      exact this.le
  · rw [h, det3_self13]
  · rcases (show l % k = i % k + 1 ∨ 2 ≤ l % k - i % k by omega) with h1 | h1
    · rw [h1, det3_self23]
    · have := hw.convex hG (i % k) h1 (by omega)
      rw [show i % k + (l % k - i % k) = l % k by omega] at this
      exact this.le

theorem Walk.det_pos (hG : G.Adm) (hw : Walk G x k) {i l : ℕ} (hi : i < k) (hl : l < k) (h1 : l ≠ i)
    (h2 : l ≠ i + 1) (h3 : ¬ (i + 1 = k ∧ l = 0)) : 0 < det3 (x i) (x (i + 1)) (x l) := by
  rcases lt_or_gt_of_ne h1 with h | h
  · have := hw.convex hG i (l := l + k - i) (by omega) (by omega)
    rwa [show i + (l + k - i) = l + k by omega, hw.per] at this
  · have := hw.convex hG i (l := l - i) (by omega) (by omega)
    rwa [show i + (l - i) = l by omega] at this

theorem Walk.wcone_all (hw : Walk G x k) {p : R3} (hp : p ∈ wcone x k) (j : ℕ) :
    0 ≤ det3 (x j) (x (j + 1)) p := by
  have hk : 0 < k := by have := hw.three; omega
  rw [hw.mod j, ← hw.mod_succ j]
  exact hp _ (Nat.mod_lt _ hk)

theorem Walk.wint_all (hw : Walk G x k) {p : R3} (hp : p ∈ wint x k) (j : ℕ) :
    0 < det3 (x j) (x (j + 1)) p := by
  have hk : 0 < k := by have := hw.three; omega
  rw [hw.mod j, ← hw.mod_succ j]
  exact hp _ (Nat.mod_lt _ hk)

theorem wint_sub_wcone (x : ℕ → R3) (k : ℕ) : wint x k ⊆ wcone x k := fun _ hp j hj => (hp j hj).le

/-- The cone of a facial walk meets the plane of a side exactly in that side. -/
theorem Walk.face_edge (hG : G.Adm) (hw : Walk G x k) {p : R3} (hp : p ∈ wcone x k) {j : ℕ}
    (h0 : det3 (x j) (x (j + 1)) p = 0) : p ∈ cone2 (x j) (x (j + 1)) := by
  have h3 := hw.three
  have hD : 0 < det3 (x j) (x (j + 1)) (x (j + 2)) := hw.convex hG j le_rfl (by omega)
  have hcr := cramer (x j) (x (j + 1)) (x (j + 2)) p
  rw [h0, zero_smul, add_zero] at hcr
  have c1 : 0 ≤ det3 p (x (j + 1)) (x (j + 2)) := by
    rw [← det3_cyc]
    exact hw.wcone_all hp (j + 1)
  have hprev : 0 < det3 (x (j + k - 1)) (x j) (x (j + 1)) := by
    have := hw.convex hG (j + k - 1) (l := 2) le_rfl (by omega)
    rwa [show j + k - 1 + 1 = j + k by omega, show j + k - 1 + 2 = (j + 1) + k by omega, hw.per,
      hw.per] at this
  have hside : 0 ≤ det3 (x (j + k - 1)) (x j) p := by
    have := hw.wcone_all hp (j + k - 1)
    rwa [show j + k - 1 + 1 = j + k by omega, hw.per] at this
  have c2 : 0 ≤ det3 (x j) p (x (j + 2)) := by
    have e := congrArg (det3 (x (j + k - 1)) (x j)) hcr
    rw [det3_smul3, det3_lin3, det3_self23, mul_zero, zero_add] at e
    by_contra hneg
    push Not at hneg
    have t1 : det3 (x j) p (x (j + 2)) * det3 (x (j + k - 1)) (x j) (x (j + 1)) < 0 :=
      mul_neg_of_neg_of_pos hneg hprev
    have t2 : 0 ≤ det3 (x j) (x (j + 1)) (x (j + 2)) * det3 (x (j + k - 1)) (x j) p :=
      mul_nonneg hD.le hside
    linarith
  refine ⟨det3 p (x (j + 1)) (x (j + 2)) / det3 (x j) (x (j + 1)) (x (j + 2)),
    det3 (x j) p (x (j + 2)) / det3 (x j) (x (j + 1)) (x (j + 2)), div_nonneg c1 hD.le,
    div_nonneg c2 hD.le, ?_⟩
  calc p = (det3 (x j) (x (j + 1)) (x (j + 2)))⁻¹ • (det3 (x j) (x (j + 1)) (x (j + 2)) • p) :=
        (inv_smul_smul₀ hD.ne' p).symm
    _ = _ := by rw [hcr]; module

/-! ## The azimuths of the fan -/

theorem Walk.indep0 (hG : G.Adm) (hw : Walk G x k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i + 1 ≤ k) :
    Indep2 (x 0) (x i) := by
  rcases (show i = 1 ∨ 2 ≤ i by omega) with rfl | h
  · exact hG.pre.edge_indep _ _ (hw.edge 0)
  · exact indep_of_det13 ((hw.fan hG).2.2.2 i h h2).ne'

theorem Walk.phi_diff (hG : G.Adm) (hw : Walk G x k) {i l : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ l) (h3 : l + 1 ≤ k) :
    azim (x 0) (x i) (x l) = azim (x 0) (x 1) (x l) - azim (x 0) (x 1) (x i) := by
  revert h3
  induction l, h2 using Nat.le_induction with
  | base => intro h3; rw [azim_self (hw.indep0 hG h1 h3)]; ring
  | succ l hil ih =>
    intro h3
    obtain ⟨hT, hadd, -⟩ := (hw.fan hG).2.1 l (by omega) (by omega)
    have ih' := ih (by omega)
    have hi0 := hw.indep0 hG h1 (by omega)
    have hl0 := hw.indep0 hG (show 1 ≤ l by omega) (by omega)
    have hl1 := hw.indep0 hG (show 1 ≤ l + 1 by omega) h3
    rcases azim_add hi0 hl0 hl1 with e | e
    · linarith
    · have := (azim_mem (x 0) (x i) (x (l + 1))).1
      have := (azim_mem (x 0) (x 1) (x (l + 1))).2
      have := (azim_mem (x 0) (x 1) (x i)).1
      linarith

theorem Walk.phi_le (hG : G.Adm) (hw : Walk G x k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i + 1 ≤ k) :
    azim (x 0) (x 1) (x i) ≤ azim (x 0) (x 1) (x (k - 1)) := by
  have := hw.phi_diff hG h1 (show i ≤ k - 1 by omega) (by have := hw.three; omega)
  have := (azim_mem (x 0) (x i) (x (k - 1))).1
  linarith

theorem Walk.det0_nonneg (hG : G.Adm) (hw : Walk G x k) {i l : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ l)
    (h3 : l + 1 ≤ k) : 0 ≤ det3 (x 0) (x i) (x l) := by
  apply det_nonneg_of_azim (hw.indep0 hG h1 (by omega)) (hw.indep0 hG (by omega) h3)
  rw [hw.phi_diff hG h1 h2 h3]
  have := hw.phi_le hG (show 1 ≤ l by omega) h3
  have := (azim_mem (x 0) (x 1) (x i)).1
  have := (hw.corner0_azim hG).2
  linarith

/-! ## The interior of a face misses the graph -/

theorem Walk.wint_misses (hG : G.Adm) (hw : Walk G x k) : G.Misses (wint x k) := by
  intro a b hab p hp hpi
  have h3 := hw.three
  have hF := hw.fan hG
  have hf : Indep2 (x 0) (x 1) := hG.pre.edge_indep _ _ (hw.edge 0)
  have hpos0 : 0 < det3 (x 0) (x 1) p := hpi 0 (by omega)
  have hposL : 0 < det3 (x (k - 1)) (x (k - 1 + 1)) p := hpi (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega, hw.x_k] at hposL
  have hip : Indep2 (x 0) p := indep_of_det13 hpos0.ne'
  have hl : Indep2 (x 0) (x (k - 1)) := hw.indep0 hG (by omega) (by omega)
  obtain ⟨ψ1, ψ2⟩ := (azim_pos_lt_pi_iff hf p).2 hpos0
  have hq : 0 < det3 (x 0) p (x (k - 1)) := by rw [det3_cyc]; exact hposL
  obtain ⟨q1, q2⟩ := (azim_pos_lt_pi_iff hip _).2 hq
  obtain ⟨a1, a2⟩ := hw.corner0_azim hG
  have hψA : azim (x 0) (x 1) p < azim (x 0) (x 1) (x (k - 1)) := by
    rcases azim_add hf hip hl with e | e
    · linarith
    · linarith
  have hP1 : azim (x 0) (x 1) (x 1) ≤ azim (x 0) (x 1) p := by rw [azim_self hf]; exact ψ1.le
  have hj1 := Nat.le_findGreatest (P := fun i => azim (x 0) (x 1) (x i) ≤ azim (x 0) (x 1) p)
    (show 1 ≤ k - 2 by omega) hP1
  have hjk := Nat.findGreatest_le (P := fun i => azim (x 0) (x 1) (x i) ≤ azim (x 0) (x 1) p) (k - 2)
  have hφj := Nat.findGreatest_spec (P := fun i => azim (x 0) (x 1) (x i) ≤ azim (x 0) (x 1) p)
    (show 1 ≤ k - 2 by omega) hP1
  have hgr : ∀ n, Nat.findGreatest (fun i => azim (x 0) (x 1) (x i) ≤ azim (x 0) (x 1) p) (k - 2) < n →
      n ≤ k - 2 → ¬ azim (x 0) (x 1) (x n) ≤ azim (x 0) (x 1) p := fun n h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2
  generalize Nat.findGreatest (fun i => azim (x 0) (x 1) (x i) ≤ azim (x 0) (x 1) p) (k - 2) = j
    at hj1 hjk hφj hgr
  beta_reduce at hφj
  have hφj1 : azim (x 0) (x 1) p < azim (x 0) (x 1) (x (j + 1)) := by
    rcases (show j + 1 ≤ k - 2 ∨ j = k - 2 by omega) with h | h
    · exact not_le.mp (hgr (j + 1) (by omega) h)
    · rw [h, show k - 2 + 1 = k - 1 by omega]; exact hψA
  obtain ⟨hTd, hTadd, hTM⟩ := hF.2.1 j hj1 (by omega)
  have hij : Indep2 (x 0) (x j) := hw.indep0 hG hj1 (by omega)
  have hij1 : Indep2 (x 0) (x (j + 1)) := hw.indep0 hG (by omega) (by omega)
  have hdiff : azim (x 0) (x j) p = azim (x 0) (x 1) p - azim (x 0) (x 1) (x j) := by
    rcases azim_add hf hij hip with e | e
    · linarith
    · have := (azim_mem (x 0) (x j) p).2
      linarith
  rcases hφj.lt_or_eq with hlt | heq
  · obtain ⟨s1, s2⟩ := (sector_iff hij hij1 hip hTd).1 ⟨by linarith, by linarith⟩
    exact hTM a b hab p hp ⟨by rw [← det3_cyc]; exact hpi j (by omega), s2, s1⟩
  · have hj2 : 2 ≤ j := by
      by_contra h
      push Not at h
      have h1 : j = 1 := by omega
      rw [h1, azim_self hf] at heq
      linarith
    have hz : azim (x 0) (x j) p = 0 := by rw [hdiff, heq]; ring
    obtain ⟨α, β, hβ, he⟩ := eq_of_azim_zero hij hip hz
    have hside : 0 < det3 (x (j - 1)) (x j) p := by
      have := hpi (j - 1) (by omega)
      rwa [show j - 1 + 1 = j by omega] at this
    have hpos := hw.det_pos hG (i := j - 1) (l := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show j - 1 + 1 = j by omega] at hpos
    have hα : 0 < α := by
      rw [he, det3_lin3, det3_self23, mul_zero, add_zero] at hside
      exact pos_of_mul_pos_left hside hpos.le
    exact hF.2.2.1 j hj2 (by omega) a b hab p hp ⟨α, β, hα, hβ, he⟩

/-! ## The face is the union of the triangles of its fan -/

theorem Walk.tri_sub (hG : G.Adm) (hw : Walk G x k) {j : ℕ} (h1 : 1 ≤ j) (h2 : j + 2 ≤ k) :
    triCone (x 0) (x j) (x (j + 1)) ⊆ wcone x k := by
  intro p hp i _
  obtain ⟨hTd, -, -⟩ := (hw.fan hG).2.1 j h1 h2
  obtain ⟨c1, c2, c3⟩ := hp
  have hcr := cramer (x 0) (x j) (x (j + 1)) p
  have e := congrArg (det3 (x i) (x (i + 1))) hcr
  rw [det3_smul3, det3_lin3_3] at e
  have k0 := hw.det_nonneg hG i 0
  have kj := hw.det_nonneg hG i j
  have kj1 := hw.det_nonneg hG i (j + 1)
  have hsum : det3 (x 0) (x j) (x (j + 1)) * (det3 (x 0) (x j) (x (j + 1)) * det3 (x i) (x (i + 1)) p) =
      (det3 (x 0) (x j) (x (j + 1)) * det3 p (x j) (x (j + 1))) * det3 (x i) (x (i + 1)) (x 0) +
      (det3 (x 0) (x j) (x (j + 1)) * det3 (x 0) p (x (j + 1))) * det3 (x i) (x (i + 1)) (x j) +
      (det3 (x 0) (x j) (x (j + 1)) * det3 (x 0) (x j) p) * det3 (x i) (x (i + 1)) (x (j + 1)) := by
    rw [e]; ring
  have : 0 ≤ det3 (x 0) (x j) (x (j + 1)) * (det3 (x 0) (x j) (x (j + 1)) * det3 (x i) (x (i + 1)) p) := by
    rw [hsum]
    exact add_nonneg (add_nonneg (mul_nonneg c1 k0) (mul_nonneg c2 kj)) (mul_nonneg c3 kj1)
  exact (mul_nonneg_iff_of_pos_left hTd).mp ((mul_nonneg_iff_of_pos_left hTd).mp this)

theorem Walk.sub_tri (hG : G.Adm) (hw : Walk G x k) {p : R3} (hp : p ∈ wcone x k) :
    ∃ j, 1 ≤ j ∧ j + 2 ≤ k ∧ p ∈ triCone (x 0) (x j) (x (j + 1)) := by
  have h3 := hw.three
  have hF := hw.fan hG
  have hf : Indep2 (x 0) (x 1) := hG.pre.edge_indep _ _ (hw.edge 0)
  have hx0 := hG.pre.ne_zero _ (hw.mem hG 0)
  obtain ⟨a1, a2⟩ := hw.corner0_azim hG
  by_cases hip : Indep2 (x 0) p
  · have h0 : 0 ≤ det3 (x 0) (x 1) p := hp 0 (by omega)
    have hL : 0 ≤ det3 (x 0) p (x (k - 1)) := by
      have := hp (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega, hw.x_k] at this
      rw [det3_cyc]
      exact this
    have hl : Indep2 (x 0) (x (k - 1)) := hw.indep0 hG (by omega) (by omega)
    have hψπ := azim_le_pi hf hip h0
    have hqπ := azim_le_pi hip hl hL
    have hψA : azim (x 0) (x 1) p ≤ azim (x 0) (x 1) (x (k - 1)) := by
      rcases azim_add hf hip hl with e | e
      · linarith [(azim_mem (x 0) p (x (k - 1))).1]
      · linarith
    have hP1 : azim (x 0) (x 1) (x 1) ≤ azim (x 0) (x 1) p := by
      rw [azim_self hf]; exact (azim_mem _ _ _).1
    have hj1 := Nat.le_findGreatest (P := fun i => azim (x 0) (x 1) (x i) ≤ azim (x 0) (x 1) p)
      (show 1 ≤ k - 2 by omega) hP1
    have hjk := Nat.findGreatest_le (P := fun i => azim (x 0) (x 1) (x i) ≤ azim (x 0) (x 1) p) (k - 2)
    have hφj := Nat.findGreatest_spec (P := fun i => azim (x 0) (x 1) (x i) ≤ azim (x 0) (x 1) p)
      (show 1 ≤ k - 2 by omega) hP1
    have hgr : ∀ n, Nat.findGreatest (fun i => azim (x 0) (x 1) (x i) ≤ azim (x 0) (x 1) p) (k - 2) < n →
        n ≤ k - 2 → ¬ azim (x 0) (x 1) (x n) ≤ azim (x 0) (x 1) p := fun n h1 h2 =>
      Nat.findGreatest_is_greatest h1 h2
    generalize Nat.findGreatest (fun i => azim (x 0) (x 1) (x i) ≤ azim (x 0) (x 1) p) (k - 2) = j
      at hj1 hjk hφj hgr
    beta_reduce at hφj
    have hφj1 : azim (x 0) (x 1) p ≤ azim (x 0) (x 1) (x (j + 1)) := by
      rcases (show j + 1 ≤ k - 2 ∨ j = k - 2 by omega) with h | h
      · exact (not_le.mp (hgr (j + 1) (by omega) h)).le
      · rw [h, show k - 2 + 1 = k - 1 by omega]; exact hψA
    refine ⟨j, hj1, by omega, ?_⟩
    obtain ⟨hTd, -, -⟩ := hF.2.1 j hj1 (by omega)
    have hij := hw.indep0 hG hj1 (by omega)
    have hij1 := hw.indep0 hG (show 1 ≤ j + 1 by omega) (by omega)
    have hφj0 := (azim_mem (x 0) (x 1) (x j)).1
    have hφle := hw.phi_le hG (show 1 ≤ j + 1 by omega) (by omega)
    have c3 : 0 ≤ det3 (x 0) (x j) p := by
      apply det_nonneg_of_azim hij hip
      rcases azim_add hf hij hip with e | e
      · linarith
      · have := (azim_mem (x 0) (x j) p).2
        linarith
    have c2 : 0 ≤ det3 (x 0) p (x (j + 1)) := by
      apply det_nonneg_of_azim hip hij1
      rcases azim_add hf hip hij1 with e | e
      · linarith [(azim_mem (x 0) (x 1) p).1]
      · have := (azim_mem (x 0) p (x (j + 1))).2
        linarith
    have c1 : 0 ≤ det3 p (x j) (x (j + 1)) := by rw [← det3_cyc]; exact hp j (by omega)
    exact ⟨mul_nonneg hTd.le c1, mul_nonneg hTd.le c2, mul_nonneg hTd.le c3⟩
  · -- `p` on the line of `x 0`
    have hpc := smul_of_not_indep hx0 hip
    set c := ⟪x 0, p⟫ / ‖x 0‖ ^ 2
    have hpos : 0 < det3 (x 1) (x 2) (x 0) := by
      have := hw.det_pos hG (i := 1) (l := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
      simpa using this
    have hc : 0 ≤ c := by
      have := hp 1 (by omega)
      rw [hpc, det3_smul3] at this
      exact nonneg_of_mul_nonneg_left this hpos
    obtain ⟨hT1, -, -⟩ := hF.2.1 1 le_rfl (by omega)
    refine ⟨1, le_rfl, by omega, ?_⟩
    rw [hpc]
    refine ⟨?_, ?_, ?_⟩
    · rw [det3_smul1]
      exact mul_nonneg hT1.le (mul_nonneg hc hT1.le)
    · rw [det3_smul2, det3_self12, mul_zero, mul_zero]
    · rw [det3_smul3, det3_self13, mul_zero, mul_zero]

/-- The union of the first `m` triangles of the fan. -/
def fanU (x : ℕ → R3) : ℕ → Set R3
  | 0 => ∅
  | m + 1 => fanU x m ∪ triCone (x 0) (x (m + 1)) (x (m + 2))

theorem mem_fanU {m : ℕ} {p : R3} :
    p ∈ fanU x m ↔ ∃ j, 1 ≤ j ∧ j ≤ m ∧ p ∈ triCone (x 0) (x j) (x (j + 1)) := by
  induction m with
  | zero => simp [fanU]
  | succ m ih =>
    simp only [fanU, mem_union, ih]
    constructor
    · rintro (⟨j, h1, h2, h⟩ | h)
      · exact ⟨j, h1, by omega, h⟩
      · exact ⟨m + 1, by omega, le_rfl, h⟩
    · rintro ⟨j, h1, h2, h⟩
      rcases (show j ≤ m ∨ j = m + 1 by omega) with h' | rfl
      · exact Or.inl ⟨j, h1, h', h⟩
      · exact Or.inr h

theorem Walk.wcone_eq (hG : G.Adm) (hw : Walk G x k) : wcone x k = fanU x (k - 2) := by
  ext p
  rw [mem_fanU]
  constructor
  · intro hp
    obtain ⟨j, h1, h2, h⟩ := hw.sub_tri hG hp
    exact ⟨j, h1, by omega, h⟩
  · rintro ⟨j, h1, h2, h⟩
    exact hw.tri_sub hG h1 (by omega) h

/-! ## The area of a face -/

/-- The angle of a triangle of the fan at a vertex, as an azimuth. -/
theorem Walk.dihV_tri (hG : G.Adm) (hw : Walk G x k) {j : ℕ} (h1 : 1 ≤ j) (h2 : j + 2 ≤ k) :
    dihV (x 0) (x j) (x (j + 1)) = azim (x 0) (x j) (x (j + 1)) ∧
    dihV (x j) (x (j + 1)) (x 0) = azim (x j) (x (j + 1)) (x 0) ∧
    dihV (x (j + 1)) (x 0) (x j) = azim (x (j + 1)) (x 0) (x j) := by
  obtain ⟨hT, -, -⟩ := (hw.fan hG).2.1 j h1 h2
  have e1 : det3 (x j) (x (j + 1)) (x 0) = det3 (x 0) (x j) (x (j + 1)) := det3_cyc _ _ _
  have e2 : det3 (x (j + 1)) (x 0) (x j) = det3 (x 0) (x j) (x (j + 1)) := by rw [det3_cyc, det3_cyc]
  refine ⟨(azim_eq_dihV (indep_of_det12 hT.ne') hT).symm, ?_, ?_⟩
  · rw [← e1] at hT
    exact (azim_eq_dihV (indep_of_det12 hT.ne') hT).symm
  · rw [← e2] at hT
    exact (azim_eq_dihV (indep_of_det12 hT.ne') hT).symm

theorem Walk.solid_fanU (hG : G.Adm) (hw : Walk G x k) {m : ℕ} (h1 : 1 ≤ m) (h2 : m + 2 ≤ k) :
    solid (fanU x m) = azim (x 0) (x 1) (x (m + 1)) +
      ∑ j ∈ Finset.range m, azim (x (j + 1)) (x (j + 2)) (x j) + azim (x (m + 1)) (x 0) (x m) - m * π := by
  revert h2
  induction m, h1 using Nat.le_induction with
  | base =>
    intro h2
    obtain ⟨hT, -, -⟩ := (hw.fan hG).2.1 1 le_rfl h2
    obtain ⟨d1, d2, d3⟩ := hw.dihV_tri hG le_rfl h2
    show solid (∅ ∪ triCone (x 0) (x 1) (x 2)) = _
    rw [empty_union, solid_triCone _ _ _ hT.ne', d1, d2, d3]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_one]
    ring_nf
  | succ m hm ih =>
    intro h2
    have ihm := ih (by omega)
    obtain ⟨hT, hadd, -⟩ := (hw.fan hG).2.1 (m + 1) (by omega) h2
    obtain ⟨hTm, -, -⟩ := (hw.fan hG).2.1 m hm (by omega)
    obtain ⟨d1, d2, d3⟩ := hw.dihV_tri hG (show 1 ≤ m + 1 by omega) h2
    -- the new triangle meets the old ones in a null set
    have hnull : volume (fanU x m ∩ triCone (x 0) (x (m + 1)) (x (m + 2))) = 0 := by
      apply measure_mono_null (t := {p | det3 p (x 0) (x (m + 1)) = 0})
      · rintro p ⟨hp1, hp2⟩
        show det3 p (x 0) (x (m + 1)) = 0
        rw [← det3_cyc]
        obtain ⟨j, hj1, hj2, hpj⟩ := mem_fanU.mp hp1
        obtain ⟨hTj, -, -⟩ := (hw.fan hG).2.1 j hj1 (by omega)
        apply le_antisymm
        · -- in the old triangles, `det(x 0, x (m+1), p) ≤ 0`
          obtain ⟨c1, c2, c3⟩ := hpj
          have hcr := cramer (x 0) (x j) (x (j + 1)) p
          have e := congrArg (det3 (x 0) (x (m + 1))) hcr
          rw [det3_smul3, det3_lin3_3, det3_self13, mul_zero, zero_add] at e
          have n1 : det3 (x 0) (x (m + 1)) (x j) ≤ 0 := by
            rw [det3_swap23]; linarith [hw.det0_nonneg hG hj1 (show j ≤ m + 1 by omega) (by omega)]
          have n2 : det3 (x 0) (x (m + 1)) (x (j + 1)) ≤ 0 := by
            rw [det3_swap23]
            linarith [hw.det0_nonneg hG (show 1 ≤ j + 1 by omega) (show j + 1 ≤ m + 1 by omega) (by omega)]
          have hs : det3 (x 0) (x j) (x (j + 1)) * (det3 (x 0) (x j) (x (j + 1)) * det3 (x 0) (x (m + 1)) p) =
              (det3 (x 0) (x j) (x (j + 1)) * det3 (x 0) p (x (j + 1))) * det3 (x 0) (x (m + 1)) (x j) +
              (det3 (x 0) (x j) (x (j + 1)) * det3 (x 0) (x j) p) * det3 (x 0) (x (m + 1)) (x (j + 1)) := by
            rw [e]; ring
          have : det3 (x 0) (x j) (x (j + 1)) * (det3 (x 0) (x j) (x (j + 1)) * det3 (x 0) (x (m + 1)) p) ≤ 0 := by
            rw [hs]
            exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos c2 n1) (mul_nonpos_of_nonneg_of_nonpos c3 n2)
          by_contra hc
          push Not at hc
          have := mul_pos hTj (mul_pos hTj hc)
          linarith
        · exact nonneg_of_mul_nonneg_right hp2.2.2 hT
      · have hD : det3 (x (m + 2)) (x 0) (x (m + 1)) ≠ 0 := by rw [det3_cyc, det3_cyc]; exact hT.ne'
        exact volume_det_zero _ _ _ hD
    show solid (fanU x m ∪ triCone (x 0) (x (m + 1)) (x (m + 2))) = _
    rw [solid_union (measurableSet_triCone _ _ _) hnull, ihm, solid_triCone _ _ _ hT.ne', d1, d2, d3,
      Finset.sum_range_succ]
    -- the angle at `x (m+1)` is the sum of the angles of the two triangles there
    have hcorner : azim (x (m + 1)) (x (m + 2)) (x 0) + azim (x (m + 1)) (x 0) (x m) =
        azim (x (m + 1)) (x (m + 2)) (x m) := by
      have hr := hG.pre.edge_indep _ _ (hw.edge (m + 1))
      have hs := hG.pre.edge_indep _ _ (hw.edge' hG m)
      have hD1 : 0 < det3 (x (m + 1)) (x (m + 2)) (x 0) := by rw [det3_cyc]; exact hT
      have hD2 : 0 < det3 (x (m + 1)) (x 0) (x m) := by
        rw [det3_cyc (x m) (x (m + 1)) (x 0), det3_cyc]; exact hTm
      have ho := indep_of_det12 hD2.ne'
      obtain ⟨k1, k2⟩ := (azim_pos_lt_pi_iff hr _).2 hD1
      obtain ⟨k3, k4⟩ := (azim_pos_lt_pi_iff ho _).2 hD2
      obtain ⟨k5, k6⟩ := (azim_pos_lt_pi_iff hr _).2 (hw.corner_det hG m)
      rcases azim_add hr ho hs with e | e
      · exact e
      · linarith
    rw [show m + 1 + 1 = m + 2 by ring] at hadd ⊢
    rw [hadd]
    push_cast
    linarith [hcorner]

/-- **The area of a face**: the solid angle of the cone of a facial walk is the sum of its interior angles minus
`(k - 2) π`. -/
theorem Walk.solid_wcone (hG : G.Adm) (hw : Walk G x k) :
    solid (wcone x k) = ∑ j ∈ Finset.range k, azim (x (j + 1)) (x (j + 2)) (x j) - (k - 2) * π := by
  have h3 := hw.three
  rw [hw.wcone_eq hG, hw.solid_fanU hG (by omega) (by omega)]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  rw [show k' + 2 - 2 = k' by omega, show k' + 1 = k' + 2 - 1 by omega, Finset.sum_range_succ,
    Finset.sum_range_succ]
  have e1 : x (k' + 2) = x 0 := hw.x_k
  have e2 : x (k' + 2 + 1) = x 1 := hw.x_k1
  rw [show k' + 1 + 1 = k' + 2 by ring, show k' + 1 + 2 = k' + 2 + 1 by ring, e1, e2,
    show k' + 2 - 1 = k' + 1 by omega]
  push_cast
  ring

end GGraph

end Kepler
