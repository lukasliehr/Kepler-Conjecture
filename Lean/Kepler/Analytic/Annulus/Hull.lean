import Kepler.Analytic.Graph.Cover

/-!
# The polar dual of the polytope of Lemma `13-15`

Let `Q` be a finite set of points of `ℝ³` such that

* every point of `Q` is strictly exposed: some linear functional takes the value `1` at it and values `< 1` at
  the other points of `Q` (`hsupp`), and
* `0` is interior to the convex hull of `Q`: every `z ≠ 0` has `⟪z, a⟫ > 0` for some `a ∈ Q` (`hcov`).

`hullGraph Q` is the 1-skeleton of the convex hull of `Q`: `[a, b]` is an edge if a linear functional takes the
value `1` at `a` and `b` and values `< 1` at the other points. `ncone Q a` is the normal cone of the hull at `a`.

* `hull_adm`: `hullGraph Q` is admissible.
* `ncone_eq`: the normal cone at `a` is cut out by the edges at `a` alone.
* `three_le_deg`: every node has at least three neighbours.
* `sum_deg_le`: the degrees add up to at most `6 N - 12` (Euler's formula).
* `sum_solid_ncone`: the solid angles of the normal cones add up to `4π`.

The proof of `ncone_eq` follows a generic segment from an interior point `y` of the normal cone at `a` to a point
`x` that satisfies the constraints of the edges at `a`; where the segment leaves the normal cone exactly one
constraint `c` is tight, and the point there (rescaled) is a supporting functional of the edge `[a, c]`. The
generic `y` exist since the bad ones lie in finitely many planes, a null set (`exists_generic`).
-/

namespace Kepler

open Set Classical GGraph MeasureTheory
open scoped Real RealInnerProductSpace

/-! ## Definitions -/

/-- The 1-skeleton of the convex hull of `Q`: `[a, b]` is an edge if a linear functional takes the value `1` at
`a` and `b` and values `< 1` at the other points of `Q`. -/
def hullGraph (Q : Finset R3) : GGraph :=
  ⟨Q, fun a b => a ∈ Q ∧ b ∈ Q ∧ a ≠ b ∧
    ∃ m : R3, ⟪m, a⟫ = 1 ∧ ⟪m, b⟫ = 1 ∧ ∀ c ∈ Q, c ≠ a → c ≠ b → ⟪m, c⟫ < 1⟩

/-- The normal cone of the convex hull of `Q` at `a`. -/
def ncone (Q : Finset R3) (a : R3) : Set R3 := {x : R3 | ∀ c ∈ Q, ⟪x, c⟫ ≤ ⟪x, a⟫}

/-- Every point of `Q` is strictly exposed. -/
def HullSupp (Q : Finset R3) : Prop := ∀ a ∈ Q, ∃ m : R3, ⟪m, a⟫ = 1 ∧ ∀ c ∈ Q, c ≠ a → ⟪m, c⟫ < 1

/-- `0` is interior to the convex hull of `Q`. -/
def HullCov (Q : Finset R3) : Prop := ∀ z : R3, z ≠ 0 → ∃ a ∈ Q, 0 < ⟪z, a⟫

variable {Q : Finset R3}

theorem hull_E {a b : R3} : (hullGraph Q).E a b ↔ (a ∈ Q ∧ b ∈ Q ∧ a ≠ b ∧
    ∃ m : R3, ⟪m, a⟫ = 1 ∧ ⟪m, b⟫ = 1 ∧ ∀ c ∈ Q, c ≠ a → c ≠ b → ⟪m, c⟫ < 1) := Iff.rfl

theorem hull_N : (hullGraph Q).N = Q := rfl

/-! ## The graph is admissible, without surroundedness -/

theorem hull_ne_zero (hsupp : HullSupp Q) {a : R3} (ha : a ∈ Q) : a ≠ 0 := by
  obtain ⟨m, hm, -⟩ := hsupp a ha
  rintro rfl
  rw [inner_zero_right] at hm
  exact zero_ne_one hm

theorem hull_ray_ne (hsupp : HullSupp Q) {a b : R3} (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b) {c : ℝ}
    (hc : 0 < c) : b ≠ c • a := by
  intro h
  obtain ⟨m, hm1, hm2⟩ := hsupp a ha
  obtain ⟨n, hn1, hn2⟩ := hsupp b hb
  have h1 := hm2 b hb (Ne.symm hab)
  have h2 := hn2 a ha hab
  rw [h, inner_smul_right, hm1, mul_one] at h1
  rw [h, inner_smul_right] at hn1
  nlinarith [mul_lt_mul_of_pos_left h2 hc]

theorem hull_indep (hsupp : HullSupp Q) {a b : R3} (hab : (hullGraph Q).E a b) : Indep2 a b := by
  obtain ⟨ha, hb, hne, m, hma, hmb, -⟩ := hull_E.mp hab
  by_contra hi
  have hb' := smul_of_not_indep (hull_ne_zero hsupp ha) hi
  rcases lt_or_ge 0 (⟪a, b⟫ / ‖a‖ ^ 2) with hk | hk
  · exact hull_ray_ne hsupp ha hb hne hk hb'
  · rw [hb', inner_smul_right, hma, mul_one] at hmb
    linarith

theorem hull_node_off (hsupp : HullSupp Q) {a b c : R3} (hab : (hullGraph Q).E a b) (hc : c ∈ Q)
    (hca : c ≠ a) (hcb : c ≠ b) : c ∉ cone2 a b := by
  obtain ⟨ha, hb, -, m, hma, hmb, hm⟩ := hull_E.mp hab
  have h1 := hm c hc hca hcb
  obtain ⟨g, hg1, hg2⟩ := hsupp c hc
  have h2 := hg2 a ha hca.symm
  have h3 := hg2 b hb hcb.symm
  rintro ⟨s, t, hs, ht, rfl⟩
  rw [inner_add_right, inner_smul_right, inner_smul_right, hma, hmb, mul_one, mul_one] at h1
  rw [inner_add_right, inner_smul_right, inner_smul_right] at hg1
  nlinarith [mul_le_mul_of_nonneg_left h2.le hs, mul_le_mul_of_nonneg_left h3.le ht]

theorem hull_disjoint {a b a' b' : R3} (hab : (hullGraph Q).E a b) (hab' : (hullGraph Q).E a' b')
    (h1 : a ≠ a') (h2 : a ≠ b') (h3 : b ≠ a') (h4 : b ≠ b') : cone2 a b ∩ cone2 a' b' = {0} := by
  obtain ⟨ha, hb, -, m, hma, hmb, hm⟩ := hull_E.mp hab
  obtain ⟨ha', hb', -, m', hma', hmb', hm'⟩ := hull_E.mp hab'
  have k1 := hm a' ha' (Ne.symm h1) (Ne.symm h3)
  have k2 := hm b' hb' (Ne.symm h2) (Ne.symm h4)
  have k3 := hm' a ha h1 h2
  have k4 := hm' b hb h3 h4
  ext x
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, t, hs, ht, hx⟩, ⟨s', t', hs', ht', hx'⟩⟩
    have e1 : ⟪m, x⟫ = s + t := by
      rw [hx, inner_add_right, inner_smul_right, inner_smul_right, hma, hmb, mul_one, mul_one]
    have e2 : ⟪m, x⟫ = s' * ⟪m, a'⟫ + t' * ⟪m, b'⟫ := by
      rw [hx', inner_add_right, inner_smul_right, inner_smul_right]
    have e3 : ⟪m', x⟫ = s' + t' := by
      rw [hx', inner_add_right, inner_smul_right, inner_smul_right, hma', hmb', mul_one, mul_one]
    have e4 : ⟪m', x⟫ = s * ⟪m', a⟫ + t * ⟪m', b⟫ := by
      rw [hx, inner_add_right, inner_smul_right, inner_smul_right]
    by_contra hx0
    have hst : 0 < s + t := by
      rcases (add_nonneg hs ht).lt_or_eq with h | h
      · exact h
      · exfalso
        apply hx0
        have hs0 : s = 0 := by linarith
        have ht0 : t = 0 := by linarith
        rw [hx, hs0, ht0, zero_smul, zero_smul, add_zero]
    have l1 : s' * ⟪m, a'⟫ + t' * ⟪m, b'⟫ ≤ s' + t' := by
      nlinarith [mul_le_mul_of_nonneg_left k1.le hs', mul_le_mul_of_nonneg_left k2.le ht']
    have l2 : s * ⟪m', a⟫ + t * ⟪m', b⟫ < s + t := by
      rcases hs.lt_or_eq with hs0 | hs0
      · nlinarith [mul_lt_mul_of_pos_left k3 hs0, mul_le_mul_of_nonneg_left k4.le ht]
      · have ht0 : 0 < t := by linarith
        nlinarith [mul_lt_mul_of_pos_left k4 ht0, mul_le_mul_of_nonneg_left k3.le hs]
    linarith
  · rintro rfl
    exact ⟨⟨0, 0, le_refl 0, le_refl 0, by simp⟩, ⟨0, 0, le_refl 0, le_refl 0, by simp⟩⟩

theorem hull_common {a b b' : R3} (hab : (hullGraph Q).E a b) (hab' : (hullGraph Q).E a b')
    (hbb : b ≠ b') : cone2 a b ∩ cone2 a b' ⊆ GGraph.ray a := by
  obtain ⟨-, hb, hne, m, hma, hmb, hm⟩ := hull_E.mp hab
  obtain ⟨-, hb', hne', m', hma', hmb', hm'⟩ := hull_E.mp hab'
  have k1 := hm b' hb' (Ne.symm hne') (Ne.symm hbb)
  have k2 := hm' b hb (Ne.symm hne) hbb
  rintro x ⟨⟨s, t, hs, ht, hx⟩, ⟨s', t', hs', ht', hx'⟩⟩
  have e1 : ⟪m, x⟫ = s + t := by
    rw [hx, inner_add_right, inner_smul_right, inner_smul_right, hma, hmb, mul_one, mul_one]
  have e2 : ⟪m, x⟫ = s' + t' * ⟪m, b'⟫ := by
    rw [hx', inner_add_right, inner_smul_right, inner_smul_right, hma, mul_one]
  have e3 : ⟪m', x⟫ = s' + t' := by
    rw [hx', inner_add_right, inner_smul_right, inner_smul_right, hma', hmb', mul_one, mul_one]
  have e4 : ⟪m', x⟫ = s + t * ⟪m', b⟫ := by
    rw [hx, inner_add_right, inner_smul_right, inner_smul_right, hma', mul_one]
  have p1 : 0 ≤ t' * (1 - ⟪m, b'⟫) := mul_nonneg ht' (by linarith)
  have p2 : 0 ≤ t * (1 - ⟪m', b⟫) := mul_nonneg ht (by linarith)
  have p3 : t' * (1 - ⟪m, b'⟫) = 0 := by nlinarith
  have ht'0 : t' = 0 := by
    rcases mul_eq_zero.mp p3 with h | h
    · exact h
    · exfalso
      linarith
  exact ⟨s', hs', by rw [hx', ht'0, zero_smul, add_zero]⟩

theorem hull_pre (hsupp : HullSupp Q) : (hullGraph Q).Pre where
  ne_zero a ha := hull_ne_zero hsupp ha
  ray_ne a ha b hb hab c hc := hull_ray_ne hsupp ha hb hab hc
  symm a b h := by
    obtain ⟨ha, hb, hne, m, hma, hmb, hm⟩ := hull_E.mp h
    exact hull_E.mpr ⟨hb, ha, hne.symm, m, hmb, hma, fun c hc h1 h2 => hm c hc h2 h1⟩
  edge_mem a b h := ⟨(hull_E.mp h).1, (hull_E.mp h).2.1, (hull_E.mp h).2.2.1⟩
  edge_indep a b h := hull_indep hsupp h
  node_off_edge a b c h hc hca hcb := hull_node_off hsupp h hc hca hcb
  edges_disjoint a b a' b' h h' h1 h2 h3 h4 := hull_disjoint h h' h1 h2 h3 h4
  edges_common a b b' h h' hbb := hull_common h h' hbb

/-! ## Linear algebra -/

/-- No point of `Q` lies on the segment between two others. -/
theorem hull_not_seg (hsupp : HullSupp Q) {p q r : R3} (hp : p ∈ Q) (hq : q ∈ Q) (hr : r ∈ Q)
    (hpq : p ≠ q) (hpr : p ≠ r) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s + t) :
    (s + t) • p ≠ s • q + t • r := by
  intro h
  obtain ⟨m, hm1, hm2⟩ := hsupp p hp
  have h1 := hm2 q hq hpq.symm
  have h2 := hm2 r hr hpr.symm
  have e := congrArg (fun w => ⟪m, w⟫) h
  simp only [inner_add_right, inner_smul_right, hm1] at e
  rcases hs.lt_or_eq with hs0 | hs0
  · nlinarith [mul_lt_mul_of_pos_left h1 hs0, mul_le_mul_of_nonneg_left h2.le ht]
  · have ht0 : 0 < t := by linarith
    nlinarith [mul_lt_mul_of_pos_left h2 ht0, mul_le_mul_of_nonneg_left h1.le hs]

/-- For distinct points `c, c'` of `Q` other than `a`, the vectors `a - c` and `a - c'` are independent (no three
points of `Q` are collinear). -/
theorem hull_cross_ne (hsupp : HullSupp Q) {a c c' : R3} (ha : a ∈ Q) (hc : c ∈ Q) (hc' : c' ∈ Q)
    (hca : c ≠ a) (hc'a : c' ≠ a) (hcc : c ≠ c') : cross (a - c) (a - c') ≠ 0 := by
  intro h0
  have hi : ¬ Indep2 (a - c) (a - c') := fun hi => cross_ne_zero_of_indep hi h0
  have hac : a - c ≠ 0 := sub_ne_zero.mpr hca.symm
  obtain ⟨k, hk⟩ : ∃ k : ℝ, a - c' = k • (a - c) := ⟨_, smul_of_not_indep hac hi⟩
  have hc'e : c' = (1 - k) • a + k • c := by
    calc c' = a - (a - c') := by abel
      _ = a - k • (a - c) := by rw [hk]
      _ = (1 - k) • a + k • c := by module
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · -- `a` lies between `c'` and `c`
    apply hull_not_seg hsupp ha hc' hc hc'a.symm hca.symm (s := 1) (t := -k) zero_le_one (by linarith)
      (by linarith)
    rw [hc'e]
    module
  · apply hc'a
    rw [hc'e, hk0]
    module
  · rcases lt_trichotomy k 1 with hk1 | hk1 | hk1
    · -- `c'` lies between `a` and `c`
      apply hull_not_seg hsupp hc' ha hc hc'a hcc.symm (s := 1 - k) (t := k) (by linarith) hk0.le
        (by linarith)
      rw [hc'e]
      module
    · apply hcc
      rw [hc'e, hk1]
      module
    · -- `c` lies between `c'` and `a`
      apply hull_not_seg hsupp hc hc' ha hcc hca (s := 1) (t := k - 1) zero_le_one (by linarith)
        (by linarith)
      rw [hc'e]
      module

/-- A vector orthogonal to two vectors `u, v` with `u × v ≠ 0` is a multiple of `u × v`. -/
theorem eq_smul_cross_of_perp {u v z : R3} (hd : cross u v ≠ 0) (hu : ⟪z, u⟫ = 0) (hv : ⟪z, v⟫ = 0) :
    ∃ k : ℝ, z = k • cross u v := by
  have h1 : cross z (cross u v) = 0 := by
    rw [cross_cross, hu, hv, zero_smul, zero_smul, sub_zero]
  have hi : ¬ Indep2 (cross u v) z := fun hi => cross_ne_zero_of_indep hi.symm h1
  exact ⟨_, smul_of_not_indep hd hi⟩

/-! ## Null sets -/

/-- The span of two vectors is a null set. -/
theorem volume_span_pair (p q : R3) : volume (Submodule.span ℝ ({p, q} : Set R3) : Set R3) = 0 := by
  apply Measure.addHaar_submodule
  intro h
  have h1 := finrank_span_finset_le_card (R := ℝ) ({p, q} : Finset R3)
  have h2 : ({p, q} : Finset R3).card ≤ 2 := Finset.card_le_two
  unfold Set.finrank at h1
  rw [Finset.coe_pair, h, finrank_top, finrank_euclideanSpace_fin] at h1
  omega

/-- `x ↦ ⟪x, n⟫` as a linear map. -/
noncomputable def hullInnerL (n : R3) : R3 →ₗ[ℝ] ℝ where
  toFun x := ⟪x, n⟫
  map_add' x y := inner_add_left x y n
  map_smul' k x := by
    simp only [real_inner_smul_left, RingHom.id_apply, smul_eq_mul]

/-- A plane through the origin is a null set. -/
theorem volume_hyperplane {n : R3} (hn : n ≠ 0) : volume {x : R3 | ⟪x, n⟫ = 0} = 0 := by
  have hk : {x : R3 | ⟪x, n⟫ = 0} = (LinearMap.ker (hullInnerL n) : Set R3) := by
    ext x
    simp [hullInnerL]
  rw [hk]
  apply Measure.addHaar_submodule
  intro htop
  have hmem : n ∈ LinearMap.ker (hullInnerL n) := by rw [htop]; trivial
  have h2 : ⟪n, n⟫ = 0 := by simpa [hullInnerL] using hmem
  exact hn (inner_self_eq_zero.mp h2)

/-- The points at which `a` is the unique maximizer of `⟪·, c⟫` over `Q` (the interior of the normal cone). -/
def nint (Q : Finset R3) (a : R3) : Set R3 := {y : R3 | ∀ c ∈ Q, c ≠ a → ⟪y, c⟫ < ⟪y, a⟫}

theorem isOpen_nint (Q : Finset R3) (a : R3) : IsOpen (nint Q a) := by
  have e : nint Q a = ⋂ c ∈ Q.erase a, {y : R3 | ⟪y, c⟫ < ⟪y, a⟫} := by
    ext y
    simp only [nint, mem_ofPred_eq, mem_iInter, Finset.mem_erase]
    constructor
    · intro h c hc
      exact h c hc.2 hc.1
    · intro h c hc hca
      exact h c ⟨hca, hc⟩
  rw [e]
  exact isOpen_biInter_finset fun c _ =>
    isOpen_lt (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)

theorem isClosed_ncone (Q : Finset R3) (a : R3) : IsClosed (ncone Q a) := by
  have e : ncone Q a = ⋂ c ∈ (↑Q : Set R3), {x : R3 | ⟪x, c⟫ ≤ ⟪x, a⟫} := by
    ext x
    simp only [ncone, mem_ofPred_eq, mem_iInter, Finset.mem_coe]
  rw [e]
  exact isClosed_biInter fun c _ =>
    isClosed_le (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)

/-- **Generic points**: a nonempty open set contains a point outside the planes spanned by `x` and the vectors
`(a - c) × (a - c')`, `c, c' ∈ Q`. -/
theorem exists_generic (Q : Finset R3) (a x : R3) {U : Set R3} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, ∀ p ∈ Q ×ˢ Q,
      y ∉ (Submodule.span ℝ ({cross (a - p.1) (a - p.2), x} : Set R3) : Set R3) := by
  by_contra hcon
  push Not at hcon
  have hsub : U ⊆ ⋃ p ∈ (↑(Q ×ˢ Q) : Set (R3 × R3)),
      (Submodule.span ℝ ({cross (a - p.1) (a - p.2), x} : Set R3) : Set R3) := by
    intro y hy
    obtain ⟨p, hp, hyp⟩ := hcon y hy
    exact mem_iUnion₂.mpr ⟨p, Finset.mem_coe.mpr hp, hyp⟩
  have h0 : volume (⋃ p ∈ (↑(Q ×ˢ Q) : Set (R3 × R3)),
      (Submodule.span ℝ ({cross (a - p.1) (a - p.2), x} : Set R3) : Set R3)) = 0 :=
    (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun p _ => volume_span_pair _ _
  exact (hU.measure_pos volume hne).ne' (measure_mono_null hsub h0)

/-! ## The normal cone is cut out by the edges -/

/-- A point satisfying the constraints of the edges at `a` lies in the normal cone at `a`. -/
theorem ncone_sub (hsupp : HullSupp Q) (hcov : HullCov Q) {a : R3} (ha : a ∈ Q) {x : R3}
    (hx : ∀ c, (hullGraph Q).E a c → ⟪x, c⟫ ≤ ⟪x, a⟫) : x ∈ ncone Q a := by
  by_contra hxn
  obtain ⟨c0, hc0, hc0x⟩ : ∃ c ∈ Q, ⟪x, a⟫ < ⟪x, c⟫ := by
    by_contra h
    push Not at h
    exact hxn h
  -- a generic point `y` of the interior of the normal cone
  obtain ⟨ma, hma1, hma2⟩ := hsupp a ha
  have hU : (nint Q a).Nonempty :=
    ⟨ma, show ∀ c ∈ Q, c ≠ a → ⟪ma, c⟫ < ⟪ma, a⟫ from fun c hc hca => by rw [hma1]; exact hma2 c hc hca⟩
  obtain ⟨y, hyU, hyB⟩ := exists_generic Q a x (isOpen_nint Q a) hU
  have hA : ∀ c ∈ Q, c ≠ a → 0 < ⟪y, a⟫ - ⟪y, c⟫ := fun c hc hca => sub_pos.mpr (hyU c hc hca)
  -- the constraints violated by `x`
  obtain ⟨V, hV⟩ : ∃ V : Finset R3, V = Q.filter (fun c => ⟪x, a⟫ < ⟪x, c⟫) := ⟨_, rfl⟩
  have hVne : V.Nonempty := ⟨c0, by rw [hV, Finset.mem_filter]; exact ⟨hc0, hc0x⟩⟩
  have hVQ : ∀ c ∈ V, c ∈ Q ∧ 0 < ⟪x, c⟫ - ⟪x, a⟫ := fun c hc => by
    rw [hV, Finset.mem_filter] at hc
    exact ⟨hc.1, sub_pos.mpr hc.2⟩
  have hVa : ∀ c ∈ V, c ≠ a := fun c hc hca => by
    have h := (hVQ c hc).2
    rw [hca, sub_self] at h
    exact lt_irrefl 0 h
  -- the first constraint crossed by the segment from `y` to `x`
  obtain ⟨cs, hcsV, hmin⟩ := Finset.exists_min_image V
    (fun c => (⟪y, a⟫ - ⟪y, c⟫) / ((⟪y, a⟫ - ⟪y, c⟫) + (⟪x, c⟫ - ⟪x, a⟫))) hVne
  obtain ⟨hcsQ, hBs⟩ := hVQ cs hcsV
  have hcsa := hVa cs hcsV
  have hAs := hA cs hcsQ hcsa
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (⟪y, a⟫ - ⟪y, cs⟫) / ((⟪y, a⟫ - ⟪y, cs⟫) + (⟪x, cs⟫ - ⟪x, a⟫)) :=
    ⟨_, rfl⟩
  have hden : 0 < (⟪y, a⟫ - ⟪y, cs⟫) + (⟪x, cs⟫ - ⟪x, a⟫) := by linarith
  have ht0 : 0 < t := by rw [ht]; exact div_pos hAs hden
  have ht1 : t < 1 := by rw [ht, div_lt_one hden]; linarith
  have h1t : (1 - t) ≠ 0 := (sub_pos.mpr ht1).ne'
  have hts : t * ((⟪y, a⟫ - ⟪y, cs⟫) + (⟪x, cs⟫ - ⟪x, a⟫)) = ⟪y, a⟫ - ⟪y, cs⟫ := by
    rw [ht]; exact div_mul_cancel₀ _ hden.ne'
  -- the exit point `z`
  obtain ⟨z, hzdef⟩ : ∃ z : R3, z = (1 - t) • y + t • x := ⟨_, rfl⟩
  have hz : ∀ w, ⟪z, w⟫ = (1 - t) * ⟪y, w⟫ + t * ⟪x, w⟫ := fun w => by
    rw [hzdef, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hzs : ⟪z, cs⟫ = ⟪z, a⟫ := by rw [hz, hz]; linarith
  -- by genericity, no other constraint is tight at `z`
  have hgen : ∀ c ∈ Q, c ≠ a → c ≠ cs → ⟪z, c⟫ ≠ ⟪z, a⟫ := by
    intro c hc hca hccs hzc
    have e1 : ⟪z, a - c⟫ = 0 := by rw [inner_sub_right, hzc, sub_self]
    have e2 : ⟪z, a - cs⟫ = 0 := by rw [inner_sub_right, hzs, sub_self]
    obtain ⟨k, hk⟩ := eq_smul_cross_of_perp (hull_cross_ne hsupp ha hc hcsQ hca hcsa hccs) e1 e2
    apply hyB (c, cs) (Finset.mem_product.mpr ⟨hc, hcsQ⟩)
    have hmem : (1 - t) • y ∈ Submodule.span ℝ ({cross (a - c) (a - cs), x} : Set R3) := by
      rw [Submodule.mem_span_pair]
      refine ⟨k, -t, ?_⟩
      rw [← hk, hzdef, neg_smul]
      abel
    have := Submodule.smul_mem _ (1 - t)⁻¹ hmem
    rw [inv_smul_smul₀ h1t] at this
    exact this
  -- every other constraint is strict at `z`
  have hzc : ∀ c ∈ Q, c ≠ a → c ≠ cs → ⟪z, c⟫ < ⟪z, a⟫ := by
    intro c hc hca hccs
    refine lt_of_le_of_ne ?_ (hgen c hc hca hccs)
    have hAc := hA c hc hca
    rw [hz, hz]
    by_cases hcV : ⟪x, a⟫ < ⟪x, c⟫
    · have hcV' : c ∈ V := by rw [hV, Finset.mem_filter]; exact ⟨hc, hcV⟩
      have hle : t ≤ (⟪y, a⟫ - ⟪y, c⟫) / ((⟪y, a⟫ - ⟪y, c⟫) + (⟪x, c⟫ - ⟪x, a⟫)) := by
        rw [ht]; exact hmin c hcV'
      rw [le_div_iff₀ (by linarith)] at hle
      linarith
    · push Not at hcV
      nlinarith [mul_pos (sub_pos.mpr ht1) hAc, mul_nonneg ht0.le (sub_nonneg.mpr hcV)]
  -- `z ≠ 0`, by genericity
  have hz0 : z ≠ 0 := by
    intro h0
    apply hyB (a, a) (Finset.mem_product.mpr ⟨ha, ha⟩)
    have hmem : (1 - t) • y ∈ Submodule.span ℝ ({cross (a - a) (a - a), x} : Set R3) := by
      rw [Submodule.mem_span_pair]
      refine ⟨0, -t, ?_⟩
      rw [hzdef] at h0
      rw [zero_smul, zero_add, neg_smul, eq_neg_of_add_eq_zero_left h0]
    have := Submodule.smul_mem _ (1 - t)⁻¹ hmem
    rw [inv_smul_smul₀ h1t] at this
    exact this
  -- the supporting functional of the edge `[a, cs]`
  have hza : 0 < ⟪z, a⟫ := by
    obtain ⟨c, hc, hzc'⟩ := hcov z hz0
    by_cases hca : c = a
    · rw [← hca]; exact hzc'
    by_cases hccs : c = cs
    · rw [← hzs, ← hccs]; exact hzc'
    exact lt_trans hzc' (hzc c hc hca hccs)
  have hE : (hullGraph Q).E a cs := by
    refine hull_E.mpr ⟨ha, hcsQ, hcsa.symm, ⟪z, a⟫⁻¹ • z, ?_, ?_, ?_⟩
    · rw [real_inner_smul_left, inv_mul_cancel₀ hza.ne']
    · rw [real_inner_smul_left, hzs, inv_mul_cancel₀ hza.ne']
    · intro c hc hca hccs
      rw [real_inner_smul_left, ← div_eq_inv_mul, div_lt_one hza]
      exact hzc c hc hca hccs
  have := hx cs hE
  linarith

/-! ## Surroundedness -/

theorem hull_surr (hsupp : HullSupp Q) (hcov : HullCov Q) (a : R3) (ha : a ∈ Q) :
    (∃ b, (hullGraph Q).E a b) ∧
      ∀ b, (hullGraph Q).E a b → ∃ c, (hullGraph Q).E a c ∧ c ≠ b ∧ azim a b c < π := by
  have ha0 := hull_ne_zero hsupp ha
  constructor
  · -- otherwise the normal cone would contain `-a`
    by_contra hno
    push Not at hno
    have hmem : -a ∈ ncone Q a := ncone_sub hsupp hcov ha fun c hc => absurd hc (hno c)
    obtain ⟨c, hc, hpos⟩ := hcov (-a) (neg_ne_zero.mpr ha0)
    have h1 : ⟪-a, c⟫ ≤ ⟪-a, a⟫ := hmem c hc
    have h2 : ⟪-a, a⟫ < 0 := by
      rw [inner_neg_left, neg_lt_zero, real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.mpr ha0) 2
    linarith
  · -- otherwise the normal cone would contain `a × b`
    intro b hab
    by_contra hno
    push Not at hno
    have hi := hull_indep hsupp hab
    have hmem : cross a b ∈ ncone Q a := by
      refine ncone_sub hsupp hcov ha fun c hc => ?_
      rw [real_inner_comm c, real_inner_comm a, inner_cross_left, ← det3_eq_inner_cross]
      by_cases hcb : c = b
      · rw [hcb]; exact (det3_self23 a b).le
      · by_contra hpos
        push Not at hpos
        have := ((azim_pos_lt_pi_iff hi c).2 hpos).2
        linarith [hno c hc hcb]
    obtain ⟨c, hc, hpos⟩ := hcov (cross a b) (cross_ne_zero_of_indep hi)
    have h1 : ⟪cross a b, c⟫ ≤ ⟪cross a b, a⟫ := hmem c hc
    rw [real_inner_comm a, inner_cross_left] at h1
    linarith

/-! ## The main statements -/

/-- `Q` is nonempty (so the hypotheses `Q.Nonempty` below follow from `hcov`). -/
theorem hull_nonempty (hcov : ∀ z : R3, z ≠ 0 → ∃ a ∈ Q, 0 < ⟪z, a⟫) : Q.Nonempty := by
  have hz : (WithLp.toLp 2 ![(1 : ℝ), 0, 0] : R3) ≠ 0 := by
    intro h
    have h1 : (WithLp.toLp 2 ![(1 : ℝ), 0, 0] : R3) 0 = 1 := rfl
    rw [h] at h1
    simp at h1
  obtain ⟨a, ha, -⟩ := hcov _ hz
  exact ⟨a, ha⟩

/-- **The 1-skeleton of the convex hull is admissible.** -/
theorem hull_adm (hsupp : ∀ a ∈ Q, ∃ m : R3, ⟪m, a⟫ = 1 ∧ ∀ c ∈ Q, c ≠ a → ⟪m, c⟫ < 1)
    (hcov : ∀ z : R3, z ≠ 0 → ∃ a ∈ Q, 0 < ⟪z, a⟫) : (hullGraph Q).Adm :=
  ⟨hull_pre hsupp, fun a ha => hull_surr hsupp hcov a ha⟩

/-- **The normal cone at `a` is cut out by the edges at `a`.** -/
theorem ncone_eq (hsupp : ∀ a ∈ Q, ∃ m : R3, ⟪m, a⟫ = 1 ∧ ∀ c ∈ Q, c ≠ a → ⟪m, c⟫ < 1)
    (hcov : ∀ z : R3, z ≠ 0 → ∃ a ∈ Q, 0 < ⟪z, a⟫) :
    ∀ a ∈ Q, ncone Q a = {x | ∀ c, (hullGraph Q).E a c → ⟪x, c⟫ ≤ ⟪x, a⟫} := by
  intro a ha
  ext x
  constructor
  · intro hx
    show ∀ c, (hullGraph Q).E a c → ⟪x, c⟫ ≤ ⟪x, a⟫
    intro c hc
    exact hx c (hull_E.mp hc).2.1
  · intro hx
    exact ncone_sub hsupp hcov ha hx

/-- **Every node of the hull has at least three neighbours.** -/
theorem three_le_deg (hsupp : ∀ a ∈ Q, ∃ m : R3, ⟪m, a⟫ = 1 ∧ ∀ c ∈ Q, c ≠ a → ⟪m, c⟫ < 1)
    (hcov : ∀ z : R3, z ≠ 0 → ∃ a ∈ Q, 0 < ⟪z, a⟫) : ∀ a ∈ Q, 3 ≤ ((hullGraph Q).nbrs a).card := by
  intro a ha
  have hG := hull_adm hsupp hcov
  obtain ⟨b, hab⟩ := (hG.surr a ha).1
  have hc := nxt_mem hG hab
  have hcb : (hullGraph Q).nxt a b ≠ b := (nxt_spec hG hab).2.1
  have hd := nxt_mem hG hc
  have hdc : (hullGraph Q).nxt a ((hullGraph Q).nxt a b) ≠ (hullGraph Q).nxt a b := (nxt_spec hG hc).2.1
  have hdb : (hullGraph Q).nxt a ((hullGraph Q).nxt a b) ≠ b := by
    intro hdb
    have h1 := azim_nxt hG hab
    have h2 := azim_nxt hG hc
    rw [hdb] at h2
    have hsw := azim_swap (hG.pre.edge_indep a b hab) (hG.pre.edge_indep _ _ hc) h1.1.ne'
    linarith [h1.2, h2.2]
  have hmem : ∀ y, (hullGraph Q).E a y → y ∈ (hullGraph Q).nbrs a := fun y hy =>
    (hullGraph Q).mem_nbrs.mpr ⟨(hG.pre.edge_mem a y hy).2.1, hy⟩
  have h3 := Finset.two_lt_card.mpr
    ⟨b, hmem b hab, _, hmem _ hc, _, hmem _ hd, hcb.symm, hdb.symm, hdc.symm⟩
  omega

/-- **Euler's formula**: the degrees of the nodes of the hull add up to at most `6 N - 12`. -/
theorem sum_deg_le (hsupp : ∀ a ∈ Q, ∃ m : R3, ⟪m, a⟫ = 1 ∧ ∀ c ∈ Q, c ≠ a → ⟪m, c⟫ < 1)
    (hcov : ∀ z : R3, z ≠ 0 → ∃ a ∈ Q, 0 < ⟪z, a⟫) (hne : Q.Nonempty) :
    (∑ a ∈ Q, (((hullGraph Q).nbrs a).card : ℝ)) ≤ 6 * Q.card - 12 := by
  have hG := hull_adm hsupp hcov
  have he := euler hG hne
  have hN : ((hullGraph Q).N.card : ℝ) = Q.card := rfl
  have hD : ((hullGraph Q).darts.card : ℝ) = ∑ a ∈ Q, (((hullGraph Q).nbrs a).card : ℝ) := by
    have h := sum_darts_head hG (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h
  have hF : 3 * ((hullGraph Q).faces.card : ℝ) ≤ (hullGraph Q).darts.card := by
    have h := sum_darts hG (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rw [h]
    have h3 : ∀ F ∈ (hullGraph Q).faces, (3 : ℝ) ≤ F.card := by
      intro F hF
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hF
      have hd' := (mem_darts hG.pre).mp hd
      rw [card_orbit hG hd']
      exact_mod_cast three_le_per hG hd'
    calc 3 * ((hullGraph Q).faces.card : ℝ) = ∑ F ∈ (hullGraph Q).faces, (3 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ F ∈ (hullGraph Q).faces, (F.card : ℝ) := Finset.sum_le_sum h3
  linarith

/-- **The solid angles of the normal cones add up to `4π`** (for any nonempty finite set `Q`). -/
theorem sum_solid_ncone (hne : Q.Nonempty) : ∑ a ∈ Q, solid (ncone Q a) = 4 * π := by
  -- the normal cones cover the unit ball
  have hcover : (⋃ a ∈ Q, ncone Q a ∩ Metric.ball (0 : R3) 1) = Metric.ball (0 : R3) 1 := by
    ext p
    simp only [mem_iUnion, mem_inter_iff, exists_prop]
    constructor
    · rintro ⟨a, -, -, hp⟩
      exact hp
    · intro hp
      obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image Q (fun c => ⟪p, c⟫) hne
      exact ⟨a, ha, fun c hc => hmax c hc, hp⟩
  -- and meet in null sets
  have hdisj : Set.Pairwise (↑Q : Set R3)
      (Function.onFun (AEDisjoint volume) fun a => ncone Q a ∩ Metric.ball (0 : R3) 1) := by
    intro a ha c hc hac
    show volume ((ncone Q a ∩ Metric.ball (0 : R3) 1) ∩ (ncone Q c ∩ Metric.ball (0 : R3) 1)) = 0
    apply measure_mono_null (t := {x : R3 | ⟪x, a - c⟫ = 0})
    · rintro x ⟨⟨hxa, -⟩, ⟨hxc, -⟩⟩
      have h1 : ⟪x, c⟫ ≤ ⟪x, a⟫ := hxa c hc
      have h2 : ⟪x, a⟫ ≤ ⟪x, c⟫ := hxc a ha
      show ⟪x, a - c⟫ = 0
      rw [inner_sub_right]
      linarith
    · exact volume_hyperplane (sub_ne_zero.mpr hac)
  have hmeas : ∀ a ∈ Q, NullMeasurableSet (ncone Q a ∩ Metric.ball (0 : R3) 1) volume := fun a _ =>
    ((isClosed_ncone Q a).measurableSet.inter Metric.isOpen_ball.measurableSet).nullMeasurableSet
  have hsum : volume (⋃ a ∈ Q, ncone Q a ∩ Metric.ball (0 : R3) 1) =
      ∑ a ∈ Q, volume (ncone Q a ∩ Metric.ball (0 : R3) 1) :=
    measure_biUnion_finset₀ hdisj hmeas
  have hfin : ∀ a ∈ Q, volume (ncone Q a ∩ Metric.ball (0 : R3) 1) ≠ ⊤ := fun a _ =>
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
  have hBval : (volume (Metric.ball (0 : R3) 1)).toReal = π * 4 / 3 := by
    rw [volume_ball_one, ENNReal.toReal_ofReal (by positivity)]
  have hreal := congrArg ENNReal.toReal hsum
  rw [hcover, ENNReal.toReal_sum hfin, hBval] at hreal
  unfold solid
  rw [← Finset.mul_sum, ← hreal]
  ring

end Kepler

#print axioms Kepler.hull_nonempty
#print axioms Kepler.hull_adm
#print axioms Kepler.ncone_eq
#print axioms Kepler.three_le_deg
#print axioms Kepler.sum_deg_le
#print axioms Kepler.sum_solid_ncone
