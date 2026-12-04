import Kepler.Analytic.Local.SCS
import Kepler.Analytic.Tame.QuadTab

/-!
# Quadrilaterals with diagonals `≥ 3` (Section 7, the system `4I2`): the configurations

The configurations of the system `4I2` (Table `init` of Section 7) are the `4`-periodic sequences `v : ℕ → R3` with
norms and edges in `[2, 2h₀]` and diagonals `≥ 3` that are limits of strictly convex quadrilaterals. Here they form
the set `QK`, defined with the closed conditions `det(v n, v (n+1), v (n+2)) ≥ 0` in place of strict convexity.

* **No straight vertex** (`q4_det_ne`, entry `2485876245a`): for such configurations these determinants never
  vanish. The entry says that the dihedral angle of `{0, p, q, r}` along `0p` is acute when `pq`, `qr` are standard
  edges and `pr ≥ 3` (`q4_acute`; `Δ₄ = 4 ⟨p × q, p × r⟩`). If `det(a, b, c) = 0`, then `b × c` and `b × a` are
  multiples of `n = a × c` (`q4_id1`, `q4_id2`), with the signs given by the acute angles at `c` and `a`; the acute
  angles at `b` (towards the opposite vertex `e`) then force `⟨n, b × e⟩` to be both positive and negative.
* Hence `QK` consists of strictly convex quadrilaterals (`q4_conv`); it is compact (`q4_isCompact`), `τ` attains its
  minimum on it (`q4_exists_min`), and it is invariant under the cyclic shifts (`q4_shift`).
* `q4_split`: `τ` of a convex quadrilateral is the sum of `τ_tri` of the two triangles cut off by the diagonal
  `v 0 v 2`, written with the apexes `v 1`, `v 3` first.
-/

namespace Kepler

open Set Filter Topology
open scoped Real RealInnerProductSpace

/-! ## No straight vertex -/

/-- If `det(a, b, c) = 0`, then `|n|² (b × c) = ⟨b × c, n⟩ n` for `n = a × c`; dotted with `b × e`. -/
theorem q4_id1 (a b c e : R3) :
    (‖a‖ ^ 2 * ‖c‖ ^ 2 - ⟪a, c⟫ ^ 2) * (‖b‖ ^ 2 * ⟪c, e⟫ - ⟪b, c⟫ * ⟪b, e⟫) -
      (‖c‖ ^ 2 * ⟪b, a⟫ - ⟪c, b⟫ * ⟪c, a⟫) * (⟪a, b⟫ * ⟪c, e⟫ - ⟪a, e⟫ * ⟪c, b⟫) =
    -det3 a b c * ⟪cross (cross a c) c, cross b e⟫ := by
  simp only [inner_eq, norm_sq_eq, det3, cross_apply0, cross_apply1, cross_apply2]
  ring

/-- If `det(a, b, c) = 0`, then `|n|² (b × a) = ⟨b × a, n⟩ n` for `n = a × c`; dotted with `b × e`. -/
theorem q4_id2 (a b c e : R3) :
    (‖a‖ ^ 2 * ‖c‖ ^ 2 - ⟪a, c⟫ ^ 2) * (‖b‖ ^ 2 * ⟪a, e⟫ - ⟪b, a⟫ * ⟪b, e⟫) +
      (‖a‖ ^ 2 * ⟪b, c⟫ - ⟪a, b⟫ * ⟪a, c⟫) * (⟪a, b⟫ * ⟪c, e⟫ - ⟪a, e⟫ * ⟪c, b⟫) =
    -det3 a b c * ⟪cross (cross a c) a, cross b e⟫ := by
  simp only [inner_eq, norm_sq_eq, det3, cross_apply0, cross_apply1, cross_apply2]
  ring

theorem q4_cross_inner (a b c : R3) : ‖a‖ ^ 2 * ⟪b, c⟫ - ⟪a, b⟫ * ⟪a, c⟫ = ⟪cross a b, cross a c⟫ := by
  simp only [inner_eq, norm_sq_eq, cross_apply0, cross_apply1, cross_apply2]
  ring

/-- **Entry `2485876245a`**: at a vertex `p` of a quadrilateral with the standard edges `pq`, `qr` and the diagonal
`pr ≥ 3` (norms in `[2, 2h₀]`), the dihedral angle of `{0, p, q, r}` along `0p` is acute. -/
theorem q4_acute (h036 : Ineq.Entry0036) {p q r : R3} (hp : 2 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * h0)
    (hq : 2 ≤ ‖q‖ ∧ ‖q‖ ≤ 2 * h0) (hr : 2 ≤ ‖r‖ ∧ ‖r‖ ≤ 2 * h0)
    (hpq : 2 ≤ dist p q ∧ dist p q ≤ 2 * h0) (hqr : 2 ≤ dist q r ∧ dist q r ≤ 2 * h0) (hpr : 3 ≤ dist p r) :
    0 < ‖p‖ ^ 2 * ⟪q, r⟫ - ⟪p, q⟫ * ⟪p, r⟫ := by
  have hh0 : h0 = 1.26 := rfl
  have e5 : ‖r - p‖ = dist p r := by rw [dist_comm, dist_eq_norm]
  have hle : dist p r ≤ ‖p‖ + ‖r‖ := by rw [dist_eq_norm]; exact norm_sub_le p r
  have b5 : 3 * 3 ≤ ‖r - p‖ ^ 2 ∧ ‖r - p‖ ^ 2 ≤ 2 * 2.52 * 2 * 2.52 := by
    rw [e5]
    constructor <;> nlinarith [dist_nonneg (x := p) (y := r)]
  have h := h036 (‖p‖ ^ 2) (‖q‖ ^ 2) (‖r‖ ^ 2) (‖r - q‖ ^ 2) (‖r - p‖ ^ 2) (‖q - p‖ ^ 2)
    (norm_sq_box hp.1 hp.2) (norm_sq_box hq.1 hq.2) (norm_sq_box hr.1 hr.2) (sq_box hqr.1 hqr.2) b5
    (sq_box hpq.1 hpq.2)
  have e4 := delta4_eq p q r
  simp only [SX.delta4, sx] at e4
  linarith

/-- **No straight vertex**: in a quadrilateral `a, b, c, e` with norms and edges in `[2, 2h₀]` and diagonals `≥ 3`,
the vertex `b` is not in the plane of `0, a, c`. -/
theorem q4_det_ne (h036 : Ineq.Entry0036) {a b c e : R3}
    (n1 : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 2 * h0) (n2 : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 2 * h0) (n3 : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 2 * h0)
    (n4 : 2 ≤ ‖e‖ ∧ ‖e‖ ≤ 2 * h0)
    (eab : 2 ≤ dist a b ∧ dist a b ≤ 2 * h0) (ebc : 2 ≤ dist b c ∧ dist b c ≤ 2 * h0)
    (ece : 2 ≤ dist c e ∧ dist c e ≤ 2 * h0) (eea : 2 ≤ dist e a ∧ dist e a ≤ 2 * h0)
    (dac : 3 ≤ dist a c) (dbe : 3 ≤ dist b e) : det3 a b c ≠ 0 := by
  intro hD
  have sw : ∀ {p q : R3}, 2 ≤ dist p q ∧ dist p q ≤ 2 * h0 → 2 ≤ dist q p ∧ dist q p ≤ 2 * h0 := by
    intro p q h
    rw [dist_comm]
    exact h
  have P1 := q4_acute h036 n2 n3 n4 ebc ece dbe
  have P2 := q4_acute h036 n2 n1 n4 (sw eab) (sw eea) dbe
  have P3 := q4_acute h036 n1 n2 n3 eab ebc dac
  have P4 := q4_acute h036 n3 n2 n1 (sw ebc) (sw eab) (by rw [dist_comm]; exact dac)
  have hcr : cross a c ≠ 0 := by
    intro h0
    rw [q4_cross_inner, h0, inner_zero_right] at P3
    exact lt_irrefl 0 P3
  have hN : 0 < ‖a‖ ^ 2 * ‖c‖ ^ 2 - ⟪a, c⟫ ^ 2 := by
    rw [← norm_cross_sq]
    have := norm_pos_iff.mpr hcr
    positivity
  have i1 := q4_id1 a b c e
  have i2 := q4_id2 a b c e
  rw [hD, neg_zero, zero_mul] at i1 i2
  have hY : 0 < ⟪a, b⟫ * ⟪c, e⟫ - ⟪a, e⟫ * ⟪c, b⟫ := by
    by_contra hY
    push Not at hY
    nlinarith [mul_pos hN P1, mul_nonpos_of_nonneg_of_nonpos P4.le hY]
  nlinarith [mul_pos hN P2, mul_pos P3 hY]

/-! ## The configurations -/

/-- **The configurations of `4I2`**: `4`-periodic sequences with norms and edges in `[2, 2h₀]`, diagonals `≥ 3`
and `det(v n, v (n+1), v (n+2)) ≥ 0`. -/
def QK : Set (ℕ → R3) :=
  {v | (∀ n, v (n + 4) = v n) ∧ (∀ n, 2 ≤ ‖v n‖ ∧ ‖v n‖ ≤ 2 * h0) ∧
    (∀ n, 2 ≤ dist (v n) (v (n + 1)) ∧ dist (v n) (v (n + 1)) ≤ 2 * h0) ∧
    (∀ n, 3 ≤ dist (v n) (v (n + 2))) ∧ (∀ n, 0 ≤ det3 (v n) (v (n + 1)) (v (n + 2)))}

/-- **The configurations of `QK` are strictly convex quadrilaterals.** -/
theorem q4_conv (h036 : Ineq.Entry0036) {v : ℕ → R3} (hv : v ∈ QK) : ConvPoly v 4 := by
  obtain ⟨hp, hn, he, hd, hdet⟩ := hv
  have pos : ∀ n, 0 < det3 (v n) (v (n + 1)) (v (n + 2)) := by
    intro n
    refine lt_of_le_of_ne (hdet n) (Ne.symm ?_)
    have e1 : dist (v (n + 1)) (v (n + 2)) = dist (v (n + 1)) (v (n + 1 + 1)) := rfl
    have e2 : dist (v (n + 2)) (v (n + 3)) = dist (v (n + 2)) (v (n + 2 + 1)) := rfl
    have e3 : dist (v (n + 3)) (v n) = dist (v (n + 3)) (v (n + 3 + 1)) := by
      rw [show n + 3 + 1 = n + 4 by ring, hp]
    have e4 : dist (v (n + 1)) (v (n + 3)) = dist (v (n + 1)) (v (n + 1 + 2)) := rfl
    exact q4_det_ne h036 (hn n) (hn (n + 1)) (hn (n + 2)) (hn (n + 3)) (he n) (by rw [e1]; exact he (n + 1))
      (by rw [e2]; exact he (n + 2)) (by rw [e3]; exact he (n + 3)) (hd n) (by rw [e4]; exact hd (n + 1))
  refine ⟨by norm_num, hp, fun j l hl1 hl2 => ?_⟩
  have hl3 : l ≤ 3 := by omega
  interval_cases l
  · exact pos j
  · have h := pos (j + 3)
    rw [show j + 3 + 1 = j + 4 by ring, show j + 3 + 2 = j + 1 + 4 by ring, hp, hp] at h
    rw [det3_cyc]
    exact h

theorem q4_isClosed : IsClosed QK := by
  have e : QK = ((((⋂ n, {v : ℕ → R3 | v (n + 4) = v n}) ∩
      (⋂ n, {v : ℕ → R3 | 2 ≤ ‖v n‖ ∧ ‖v n‖ ≤ 2 * h0})) ∩
      (⋂ n, {v : ℕ → R3 | 2 ≤ dist (v n) (v (n + 1)) ∧ dist (v n) (v (n + 1)) ≤ 2 * h0})) ∩
      (⋂ n, {v : ℕ → R3 | 3 ≤ dist (v n) (v (n + 2))})) ∩
      (⋂ n, {v : ℕ → R3 | 0 ≤ det3 (v n) (v (n + 1)) (v (n + 2))}) := by
    ext v
    simp only [QK, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    tauto
  have hdc : Continuous (fun p : R3 × R3 × R3 => det3 p.1 p.2.1 p.2.2) := by
    unfold det3
    fun_prop
  rw [e]
  refine (((IsClosed.inter ?_ ?_).inter ?_).inter ?_).inter ?_
  · exact isClosed_iInter fun n => isClosed_eq (continuous_apply _) (continuous_apply _)
  · exact isClosed_iInter fun n => (isClosed_le continuous_const (continuous_norm.comp (continuous_apply n))).inter
      (isClosed_le (continuous_norm.comp (continuous_apply n)) continuous_const)
  · exact isClosed_iInter fun n =>
      (isClosed_le continuous_const ((continuous_apply n).dist (continuous_apply (n + 1)))).inter
      (isClosed_le ((continuous_apply n).dist (continuous_apply (n + 1))) continuous_const)
  · exact isClosed_iInter fun n => isClosed_le continuous_const ((continuous_apply n).dist (continuous_apply (n + 2)))
  · refine isClosed_iInter fun n => isClosed_le continuous_const ?_
    exact hdc.comp (f := fun w : ℕ → R3 => (w n, w (n + 1), w (n + 2)))
      ((continuous_apply n).prodMk ((continuous_apply (n + 1)).prodMk (continuous_apply (n + 2))))

/-- **`QK` is compact.** -/
theorem q4_isCompact : IsCompact QK := by
  have hK : IsCompact (Set.pi univ fun _ : ℕ => Metric.closedBall (0 : R3) (2 * h0)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  apply hK.of_isClosed_subset q4_isClosed
  intro v hv i _
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact (hv.2.1 i).2

/-- **`τ` attains its minimum on `QK`.** -/
theorem q4_exists_min (h036 : Ineq.Entry0036) (hne : QK.Nonempty) :
    ∃ v ∈ QK, ∀ w ∈ QK, tauP v 4 ≤ tauP w 4 := by
  have hcont : ContinuousOn (fun w => tauD w 4) QK := by
    intro v hv
    apply ContinuousAt.continuousWithinAt
    have hc := q4_conv h036 hv
    exact continuousAt_tauD fun i _ => ⟨hc.indep_succ (i + 1), (hc.indep_succ i).symm⟩
  obtain ⟨v, hv, hmin⟩ := q4_isCompact.exists_isMinOn hne hcont
  refine ⟨v, hv, fun w hw => ?_⟩
  have h : tauD v 4 ≤ tauD w 4 := hmin hw
  rwa [tauD_eq_tauP (q4_conv h036 hv), tauD_eq_tauP (q4_conv h036 hw)] at h

/-- `QK` is invariant under the cyclic shifts. -/
theorem q4_shift {v : ℕ → R3} (hv : v ∈ QK) (m : ℕ) : (fun n => v (n + m)) ∈ QK := by
  obtain ⟨hp, hn, he, hd, hdet⟩ := hv
  refine ⟨fun n => ?_, fun n => hn _, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · show v (n + 4 + m) = v (n + m)
    rw [show n + 4 + m = n + m + 4 by ring, hp]
  · show 2 ≤ dist (v (n + m)) (v (n + 1 + m)) ∧ dist (v (n + m)) (v (n + 1 + m)) ≤ 2 * h0
    rw [show n + 1 + m = n + m + 1 by ring]
    exact he _
  · show 3 ≤ dist (v (n + m)) (v (n + 2 + m))
    rw [show n + 2 + m = n + m + 2 by ring]
    exact hd _
  · show 0 ≤ det3 (v (n + m)) (v (n + 1 + m)) (v (n + 2 + m))
    rw [show n + 1 + m = n + m + 1 by ring, show n + 2 + m = n + m + 2 by ring]
    exact hdet _

/-- The quadrilaterals of Theorem `main-local` (5) lie in `QK`. -/
theorem q4_mem_of_lfan {x : ℕ → R3} (hL : LFan x 4) (hE : EdgesStd x) (hD : DiagGe x 4 3) : x ∈ QK :=
  ⟨hL.conv.per, fun n => ⟨hL.norm_ge n, hL.norm_le n⟩, fun n => ⟨lfan_sep_mod hL (by omega), hE n⟩,
    fun n => lfan_diag2 hL hD n, fun n => (hL.conv.convex n 2 le_rfl (by norm_num)).le⟩

/-- A periodic sequence is in `QK` if the conditions hold at `0, 1, 2, 3`. -/
theorem q4_mem_of {w : ℕ → R3} (hp : ∀ n, w (n + 4) = w n)
    (c0 : (2 ≤ ‖w 0‖ ∧ ‖w 0‖ ≤ 2 * h0) ∧ (2 ≤ dist (w 0) (w 1) ∧ dist (w 0) (w 1) ≤ 2 * h0) ∧
      3 ≤ dist (w 0) (w 2) ∧ 0 ≤ det3 (w 0) (w 1) (w 2))
    (c1 : (2 ≤ ‖w 1‖ ∧ ‖w 1‖ ≤ 2 * h0) ∧ (2 ≤ dist (w 1) (w 2) ∧ dist (w 1) (w 2) ≤ 2 * h0) ∧
      3 ≤ dist (w 1) (w 3) ∧ 0 ≤ det3 (w 1) (w 2) (w 3))
    (c2 : (2 ≤ ‖w 2‖ ∧ ‖w 2‖ ≤ 2 * h0) ∧ (2 ≤ dist (w 2) (w 3) ∧ dist (w 2) (w 3) ≤ 2 * h0) ∧
      3 ≤ dist (w 2) (w 4) ∧ 0 ≤ det3 (w 2) (w 3) (w 4))
    (c3 : (2 ≤ ‖w 3‖ ∧ ‖w 3‖ ≤ 2 * h0) ∧ (2 ≤ dist (w 3) (w 4) ∧ dist (w 3) (w 4) ≤ 2 * h0) ∧
      3 ≤ dist (w 3) (w 5) ∧ 0 ≤ det3 (w 3) (w 4) (w 5)) : w ∈ QK := by
  have hq : ∀ m q, w (m + 4 * q) = w m := by
    intro m q
    induction q with
    | zero => simp
    | succ q ih => rw [show m + 4 * (q + 1) = (m + 4 * q) + 4 by ring, hp, ih]
  have hm : ∀ n j, w (n + j) = w (n % 4 + j) := by
    intro n j
    rw [← hq (n % 4 + j) (n / 4)]
    congr 1
    omega
  have h : ∀ n < 4, (2 ≤ ‖w n‖ ∧ ‖w n‖ ≤ 2 * h0) ∧
      (2 ≤ dist (w n) (w (n + 1)) ∧ dist (w n) (w (n + 1)) ≤ 2 * h0) ∧
      3 ≤ dist (w n) (w (n + 2)) ∧ 0 ≤ det3 (w n) (w (n + 1)) (w (n + 2)) := by
    intro n hn
    interval_cases n
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  have hm0 : ∀ n, w n = w (n % 4) := fun n => by simpa using hm n 0
  have h4 : ∀ n, n % 4 < 4 := fun n => Nat.mod_lt _ (by norm_num)
  refine ⟨hp, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · rw [hm0 n]
    exact (h _ (h4 n)).1
  · rw [hm0 n, hm n 1]
    exact (h _ (h4 n)).2.1
  · rw [hm0 n, hm n 2]
    exact (h _ (h4 n)).2.2.1
  · rw [hm0 n, hm n 1, hm n 2]
    exact (h _ (h4 n)).2.2.2

/-! ## `τ` of a quadrilateral -/

/-- **`τ` of a convex quadrilateral** is the sum of `τ_tri` of the triangles `v 1, v 0, v 2` and `v 3, v 0, v 2`. -/
theorem q4_split {v : ℕ → R3} (hw : ConvPoly v 4) :
    tauP v 4 = tauTri (sx (v 1) (v 0) (v 2)) + tauTri (sx (v 3) (v 0) (v 2)) := by
  have hsplit := tauP_split hw (m := 2) le_rfl le_rfl
  norm_num at hsplit
  have hA := hw.sub (a := 0) (b := 2) (by norm_num) (by norm_num)
  have hB := hw.sub (a := 2) (b := 4) (by norm_num) (by norm_num)
  have tA := ConvPoly.tri_tau_eq hA 0
  have tB := ConvPoly.tri_tau_eq hB 0
  have a0 : subP v 0 2 0 = v 0 := by rw [subP_of_le (by norm_num)]
  have a1 : subP v 0 2 (0 + 1) = v 1 := by rw [subP_of_le (by norm_num)]
  have a2 : subP v 0 2 (0 + 2) = v 2 := by rw [subP_of_le (by norm_num)]
  have b0 : subP v 2 4 0 = v 2 := by rw [subP_of_le (by norm_num)]
  have b1 : subP v 2 4 (0 + 1) = v 3 := by rw [subP_of_le (by norm_num)]
  have b2 : subP v 2 4 (0 + 2) = v 0 := by rw [subP_of_le (by norm_num)]; exact hw.x_k
  rw [a0, a1, a2, tauTri_swap] at tA
  rw [b0, b1, b2] at tB
  rw [hsplit, tA, tB]

/-- The cyclic symmetry of `τ_tri` of a simplex. -/
theorem q4_tauTri_cyc (a b c : R3) : tauTri (sx a b c) = tauTri (sx b c a) := by
  rw [sx_cyc a b c]
  simp only [tauTri, Ineq.rhazimatn_x, Ineq.rhazim2atn_x, Ineq.rhazim3atn_x]
  ring

end Kepler

#print axioms Kepler.q4_det_ne
#print axioms Kepler.q4_conv
#print axioms Kepler.q4_exists_min
#print axioms Kepler.q4_split
