import Kepler.Analytic.Local.TriTau
import Kepler.Analytic.Geom.Slice

/-!
# Stable constraint systems (Section 7): the sets `𝔹_s` and the existence of minimizers

Configurations are sequences `v : ℕ → R3` (with the product topology); a polygon with `k` vertices is a
`k`-periodic sequence.

* `tauD v k`: `τ` with the dihedral angles `dihV` in place of `azim`. It agrees with `tauP` on strictly convex
  polygons (`tauD_eq_tauP`) and is continuous at every configuration whose consecutive vertices are independent
  (`continuousAt_tauD`).
* `SC k`: the strictly convex polygons (`ConvPoly`). For a constraint system `s`, `𝔹_s` (`SCS.B`) is the set of
  configurations that satisfy the constraints and lie in the closure of `SC k`: the limits of nonreflexive local
  fans with all angles `< π` (the nonreflexive local fans of the text that occur as limits). It is compact
  (`SCS.isCompact_B`), and `τ*` attains its minimum on it (`SCS.exists_min`).
* Inequalities between continuous functions pass from `SC k` to its closure (`closure_le`); this is how the
  identities for convex polygons (slicing, angle sums) are used at the minimizers.
-/

namespace Kepler

open Set Filter Topology
open scoped Real RealInnerProductSpace

/-! ## `τ` with dihedral angles -/

/-- `τ` of a polygon, with the dihedral angles. -/
noncomputable def tauD (v : ℕ → R3) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, rho ‖v (i + 1)‖ * dihV (v (i + 1)) (v (i + 2)) (v i) - (π + Ineq.sol0) * (k - 2)

theorem tauD_eq_tauP {v : ℕ → R3} {k : ℕ} (hw : ConvPoly v k) : tauD v k = tauP v k := by
  unfold tauD tauP
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [azim_eq_dihV (hw.indep_succ (i + 1)) (hw.corner_det i)]

/-- `dihV` is continuous where it is defined. -/
theorem continuousAt_dihV {a b c : R3} (hb : Indep2 a b) (hc : Indep2 a c) :
    ContinuousAt (fun p : R3 × R3 × R3 => dihV p.1 p.2.1 p.2.2) (a, b, c) := by
  have ha : a ≠ 0 := hb.ne_zero
  have hpa : ‖a‖ ^ 2 ≠ 0 := by positivity
  have hperp : ∀ (f g : R3 × R3 × R3 → R3), ContinuousAt f (a, b, c) → ContinuousAt g (a, b, c) →
      f (a, b, c) = a → ContinuousAt (fun p => perpTo (f p) (g p)) (a, b, c) := by
    intro f g hf hg hfa
    unfold perpTo
    have hc : ContinuousAt (fun p => ⟪f p, g p⟫ / ‖f p‖ ^ 2) (a, b, c) :=
      (hf.inner hg).div ((continuous_norm.continuousAt.comp hf).pow 2) (by simp only [Function.comp, hfa]; exact hpa)
    exact hg.sub (hc.smul hf)
  have h1 := hperp (fun p => p.1) (fun p => p.2.1) continuousAt_fst
    (continuousAt_fst.comp continuousAt_snd) rfl
  have h2 := hperp (fun p => p.1) (fun p => p.2.2) continuousAt_fst
    (continuousAt_snd.comp continuousAt_snd) rfl
  have := (InnerProductGeometry.continuousAt_angle (x := (perpTo a b, perpTo a c)) (perpTo_ne_zero hb)
    (perpTo_ne_zero hc)).comp (f := fun p : R3 × R3 × R3 => (perpTo p.1 p.2.1, perpTo p.1 p.2.2))
    (h1.prodMk h2)
  exact this

/-- **`tauD` is continuous** at a configuration whose consecutive vertices (and the vertices before them) are
independent. -/
theorem continuousAt_tauD {v : ℕ → R3} {k : ℕ}
    (hv : ∀ i < k, Indep2 (v (i + 1)) (v (i + 2)) ∧ Indep2 (v (i + 1)) (v i)) :
    ContinuousAt (fun w : ℕ → R3 => tauD w k) v := by
  unfold tauD
  apply ContinuousAt.sub _ continuousAt_const
  refine tendsto_finsetSum _ fun i hi => ?_
  have hik := Finset.mem_range.mp hi
  apply ContinuousAt.mul
  · have hrho : Continuous rho := by unfold rho; fun_prop
    exact hrho.continuousAt.comp ((continuous_norm.comp (continuous_apply (i + 1))).continuousAt)
  · have hc := continuousAt_dihV (hv i hik).1 (hv i hik).2
    have hmap : ContinuousAt (fun w : ℕ → R3 => (w (i + 1), w (i + 2), w i)) v :=
      ((continuous_apply (i + 1)).prodMk ((continuous_apply (i + 2)).prodMk (continuous_apply i))).continuousAt
    exact hc.comp (f := fun w : ℕ → R3 => (w (i + 1), w (i + 2), w i)) hmap

/-! ## Constraint systems and the sets `𝔹_s` -/

/-- The strictly convex polygons with `k` vertices. -/
def SC (k : ℕ) : Set (ℕ → R3) := {v | ConvPoly v k}

/-- A (basic) stable constraint system: the number of vertices, the bounds `a_ij ≤ |v_i - v_j| ≤ b_ij`, the
constant `d`, the edges `{i, i+1}` in `J` (by `i < k`), and whether it is an ear. -/
structure SCS where
  k : ℕ
  lo : ℕ → ℕ → ℝ
  hi : ℕ → ℕ → ℝ
  d : ℝ
  J : Finset ℕ
  ear : Bool

namespace SCS

variable (s : SCS)

/-- The constraints: norms in `[2, 2h0]`, and the bounds on the distances of the vertices `i ≠ j < k`. -/
def Cons (v : ℕ → R3) : Prop :=
  (∀ i, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2 * h0) ∧
    ∀ i j, i < s.k → j < s.k → i ≠ j → s.lo i j ≤ dist (v i) (v j) ∧ dist (v i) (v j) ≤ s.hi i j

/-- **The set `𝔹_s`.** -/
def B : Set (ℕ → R3) := {v | s.Cons v} ∩ closure (SC s.k)

/-- `d(s, v)`. -/
noncomputable def dsv (v : ℕ → R3) : ℝ :=
  s.d + 0.1 * (if s.ear then 1 else -1) * ∑ i ∈ s.J, (3.01 - dist (v i) (v (i + 1)))

/-- `τ*(s, v)`. -/
noncomputable def tauStar (v : ℕ → R3) : ℝ := tauD v s.k - s.dsv v

theorem isClosed_cons : IsClosed {v : ℕ → R3 | s.Cons v} := by
  have e : {v : ℕ → R3 | s.Cons v} = (⋂ i, {v : ℕ → R3 | 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2 * h0}) ∩
      ⋂ i, ⋂ j, ⋂ (_ : i < s.k), ⋂ (_ : j < s.k), ⋂ (_ : i ≠ j),
        {v : ℕ → R3 | s.lo i j ≤ dist (v i) (v j) ∧ dist (v i) (v j) ≤ s.hi i j} := by
    ext v; simp [Cons]
  rw [e]
  apply IsClosed.inter
  · exact isClosed_iInter fun i => (isClosed_le continuous_const
      (continuous_norm.comp (continuous_apply i))).inter
      (isClosed_le (continuous_norm.comp (continuous_apply i)) continuous_const)
  · refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => ?_
    exact (isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j))).inter
      (isClosed_le ((continuous_apply i).dist (continuous_apply j)) continuous_const)

theorem isClosed_B : IsClosed s.B := s.isClosed_cons.inter isClosed_closure

/-- **`𝔹_s` is compact.** -/
theorem isCompact_B : IsCompact s.B := by
  have hK : IsCompact (Set.pi univ fun _ : ℕ => Metric.closedBall (0 : R3) (2 * h0)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  apply hK.of_isClosed_subset s.isClosed_B
  intro v hv i _
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact (hv.1.1 i).2

/-- Two points of `𝔹` at distance in `[2, 4)` are independent. -/
theorem indep_of_dist {a b : R3} (ha1 : 2 ≤ ‖a‖) (ha2 : ‖a‖ ≤ 2 * h0) (hb1 : 2 ≤ ‖b‖) (hb2 : ‖b‖ ≤ 2 * h0)
    (h1 : 2 ≤ dist a b) (h2 : dist a b < 4) : Indep2 a b := by
  have hh0 : h0 = 1.26 := rfl
  unfold Indep2
  intro h
  have hsq : ⟪a, b⟫ ^ 2 = (‖a‖ * ‖b‖) ^ 2 := by linear_combination -h
  have hd : dist a b ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, b⟫ + ‖b‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have hdn := dist_nonneg (x := a) (y := b)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with e | e
  · -- `|a - b| = ||a| - |b|| ≤ 0.52`
    have : dist a b ^ 2 = (‖a‖ - ‖b‖) ^ 2 := by rw [hd, e]; ring
    nlinarith
  · -- `|a - b| = |a| + |b| ≥ 4`
    have : dist a b ^ 2 = (‖a‖ + ‖b‖) ^ 2 := by rw [hd, e]; ring
    nlinarith

/-- The hypothesis of continuity on `𝔹_s`: the lower bounds are at least `2` and the edges are shorter than `4`. -/
def EdgesLt4 : Prop := (∀ i j, 2 ≤ s.lo i j) ∧ ∀ i < s.k, s.hi i ((i + 1) % s.k) < 4

theorem per_of_B {v : ℕ → R3} (hv : v ∈ s.B) (n : ℕ) : v (n + s.k) = v n := by
  have hc : IsClosed {w : ℕ → R3 | w (n + s.k) = w n} := isClosed_eq (continuous_apply _) (continuous_apply _)
  exact (hc.closure_subset_iff.mpr fun w hw => hw.per n) hv.2

theorem mod_of_B {v : ℕ → R3} (hv : v ∈ s.B) (n : ℕ) : v n = v (n % s.k) := by
  conv_lhs => rw [← Nat.mod_add_div n s.k]
  induction n / s.k with
  | zero => simp
  | succ q ih => rw [show n % s.k + s.k * (q + 1) = (n % s.k + s.k * q) + s.k by ring, s.per_of_B hv, ih]

theorem indep_of_B (hs : s.EdgesLt4) (h3 : 3 ≤ s.k) {v : ℕ → R3} (hv : v ∈ s.B) :
    ∀ i < s.k, Indep2 (v (i + 1)) (v (i + 2)) ∧ Indep2 (v (i + 1)) (v i) := by
  have hk : 0 < s.k := by omega
  have edge : ∀ j, Indep2 (v j) (v (j + 1)) := by
    intro j
    rw [s.mod_of_B hv j, s.mod_of_B hv (j + 1)]
    have hj := Nat.mod_lt j hk
    have hj1 := Nat.mod_lt (j + 1) hk
    have e1 : (j + 1) % s.k = (j % s.k + 1) % s.k := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < s.k by omega)]
    have hne : j % s.k ≠ (j + 1) % s.k := by
      rw [e1]
      intro h
      rcases Nat.lt_or_ge (j % s.k + 1) s.k with h' | h'
      · rw [Nat.mod_eq_of_lt h'] at h; omega
      · rw [show j % s.k + 1 = s.k by omega, Nat.mod_self] at h; omega
    obtain ⟨n1, n2⟩ := hv.1.1 (j % s.k)
    obtain ⟨m1, m2⟩ := hv.1.1 ((j + 1) % s.k)
    obtain ⟨d1, d2⟩ := hv.1.2 _ _ hj hj1 hne
    have hlt : dist (v (j % s.k)) (v ((j + 1) % s.k)) < 4 := lt_of_le_of_lt d2 (by rw [e1]; exact hs.2 _ hj)
    exact indep_of_dist n1 n2 m1 m2 (le_trans (hs.1 _ _) d1) hlt
  intro i _
  exact ⟨edge (i + 1), (edge i).symm⟩

/-- **`τ*` attains its minimum on `𝔹_s`.** -/
theorem exists_min (hs : s.EdgesLt4) (h3 : 3 ≤ s.k) (hne : s.B.Nonempty) :
    ∃ v ∈ s.B, ∀ w ∈ s.B, s.tauStar v ≤ s.tauStar w := by
  have hcont : ContinuousOn s.tauStar s.B := by
    intro v hv
    apply ContinuousAt.continuousWithinAt
    unfold tauStar dsv
    apply (continuousAt_tauD (s.indep_of_B hs h3 hv)).sub
    apply continuousAt_const.add
    apply continuousAt_const.mul
    refine tendsto_finsetSum _ fun i _ => ?_
    exact continuousAt_const.sub ((continuous_apply i).dist (continuous_apply (i + 1))).continuousAt
  obtain ⟨v, hv, hmin⟩ := s.isCompact_B.exists_isMinOn hne hcont
  exact ⟨v, hv, fun w hw => hmin hw⟩

end SCS

/-! ## From the strictly convex polygons to the closure -/

/-- **An inequality between continuous functions passes to the closure.** -/
theorem closure_le {S : Set (ℕ → R3)} {f g : (ℕ → R3) → ℝ} {v : ℕ → R3} (hv : v ∈ closure S)
    (hf : ContinuousAt f v) (hg : ContinuousAt g v)
    (h : ∀ᶠ w in 𝓝 v, w ∈ S → f w ≤ g w) : f v ≤ g v := by
  have hfg : ContinuousAt (fun w => g w - f w) v := hg.sub hf
  by_contra hlt
  push Not at hlt
  have hneg : ∀ᶠ w in 𝓝 v, g w - f w < 0 := hfg.eventually (gt_mem_nhds (by linarith))
  obtain ⟨w, ⟨hw1, hw2⟩, hwS⟩ := mem_closure_iff_nhds.mp hv _ (hneg.and h)
  linarith [hw2 hwS]

end Kepler

#print axioms Kepler.SCS.isCompact_B
#print axioms Kepler.continuousAt_tauD
#print axioms Kepler.closure_le
