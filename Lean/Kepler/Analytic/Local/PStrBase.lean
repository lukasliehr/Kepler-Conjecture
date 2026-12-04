import Kepler.Analytic.Local.M78Cop
import Kepler.Analytic.Local.PolyStr
import Kepler.Analytic.Constants

/-!
# Straight vertices of polygon systems (Section 7): tools for `P5str`, `P6str`

For `v ∈ PG k lo hi dl` (`k ≥ 4`, `Local/PolyGen.lean`) with the edges in `[2, 3.01]` (`2 ≤ lo n`, `hi n ≤ 3.01`),
no two consecutive nonstandard edges (`hi n ≤ 2h₀ ∨ hi (n+1) ≤ 2h₀`) and the diagonals `≥ 3.01` (`3.01 ≤ dl`):

* `ps_corner`: a vanishing determinant `det(v n, v (n+1), v (n+l))` gives a vanishing corner determinant
  `det(v s, v (s+1), v (s+2))`: if `l ≥ 3` then `v (n+l) = a v n + b v (n+1)`; `a, b ≥ 0` is impossible
  (`qs_cone`), `a < 0` forces `det(v n, v (n+1), v (n+2)) = 0` and `b < 0` forces the corner determinant at `v n`
  to vanish;
* `ps_cone`: a vanishing corner determinant makes the middle vertex straight, in the open cone of its neighbours,
  `v (s+1) = α v s + β v (s+2)` with `α, β > 0` (`m78_sign`; the neighbours are independent by `ps_indep`);
* `ps_straight`: both together, with `s < k`;
* `ps_tauD_shift`: `tauD` does not depend on the starting vertex;
* `ps_tau_remove`: `τ` (`tauD`) of a polygon with a straight vertex `v 0 = α v (k-1) + β v 1` (`α, β > 0`) is `τ` of
  the polygon without it (`delP v k`: `v 1, …, v (k-1)`, `k - 1` vertices) plus `(ρ(|v 0|) - 1) π - σ₀`;
* `ps_planar`: if all corner determinants vanish (all vertices in a plane through `0`), every dihedral angle is `π`
  and `τ ≥ 2π - (k - 2) σ₀`; `ps_planar_one`: hence `τ ≥ 1` for `k ≤ 6`.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

theorem ps_det_rev (a b c : R3) : det3 c b a = -det3 a b c := by simp only [det3]; ring

theorem ps_det_cyc2 (a b c : R3) : det3 c a b = det3 a b c := by simp only [det3]; ring

/-- `ρ ≥ 1` on `[2, ∞)`. -/
theorem ps_rho_ge {y : ℝ} (hy : 2 ≤ y) : 1 ≤ rho y := by
  unfold rho
  have hs : 0 < Ineq.sol0 := by linarith [sol0_bounds.1]
  have h1 : 0 ≤ Ineq.sol0 / π := div_nonneg hs.le Real.pi_pos.le
  have h2 : 0 ≤ (y - 2) / (2 * h0 - 2) := div_nonneg (by linarith) (by rw [h0_val]; norm_num)
  nlinarith [mul_nonneg h1 h2]

/-- A vector parallel to `x` is dependent on `x`. -/
theorem ps_not_indep_smul (c : ℝ) (x : R3) : ¬ Indep2 (c • x) x := by
  unfold Indep2
  intro h
  apply h
  rw [norm_smul, real_inner_smul_left, real_inner_self_eq_norm_sq, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- **The neighbours of a vertex are independent**: `|x - y| ≤ 3.01`, `|y - z|` standard and `|x - z| ≥ 3.01`
(norms in `[2, 2h₀]`; the argument of `m78_no_opp`). -/
theorem ps_indep {x y z : R3} (nx : 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * h0) (ny : 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * h0)
    (nz : 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * h0) (hxy : dist x y ≤ 3.01) (hyz : dist y z ≤ 2 * h0) (hxz : 3.01 ≤ dist x z) :
    Indep2 x z := by
  have hh : h0 = 1.26 := rfl
  unfold Indep2
  intro hi
  have hsq : ⟪x, z⟫ ^ 2 = (‖x‖ * ‖z‖) ^ 2 := by linear_combination -hi
  have d2 : dist x z ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, z⟫ + ‖z‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with e | e
  · rw [hh] at nx nz
    nlinarith
  · have hw : ‖‖x‖ • z + ‖z‖ • x‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        Real.norm_of_nonneg (norm_nonneg x), Real.norm_of_nonneg (norm_nonneg z), real_inner_comm x z, e]
      ring
    have hw0 : ‖x‖ • z + ‖z‖ • x = 0 := by
      have : ‖‖x‖ • z + ‖z‖ • x‖ = 0 := by nlinarith [norm_nonneg (‖x‖ • z + ‖z‖ • x)]
      exact norm_eq_zero.mp this
    have hI : ‖x‖ * ⟪y, z⟫ + ‖z‖ * ⟪y, x⟫ = 0 := by
      have := congrArg (fun w => ⟪y, w⟫) hw0
      simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at this
      exact this
    have d12 : dist y z ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, z⟫ + ‖z‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
    have d10 : dist x y ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, x⟫ + ‖x‖ ^ 2 := by
      rw [dist_comm, dist_eq_norm, norm_sub_sq_real]
    rw [hh] at nx ny nz hyz
    have hB : ‖y‖ ^ 2 + ‖z‖ ^ 2 - 6.3504 ≤ 2 * ⟪y, z⟫ := by nlinarith [dist_nonneg (x := y) (y := z)]
    have hA : ‖y‖ ^ 2 + ‖x‖ ^ 2 - 9.0601 ≤ 2 * ⟪y, x⟫ := by nlinarith [dist_nonneg (x := x) (y := y)]
    have h5 := mul_le_mul_of_nonneg_left hB (norm_nonneg x)
    have h6 := mul_le_mul_of_nonneg_left hA (norm_nonneg z)
    have hH := m78_H (a := ‖x‖) (b := ‖y‖) (c := ‖z‖) ⟨nx.1, by linarith [nx.2]⟩
      ⟨ny.1, by linarith [ny.2]⟩ ⟨nz.1, by linarith [nz.2]⟩
    linarith

/-! ## A vanishing determinant gives a straight vertex -/

set_option maxHeartbeats 1000000 in
/-- **A vanishing determinant gives a vanishing corner determinant.** -/
theorem ps_corner {k : ℕ} {lo hi : ℕ → ℝ} {dl : ℝ} (hlo : ∀ n, 2 ≤ lo n) (hhi : ∀ n, hi n ≤ 3.01)
    (hdl : 3.01 ≤ dl) {v : ℕ → R3} (hv : v ∈ PG k lo hi dl) {n l : ℕ} (hl1 : 2 ≤ l) (hl2 : l + 1 ≤ k)
    (h : det3 (v n) (v (n + 1)) (v (n + l)) = 0) : ∃ s, det3 (v s) (v (s + 1)) (v (s + 2)) = 0 := by
  obtain ⟨hp, hn, he, hd, hdet⟩ := hv
  rcases (show l = 2 ∨ l + 1 = k ∨ (3 ≤ l ∧ l + 2 ≤ k) by omega) with h2 | hk1 | ⟨h3, h4⟩
  · subst h2
    exact ⟨n, h⟩
  · -- the corner at `v n`
    refine ⟨n + l, ?_⟩
    have e1 : v (n + l + 1) = v n := by rw [show n + l + 1 = n + k by omega, hp]
    have e2 : v (n + l + 2) = v (n + 1) := by rw [show n + l + 2 = n + 1 + k by omega, hp]
    rw [e1, e2, ps_det_cyc2]
    exact h
  · have n0 := hn n
    have n1 := hn (n + 1)
    have nl := hn (n + l)
    have e01 := he n
    have hd01 : dist (v n) (v (n + 1)) ≤ 3.01 := le_trans e01.2 (hhi n)
    have i01 : Indep2 (v n) (v (n + 1)) :=
      SCS.indep_of_dist n0.1 n0.2 n1.1 n1.2 (le_trans (hlo n) e01.1) (by linarith)
    have h' : det3 (v n) (v (n + l)) (v (n + 1)) = 0 := by rw [det3_swap23, h, neg_zero]
    obtain ⟨a, b, hab⟩ := qs_span h' i01
    have dnl : dl ≤ dist (v n) (v (n + l)) := hd n l hl1 h4
    have dn1l : dl ≤ dist (v (n + 1)) (v (n + l)) := by
      have := hd (n + 1) (l - 1) (by omega) (by omega)
      rwa [show n + 1 + (l - 1) = n + l by omega] at this
    by_cases ha : 0 ≤ a
    · by_cases hb : 0 ≤ b
      · exact (qs_cone ha hb hab n0 nl n1 (by linarith) (by rw [dist_comm]; linarith) hd01).elim
      · -- `b < 0`: the corner determinant at `v n` vanishes
        push Not at hb
        refine ⟨n + k - 1, ?_⟩
        have e1 : v (n + k - 1 + 1) = v n := by rw [show n + k - 1 + 1 = n + k by omega, hp]
        have e2 : v (n + k - 1 + 2) = v (n + 1) := by rw [show n + k - 1 + 2 = n + 1 + k by omega, hp]
        have Y0 : 0 ≤ det3 (v (n + k - 1)) (v n) (v (n + 1)) := by
          have := hdet (n + k - 1) 2 le_rfl (by omega)
          rwa [e1, e2] at this
        have Z0 : 0 ≤ det3 (v (n + k - 1)) (v n) (v (n + l)) := by
          have := hdet (n + k - 1) (l + 1) (by omega) (by omega)
          rwa [e1, show n + k - 1 + (l + 1) = n + l + k by omega, hp] at this
        have eZ : det3 (v (n + k - 1)) (v n) (v (n + l)) = b * det3 (v (n + k - 1)) (v n) (v (n + 1)) := by
          rw [hab]
          simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [e1, e2]
        rw [eZ] at Z0
        by_contra hY
        have hY' : 0 < det3 (v (n + k - 1)) (v n) (v (n + 1)) := lt_of_le_of_ne Y0 (Ne.symm hY)
        have := mul_neg_of_neg_of_pos hb hY'
        linarith
    · -- `a < 0`: the corner determinant at `v (n+1)` vanishes
      push Not at ha
      refine ⟨n, ?_⟩
      have X0 : 0 ≤ det3 (v n) (v (n + 1)) (v (n + 2)) := hdet n 2 le_rfl (by omega)
      have Z0 : 0 ≤ det3 (v (n + 1)) (v (n + 2)) (v (n + l)) := by
        have := hdet (n + 1) (l - 1) (by omega) (by omega)
        rwa [show n + 1 + 1 = n + 2 by ring, show n + 1 + (l - 1) = n + l by omega] at this
      have eZ : det3 (v (n + 1)) (v (n + 2)) (v (n + l)) = a * det3 (v n) (v (n + 1)) (v (n + 2)) := by
        rw [hab]
        simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [eZ] at Z0
      by_contra hX
      have hX' : 0 < det3 (v n) (v (n + 1)) (v (n + 2)) := lt_of_le_of_ne X0 (Ne.symm hX)
      have := mul_neg_of_neg_of_pos ha hX'
      linarith

set_option maxHeartbeats 1000000 in
/-- **A vanishing corner determinant gives a straight vertex in the open cone of its neighbours.** -/
theorem ps_cone {k : ℕ} {lo hi : ℕ → ℝ} {dl : ℝ} (hk : 4 ≤ k) (hlo : ∀ n, 2 ≤ lo n) (hhi : ∀ n, hi n ≤ 3.01)
    (hstd : ∀ n, hi n ≤ 2 * h0 ∨ hi (n + 1) ≤ 2 * h0) (hdl : 3.01 ≤ dl) {v : ℕ → R3} (hv : v ∈ PG k lo hi dl)
    {s : ℕ} (h : det3 (v s) (v (s + 1)) (v (s + 2)) = 0) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ v (s + 1) = α • v s + β • v (s + 2) := by
  obtain ⟨hp, hn, he, hd, hdet⟩ := hv
  have hh : h0 = 1.26 := rfl
  have n0 := hn s
  have n1 := hn (s + 1)
  have n2 := hn (s + 2)
  have e0 := he s
  have e1 := he (s + 1)
  have d02 : 3.01 ≤ dist (v s) (v (s + 2)) := le_trans hdl (hd s 2 le_rfl (by omega))
  have e0' : 2 ≤ dist (v s) (v (s + 1)) ∧ dist (v s) (v (s + 1)) ≤ 3.01 :=
    ⟨le_trans (hlo s) e0.1, le_trans e0.2 (hhi s)⟩
  have e1' : 2 ≤ dist (v (s + 1)) (v (s + 2)) ∧ dist (v (s + 1)) (v (s + 2)) ≤ 3.01 :=
    ⟨le_trans (hlo (s + 1)) e1.1, le_trans e1.2 (hhi (s + 1))⟩
  have i10 : Indep2 (v (s + 1)) (v s) :=
    SCS.indep_of_dist n1.1 n1.2 n0.1 n0.2 (by rw [dist_comm]; exact e0'.1) (by rw [dist_comm]; linarith [e0'.2])
  have i12 : Indep2 (v (s + 1)) (v (s + 2)) :=
    SCS.indep_of_dist n1.1 n1.2 n2.1 n2.2 e1'.1 (by linarith [e1'.2])
  rcases hstd s with hs | hs
  · -- the edge `v s v (s+1)` is standard
    have i20 : Indep2 (v (s + 2)) (v s) :=
      ps_indep n2 n1 n0 (by rw [dist_comm]; exact e1'.2) (by rw [dist_comm]; exact le_trans e0.2 hs)
        (by rw [dist_comm]; exact d02)
    have h' : det3 (v (s + 2)) (v (s + 1)) (v s) = 0 := by rw [ps_det_rev, h, neg_zero]
    obtain ⟨b, a, hab⟩ := qs_span h' i20
    obtain ⟨hb, ha⟩ := m78_sign hab n2 n1 n0 e1'
      ⟨by rw [dist_comm]; exact e0'.1, by rw [dist_comm]; exact le_trans e0.2 hs⟩ (by rw [dist_comm]; exact d02)
    have hb' : 0 < b := by
      refine lt_of_le_of_ne hb fun hb0 => ?_
      rw [← hb0, zero_smul, zero_add] at hab
      rw [hab] at i10
      exact ps_not_indep_smul a (v s) i10
    exact ⟨a, b, ha, hb', by rw [hab, add_comm]⟩
  · -- the edge `v (s+1) v (s+2)` is standard
    have i02 : Indep2 (v s) (v (s + 2)) := ps_indep n0 n1 n2 e0'.2 (le_trans e1.2 hs) d02
    obtain ⟨a, b, hab⟩ := qs_span h i02
    obtain ⟨ha, hb⟩ := m78_sign hab n0 n1 n2 ⟨by rw [dist_comm]; exact e0'.1, by rw [dist_comm]; exact e0'.2⟩
      ⟨e1'.1, le_trans e1.2 hs⟩ d02
    have ha' : 0 < a := by
      refine lt_of_le_of_ne ha fun ha0 => ?_
      rw [← ha0, zero_smul, zero_add] at hab
      rw [hab] at i12
      exact ps_not_indep_smul b (v (s + 2)) i12
    exact ⟨a, b, ha', hb, hab⟩

/-- **A vanishing determinant gives a straight vertex** `v (s+1) = α v s + β v (s+2)`, `α, β > 0`, `s < k`. -/
theorem ps_straight {k : ℕ} {lo hi : ℕ → ℝ} {dl : ℝ} (hk : 4 ≤ k) (hlo : ∀ n, 2 ≤ lo n)
    (hhi : ∀ n, hi n ≤ 3.01) (hstd : ∀ n, hi n ≤ 2 * h0 ∨ hi (n + 1) ≤ 2 * h0) (hdl : 3.01 ≤ dl) {v : ℕ → R3}
    (hv : v ∈ PG k lo hi dl) (h : ∃ n l, 2 ≤ l ∧ l + 1 ≤ k ∧ det3 (v n) (v (n + 1)) (v (n + l)) = 0) :
    ∃ s, s < k ∧ ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ v (s + 1) = α • v s + β • v (s + 2) := by
  obtain ⟨n, l, hl1, hl2, h0⟩ := h
  obtain ⟨s, hs⟩ := ps_corner hlo hhi hdl hv hl1 hl2 h0
  have hm := pg_rep_mod hv.1
  have e0 : v s = v (s % k) := by simpa using hm s 0
  rw [e0, hm s 1, hm s 2] at hs
  exact ⟨s % k, Nat.mod_lt _ (by omega), ps_cone hk hlo hhi hstd hdl hv hs⟩

/-! ## `τ` with a straight vertex -/

theorem ps_sum_shift {k : ℕ} (f : ℕ → ℝ) (hf : ∀ i, f (i + k) = f i) (m : ℕ) :
    ∑ i ∈ Finset.range k, f (i + m) = ∑ i ∈ Finset.range k, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := Finset.sum_range_succ (fun i => f (i + m)) k
    have h2 := Finset.sum_range_succ' (fun i => f (i + m)) k
    have h3 : f (k + m) = f (0 + m) := by rw [add_comm k m, hf, zero_add]
    rw [← ih]
    have e : ∀ i, f (i + (m + 1)) = f (i + 1 + m) := fun i => by rw [show i + (m + 1) = i + 1 + m by ring]
    simp only [e]
    linarith

/-- `tauD` does not depend on the starting vertex. -/
theorem ps_tauD_shift {k : ℕ} {v : ℕ → R3} (hp : ∀ n, v (n + k) = v n) (m : ℕ) :
    tauD (fun n => v (n + m)) k = tauD v k := by
  unfold tauD
  congr 1
  set f : ℕ → ℝ := fun i => rho ‖v (i + 1)‖ * dihV (v (i + 1)) (v (i + 2)) (v i) with hf
  have e : ∀ i, rho ‖v (i + 1 + m)‖ * dihV (v (i + 1 + m)) (v (i + 2 + m)) (v (i + m)) = f (i + m) := by
    intro i
    simp only [hf]
    rw [show i + 1 + m = i + m + 1 by ring, show i + 2 + m = i + m + 2 by ring]
  simp only [e]
  apply ps_sum_shift
  intro i
  simp only [hf]
  rw [show i + k + 1 = (i + 1) + k by ring, show i + k + 2 = (i + 2) + k by ring, hp, hp, hp]

/-- The polygon `v 1, …, v (k-1)` (the vertex `v 0` removed), with `k - 1` vertices. -/
def delP (v : ℕ → R3) (k : ℕ) : ℕ → R3 := fun n => v (n % (k - 1) + 1)

theorem delP_per (v : ℕ → R3) (k : ℕ) (n : ℕ) : delP v k (n + (k - 1)) = delP v k n := by
  unfold delP
  rw [Nat.add_mod_right]

theorem delP_of_lt {v : ℕ → R3} {k n : ℕ} (h : n < k - 1) : delP v k n = v (n + 1) := by
  unfold delP
  rw [Nat.mod_eq_of_lt h]

theorem delP_last {v : ℕ → R3} {k : ℕ} : delP v k (k - 1) = v 1 := by
  unfold delP
  rw [Nat.mod_self, zero_add]

theorem ps_sum3 (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 3), f i = ∑ i ∈ Finset.range m, f (i + 1) + f (m + 1) + f (m + 2) + f 0 := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ, Finset.sum_range_succ]

theorem ps_sum2 (g : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 2), g i = ∑ i ∈ Finset.range m, g i + g m + g (m + 1) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ]

set_option maxHeartbeats 1000000 in
/-- **`τ` with a straight vertex**: if `v 0 = α v (k-1) + β v 1` (`α, β > 0`), then `τ(v)` is `τ` of the polygon
`v 1, …, v (k-1)` plus `(ρ(|v 0|) - 1) π - σ₀`. -/
theorem ps_tau_remove {k : ℕ} (hk : 4 ≤ k) {v : ℕ → R3} (hp : ∀ n, v (n + k) = v n) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (h0 : v 0 = α • v (k - 1) + β • v 1) (hi : Indep2 (v 0) (v (k - 1))) (h1 : v 1 ≠ 0) :
    tauD v k = tauD (delP v k) (k - 1) + ((rho ‖v 0‖ - 1) * π - Ineq.sol0) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have hm : m + 3 - 1 = m + 2 := by omega
  rw [hm] at h0 hi
  have hk1 : v (m + 2) ≠ 0 := hi.symm.ne_zero
  have v3 : v (m + 3) = v 0 := by simpa using hp 0
  have v4 : v (m + 4) = v 1 := by rw [show m + 4 = 1 + (m + 3) by ring, hp]
  -- the vertices of `delP`
  have w_lt : ∀ j, j < m + 2 → delP v (m + 3) j = v (j + 1) := fun j hj => delP_of_lt (by omega)
  have w_m0 : delP v (m + 3) m = v (m + 1) := w_lt m (by omega)
  have w_m1 : delP v (m + 3) (m + 1) = v (m + 2) := w_lt (m + 1) (by omega)
  have w_m2 : delP v (m + 3) (m + 2) = v 1 := by
    have := delP_last (v := v) (k := m + 3)
    rwa [hm] at this
  have w_m3 : delP v (m + 3) (m + 3) = v 2 := by
    unfold delP
    rw [hm, Nat.mod_eq_sub_mod (a := m + 3) (b := m + 2) (by omega), show m + 3 - (m + 2) = 1 by omega,
      Nat.mod_eq_of_lt (show 1 < m + 2 by omega)]
  -- the dihedral angles at the neighbours of the straight vertex
  have hA : dihV (v (m + 2)) (v 0) (v (m + 1)) = dihV (v (m + 2)) (v 1) (v (m + 1)) := by
    unfold dihV
    rw [h0, qs_perp_comb (v 1) α β hk1, angle_smul_left_of_pos _ _ hβ]
  have h0' : v 0 = β • v 1 + α • v (m + 2) := by rw [h0, add_comm]
  have hB : dihV (v 1) (v 2) (v 0) = dihV (v 1) (v 2) (v (m + 2)) := by
    unfold dihV
    rw [h0', qs_perp_comb (v (m + 2)) β α h1, angle_smul_right_of_pos _ _ hα]
  have hS : dihV (v 0) (v 1) (v (m + 2)) = π := qs_dihV_pi hβ hα h0' hi.ne_zero (perpTo_ne_zero hi)
  -- the sums
  unfold tauD
  set f : ℕ → ℝ := fun i => rho ‖v (i + 1)‖ * dihV (v (i + 1)) (v (i + 2)) (v i) with hf
  set g : ℕ → ℝ := fun i => rho ‖delP v (m + 3) (i + 1)‖ *
    dihV (delP v (m + 3) (i + 1)) (delP v (m + 3) (i + 2)) (delP v (m + 3) i) with hg
  have F0 : f 0 = rho ‖v 1‖ * dihV (v 1) (v 2) (v (m + 2)) := by
    have e : f 0 = rho ‖v 1‖ * dihV (v 1) (v 2) (v 0) := rfl
    rw [e, hB]
  have F1 : f (m + 1) = rho ‖v (m + 2)‖ * dihV (v (m + 2)) (v 1) (v (m + 1)) := by
    have e : f (m + 1) = rho ‖v (m + 2)‖ * dihV (v (m + 2)) (v (m + 3)) (v (m + 1)) := rfl
    rw [e, v3, hA]
  have F2 : f (m + 2) = rho ‖v 0‖ * π := by
    have e : f (m + 2) = rho ‖v (m + 3)‖ * dihV (v (m + 3)) (v (m + 4)) (v (m + 2)) := rfl
    rw [e, v3, v4, hS]
  have G1 : g m = rho ‖v (m + 2)‖ * dihV (v (m + 2)) (v 1) (v (m + 1)) := by
    have e : g m = rho ‖delP v (m + 3) (m + 1)‖ *
        dihV (delP v (m + 3) (m + 1)) (delP v (m + 3) (m + 2)) (delP v (m + 3) m) := rfl
    rw [e, w_m0, w_m1, w_m2]
  have G2 : g (m + 1) = rho ‖v 1‖ * dihV (v 1) (v 2) (v (m + 2)) := by
    have e : g (m + 1) = rho ‖delP v (m + 3) (m + 2)‖ *
        dihV (delP v (m + 3) (m + 2)) (delP v (m + 3) (m + 3)) (delP v (m + 3) (m + 1)) := rfl
    rw [e, w_m2, w_m3, w_m1]
  have GS : ∑ i ∈ Finset.range m, g i = ∑ i ∈ Finset.range m, f (i + 1) := by
    apply Finset.sum_congr rfl
    intro i hi'
    have hi'' := Finset.mem_range.mp hi'
    have e1 : g i = rho ‖delP v (m + 3) (i + 1)‖ *
        dihV (delP v (m + 3) (i + 1)) (delP v (m + 3) (i + 2)) (delP v (m + 3) i) := rfl
    have e2 : f (i + 1) = rho ‖v (i + 2)‖ * dihV (v (i + 2)) (v (i + 3)) (v (i + 1)) := rfl
    have a0 : delP v (m + 3) i = v (i + 1) := w_lt i (by omega)
    have a1 : delP v (m + 3) (i + 1) = v (i + 2) := w_lt (i + 1) (by omega)
    have a2 : delP v (m + 3) (i + 2) = v (i + 3) := w_lt (i + 2) (by omega)
    rw [e1, e2, a0, a1, a2]
  rw [hm, ps_sum3 f m, ps_sum2 g m, GS, F0, F1, F2, G1, G2]
  push_cast
  ring

/-! ## The planar case -/

set_option maxHeartbeats 1000000 in
/-- **The planar case**: if all corner determinants vanish, all dihedral angles are `π` and
`τ ≥ 2π - (k - 2) σ₀`. -/
theorem ps_planar {k : ℕ} {lo hi : ℕ → ℝ} {dl : ℝ} (hk : 4 ≤ k) (hlo : ∀ n, 2 ≤ lo n) (hhi : ∀ n, hi n ≤ 3.01)
    (hstd : ∀ n, hi n ≤ 2 * h0 ∨ hi (n + 1) ≤ 2 * h0) (hdl : 3.01 ≤ dl) {v : ℕ → R3} (hv : v ∈ PG k lo hi dl)
    (h : ∀ s, det3 (v s) (v (s + 1)) (v (s + 2)) = 0) : 2 * π - (k - 2) * Ineq.sol0 ≤ tauD v k := by
  have hh : h0 = 1.26 := rfl
  have hn := hv.2.1
  have key : ∀ i, rho ‖v (i + 1)‖ * dihV (v (i + 1)) (v (i + 2)) (v i) = rho ‖v (i + 1)‖ * π := by
    intro i
    obtain ⟨α, β, hα, hβ, hab⟩ := ps_cone hk hlo hhi hstd hdl hv (h i)
    have e0 := hv.2.2.1 i
    have i10 : Indep2 (v (i + 1)) (v i) :=
      SCS.indep_of_dist (hn (i + 1)).1 (hn (i + 1)).2 (hn i).1 (hn i).2
        (by rw [dist_comm]; exact le_trans (hlo i) e0.1) (by rw [dist_comm]; linarith [e0.2, hhi i])
    rw [qs_dihV_pi hβ hα (by rw [hab, add_comm]) i10.ne_zero (perpTo_ne_zero i10)]
  unfold tauD
  simp only [key]
  have hr : ∀ i ∈ Finset.range k, π ≤ rho ‖v (i + 1)‖ * π := by
    intro i _
    have := ps_rho_ge (hn (i + 1)).1
    nlinarith [Real.pi_pos]
  have hs := Finset.sum_le_sum hr
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  nlinarith

/-- **The planar case, numerically**: `τ ≥ 1` if `k ≤ 6`. -/
theorem ps_planar_one {k : ℕ} {lo hi : ℕ → ℝ} {dl : ℝ} (hk : 4 ≤ k) (hk6 : k ≤ 6) (hlo : ∀ n, 2 ≤ lo n)
    (hhi : ∀ n, hi n ≤ 3.01) (hstd : ∀ n, hi n ≤ 2 * h0 ∨ hi (n + 1) ≤ 2 * h0) (hdl : 3.01 ≤ dl)
    {v : ℕ → R3} (hv : v ∈ PG k lo hi dl) (h : ∀ s, det3 (v s) (v (s + 1)) (v (s + 2)) = 0) : 1 ≤ tauD v k := by
  have h1 := ps_planar hk hlo hhi hstd hdl hv h
  have hs := sol0_bounds
  have hk' : (k : ℝ) ≤ 6 := by exact_mod_cast hk6
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hp := Real.pi_gt_three
  nlinarith

end Kepler

#print axioms Kepler.ps_indep
#print axioms Kepler.ps_corner
#print axioms Kepler.ps_cone
#print axioms Kepler.ps_straight
#print axioms Kepler.ps_tauD_shift
#print axioms Kepler.ps_tau_remove
#print axioms Kepler.ps_planar
#print axioms Kepler.ps_planar_one
