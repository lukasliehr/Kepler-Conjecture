import Kepler.Analytic.Final.S9Geo
import Kepler.Analytic.Tame.QuadTab
import Kepler.Analytic.Tame.Sum
import Kepler.Analytic.Tame.FaceSize

/-!
# Section 9: facts about faces and convex polygons

* `walk_vtx`, `walk_per`: a facial walk is the boundary walk of the face of its first dart;
* `walk_lfan`, `walk_le6`: the boundary of a face of `G(W)` is a strictly convex local fan with standard edges and
  diagonals `> 2h0`, with at most six vertices;
* `walk_tau_ge`, `walk_tau_lt`: `d(k) ≤ τ(F) < 1.541` (Theorem `main-local` (1), Lemma `target`);
* `corner x k t`: the interior angle at the position `t`; for a convex polygon it lies in `(0, π)`, it is the
  function `dihatn_x` of the simplex of the corner, and `τ`, the area are sums over the corners.
-/

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

/-! ## Facial walks and the faces of darts -/

theorem walk_iter {G : GGraph} (hG : G.Adm) {x : ℕ → R3} {k : ℕ} (hw : Walk G x k) (m : ℕ) :
    G.step^[m] (x 0, x 1) = (x m, x (m + 1)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    show (x (m + 1), G.prv (x (m + 1)) (x m)) = _
    rw [hw.prv hG m]

theorem walk_vtx {G : GGraph} (hG : G.Adm) {x : ℕ → R3} {k : ℕ} (hw : Walk G x k) : G.vtx (x 0, x 1) = x := by
  funext m
  show (G.step^[m] (x 0, x 1)).1 = x m
  rw [walk_iter hG hw]

theorem walk_per {G : GGraph} (hG : G.Adm) {x : ℕ → R3} {k : ℕ} (hw : Walk G x k) : G.per (x 0, x 1) = k := by
  have hk := hw.three
  have hper : Function.IsPeriodicPt G.step k (x 0, x 1) := by
    show G.step^[k] (x 0, x 1) = (x 0, x 1)
    rw [walk_iter hG hw, hw.x_k, hw.x_k1]
  have hpos : 0 < G.per (x 0, x 1) := Function.minimalPeriod_pos_of_mem_periodicPts ⟨k, by omega, hper⟩
  have hle : G.per (x 0, x 1) ≤ k := hper.minimalPeriod_le (by omega)
  by_contra hne
  have hlt : G.per (x 0, x 1) < k := lt_of_le_of_ne hle hne
  have hfix := Function.isPeriodicPt_minimalPeriod G.step (x 0, x 1)
  have e : G.step^[G.per (x 0, x 1)] (x 0, x 1) = (x 0, x 1) := hfix
  rw [walk_iter hG hw] at e
  simp only [Prod.mk.injEq] at e
  have := hw.dart _ 0 hlt (by omega) e.1 e.2
  omega

/-! ## The faces of `G(W)` -/

/-- The boundary of a face is a strictly convex local fan with standard edges and diagonals `> 2h0`. -/
theorem walk_lfan (hC : Contravening W) {x : ℕ → R3} {k : ℕ} (hw : Walk (pgraph W) x k) :
    LFan x k ∧ EdgesStd x ∧ DiagGe x k (2 * h0) := by
  have hA := hC.adm
  have hW := hC.pack
  have hmem : ∀ j, x j ∈ W := fun j => hw.mem hA j
  have hdist := (hw.fan hA).1
  refine ⟨⟨ConvPoly.of_walk hA hw, fun i => hW.norm_ge _ (hmem i), fun i => hW.norm_le _ (hmem i),
    fun i j hi hj hij => hW.sep _ (hmem i) _ (hmem j) (fun h => hij (hdist i j hi hj h))⟩,
    fun i => (hw.edge i).2.2.2, fun i j hij hjk hn => ?_⟩
  have hne := hw.not_edge_diag hA hij hjk hn
  by_contra hlt
  push Not at hlt
  exact hne ⟨hmem i, hmem j, fun h => by have := hdist i j (by omega) hjk h; omega, hlt.le⟩

theorem walk_le6 (hC : Contravening W) {x : ℕ → R3} {k : ℕ} (hw : Walk (pgraph W) x k) : k ≤ 6 := by
  have := face_size hC (d := (x 0, x 1)) (hw.edge 0)
  rwa [walk_per hC.adm hw] at this

theorem dLoc_nonneg (k : ℕ) : 0 ≤ dLoc k := by
  unfold dLoc; split <;> norm_num

/-- **Theorem `main-local` (1)** for a face. -/
theorem walk_tau_ge (hML : MainLocal) (hC : Contravening W) {x : ℕ → R3} {k : ℕ} (hw : Walk (pgraph W) x k) :
    dLoc k ≤ tauP x k := by
  obtain ⟨hL, hE, hD⟩ := walk_lfan hC hw
  exact hML.1 x k hL (walk_le6 hC hw) hE hD

/-- **`τ(F) < 1.541`** for a face (Lemma `target`: the weights of the faces are nonnegative and add up to less
than `1.541`). -/
theorem walk_tau_lt (hML : MainLocal) (hC : Contravening W) {x : ℕ → R3} {k : ℕ} (hw : Walk (pgraph W) x k) :
    tauP x k < 1.541 := by
  have hA := hC.adm
  have hsum := sum_tau_lt hC
  set G := pgraph W with hG
  have hk := hw.three
  have hnn : ∀ d ∈ G.darts, 0 ≤ tauF G d / G.per d := by
    intro d hd
    have hd' := (mem_darts hA.pre).mp hd
    rw [tauF_eq_tauP hA hd']
    apply div_nonneg _ (Nat.cast_nonneg _)
    have := walk_tau_ge hML hC (walk_of_dart hA hd')
    linarith [dLoc_nonneg (G.per d)]
  set f : ℕ → R3 × R3 := fun t => (x t, x (t + 1)) with hf
  have hinj : Set.InjOn f (Finset.range k : Set ℕ) := by
    intro i hi j hj h
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    simp only [hf, Prod.mk.injEq] at h
    exact hw.dart i j hi hj h.1 h.2
  have hS : (Finset.range k).image f ⊆ G.darts := by
    intro d hd
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hd
    exact (mem_darts hA.pre).mpr (hw.edge t)
  have hval : ∀ t ∈ Finset.range k, tauF G (f t) / G.per (f t) = tauP x k / k := by
    intro t _
    have hwt := hw.shift t
    have e0 : f t = ((fun m => x (m + t)) 0, (fun m => x (m + t)) 1) := by
      simp only [hf, zero_add]; rw [add_comm 1 t]
    rw [e0, tauF_eq_tauP hA (hwt.edge 0), walk_vtx hA hwt, walk_per hA hwt,
      tauP_shift (ConvPoly.of_walk hA hw) t]
  have e : ∑ d ∈ (Finset.range k).image f, tauF G d / G.per d = tauP x k := by
    rw [Finset.sum_image hinj, Finset.sum_congr rfl hval, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    field_simp
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hS (fun d hd _ => hnn d hd)
  linarith

/-! ## Corners of convex polygons -/

/-- The interior angle of the `k`-gon `x` at the position `t`. -/
noncomputable def corner (x : ℕ → R3) (k t : ℕ) : ℝ := azim (x t) (x (t + 1)) (x (t + (k - 1)))

theorem _root_.Kepler.ConvPoly.s9_corner_eq {x : ℕ → R3} {k : ℕ} (hw : ConvPoly x k) (t : ℕ) :
    corner x k t = azim (x (t + (k - 1) + 1)) (x (t + (k - 1) + 2)) (x (t + (k - 1))) := by
  have h3 := hw.three
  unfold corner
  rw [show t + (k - 1) + 1 = t + k by omega, show t + (k - 1) + 2 = (t + 1) + k by omega, hw.per, hw.per]

theorem _root_.Kepler.ConvPoly.s9_corner_pos {x : ℕ → R3} {k : ℕ} (hw : ConvPoly x k) (t : ℕ) :
    0 < corner x k t ∧ corner x k t < π := by
  rw [hw.s9_corner_eq]
  exact (azim_pos_lt_pi_iff (hw.indep_succ _) _).2 (hw.corner_det _)

theorem _root_.Kepler.ConvPoly.s9_corner_dih {x : ℕ → R3} {k : ℕ} (hw : ConvPoly x k) (t : ℕ) :
    corner x k t = dihSX (sx (x t) (x (t + 1)) (x (t + (k - 1)))) := by
  have h3 := hw.three
  rw [hw.s9_corner_eq, hw.corner_eq_dihatn]
  rw [show t + (k - 1) + 1 = t + k by omega, show t + (k - 1) + 2 = (t + 1) + k by omega, hw.per, hw.per]

theorem _root_.Kepler.ConvPoly.s9_sum_corner {x : ℕ → R3} {k : ℕ} (hw : ConvPoly x k) (g : ℕ → ℝ) (hg : ∀ i, g (i + k) = g i) :
    ∑ t ∈ Finset.range k, g t * corner x k t =
      ∑ j ∈ Finset.range k, g (j + 1) * azim (x (j + 1)) (x (j + 2)) (x j) := by
  have h3 := hw.three
  have hper : ∀ i, (fun t => g t * corner x k t) (i + k) = (fun t => g t * corner x k t) i := by
    intro i
    show g (i + k) * corner x k (i + k) = g i * corner x k i
    rw [hg]
    unfold corner
    rw [show i + k + 1 = (i + 1) + k by omega, show i + k + (k - 1) = (i + (k - 1)) + k by omega, hw.per, hw.per,
      hw.per]
  rw [← sum_range_shift_periodic _ hper 1]
  apply Finset.sum_congr rfl
  intro j _
  show g (j + 1) * corner x k (j + 1) = _
  unfold corner
  rw [show j + 1 + 1 = j + 2 by omega, show j + 1 + (k - 1) = j + k by omega, hw.per]

/-- `τ` as a sum over the corners. -/
theorem _root_.Kepler.ConvPoly.s9_tauP_corner {x : ℕ → R3} {k : ℕ} (hw : ConvPoly x k) :
    tauP x k = ∑ t ∈ Finset.range k, rho ‖x t‖ * corner x k t - (π + Ineq.sol0) * (k - 2) := by
  rw [hw.s9_sum_corner (fun t => rho ‖x t‖) (fun i => by show rho ‖x (i + k)‖ = rho ‖x i‖; rw [hw.per])]
  rfl

/-- The area is nonnegative (Girard's formula). -/
theorem _root_.Kepler.ConvPoly.s9_area_nonneg {x : ℕ → R3} {k : ℕ} (hw : ConvPoly x k) :
    0 ≤ ∑ t ∈ Finset.range k, corner x k t - (k - 2) * π := by
  have h := hw.solid_wcone
  have e := hw.s9_sum_corner (fun _ => 1) (fun _ => rfl)
  simp only [one_mul] at e
  rw [e, ← h]
  unfold solid
  positivity

/-- The area is at most `2π`. -/
theorem _root_.Kepler.ConvPoly.s9_area_le {x : ℕ → R3} {k : ℕ} (hw : ConvPoly x k) :
    ∑ t ∈ Finset.range k, corner x k t - (k - 2) * π ≤ 2 * π := by
  have h : ∑ t ∈ Finset.range k, corner x k t ≤ ∑ t ∈ Finset.range k, π :=
    Finset.sum_le_sum (fun t _ => (hw.s9_corner_pos t).2.le)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  linarith

/-- A triangle with a positive determinant is a convex polygon. -/
theorem tri_conv {x : ℕ → R3} (hper : ∀ m, x (m + 3) = x m) (hd : 0 < det3 (x 0) (x 1) (x 2)) : ConvPoly x 3 where
  three := le_rfl
  per := hper
  convex := by
    intro j l hl1 hl2
    have hl : l = 2 := by omega
    subst hl
    have hm : ∀ m, x m = x (m % 3) := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        rcases Nat.lt_or_ge m 3 with h | h
        · rw [Nat.mod_eq_of_lt h]
        · obtain ⟨q, rfl⟩ : ∃ q, m = q + 3 := ⟨m - 3, by omega⟩
          rw [hper, ih q (by omega), Nat.add_mod_right]
    rw [hm j, hm (j + 1), hm (j + 2)]
    have : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases h : j % 3
    · rw [show (j + 1) % 3 = 1 by omega, show (j + 2) % 3 = 2 by omega]; exact hd
    · rw [show (j + 1) % 3 = 2 by omega, show (j + 2) % 3 = 0 by omega, det3_cyc]; exact hd
    · rw [show (j + 1) % 3 = 0 by omega, show (j + 2) % 3 = 1 by omega, ← det3_cyc]; exact hd

end Kepler.S9

#print axioms Kepler.S9.walk_tau_lt
#print axioms Kepler.S9.tri_conv
