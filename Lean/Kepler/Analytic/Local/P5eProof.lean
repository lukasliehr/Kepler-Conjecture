import Kepler.Analytic.Local.P5eRot
import Kepler.Analytic.Local.Lat134
import Kepler.Analytic.Local.P5Red

/-!
# Proof of `P5e` (Section 7, Lemma `lateral motions` (3), "684" for pentagons)

`P5e` (`Local/PolyStr.lean`): a strictly convex minimizer `v` of `5M2` whose diagonals all exceed `3.01`, whose
standard edges are `2` and whose distinguished edge is `3.01` does not exist. Turn the ear `v 4, v 0` rigidly about the
axis `ℝ v 3` (`earRot`; the edges `v 3 v 4`, `v 4 v 0` and the norms stay fixed) in the sense that shortens
`|v 0 - v 1|` (`rv_dir`, since `det(v 3, v 0, v 1) > 0`). In the fan from `v 3` (`p5_fan3`) the outer triangle
`v 3, v 4, v 0` moves rigidly and only `τ_tri(v 3, v 0, v 1)` changes, through the edge `|v 0 - v 1|`; by "684"
(`lat134_mono`, entry `6843920790`, with the diagonals `|v 1 - v 3|`, `|v 0 - v 3| ∈ (3.01, 3.915)`, the upper bound
by entry `6459846571`, `p5e_diag_lt`) it decreases. For small motions the configuration stays in `5M2`, so `v` is not
a minimizer.
-/

namespace Kepler

open Set Filter Topology
open scoped Real RealInnerProductSpace

/-- Two consecutive edges `2` force the opposite diagonal `< 3.915` (entry `6459846571`). -/
theorem p5e_diag_lt (h125 : Ineq.Entry0125) {p u w : R3} (np : 2 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * h0)
    (nu : 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 2 * h0) (nw : 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * h0) (hpu : dist p u = 2) (hpw : dist p w = 2)
    (huw : 2 ≤ dist u w) : dist u w < 3.915 := by
  have e1 : ‖w - p‖ ^ 2 = 4 := by rw [← dist_eq_norm, dist_comm, hpw]; norm_num
  have e2 : ‖u - p‖ ^ 2 = 4 := by rw [← dist_eq_norm, dist_comm, hpu]; norm_num
  have hwu : ‖w - u‖ = dist u w := by rw [dist_comm, dist_eq_norm]
  have hle : dist u w ≤ 4 := by
    have := dist_triangle u p w
    rw [dist_comm u p, hpu, hpw] at this
    linarith
  have hx4 : 4 ≤ ‖w - u‖ ^ 2 ∧ ‖w - u‖ ^ 2 ≤ 4.52 * 4.52 := by
    rw [hwu]
    constructor <;> nlinarith [dist_nonneg (x := u) (y := w)]
  have e := h125 (‖p‖ ^ 2) (‖u‖ ^ 2) (‖w‖ ^ 2) (‖w - u‖ ^ 2) 4 4 (norm_sq_box np.1 np.2)
    (norm_sq_box nu.1 nu.2) (norm_sq_box nw.1 nw.2) hx4 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  simp only [Ineq.unit6, Ineq.sqrt_x4] at e
  have hD : 0 ≤ Ineq.delta_x (‖p‖ ^ 2) (‖u‖ ^ 2) (‖w‖ ^ 2) (‖w - u‖ ^ 2) 4 4 := by
    have h := delta_nonneg p u w
    simp only [SX.delta, sx, e1, e2] at h
    exact h
  rcases e with e | e
  · rw [Real.sqrt_sq (norm_nonneg _), hwu] at e
    linarith
  · linarith

/-- `τ` of a convex pentagon in the fan from `x 3`. -/
theorem p5_fan3 {y : ℕ → R3} (hL : LFan y 5) :
    tauP y 5 = tauTri (sx (y 4) (y 3) (y 0)) + tauTri (sx (y 0) (y 3) (y 1)) + tauTri (sx (y 2) (y 3) (y 1)) := by
  have hz := lfan_shift hL 3
  rw [← tauP_shift hL.conv 3, pent_split hz, q4_split (lfan_pq hz).conv]
  have y5 : y 5 = y 0 := hL.conv.per 0
  have y6 : y 6 = y 1 := hL.conv.per 1
  have y7 : y 7 = y 2 := hL.conv.per 2
  have y8 : y 8 = y 3 := hL.conv.per 3
  show tauTri (sx (y 4) (y 3) (y 5)) + (tauTri (sx (y 5) (y 8) (y 6)) + tauTri (sx (y 7) (y 8) (y 6))) = _
  rw [y5, y6, y7, y8]
  ring

/-- The pentagon `v` with the ear `v 4, v 0` turned about the axis `ℝ v 3`. -/
noncomputable def earRot (v : ℕ → R3) (s : ℝ) : ℕ → R3 :=
  fun n => if n % 5 = 0 ∨ n % 5 = 4 then rvRot (v 3) 1 s (v n) else v n

theorem earRot_0 (v : ℕ → R3) (s : ℝ) : earRot v s 0 = rvRot (v 3) 1 s (v 0) := if_pos (by decide)
theorem earRot_1 (v : ℕ → R3) (s : ℝ) : earRot v s 1 = v 1 := if_neg (by decide)
theorem earRot_2 (v : ℕ → R3) (s : ℝ) : earRot v s 2 = v 2 := if_neg (by decide)
theorem earRot_3 (v : ℕ → R3) (s : ℝ) : earRot v s 3 = v 3 := if_neg (by decide)
theorem earRot_4 (v : ℕ → R3) (s : ℝ) : earRot v s 4 = rvRot (v 3) 1 s (v 4) := if_pos (by decide)

theorem earRot_per {v : ℕ → R3} (hp : ∀ n, v (n + 5) = v n) (s : ℝ) (n : ℕ) :
    earRot v s (n + 5) = earRot v s n := by
  simp only [earRot, Nat.add_mod_right, hp]

theorem earRot_zero (v : ℕ → R3) : earRot v 0 = v := by
  funext n
  unfold earRot
  split_ifs
  · exact rv_zero _ _ _
  · rfl

theorem earRot_cont (v : ℕ → R3) (n : ℕ) : Continuous fun s => earRot v s n := by
  by_cases h : n % 5 = 0 ∨ n % 5 = 4
  · rw [show (fun s => earRot v s n) = fun s => rvRot (v 3) 1 s (v n) from funext fun s => if_pos h]
    exact rv_cont _ _ _
  · rw [show (fun s => earRot v s n) = fun s => v n from funext fun s => if_neg h]
    exact continuous_const

set_option maxHeartbeats 1000000 in
/-- **`P5e`** from the entries `6843920790` and `6459846571`. -/
theorem p5e (h134 : Ineq.Entry0134) (h125 : Ineq.Entry0125) : P5e := by
  intro v hv hmin hc hsd h01 hs4
  exfalso
  have hh : h0 = 1.26 := rfl
  have hp := hv.1
  have hn := hv.2.1
  have v5 : v 5 = v 0 := hp 0
  have e12 : dist (v 1) (v 2) = 2 := hs4 1 le_rfl (by norm_num)
  have e23 : dist (v 2) (v 3) = 2 := hs4 2 (by norm_num) (by norm_num)
  have e34 : dist (v 3) (v 4) = 2 := hs4 3 (by norm_num) (by norm_num)
  have e40 : dist (v 4) (v 0) = 2 := by rw [← v5]; exact hs4 4 (by norm_num) (by norm_num)
  have d13 : 3.01 < dist (v 1) (v 3) := hsd 1 2 le_rfl (by norm_num)
  have d30 : 3.01 < dist (v 3) (v 0) := by
    have h : 3.01 < dist (v 3) (v 5) := hsd 3 2 le_rfl (by norm_num)
    rwa [v5] at h
  have a3 : v 3 ≠ 0 := by
    intro h
    have := (hn 3).1
    rw [h, norm_zero] at this
    norm_num at this
  have hσ : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  -- the long diagonals at `v 3`
  have u13 : dist (v 1) (v 3) < 3.915 :=
    p5e_diag_lt h125 (hn 2) (hn 1) (hn 3) (by rw [dist_comm]; exact e12) e23 (by linarith)
  have u30 : dist (v 3) (v 0) < 3.915 :=
    p5e_diag_lt h125 (hn 4) (hn 3) (hn 0) (by rw [dist_comm]; exact e34) e40 (by linarith)
  -- the sense of the rotation
  have hdet : 0 < det3 (v 3) (v 0) (v 1) := by
    have h : 0 < det3 (v 0) (v (0 + 1)) (v (0 + 3)) := hc.convex 0 3 (by norm_num) (by norm_num)
    have e : det3 (v 3) (v 0) (v 1) = det3 (v 0) (v 1) (v 3) := by unfold det3; ring
    rw [e]
    exact h
  have E1 := rv_dir a3 hσ (by rw [one_mul]; exact hdet)
  have E2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 < dist (rvRot (v 3) 1 s (v 0)) (v 1) :=
    q4_evF nhdsWithin_le_nhds (f := fun s => dist (rvRot (v 3) 1 s (v 0)) (v 1))
      ((rv_cont _ _ _).dist continuous_const) (by simp only [rv_zero]; rw [h01]; norm_num)
  have E3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ n ∈ Finset.range 5, ∀ l ∈ Finset.range 5, 2 ≤ l → l + 2 ≤ 5 →
      3.01 < dist (earRot v s n) (earRot v s (n + l)) := by
    rw [Filter.eventually_all_finset]
    intro n _
    rw [Filter.eventually_all_finset]
    intro l _
    by_cases h2 : 2 ≤ l ∧ l + 2 ≤ 5
    · have hf : Continuous fun s => dist (earRot v s n) (earRot v s (n + l)) :=
        (earRot_cont v n).dist (earRot_cont v (n + l))
      have h0 : 3.01 < (fun s => dist (earRot v s n) (earRot v s (n + l))) 0 := by
        simp only [earRot_zero]
        exact hsd n l h2.1 h2.2
      filter_upwards [q4_evF nhdsWithin_le_nhds hf h0] with s hs _ _
      exact hs
    · exact Filter.Eventually.of_forall fun s h h' => absurd ⟨h, h'⟩ h2
  have hdc : Continuous (fun p : R3 × R3 × R3 => det3 p.1 p.2.1 p.2.2) := by
    unfold det3
    fun_prop
  have E4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ n ∈ Finset.range 5, ∀ l ∈ Finset.range 5, 2 ≤ l →
      0 < det3 (earRot v s n) (earRot v s (n + 1)) (earRot v s (n + l)) := by
    rw [Filter.eventually_all_finset]
    intro n _
    rw [Filter.eventually_all_finset]
    intro l hl
    have hl' := Finset.mem_range.mp hl
    by_cases h2 : 2 ≤ l
    · have hf : Continuous fun s => det3 (earRot v s n) (earRot v s (n + 1)) (earRot v s (n + l)) :=
        hdc.comp ((earRot_cont v n).prodMk ((earRot_cont v (n + 1)).prodMk (earRot_cont v (n + l))))
      have h0 : (0 : ℝ) < (fun s => det3 (earRot v s n) (earRot v s (n + 1)) (earRot v s (n + l))) 0 := by
        simp only [earRot_zero]
        exact hc.convex n l h2 (by omega)
      filter_upwards [q4_evF nhdsWithin_le_nhds hf h0] with s hs _
      exact hs
    · exact Filter.Eventually.of_forall fun s h => absurd h h2
  obtain ⟨s, e1, e2, e3, e4⟩ := (E1.and (E2.and (E3.and E4))).exists
  rw [h01] at e1
  -- the moved pentagon
  set w := earRot v s with hw
  have hwp : ∀ n, w (n + 5) = w n := earRot_per hp s
  have w0 : w 0 = rvRot (v 3) 1 s (v 0) := earRot_0 v s
  have w1 : w 1 = v 1 := earRot_1 v s
  have w2 : w 2 = v 2 := earRot_2 v s
  have w3 : w 3 = v 3 := earRot_3 v s
  have w4 : w 4 = rvRot (v 3) 1 s (v 4) := earRot_4 v s
  have w5 : w 5 = rvRot (v 3) 1 s (v 0) := by rw [show (5 : ℕ) = 0 + 5 from rfl, hwp, w0]
  have hpos : ∀ n < 5, ∀ l, 2 ≤ l → l + 1 ≤ 5 → 0 < det3 (w n) (w (n + 1)) (w (n + l)) :=
    fun n hn l h1 h2 => e4 n (Finset.mem_range.mpr hn) l (Finset.mem_range.mpr (by omega)) h1
  have hwc : ConvPoly w 5 := pg_conv_of_pos (by norm_num) hwp hpos
  have n0 : ‖rvRot (v 3) 1 s (v 0)‖ = ‖v 0‖ := rv_norm a3 hσ s (v 0)
  have n4 : ‖rvRot (v 3) 1 s (v 4)‖ = ‖v 4‖ := rv_norm a3 hσ s (v 4)
  have hwQ : w ∈ PG 5 loP hiP5 3.01 := by
    refine pg_mem_of (by norm_num) (fun n => rfl) hiP5_per hwp fun n hn5 =>
      ⟨?_, ?_, fun l hl1 hl2 => (e3 n (Finset.mem_range.mpr hn5) l (Finset.mem_range.mpr (by omega)) hl1 hl2).le,
        fun l hl1 hl2 => (hpos n hn5 l hl1 hl2).le⟩
    · interval_cases n
      · rw [w0, n0]; exact hn 0
      · rw [w1]; exact hn 1
      · rw [w2]; exact hn 2
      · rw [w3]; exact hn 3
      · rw [w4, n4]; exact hn 4
    · have h2 : (2 : ℝ) ≤ 2 * h0 := by rw [hh]; norm_num
      show 2 ≤ dist (w n) (w (n + 1)) ∧ dist (w n) (w (n + 1)) ≤ hiP5 n
      interval_cases n
      · rw [w0, show (0 : ℕ) + 1 = 1 from rfl, w1, hiP5_0]
        exact ⟨e2.le, e1.le⟩
      · rw [w1, show (1 : ℕ) + 1 = 2 from rfl, w2, hiP5_ne (by norm_num), e12]
        exact ⟨le_rfl, h2⟩
      · rw [w2, show (2 : ℕ) + 1 = 3 from rfl, w3, hiP5_ne (by norm_num), e23]
        exact ⟨le_rfl, h2⟩
      · rw [w3, show (3 : ℕ) + 1 = 4 from rfl, w4, hiP5_ne (by norm_num), rv_dist_axis a3 hσ, e34]
        exact ⟨le_rfl, h2⟩
      · rw [w4, show (4 : ℕ) + 1 = 5 from rfl, w5, hiP5_ne (by norm_num), rv_dist a3 hσ, e40]
        exact ⟨le_rfl, h2⟩
  have hLw : LFan w 5 := pg_lfan hwQ hwc (fun n => le_refl (2 : ℝ)) (by norm_num)
  have hLv : LFan v 5 := pg_lfan hv hc (fun n => le_refl (2 : ℝ)) (by norm_num)
  -- `τ` in the fan from `v 3`
  have f1 : ‖rvRot (v 3) 1 s (v 0) - v 3‖ = ‖v 0 - v 3‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm, rv_dist_axis a3 hσ, dist_comm]
  have f2 : ‖rvRot (v 3) 1 s (v 0) - rvRot (v 3) 1 s (v 4)‖ = ‖v 0 - v 4‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, rv_dist a3 hσ]
  have f3 : ‖v 3 - rvRot (v 3) 1 s (v 4)‖ = ‖v 3 - v 4‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, rv_dist_axis a3 hσ]
  have eq1 : sx (rvRot (v 3) 1 s (v 4)) (v 3) (rvRot (v 3) 1 s (v 0)) = sx (v 4) (v 3) (v 0) := by
    simp only [sx, n0, n4, f1, f2, f3]
  -- the triangle `v 3, v 0, v 1`: only the edge `|v 0 - v 1|` changes
  have hlt : tauTri (sx (rvRot (v 3) 1 s (v 0)) (v 3) (v 1)) < tauTri (sx (v 0) (v 3) (v 1)) := by
    rw [q4_tauTri_cyc (rvRot (v 3) 1 s (v 0)) (v 3) (v 1), tauTri_swap (v 3) (rvRot (v 3) 1 s (v 0)) (v 1),
      q4_tauTri_cyc (v 0) (v 3) (v 1), tauTri_swap (v 3) (v 0) (v 1)]
    have hD : 0 < (sx (v 3) (rvRot (v 3) 1 s (v 0)) (v 1)).delta := by
      have h := hpos 0 (by norm_num) 3 (by norm_num) (by norm_num)
      rw [show (0 : ℕ) + 1 = 1 from rfl, show (0 : ℕ) + 3 = 3 from rfl, w0, w1, w3] at h
      have e : det3 (v 3) (rvRot (v 3) 1 s (v 0)) (v 1) = det3 (rvRot (v 3) 1 s (v 0)) (v 1) (v 3) := by
        unfold det3; ring
      rw [delta_eq, e]
      positivity
    have hD' : 0 < (sx (v 3) (v 0) (v 1)).delta := by
      rw [delta_eq]
      positivity
    simp only [SX.delta, sx, n0, f1] at hD hD' ⊢
    have g13 : ‖v 1 - v 3‖ = dist (v 1) (v 3) := (dist_eq_norm _ _).symm
    have g03 : ‖v 0 - v 3‖ = dist (v 3) (v 0) := by rw [← dist_eq_norm, dist_comm]
    have g10 : ‖v 1 - v 0‖ = dist (v 0) (v 1) := by rw [← dist_eq_norm, dist_comm]
    have g1r : ‖v 1 - rvRot (v 3) 1 s (v 0)‖ = dist (rvRot (v 3) 1 s (v 0)) (v 1) := by
      rw [← dist_eq_norm, dist_comm]
    rw [g13, g03, g1r] at hD
    rw [g13, g03, g10] at hD'
    rw [g13, g03, g10, g1r]
    rw [h01] at hD' ⊢
    have hd0 := dist_nonneg (x := rvRot (v 3) 1 s (v 0)) (y := v 1)
    exact lat134_mono h134 (norm_sq_box (hn 3).1 (hn 3).2) (norm_sq_box (hn 0).1 (hn 0).2)
      (norm_sq_box (hn 1).1 (hn 1).2) (by nlinarith) (by nlinarith) (by norm_num)
      ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ hD hD'
  -- the contradiction with the minimality of `v`
  have hτw : tauP w 5 < tauP v 5 := by
    rw [p5_fan3 hLw, p5_fan3 hLv, w0, w1, w2, w3, w4, eq1]
    linarith
  have h := hmin w hwQ
  rw [tauD_eq_tauP hc, tauD_eq_tauP hwc] at h
  linarith

end Kepler

#print axioms Kepler.p5e
