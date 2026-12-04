import Kepler.Analytic.Local.PStr5Y

/-!
# `P5str`: the ear rotation for the edge `v 2 v 3` opposite to the straight vertex (Section 7, "684")

**`ps5_earCD`**: at a minimizer in the normal form with all diagonals `> 3.01`, the edges at `v 0` and the edges
`v 1 v 2`, `v 3 v 4` standard, `|v 2 - v 3| = 2`. The ear `v 1, v 2` is turned about `ℝ v 0` (the sense that shortens
`|v 2 - v 3|`); `v 0` becomes strictly convex, and in the fan from `v 0` only `τ_tri(v 0, v 2, v 3)` changes.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- `v` with the vertices `v 1`, `v 2` replaced by `y`, `z`. -/
def rep12 (v : ℕ → R3) (y z : R3) : ℕ → R3 := fun n => if n % 5 = 1 then y else if n % 5 = 2 then z else v n

theorem rep12_1 (v : ℕ → R3) (y z : R3) : rep12 v y z 1 = y := rfl
theorem rep12_2 (v : ℕ → R3) (y z : R3) : rep12 v y z 2 = z := rfl
theorem rep12_ne {v : ℕ → R3} {y z : R3} {n : ℕ} (h1 : n % 5 ≠ 1) (h2 : n % 5 ≠ 2) : rep12 v y z n = v n := by
  unfold rep12; rw [if_neg h1, if_neg h2]

theorem rep12_per (v : ℕ → R3) (y z : R3) (hp : ∀ n, v (n + 5) = v n) (n : ℕ) :
    rep12 v y z (n + 5) = rep12 v y z n := by
  simp only [rep12, Nat.add_mod_right, hp]

theorem rep12_self {v : ℕ → R3} (hp : ∀ n, v (n + 5) = v n) (n : ℕ) : rep12 v (v 1) (v 2) n = v n := by
  have hm := pg_rep_mod hp n 0
  simp only [add_zero] at hm
  unfold rep12
  split_ifs with h1 h2
  · rw [hm, h1]
  · rw [hm, h2]
  · rfl

theorem subP25_qd {v : ℕ → R3} (hp : ∀ n, v (n + 5) = v n) : subP v 2 5 = qd (v 2) (v 3) (v 4) (v 0) := by
  have v5 : v 5 = v 0 := by simpa using hp 0
  funext n
  unfold subP qd
  have h4 : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with e | e | e | e <;>
    simp [show 5 - 2 + 1 = 4 from rfl, e, v5]

set_option maxHeartbeats 4000000 in
/-- **The ear rotation for the edge `v 2 v 3`**: at a minimizer, `|v 2 - v 3| = 2`. -/
theorem ps5_earCD (h134 : Ineq.Entry0134) {m : ℕ} {v : ℕ → R3} {α β : ℝ} (h : P5NF m v α β)
    (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5)
    (hsd : ∀ n l, 2 ≤ l → l + 2 ≤ 5 → 3.01 < dist (v n) (v (n + l)))
    (hS4 : dist (v 4) (v 0) ≤ 2 * h0) (hS0 : dist (v 0) (v 1) ≤ 2 * h0) (h12 : dist (v 1) (v 2) ≤ 2 * h0)
    (h34 : dist (v 3) (v 4) ≤ 2 * h0) : dist (v 2) (v 3) = 2 := by
  by_contra hne
  have hp := h.per
  have h23 : 2 < dist (v 2) (v 3) := lt_of_le_of_ne (h.edge 2).1 (Ne.symm hne)
  have a0 : v 0 ≠ 0 := fun h0' => by have := (h.nrm 0).1; rw [h0', norm_zero] at this; norm_num at this
  have hσ : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have d023 : 0 < det3 (v 0) (v 2) (v 3) := by
    have t := h.pos (n := 2) (l := 3) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    rw [show (2 : ℕ) + 1 = 3 from rfl, show (2 : ℕ) + 3 = 5 from rfl, h.v5] at t
    have e : det3 (v 0) (v 2) (v 3) = det3 (v 2) (v 3) (v 0) := by simp only [det3]; ring
    rw [e]; exact t
  have d402 : 0 < det3 (v 4) (v 0) (v 2) := by
    have t := h.pos (n := 4) (l := 3) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    rwa [show (4 : ℕ) + 1 = 5 from rfl, show (4 : ℕ) + 3 = 7 from rfl, h.v5, h.v7] at t
  set R : ℝ → R3 → R3 := fun s x => rvRot (v 0) 1 s x with hR
  have E1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), dist (R s (v 2)) (v 3) < dist (v 2) (v 3) :=
    rv_dir a0 hσ (by rw [one_mul]; exact d023)
  have hF : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hRc : ∀ x, Continuous fun s => R s x := fun x => rv_cont _ _ _
  have hR0 : ∀ x, R 0 x = x := fun x => rv_zero _ _ _
  have nR : ∀ s x, ‖R s x‖ = ‖x‖ := fun s x => rv_norm a0 hσ s x
  have dR : ∀ s x y, dist (R s x) (R s y) = dist x y := fun s x y => rv_dist a0 hσ s x y
  have dRa : ∀ s x, dist (v 0) (R s x) = dist (v 0) x := fun s x => rv_dist_axis a0 hσ s x
  -- the straight vertex becomes strictly convex
  have hlin : ∀ (x p q : R3) (c1 c2 : ℝ),
      det3 (v 4) (v 0) (x + c1 • p + c2 • q) = det3 (v 4) (v 0) x + c1 * det3 (v 4) (v 0) p +
        c2 * det3 (v 4) (v 0) q := by
    intros; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hz : det3 (v 4) (v 0) (v 1) = 0 := by
    rw [h.str]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  set K1 := det3 (v 4) (v 0) (perpTo (v 0) (v 1)) with hK1
  set K2 := det3 (v 4) (v 0) ((1 / ‖v 0‖) • cross (v 0) (v 1)) with hK2
  have hK2pos : 0 < K2 := by
    have e1 : K2 = (1 / ‖v 0‖) * ⟪cross (v 0) (v 1), cross (v 4) (v 0)⟫ := by
      rw [hK2, det3_eq_inner_cross, real_inner_smul_left]
    rw [e1, inner_cross_cross]
    have i1 : ⟪v 0, v 4⟫ = α * ‖v 4‖ ^ 2 + β * ⟪v 1, v 4⟫ := by
      rw [h.str, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have i2 : ⟪v 1, v 0⟫ = α * ⟪v 1, v 4⟫ + β * ‖v 1‖ ^ 2 := by
      rw [h.str, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have i3 : ⟪v 0, v 0⟫ = α ^ 2 * ‖v 4‖ ^ 2 + 2 * α * β * ⟪v 1, v 4⟫ + β ^ 2 * ‖v 1‖ ^ 2 := by
      rw [h.str]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_self_eq_norm_sq (v 4), real_inner_self_eq_norm_sq (v 1), real_inner_comm (v 4) (v 1)]
      ring
    rw [i1, i2, i3]
    have iG : Indep2 (v 4) (v 1) := indep_of_det12 h.dABC.ne'
    have hG : 0 < ‖v 4‖ ^ 2 * ‖v 1‖ ^ 2 - ⟪v 1, v 4⟫ ^ 2 := by
      have hcs := real_inner_mul_inner_self_le (v 4) (v 1)
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
      have hne' : ‖v 4‖ ^ 2 * ‖v 1‖ ^ 2 - ⟪v 4, v 1⟫ ^ 2 ≠ 0 := iG
      rw [real_inner_comm] at hne' hcs
      rcases lt_or_eq_of_le (show 0 ≤ ‖v 4‖ ^ 2 * ‖v 1‖ ^ 2 - ⟪v 1, v 4⟫ ^ 2 by nlinarith) with h1 | h1
      · exact h1
      · exact absurd h1.symm hne'
    have hn0 : 0 < ‖v 0‖ := norm_pos_iff.mpr a0
    have e2 : (α * ‖v 4‖ ^ 2 + β * ⟪v 1, v 4⟫) * (α * ⟪v 1, v 4⟫ + β * ‖v 1‖ ^ 2) -
        (α ^ 2 * ‖v 4‖ ^ 2 + 2 * α * β * ⟪v 1, v 4⟫ + β ^ 2 * ‖v 1‖ ^ 2) * ⟪v 1, v 4⟫ =
        α * β * (‖v 4‖ ^ 2 * ‖v 1‖ ^ 2 - ⟪v 1, v 4⟫ ^ 2) := by ring
    rw [e2]
    have := mul_pos (mul_pos h.ha h.hb) hG
    positivity
  have hdet : ∀ s, det3 (v 4) (v 0) (R s (v 1)) = (2 * s / (1 + s ^ 2)) * (K2 - s * K1) := by
    intro s
    have e : R s (v 1) = v 1 + (-(2 * s ^ 2) / (1 + s ^ 2)) • perpTo (v 0) (v 1) +
        (2 * s / (1 + s ^ 2)) • ((1 / ‖v 0‖) • cross (v 0) (v 1)) := rfl
    rw [e, hlin, hz]
    have h1s : (1 + s ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  have ES : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < det3 (v 4) (v 0) (R s (v 1)) := by
    have hc : Continuous fun s : ℝ => K2 - s * K1 := by fun_prop
    filter_upwards [q4_evF hF hc (by simp only [zero_mul, sub_zero]; exact hK2pos), self_mem_nhdsWithin]
      with s hs1 hs2
    rw [hdet s]
    have hs : 0 < s := hs2
    positivity
  -- the deformation
  set w : ℝ → ℕ → R3 := fun s => rep12 v (R s (v 1)) (R s (v 2)) with hwdef
  have hw0 : ∀ n, w 0 n = v n := fun n => by simp only [hwdef, hR0]; exact rep12_self hp n
  have hwc : ∀ n, Continuous fun s => w s n := by
    intro n
    by_cases h1 : n % 5 = 1
    · simp only [hwdef, rep12, h1, if_true]; exact hRc _
    by_cases h2 : n % 5 = 2
    · simp only [hwdef, rep12, h1, h2, if_true, if_false]; exact hRc _
    · simp only [hwdef, rep12, h1, h2, if_false]; exact continuous_const
  have hwp : ∀ s n, w s (n + 5) = w s n := fun s n => rep12_per v _ _ hp n
  have hS' : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < det3 (w s 4) (w s 0) (w s 1) := by
    filter_upwards [ES] with s hs
    show 0 < det3 (rep12 v (R s (v 1)) (R s (v 2)) 4) (rep12 v (R s (v 1)) (R s (v 2)) 0)
      (rep12 v (R s (v 1)) (R s (v 2)) 1)
    rw [rep12_ne (by norm_num) (by norm_num), rep12_ne (by norm_num) (by norm_num), rep12_1]
    exact hs
  have E2 := q4_evF hF (f := fun s => dist (R s (v 2)) (v 3)) ((hRc _).dist continuous_const)
    (by simp only [hR0]; exact h23)
  have hmem := ps5_ev_mem h hsd hw0 hwc hwp hF
    (fun n hn => Filter.Eventually.of_forall fun s => by
      interval_cases n
      · show 2 ≤ ‖rep12 v (R s (v 1)) (R s (v 2)) 0‖ ∧ ‖rep12 v (R s (v 1)) (R s (v 2)) 0‖ ≤ 2 * h0
        rw [rep12_ne (by norm_num) (by norm_num)]; exact h.nrm 0
      · show 2 ≤ ‖rep12 v (R s (v 1)) (R s (v 2)) 1‖ ∧ ‖rep12 v (R s (v 1)) (R s (v 2)) 1‖ ≤ 2 * h0
        rw [rep12_1, nR]; exact h.nrm 1
      · show 2 ≤ ‖rep12 v (R s (v 1)) (R s (v 2)) 2‖ ∧ ‖rep12 v (R s (v 1)) (R s (v 2)) 2‖ ≤ 2 * h0
        rw [rep12_2, nR]; exact h.nrm 2
      · show 2 ≤ ‖rep12 v (R s (v 1)) (R s (v 2)) 3‖ ∧ ‖rep12 v (R s (v 1)) (R s (v 2)) 3‖ ≤ 2 * h0
        rw [rep12_ne (by norm_num) (by norm_num)]; exact h.nrm 3
      · show 2 ≤ ‖rep12 v (R s (v 1)) (R s (v 2)) 4‖ ∧ ‖rep12 v (R s (v 1)) (R s (v 2)) 4‖ ≤ 2 * h0
        rw [rep12_ne (by norm_num) (by norm_num)]; exact h.nrm 4)
    (fun n hn => by
      filter_upwards [E1, E2] with s s1 s2
      interval_cases n
      · show 2 ≤ dist (rep12 v (R s (v 1)) (R s (v 2)) 0) (rep12 v (R s (v 1)) (R s (v 2)) 1) ∧
          dist (rep12 v (R s (v 1)) (R s (v 2)) 0) (rep12 v (R s (v 1)) (R s (v 2)) 1) ≤ hiS m 0
        rw [rep12_ne (by norm_num) (by norm_num), rep12_1, dRa]; exact ⟨(h.edge 0).1, h.edge_hi 0⟩
      · show 2 ≤ dist (rep12 v (R s (v 1)) (R s (v 2)) 1) (rep12 v (R s (v 1)) (R s (v 2)) 2) ∧
          dist (rep12 v (R s (v 1)) (R s (v 2)) 1) (rep12 v (R s (v 1)) (R s (v 2)) 2) ≤ hiS m 1
        rw [rep12_1, rep12_2, dR]; exact ⟨(h.edge 1).1, h.edge_hi 1⟩
      · show 2 ≤ dist (rep12 v (R s (v 1)) (R s (v 2)) 2) (rep12 v (R s (v 1)) (R s (v 2)) 3) ∧
          dist (rep12 v (R s (v 1)) (R s (v 2)) 2) (rep12 v (R s (v 1)) (R s (v 2)) 3) ≤ hiS m 2
        rw [rep12_2, rep12_ne (by norm_num) (by norm_num)]
        exact ⟨s2.le, le_trans s1.le (h.edge_hi 2)⟩
      · show 2 ≤ dist (rep12 v (R s (v 1)) (R s (v 2)) 3) (rep12 v (R s (v 1)) (R s (v 2)) 4) ∧ _
        rw [rep12_ne (by norm_num) (by norm_num), rep12_ne (by norm_num) (by norm_num)]
        exact ⟨(h.edge 3).1, h.edge_hi 3⟩
      · show 2 ≤ dist (rep12 v (R s (v 1)) (R s (v 2)) 4) (rep12 v (R s (v 1)) (R s (v 2)) 5) ∧ _
        rw [rep12_ne (by norm_num) (by norm_num), rep12_ne (by norm_num) (by norm_num)]
        exact ⟨(h.edge 4).1, h.edge_hi 4⟩)
    (by filter_upwards [hS'] with s hs; exact hs.le)
  have hconv := ps5_ev_conv h hw0 hwc hwp hF hS'
  obtain ⟨s, ⟨hs, hc⟩, s1, s2⟩ := ((hmem.and hconv).and (E1.and E2)).exists
  -- `τ` of the moved configuration in the fan from `v 0`
  have hcw : ConvPoly (rep12 v (R s (v 1)) (R s (v 2))) 5 := hc
  have hsub : subP (rep12 v (R s (v 1)) (R s (v 2))) 2 5 = qd (R s (v 2)) (v 3) (v 4) (v 0) := by
    rw [subP25_qd (rep12_per v _ _ hp), rep12_2, rep12_ne (by norm_num) (by norm_num),
      rep12_ne (by norm_num) (by norm_num), rep12_ne (by norm_num) (by norm_num)]
  have hcq : ConvPoly (qd (R s (v 2)) (v 3) (v 4) (v 0)) 4 := by
    have := hcw.sub (a := 2) (b := 5) (by norm_num) (by norm_num)
    rwa [hsub] at this
  have hτw : tauD (rep12 v (R s (v 1)) (R s (v 2))) 5 = tauTri (sx (R s (v 1)) (v 0) (R s (v 2))) +
      (tauTri (sx (v 4) (v 3) (v 0)) + tauTri (sx (R s (v 2)) (v 3) (v 0))) := by
    rw [tauD_eq_tauP hcw, pg_split2 (by norm_num) hcw, show 5 - 2 + 1 = 4 from rfl, hsub, q4_split13 hcq,
      qd_0, qd_1, qd_2, qd_3, rep12_1, rep12_2, rep12_ne (by norm_num) (by norm_num)]
  -- `τ` of `v` in the fan from `v 0`
  have hcv : ConvPoly (qd (v 2) (v 3) (v 4) (v 0)) 4 := qd_conv h.d2 h.d3 d402 d023
  have hτv : tauD v 5 = tauTri (sx (v 1) (v 0) (v 2)) + (tauTri (sx (v 4) (v 3) (v 0)) +
      tauTri (sx (v 2) (v 3) (v 0))) := by
    rw [ps5_split02 hp h.ha h.hb h.str h.dABC h.d1 h.d2 h.i04, subP25_qd hp, tauD_eq_tauP hcv, q4_split13 hcv,
      qd_0, qd_1, qd_2, qd_3]
  -- the rigid triangle `v 1, v 0, v 2`
  have eT : sx (R s (v 1)) (v 0) (R s (v 2)) = sx (v 1) (v 0) (v 2) := by
    have e1 : ‖R s (v 2) - v 0‖ = ‖v 2 - v 0‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm, dRa, dist_comm]
    have e2 : ‖v 0 - R s (v 1)‖ = ‖v 0 - v 1‖ := by rw [← dist_eq_norm, ← dist_eq_norm, dRa]
    have e3 : ‖R s (v 2) - R s (v 1)‖ = ‖v 2 - v 1‖ := by rw [← dist_eq_norm, ← dist_eq_norm, dR]
    simp only [sx, nR, e1, e2, e3]
  rw [eT] at hτw
  -- the triangle `v 0, v 2, v 3`: "684"
  set u := R s (v 2) with hu
  have hlt : tauTri (sx u (v 3) (v 0)) < tauTri (sx (v 2) (v 3) (v 0)) := by
    rw [q4_tauTri_cyc u (v 3) (v 0), q4_tauTri_cyc (v 3) (v 0) u, q4_tauTri_cyc (v 2) (v 3) (v 0),
      q4_tauTri_cyc (v 3) (v 0) (v 2)]
    have hdu : 0 < det3 (v 0) u (v 3) := by
      have t := hcq.convex 3 2 le_rfl (by norm_num)
      rwa [show (3 : ℕ) + 1 = 4 from rfl, show (3 : ℕ) + 2 = 5 from rfl, qd_3, qd_4, qd_5] at t
    have hD : 0 < (sx (v 0) u (v 3)).delta := by rw [delta_eq]; have := hdu.ne'; positivity
    have hD' : 0 < (sx (v 0) (v 2) (v 3)).delta := by rw [delta_eq]; have := d023.ne'; positivity
    have nu : ‖u‖ = ‖v 2‖ := nR s (v 2)
    have hu0 : ‖u - v 0‖ = ‖v 2 - v 0‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm, dist_comm (v 2)]; exact dRa s (v 2)
    simp only [SX.delta, sx, nu, hu0] at hD hD' ⊢
    have h44 : ‖v 3 - u‖ ^ 2 < ‖v 3 - v 2‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm (v 3), dist_comm (v 3)]
      exact ps_sq_lt dist_nonneg s1
    have hb4 : 4 ≤ ‖v 3 - u‖ ^ 2 := q4_sq_ge4 (by rw [← dist_eq_norm, dist_comm]; linarith)
    have b4' : ‖v 3 - v 2‖ ^ 2 ≤ 3.01 * 3.01 :=
      q4_sq_le301 (norm_nonneg _) (by rw [← dist_eq_norm, dist_comm]; exact (h.edge 2).2)
    have l5 : 2.38 * 2.38 ≤ latPr (‖v 0‖ ^ 2) (‖v 3‖ ^ 2) (‖v 3 - v 0‖ ^ 2) ∧
        latPr (‖v 0‖ ^ 2) (‖v 3‖ ^ 2) (‖v 3 - v 0‖ ^ 2) ≤ 15.53 := by
      refine ⟨q4_latPr_diag (norm_sq_box (h.nrm 0).1 (h.nrm 0).2) (norm_sq_box (h.nrm 3).1 (h.nrm 3).2)
        (q4_sq_ge9 (by rw [← dist_eq_norm, dist_comm]; linarith [h.diag3 0])), ?_⟩
      rw [norm_sub_rev]
      exact ps_latPr15 (h.nrm 0) (h.nrm 4) (h.nrm 3) (by rw [dist_comm]; exact hS4) (by rw [dist_comm]; exact h34)
    have l6 : 2.38 * 2.38 ≤ latPr (‖v 0‖ ^ 2) (‖v 2‖ ^ 2) (‖v 2 - v 0‖ ^ 2) ∧
        latPr (‖v 0‖ ^ 2) (‖v 2‖ ^ 2) (‖v 2 - v 0‖ ^ 2) ≤ 15.53 := by
      refine ⟨q4_latPr_diag (norm_sq_box (h.nrm 0).1 (h.nrm 0).2) (norm_sq_box (h.nrm 2).1 (h.nrm 2).2)
        (q4_sq_ge9 (by rw [← dist_eq_norm, dist_comm]; linarith [h.diag 0])), ?_⟩
      rw [norm_sub_rev]
      exact ps_latPr15 (h.nrm 0) (h.nrm 1) (h.nrm 2) hS0 h12
    exact lat134_mono_pr h134 (norm_sq_box (h.nrm 0).1 (h.nrm 0).2) (norm_sq_box (h.nrm 2).1 (h.nrm 2).2)
      (norm_sq_box (h.nrm 3).1 (h.nrm 3).2) hb4 h44 b4' l5 l6 hD hD'
  have hle := hmin _ hs
  rw [hτw, hτv] at hle
  linarith

end Kepler

#print axioms Kepler.ps5_earCD
