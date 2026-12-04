import Kepler.Analytic.Local.PStr5One
import Kepler.Analytic.Local.PStr5V

/-!
# `P5str`: the claim `P5DS` (Section 7, "684")

Let `v` be a minimizer in the normal form (`v 0 = α v 4 + β v 1`) with all diagonals `> 3.01`, `|v 0| = 2`, the edge
`v 0 v 1` longer than `2h₀` and the edges `v 1 v 2`, `v 2 v 3`, `v 3 v 4` of length `2`.

* **`ps5_earS`**: the dihedral angle at `v 1` between `v 4` and `v 3` is at most `π/2`. Otherwise turn the ear
  `v 4, v 0` rigidly about the axis `ℝ v 3` in the sense that shortens `|v 0 - v 1|`: the vertex `v 0` becomes strictly
  convex (`det(R v 4, R v 0, v 1) = β (2s/(1+s²)) (det(R v 4, Q, v 1) - s det(R v 4, P, v 1))` with `P`, `Q` the
  components of the rotation, and `det(v 4, Q, v 1) = (⟨v 4, v 1⟩⟨v 1, v 3⟩ - |v 1|²⟨v 4, v 3⟩)/|v 3| > 0`). In the
  fan from `v 3` (`ps_quad_flip`: the two slices of the quadrilateral `v 0, v 1, v 2, v 3`) the triangle `v 3, v 4, v 0`
  moves rigidly and only `τ_tri(v 3, v 0, v 1)` changes; it decreases by "684" (`lat134_mono_pr`).
* With the dihedral angle at most `π/2`, `ps5_CDac` gives `|v 2 - v 3| > 2`, a contradiction.

**`p5DS`**: `P5DS` from entry `6843920790`; **`p5One_ent`**: `P5One` from the entries and the closed-set versions of
`4M6`, `4M7`, `4M8` (`p5One_of` with `p5DS`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- The rotation about an axis is linear. -/
theorem rv_lin (a : R3) (σ s : ℝ) (x y : R3) (c d : ℝ) :
    rvRot a σ s (c • x + d • y) = c • rvRot a σ s x + d • rvRot a σ s y := by
  simp only [rvRot, latU, qs_perp_lin, cross_add_smul]
  module

/-- `v` with the vertices `v 4`, `v 0` replaced by `y`, `z`. -/
def rep40 (v : ℕ → R3) (y z : R3) : ℕ → R3 := fun n => if n % 5 = 4 then y else if n % 5 = 0 then z else v n

theorem rep40_4 (v : ℕ → R3) (y z : R3) : rep40 v y z 4 = y := rfl
theorem rep40_0 (v : ℕ → R3) (y z : R3) : rep40 v y z 0 = z := rfl
theorem rep40_5 (v : ℕ → R3) (y z : R3) : rep40 v y z 5 = z := rfl
theorem rep40_ne {v : ℕ → R3} {y z : R3} {n : ℕ} (h4 : n % 5 ≠ 4) (hz : n % 5 ≠ 0) : rep40 v y z n = v n := by
  unfold rep40; rw [if_neg h4, if_neg hz]

theorem rep40_per (v : ℕ → R3) (y z : R3) (hp : ∀ n, v (n + 5) = v n) (n : ℕ) :
    rep40 v y z (n + 5) = rep40 v y z n := by
  simp only [rep40, Nat.add_mod_right, hp]

theorem rep40_self {v : ℕ → R3} (hp : ∀ n, v (n + 5) = v n) (n : ℕ) : rep40 v (v 4) (v 0) n = v n := by
  have hm := pg_rep_mod hp n 0
  simp only [add_zero] at hm
  unfold rep40
  split_ifs with h4 hz
  · rw [hm, h4]
  · rw [hm, hz]
  · rfl

/-- **The two slices of a strictly convex quadrilateral** `X, b, c, d`. -/
theorem ps_quad_flip {X b c d : R3} (h1 : ConvPoly (qd X b c d) 4) (h2 : ConvPoly (qd b c d X) 4) :
    tauTri (sx b X c) + tauTri (sx c d X) = tauTri (sx c b d) + tauTri (sx d X b) := by
  have e1 := q4_split13 h1
  have e2 := q4_split13 h2
  have e3 := qd_rot X b c d
  rw [tauD_eq_tauP h2, tauD_eq_tauP h1] at e3
  simp only [qd_0, qd_1, qd_2, qd_3] at e1 e2
  rw [tauTri_swap b c X, q4_tauTri_cyc c d X, tauTri_swap d c X, ← q4_tauTri_cyc b d X, ← q4_tauTri_cyc X b d]
  linarith

set_option maxHeartbeats 4000000 in
/-- **The ear rotation of the straight vertex**: at a minimizer with all diagonals `> 3.01`, the edges `v 4 v 0`,
`v 1 v 2`, `v 2 v 3`, `v 3 v 4` standard and `|v 0 - v 1| > 2`, the dihedral angle at `v 1` between `v 4` and `v 3` is
at most `π/2`. -/
theorem ps5_earS (h134 : Ineq.Entry0134) {m : ℕ} {v : ℕ → R3} {α β : ℝ} (h : P5NF m v α β)
    (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5)
    (hsd : ∀ n l, 2 ≤ l → l + 2 ≤ 5 → 3.01 < dist (v n) (v (n + l)))
    (hS4 : dist (v 4) (v 0) ≤ 2 * h0) (h01 : 2 < dist (v 0) (v 1)) (h12 : dist (v 1) (v 2) ≤ 2 * h0)
    (h23 : dist (v 2) (v 3) ≤ 2 * h0) (h34 : dist (v 3) (v 4) ≤ 2 * h0) :
    ⟪v 4, v 1⟫ * ⟪v 1, v 3⟫ ≤ ‖v 1‖ ^ 2 * ⟪v 4, v 3⟫ := by
  by_contra hob
  push Not at hob
  have hp := h.per
  have a3 : v 3 ≠ 0 := fun h0' => by have := (h.nrm 3).1; rw [h0', norm_zero] at this; norm_num at this
  have hσ : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  -- determinants of `v`
  have d301 : 0 < det3 (v 3) (v 0) (v 1) := by
    have t := h.pos (n := 0) (l := 3) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    rw [show (0 : ℕ) + 1 = 1 from rfl, show (0 : ℕ) + 3 = 3 from rfl] at t
    have e : det3 (v 3) (v 0) (v 1) = det3 (v 0) (v 1) (v 3) := by simp only [det3]; ring
    rw [e]; exact t
  have d230 : 0 < det3 (v 2) (v 3) (v 0) := by
    have t := h.pos (n := 2) (l := 3) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    rwa [show (2 : ℕ) + 1 = 3 from rfl, show (2 : ℕ) + 3 = 5 from rfl, h.v5] at t
  have d023 : 0 < det3 (v 0) (v 2) (v 3) := by
    have e : det3 (v 0) (v 2) (v 3) = det3 (v 2) (v 3) (v 0) := by simp only [det3]; ring
    rw [e]; exact d230
  have d402 : 0 < det3 (v 4) (v 0) (v 2) := by
    have t := h.pos (n := 4) (l := 3) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    rwa [show (4 : ℕ) + 1 = 5 from rfl, show (4 : ℕ) + 3 = 7 from rfl, h.v5, h.v7] at t
  -- the rotation about `ℝ v 3`
  set R : ℝ → R3 → R3 := fun s x => rvRot (v 3) 1 s x with hR
  have E1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), dist (R s (v 0)) (v 1) < dist (v 0) (v 1) :=
    rv_dir a3 hσ (by rw [one_mul]; exact d301)
  have hF : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hRc : ∀ x, Continuous fun s => R s x := fun x => rv_cont _ _ _
  have hR0 : ∀ x, R 0 x = x := fun x => rv_zero _ _ _
  have nR : ∀ s x, ‖R s x‖ = ‖x‖ := fun s x => rv_norm a3 hσ s x
  have dR : ∀ s x y, dist (R s x) (R s y) = dist x y := fun s x y => rv_dist a3 hσ s x y
  have dRa : ∀ s x, dist (v 3) (R s x) = dist (v 3) x := fun s x => rv_dist_axis a3 hσ s x
  -- the straight vertex becomes strictly convex
  set P := perpTo (v 3) (v 1) with hP
  set Q := (1 / ‖v 3‖) • cross (v 3) (v 1) with hQ
  have hlin3 : ∀ (X p q : R3) (c1 c2 : ℝ), det3 X (v 1 + c1 • p + c2 • q) (v 1) =
      c1 * det3 X p (v 1) + c2 * det3 X q (v 1) := by
    intros; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hdet : ∀ s, det3 (R s (v 4)) (R s (v 0)) (v 1) =
      β * ((2 * s / (1 + s ^ 2)) * (det3 (R s (v 4)) Q (v 1) - s * det3 (R s (v 4)) P (v 1))) := by
    intro s
    have e0 : R s (v 0) = α • R s (v 4) + β • R s (v 1) := by
      show rvRot (v 3) 1 s (v 0) = α • rvRot (v 3) 1 s (v 4) + β • rvRot (v 3) 1 s (v 1)
      rw [h.str]; exact rv_lin _ _ _ _ _ _ _
    have e1 : det3 (R s (v 4)) (α • R s (v 4) + β • R s (v 1)) (v 1) =
        β * det3 (R s (v 4)) (R s (v 1)) (v 1) := by
      simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have e2 : R s (v 1) = v 1 + (-(2 * s ^ 2) / (1 + s ^ 2)) • P + (2 * s / (1 + s ^ 2)) • Q := rfl
    rw [e0, e1, e2, hlin3]
    ring
  have hdc : Continuous (fun p : R3 × R3 × R3 => det3 p.1 p.2.1 p.2.2) := by unfold det3; fun_prop
  have cont3 : ∀ f g k : ℝ → R3, Continuous f → Continuous g → Continuous k →
      Continuous fun s => det3 (f s) (g s) (k s) := fun f g k hf hg hk =>
    hdc.comp (hf.prodMk (hg.prodMk hk))
  have hgc : Continuous fun s : ℝ => det3 (R s (v 4)) Q (v 1) - s * det3 (R s (v 4)) P (v 1) :=
    (cont3 _ _ _ (hRc (v 4)) continuous_const continuous_const).sub
      (continuous_id.mul (cont3 _ _ _ (hRc (v 4)) continuous_const continuous_const))
  have hg0 : 0 < det3 (R 0 (v 4)) Q (v 1) - 0 * det3 (R 0 (v 4)) P (v 1) := by
    rw [hR0, zero_mul, sub_zero]
    have e1 : det3 (v 4) Q (v 1) = (1 / ‖v 3‖) * det3 (v 4) (cross (v 3) (v 1)) (v 1) := by
      rw [hQ]; simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e1, det3_eq_inner_cross, cross_cross, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have h3 : 0 < 1 / ‖v 3‖ := one_div_pos.mpr (norm_pos_iff.mpr a3)
    exact mul_pos h3 (by linarith)
  have ES : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < det3 (R s (v 4)) (R s (v 0)) (v 1) := by
    filter_upwards [q4_evF hF hgc hg0, self_mem_nhdsWithin] with s hs1 hs2
    rw [hdet s]
    have hs : (0 : ℝ) < s := hs2
    have hs1' : 0 < det3 (R s (v 4)) Q (v 1) - s * det3 (R s (v 4)) P (v 1) := hs1
    exact mul_pos h.hb (mul_pos (by positivity) hs1')
  -- the deformation
  set w : ℝ → ℕ → R3 := fun s => rep40 v (R s (v 4)) (R s (v 0)) with hwdef
  have hw0 : ∀ n, w 0 n = v n := fun n => by simp only [hwdef, hR0]; exact rep40_self hp n
  have hwc : ∀ n, Continuous fun s => w s n := by
    intro n
    by_cases hn4 : n % 5 = 4
    · simp only [hwdef, rep40, hn4, if_true]; exact hRc _
    by_cases hn0 : n % 5 = 0
    · simp only [hwdef, rep40, hn0, if_true]; exact hRc _
    · simp only [hwdef, rep40, hn4, hn0, if_false]; exact continuous_const
  have hwp : ∀ s n, w s (n + 5) = w s n := fun s n => rep40_per v _ _ hp n
  have hS' : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < det3 (w s 4) (w s 0) (w s 1) := by
    filter_upwards [ES] with s hs
    show 0 < det3 (rep40 v (R s (v 4)) (R s (v 0)) 4) (rep40 v (R s (v 4)) (R s (v 0)) 0)
      (rep40 v (R s (v 4)) (R s (v 0)) 1)
    rw [rep40_4, rep40_0, rep40_ne (by norm_num) (by norm_num)]
    exact hs
  have E2 := q4_evF hF (c := 2) (f := fun s => dist (R s (v 0)) (v 1)) ((hRc _).dist continuous_const)
    (by simp only [hR0]; exact h01)
  have hmem := ps5_ev_mem h hsd hw0 hwc hwp hF
    (fun n hn => Filter.Eventually.of_forall fun s => by
      interval_cases n
      · show 2 ≤ ‖rep40 v (R s (v 4)) (R s (v 0)) 0‖ ∧ ‖rep40 v (R s (v 4)) (R s (v 0)) 0‖ ≤ 2 * h0
        rw [rep40_0, nR]; exact h.nrm 0
      · show 2 ≤ ‖rep40 v (R s (v 4)) (R s (v 0)) 1‖ ∧ ‖rep40 v (R s (v 4)) (R s (v 0)) 1‖ ≤ 2 * h0
        rw [rep40_ne (by norm_num) (by norm_num)]; exact h.nrm 1
      · show 2 ≤ ‖rep40 v (R s (v 4)) (R s (v 0)) 2‖ ∧ ‖rep40 v (R s (v 4)) (R s (v 0)) 2‖ ≤ 2 * h0
        rw [rep40_ne (by norm_num) (by norm_num)]; exact h.nrm 2
      · show 2 ≤ ‖rep40 v (R s (v 4)) (R s (v 0)) 3‖ ∧ ‖rep40 v (R s (v 4)) (R s (v 0)) 3‖ ≤ 2 * h0
        rw [rep40_ne (by norm_num) (by norm_num)]; exact h.nrm 3
      · show 2 ≤ ‖rep40 v (R s (v 4)) (R s (v 0)) 4‖ ∧ ‖rep40 v (R s (v 4)) (R s (v 0)) 4‖ ≤ 2 * h0
        rw [rep40_4, nR]; exact h.nrm 4)
    (fun n hn => by
      filter_upwards [E1, E2] with s s1 s2
      have s2' : 2 < dist (R s (v 0)) (v 1) := s2
      interval_cases n
      · show 2 ≤ dist (rep40 v (R s (v 4)) (R s (v 0)) 0) (rep40 v (R s (v 4)) (R s (v 0)) 1) ∧
          dist (rep40 v (R s (v 4)) (R s (v 0)) 0) (rep40 v (R s (v 4)) (R s (v 0)) 1) ≤ hiS m 0
        rw [rep40_0, rep40_ne (by norm_num) (by norm_num)]
        exact ⟨s2'.le, le_trans s1.le (h.edge_hi 0)⟩
      · show 2 ≤ dist (rep40 v (R s (v 4)) (R s (v 0)) 1) (rep40 v (R s (v 4)) (R s (v 0)) 2) ∧
          dist (rep40 v (R s (v 4)) (R s (v 0)) 1) (rep40 v (R s (v 4)) (R s (v 0)) 2) ≤ hiS m 1
        rw [rep40_ne (by norm_num) (by norm_num), rep40_ne (by norm_num) (by norm_num)]
        exact ⟨(h.edge 1).1, h.edge_hi 1⟩
      · show 2 ≤ dist (rep40 v (R s (v 4)) (R s (v 0)) 2) (rep40 v (R s (v 4)) (R s (v 0)) 3) ∧
          dist (rep40 v (R s (v 4)) (R s (v 0)) 2) (rep40 v (R s (v 4)) (R s (v 0)) 3) ≤ hiS m 2
        rw [rep40_ne (by norm_num) (by norm_num), rep40_ne (by norm_num) (by norm_num)]
        exact ⟨(h.edge 2).1, h.edge_hi 2⟩
      · show 2 ≤ dist (rep40 v (R s (v 4)) (R s (v 0)) 3) (rep40 v (R s (v 4)) (R s (v 0)) 4) ∧
          dist (rep40 v (R s (v 4)) (R s (v 0)) 3) (rep40 v (R s (v 4)) (R s (v 0)) 4) ≤ hiS m 3
        rw [rep40_ne (by norm_num) (by norm_num), rep40_4, dRa]
        exact ⟨(h.edge 3).1, h.edge_hi 3⟩
      · show 2 ≤ dist (rep40 v (R s (v 4)) (R s (v 0)) 4) (rep40 v (R s (v 4)) (R s (v 0)) 5) ∧
          dist (rep40 v (R s (v 4)) (R s (v 0)) 4) (rep40 v (R s (v 4)) (R s (v 0)) 5) ≤ hiS m 4
        rw [rep40_4, rep40_5, dR, ← h.v5]
        exact ⟨(h.edge 4).1, h.edge_hi 4⟩)
    (by filter_upwards [hS'] with s hs; exact hs.le)
  have hconv := ps5_ev_conv h hw0 hwc hwp hF hS'
  -- the determinants of the quadrilateral `R v 0, v 1, v 2, v 3`
  have D1 := q4_evF hF (cont3 _ _ _ (hRc (v 0)) continuous_const continuous_const)
    (by simp only [hR0]; exact h.d0)
  have D2 := q4_evF hF (cont3 _ _ _ continuous_const continuous_const (hRc (v 0)))
    (by simp only [hR0]; exact d230)
  have D3 := q4_evF hF (cont3 _ _ _ continuous_const (hRc (v 0)) continuous_const)
    (by simp only [hR0]; exact d301)
  obtain ⟨s, ⟨hs, hc⟩, ⟨s1, s2⟩, d1, d2, d3⟩ :=
    ((hmem.and hconv).and ((E1.and E2).and (D1.and (D2.and D3)))).exists
  have s2' : 2 < dist (R s (v 0)) (v 1) := s2
  have d1' : 0 < det3 (R s (v 0)) (v 1) (v 2) := d1
  have d2' : 0 < det3 (v 2) (v 3) (R s (v 0)) := d2
  have d3' : 0 < det3 (v 3) (R s (v 0)) (v 1) := d3
  -- `τ` of the moved configuration
  have hcw : ConvPoly (rep40 v (R s (v 4)) (R s (v 0))) 5 := hc
  have hsub : subP (rep40 v (R s (v 4)) (R s (v 0))) 2 5 = qd (v 2) (v 3) (R s (v 4)) (R s (v 0)) := by
    rw [subP25_qd (rep40_per v _ _ hp), rep40_ne (by norm_num) (by norm_num),
      rep40_ne (by norm_num) (by norm_num), rep40_4, rep40_0]
  have hcq : ConvPoly (qd (v 2) (v 3) (R s (v 4)) (R s (v 0))) 4 := by
    have := hcw.sub (a := 2) (b := 5) (by norm_num) (by norm_num)
    rwa [hsub] at this
  have hτw : tauD (rep40 v (R s (v 4)) (R s (v 0))) 5 = tauTri (sx (v 1) (R s (v 0)) (v 2)) +
      (tauTri (sx (R s (v 4)) (v 3) (R s (v 0))) + tauTri (sx (v 2) (v 3) (R s (v 0)))) := by
    rw [tauD_eq_tauP hcw, pg_split2 (by norm_num) hcw, show 5 - 2 + 1 = 4 from rfl, hsub, q4_split13 hcq,
      qd_0, qd_1, qd_2, qd_3, rep40_0, rep40_ne (by norm_num) (by norm_num),
      rep40_ne (by norm_num) (by norm_num)]
  -- `τ` of `v`
  have hcv : ConvPoly (qd (v 2) (v 3) (v 4) (v 0)) 4 := qd_conv h.d2 h.d3 d402 d023
  have hτv : tauD v 5 = tauTri (sx (v 1) (v 0) (v 2)) + (tauTri (sx (v 4) (v 3) (v 0)) +
      tauTri (sx (v 2) (v 3) (v 0))) := by
    rw [ps5_split02 hp h.ha h.hb h.str h.dABC h.d1 h.d2 h.i04, subP25_qd hp, tauD_eq_tauP hcv, q4_split13 hcv,
      qd_0, qd_1, qd_2, qd_3]
  -- the fan from `v 3`
  have fv := ps_quad_flip (qd_conv h.d0 h.d1 d230 d301) (qd_conv h.d1 d230 d301 h.d0)
  have fw := ps_quad_flip (qd_conv d1' h.d1 d2' d3') (qd_conv h.d1 d2' d3' d1')
  -- the rigid triangle `v 4, v 3, v 0`
  have eT : sx (R s (v 4)) (v 3) (R s (v 0)) = sx (v 4) (v 3) (v 0) := by
    have e1 : ‖R s (v 0) - v 3‖ = ‖v 0 - v 3‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm, dRa, dist_comm]
    have e2 : ‖R s (v 0) - R s (v 4)‖ = ‖v 0 - v 4‖ := by rw [← dist_eq_norm, ← dist_eq_norm, dR]
    have e3 : ‖v 3 - R s (v 4)‖ = ‖v 3 - v 4‖ := by rw [← dist_eq_norm, ← dist_eq_norm, dRa]
    simp only [sx, nR, e1, e2, e3]
  rw [eT] at hτw
  -- the triangle `v 3, v 0, v 1`: "684"
  set u := R s (v 0) with hu
  have hlt : tauTri (sx (v 3) u (v 1)) < tauTri (sx (v 3) (v 0) (v 1)) := by
    have hD : 0 < (sx (v 3) u (v 1)).delta := by rw [delta_eq]; have := d3'.ne'; positivity
    have hD' : 0 < (sx (v 3) (v 0) (v 1)).delta := by rw [delta_eq]; have := d301.ne'; positivity
    have nu : ‖u‖ = ‖v 0‖ := nR s (v 0)
    have hu3 : ‖u - v 3‖ = ‖v 0 - v 3‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm, dist_comm (v 0)]; exact dRa s (v 0)
    simp only [SX.delta, sx, nu, hu3] at hD hD' ⊢
    have h44 : ‖v 1 - u‖ ^ 2 < ‖v 1 - v 0‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm (v 1), dist_comm (v 1)]
      exact ps_sq_lt dist_nonneg s1
    have hb4 : 4 ≤ ‖v 1 - u‖ ^ 2 := q4_sq_ge4 (by rw [← dist_eq_norm, dist_comm]; linarith)
    have b4' : ‖v 1 - v 0‖ ^ 2 ≤ 3.01 * 3.01 :=
      q4_sq_le301 (norm_nonneg _) (by rw [← dist_eq_norm, dist_comm]; exact (h.edge 0).2)
    have l5 : 2.38 * 2.38 ≤ latPr (‖v 3‖ ^ 2) (‖v 1‖ ^ 2) (‖v 1 - v 3‖ ^ 2) ∧
        latPr (‖v 3‖ ^ 2) (‖v 1‖ ^ 2) (‖v 1 - v 3‖ ^ 2) ≤ 15.53 := by
      refine ⟨q4_latPr_diag (norm_sq_box (h.nrm 3).1 (h.nrm 3).2) (norm_sq_box (h.nrm 1).1 (h.nrm 1).2)
        (q4_sq_ge9 (by rw [← dist_eq_norm]; linarith [h.diag 1])), ?_⟩
      rw [norm_sub_rev]
      exact ps_latPr15 (h.nrm 3) (h.nrm 2) (h.nrm 1) (by rw [dist_comm]; exact h23) (by rw [dist_comm]; exact h12)
    have l6 : 2.38 * 2.38 ≤ latPr (‖v 3‖ ^ 2) (‖v 0‖ ^ 2) (‖v 0 - v 3‖ ^ 2) ∧
        latPr (‖v 3‖ ^ 2) (‖v 0‖ ^ 2) (‖v 0 - v 3‖ ^ 2) ≤ 15.53 := by
      refine ⟨q4_latPr_diag (norm_sq_box (h.nrm 3).1 (h.nrm 3).2) (norm_sq_box (h.nrm 0).1 (h.nrm 0).2)
        (q4_sq_ge9 (by rw [← dist_eq_norm]; linarith [h.diag3 0])), ?_⟩
      rw [norm_sub_rev]
      exact ps_latPr15 (h.nrm 3) (h.nrm 4) (h.nrm 0) h34 hS4
    exact lat134_mono_pr h134 (norm_sq_box (h.nrm 3).1 (h.nrm 3).2) (norm_sq_box (h.nrm 0).1 (h.nrm 0).2)
      (norm_sq_box (h.nrm 1).1 (h.nrm 1).2) hb4 h44 b4' l5 l6 hD hD'
  have hle := hmin _ hs
  rw [hτw, hτv] at hle
  linarith

/-- **`P5DS`** from entry `6843920790`. -/
theorem p5DS (h134 : Ineq.Entry0134) : P5DS := by
  intro m v α β h hmin hsd h12 h23 h34 hS hS4 hS0
  have hh : h0 = 1.26 := rfl
  have h01 : 2 < dist (v 0) (v 1) := by rw [hh] at hS0; linarith
  have h2le : (2 : ℝ) ≤ 2 * h0 := by rw [hh]; norm_num
  have hac := ps5_earS h134 h hmin hsd hS4 h01 (by rw [h12]; exact h2le) (by rw [h23]; exact h2le)
    (by rw [h34]; exact h2le)
  have hCD := ps5_CDac h.ha h.hb h.str (h.nrm 4) (h.nrm 1) hS (h.nrm 2) (h.nrm 3)
    ⟨by rw [dist_comm]; exact h.e40.1, by rw [dist_comm]; exact hS4⟩ ⟨hS0.le, (h.edge 0).2⟩ h12
    (by rw [dist_comm]; exact h34) (h.diag 0) (h.diag3 0) hac
  linarith

/-- **`P5One`** from the entries and the closed-set versions of `4M6`, `4M7`, `4M8`. -/
theorem p5One_ent (h057 : Ineq.Entry0057) (h132 : Ineq.Entry0132) (h087 : Ineq.Entry0087)
    (h134 : Ineq.Entry0134) (hM6 : ∀ x ∈ QG lo6 hi6 3.01, 0.513 ≤ tauD x 4)
    (hM7 : ∀ x ∈ QG lo7 hi7 3.01, 0.513 ≤ tauD x 4) (hM8 : ∀ x ∈ QG lo8 hi8 3.01, 0.513 ≤ tauD x 4) : P5One :=
  p5One_of h057 h132 h087 h134 hM6 hM7 hM8 (p5DS h134)

end Kepler

#print axioms Kepler.rv_lin
#print axioms Kepler.ps_quad_flip
#print axioms Kepler.ps5_earS
#print axioms Kepler.p5DS
#print axioms Kepler.p5One_ent
