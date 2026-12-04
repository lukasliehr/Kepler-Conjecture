import Kepler.Analytic.Local.P5NB
import Kepler.Analytic.Local.PStr5B
import Kepler.Analytic.Local.P6StrS

/-!
# `P5TwoR2`: moving a straight vertex `v 0` in its plane (Section 7)

For a configuration `v` of `PG 5 loP (hiS m) 3.01` with `v 0 = α v 4 + β v 1` (`α, β > 0`):

* `p5n_rep0_str`: `rep0 v x` with `x = a v 4 + b v 1` (`a, b > 0`) is a configuration if `x` satisfies the norm,
  edge and diagonal bounds of `v 0` (the determinants containing `x` are nonnegative combinations of those of `v`);
* `p5n_tau_str`: `τ(rep0 v x) - τ(v) = (ρ(|x|) - ρ(|v 0|)) π` (`ps5_tau_rep0`, `ps5_tau`);
* **`p5n_rad0`** (radial contraction): at a minimizer with the diagonals at `v 0` above `3.01`, `|v 0| = 2` or an edge
  at `v 0` is `2`;
* **`p5n_slide0`** (rotation of `v 0` in its plane at fixed norm, `p6s_rot_curve`): `τ` is unchanged, the edge
  towards `v 1` shortens and the edge towards `v 4` lengthens, and the normal form `P5TN` is kept.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

theorem p5n_dl1 (p q y z : R3) (a b : ℝ) : det3 (a • p + b • q) y z = a * det3 p y z + b * det3 q y z := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem p5n_dl2 (p q y z : R3) (a b : ℝ) : det3 y (a • p + b • q) z = a * det3 y p z + b * det3 y q z := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem p5n_dl3 (p q y z : R3) (a b : ℝ) : det3 y z (a • p + b • q) = a * det3 y z p + b * det3 y z q := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem p5n_d0 (p q : R3) : det3 p q p = 0 := by simp only [det3]; ring
theorem p5n_d0' (p q : R3) : det3 p p q = 0 := by simp only [det3]; ring
theorem p5n_d0'' (p q : R3) : det3 q p p = 0 := by simp only [det3]; ring

theorem p5n_pos_of_mul {a x : ℝ} (ha : 0 < a) (h : 0 ≤ a * x) : 0 ≤ x := by
  by_contra hx
  push Not at hx
  nlinarith

variable {m : ℕ} {v : ℕ → R3}

set_option maxHeartbeats 2000000 in
/-- **Replacing a straight `v 0`** by another point `x = a v 4 + b v 1` of its plane. -/
theorem p5n_rep0_str (hv : v ∈ PG 5 loP (hiS m) 3.01) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hS0 : v 0 = α • v 4 + β • v 1) {x : R3} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x = a • v 4 + b • v 1)
    (nx : 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * h0) (e4 : 2 ≤ dist (v 4) x ∧ dist (v 4) x ≤ hiS m 4)
    (e0 : 2 ≤ dist x (v 1) ∧ dist x (v 1) ≤ hiS m 0) (g2 : 3.01 ≤ dist x (v 2)) (g3 : 3.01 ≤ dist x (v 3)) :
    rep0 v x ∈ PG 5 loP (hiS m) 3.01 := by
  have hp := hv.1
  have hn := hv.2.1
  have he := hv.2.2.1
  have hd := hv.2.2.2.1
  have hdet := hv.2.2.2.2
  have v5 : v 5 = v 0 := by simpa using hp 0
  have v6 : v 6 = v 1 := by simpa using hp 1
  have v7 : v 7 = v 2 := by simpa using hp 2
  have v8 : v 8 = v 3 := by simpa using hp 3
  -- the determinants of `v` with `v 4`, `v 1` in place of `v 0`
  have k412 : 0 ≤ det3 (v 4) (v 1) (v 2) := by
    have h : 0 ≤ det3 (v 0) (v 1) (v 2) := hdet 0 2 le_rfl (by norm_num)
    rw [hS0, p5n_dl1, p5n_d0', mul_zero, add_zero] at h
    exact p5n_pos_of_mul hα h
  have k413 : 0 ≤ det3 (v 4) (v 1) (v 3) := by
    have h : 0 ≤ det3 (v 0) (v 1) (v 3) := hdet 0 3 (by norm_num) (by norm_num)
    rw [hS0, p5n_dl1, p5n_d0', mul_zero, add_zero] at h
    exact p5n_pos_of_mul hα h
  have k341 : 0 ≤ det3 (v 3) (v 4) (v 1) := by
    have h := hdet 3 2 le_rfl (by norm_num)
    rw [show 3 + 1 = 4 from rfl, show 3 + 2 = 5 from rfl, v5, hS0, p5n_dl3, p5n_d0'', mul_zero, zero_add] at h
    exact p5n_pos_of_mul hβ h
  have k234 : 0 ≤ det3 (v 2) (v 3) (v 4) := hdet 2 2 le_rfl (by norm_num)
  have k231 : 0 ≤ det3 (v 2) (v 3) (v 1) := by
    have h := hdet 2 4 (by norm_num) (by norm_num)
    rwa [show 2 + 1 = 3 from rfl, show 2 + 4 = 6 from rfl, v6] at h
  refine pg_mem_of (by norm_num) (fun n => rfl) (fun n => hiS_per m n) (rep0_per v x hp) fun n hn5 => ?_
  interval_cases n
  · refine ⟨nx, e0, fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_⟩
    · obtain rfl | rfl : l = 2 ∨ l = 3 := by omega
      · exact g2
      · exact g3
    · obtain rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
      · show 0 ≤ det3 x (v 1) (v 2)
        rw [hx, p5n_dl1, p5n_d0', mul_zero, add_zero]
        exact mul_nonneg ha.le k412
      · show 0 ≤ det3 x (v 1) (v 3)
        rw [hx, p5n_dl1, p5n_d0', mul_zero, add_zero]
        exact mul_nonneg ha.le k413
      · show 0 ≤ det3 x (v 1) (v 4)
        rw [hx, p5n_dl1, p5n_d0, p5n_d0', mul_zero, mul_zero, add_zero]
  · refine ⟨hn 1, he 1, fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_⟩
    · obtain rfl | rfl : l = 2 ∨ l = 3 := by omega
      · exact hd 1 2 le_rfl (by norm_num)
      · exact hd 1 3 (by norm_num) (by norm_num)
    · obtain rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
      · exact hdet 1 2 le_rfl (by norm_num)
      · exact hdet 1 3 (by norm_num) (by norm_num)
      · show 0 ≤ det3 (v 1) (v 2) x
        rw [det3_cyc, hx, p5n_dl1, p5n_d0', mul_zero, add_zero]
        exact mul_nonneg ha.le k412
  · refine ⟨hn 2, he 2, fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_⟩
    · obtain rfl | rfl : l = 2 ∨ l = 3 := by omega
      · exact hd 2 2 le_rfl (by norm_num)
      · show 3.01 ≤ dist (v 2) x
        rw [dist_comm]; exact g2
    · obtain rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
      · exact hdet 2 2 le_rfl (by norm_num)
      · show 0 ≤ det3 (v 2) (v 3) x
        rw [hx, p5n_dl3]
        exact add_nonneg (mul_nonneg ha.le k234) (mul_nonneg hb.le k231)
      · exact hdet 2 4 (by norm_num) (by norm_num)
  · refine ⟨hn 3, he 3, fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_⟩
    · obtain rfl | rfl : l = 2 ∨ l = 3 := by omega
      · show 3.01 ≤ dist (v 3) x
        rw [dist_comm]; exact g3
      · exact hd 3 3 (by norm_num) (by norm_num)
    · obtain rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
      · show 0 ≤ det3 (v 3) (v 4) x
        rw [hx, p5n_dl3, p5n_d0'', mul_zero, zero_add]
        exact mul_nonneg hb.le k341
      · exact hdet 3 3 (by norm_num) (by norm_num)
      · exact hdet 3 4 (by norm_num) (by norm_num)
  · refine ⟨hn 4, e4, fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_⟩
    · obtain rfl | rfl : l = 2 ∨ l = 3 := by omega
      · exact hd 4 2 le_rfl (by norm_num)
      · exact hd 4 3 (by norm_num) (by norm_num)
    · obtain rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
      · show 0 ≤ det3 (v 4) x (v 6)
        rw [v6, hx, p5n_dl2, p5n_d0', p5n_d0'', mul_zero, mul_zero, add_zero]
      · show 0 ≤ det3 (v 4) x (v 7)
        rw [v7, hx, p5n_dl2, p5n_d0', mul_zero, zero_add]
        exact mul_nonneg hb.le k412
      · show 0 ≤ det3 (v 4) x (v 8)
        rw [v8, hx, p5n_dl2, p5n_d0', mul_zero, zero_add]
        exact mul_nonneg hb.le k413

/-- `τ` after replacing a straight `v 0` within its plane. -/
theorem p5n_tau_str (hv : v ∈ PG 5 loP (hiS m) 3.01) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hS0 : v 0 = α • v 4 + β • v 1) {x : R3} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x = a • v 4 + b • v 1)
    (hw : rep0 v x ∈ PG 5 loP (hiS m) 3.01) :
    tauD (rep0 v x) 5 = tauD v 5 + (rho ‖x‖ - rho ‖v 0‖) * π := by
  rw [ps5_tau_rep0 hw ha hb hx, ps5_tau (hiS_le m) hv hα hβ hS0]
  ring

/-- `ρ` is strictly increasing. -/
theorem p5n_rho_lt {a b : ℝ} (h : a < b) : rho a < rho b := by
  unfold rho
  have hs0 : 0 < Ineq.sol0 := by linarith [sol0_bounds.1]
  have hc : 0 < Ineq.sol0 / π * (1 / (2 * h0 - 2)) := by
    have : (0 : ℝ) < 2 * h0 - 2 := by rw [show h0 = 1.26 from rfl]; norm_num
    positivity
  have e : ∀ y : ℝ, Ineq.sol0 / π * ((y - 2) / (2 * h0 - 2)) = Ineq.sol0 / π * (1 / (2 * h0 - 2)) * (y - 2) :=
    fun y => by ring
  rw [e, e]
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **Radial contraction of a straight `v 0`** at a minimizer. -/
theorem p5n_rad0 (hv : v ∈ PG 5 loP (hiS m) 3.01) (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hS0 : v 0 = α • v 4 + β • v 1)
    (g2 : 3.01 < dist (v 0) (v 2)) (g3 : 3.01 < dist (v 0) (v 3)) :
    ‖v 0‖ = 2 ∨ dist (v 4) (v 0) = 2 ∨ dist (v 0) (v 1) = 2 := by
  by_contra hne
  push Not at hne
  obtain ⟨n0, n40, n01⟩ := hne
  have hp := hv.1
  have hn := hv.2.1
  have he := hv.2.2.1
  have v5 : v 5 = v 0 := by simpa using hp 0
  have hN0 : 2 < ‖v 0‖ := lt_of_le_of_ne (hn 0).1 (Ne.symm n0)
  have e40 : 2 ≤ dist (v 4) (v 0) ∧ dist (v 4) (v 0) ≤ hiS m 4 := by rw [← v5]; exact he 4
  have hE4 : 2 < dist (v 4) (v 0) := lt_of_le_of_ne e40.1 (Ne.symm n40)
  have hE0 : 2 < dist (v 0) (v 1) := lt_of_le_of_ne (he 0).1 (Ne.symm n01)
  have hu : Continuous fun s : ℝ => (1 - s) • v 0 := (continuous_const.sub continuous_id).smul continuous_const
  have hF : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have Es : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s ≤ 0.1 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 0.1 by norm_num)] with s hs
    exact ⟨hs.1, hs.2.le⟩
  have EN0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 < ‖(1 - s) • v 0‖ :=
    q4_evF hF (f := fun s => ‖(1 - s) • v 0‖) hu.norm (by simp only [sub_zero, one_smul]; exact hN0)
  have EE0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 < dist ((1 - s) • v 0) (v 1) :=
    q4_evF hF (f := fun s => dist ((1 - s) • v 0) (v 1)) (hu.dist continuous_const)
      (by simp only [sub_zero, one_smul]; exact hE0)
  have EE4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 < dist (v 4) ((1 - s) • v 0) :=
    q4_evF hF (f := fun s => dist (v 4) ((1 - s) • v 0)) (continuous_const.dist hu)
      (by simp only [sub_zero, one_smul]; exact hE4)
  have EG2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 3.01 < dist ((1 - s) • v 0) (v 2) :=
    q4_evF hF (f := fun s => dist ((1 - s) • v 0) (v 2)) (hu.dist continuous_const)
      (by simp only [sub_zero, one_smul]; exact g2)
  have EG3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 3.01 < dist ((1 - s) • v 0) (v 3) :=
    q4_evF hF (f := fun s => dist ((1 - s) • v 0) (v 3)) (hu.dist continuous_const)
      (by simp only [sub_zero, one_smul]; exact g3)
  obtain ⟨s, hs, hs0, hs1, hs4, hs2, hs3⟩ := (Es.and (EN0.and (EE0.and (EE4.and (EG2.and EG3))))).exists
  have h1s : 0 < 1 - s := by linarith [hs.2]
  have hx : (1 - s) • v 0 = ((1 - s) * α) • v 4 + ((1 - s) * β) • v 1 := by rw [hS0]; module
  have hnx : ‖(1 - s) • v 0‖ = (1 - s) * ‖v 0‖ := by rw [norm_smul, Real.norm_of_nonneg h1s.le]
  have hnx2 : ‖(1 - s) • v 0‖ ≤ 2 * h0 := by rw [hnx]; nlinarith [(hn 0).2, norm_nonneg (v 0), hs.1]
  have c4 : dist ((1 - s) • v 0) (v 4) ≤ dist (v 0) (v 4) :=
    ps_contract_dist (hn 0) (hn 4).2 (by rw [dist_comm]; exact e40.1) hs.1.le hs.2
  have c4' : dist (v 4) ((1 - s) • v 0) ≤ hiS m 4 := by
    rw [dist_comm]; rw [dist_comm] at e40; exact le_trans c4 e40.2
  have c1 : dist ((1 - s) • v 0) (v 1) ≤ hiS m 0 :=
    le_trans (ps_contract_dist (hn 0) (hn 1).2 (he 0).1 hs.1.le hs.2) (he 0).2
  have hw := p5n_rep0_str hv hα hβ hS0 (mul_pos h1s hα) (mul_pos h1s hβ) hx ⟨hs0.le, hnx2⟩ ⟨hs4.le, c4'⟩
    ⟨hs1.le, c1⟩ hs2.le hs3.le
  have ht := p5n_tau_str hv hα hβ hS0 (mul_pos h1s hα) (mul_pos h1s hβ) hx hw
  have hle := hmin _ hw
  have hρ : rho ‖(1 - s) • v 0‖ < rho ‖v 0‖ := by
    apply p5n_rho_lt
    rw [hnx]
    nlinarith [hs.1, (hn 0).1]
  rw [ht] at hle
  nlinarith [Real.pi_pos]

set_option maxHeartbeats 2000000 in
/-- **Rotation of a straight `v 0` in its plane towards `v 1`** (`|v 0|` fixed): `τ` is unchanged, the edge `v 0 v 1`
shortens, the edge `v 4 v 0` lengthens; the result is again in the normal form `P5TN`, with the diagonals at `v 0`
above `3.01`. -/
theorem p5n_slide0 {α β γ δ : ℝ} (h : P5TN m v α β γ δ) (g2 : 3.01 < dist (v 0) (v 2))
    (g3 : 3.01 < dist (v 0) (v 3)) (hA : 0 ≤ ⟪v 0, v 4⟫) (h01 : 2 < dist (v 0) (v 1))
    (h40 : dist (v 4) (v 0) < hiS m 4) :
    ∃ x : R3, ∃ a b : ℝ, P5TN m (rep0 v x) a b γ δ ∧ tauD (rep0 v x) 5 = tauD v 5 ∧ ‖x‖ = ‖v 0‖ ∧
      dist (v 4) (v 0) < dist (v 4) x ∧ dist x (v 1) < dist (v 0) (v 1) ∧ 2 < dist x (v 1) ∧
      3.01 < dist x (v 2) ∧ 3.01 < dist x (v 3) := by
  have hv := h.mem
  have hp := hv.1
  have hn := hv.2.1
  have he := hv.2.2.1
  have v5 : v 5 = v 0 := by simpa using hp 0
  have i01 : Indep2 (v 0) (v 1) := p5n_indep_edge hv 0
  obtain ⟨y, hy, hy0, hyn, hyA, hyB⟩ := p6s_rot_curve h.hα h.hβ h.s0 i01 hA
  have hF : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have ev : ∀ {f : R3 → ℝ} {c : ℝ}, Continuous f → c < f (v 0) → ∀ᶠ t in 𝓝[>] (0 : ℝ), c < f (y t) :=
    fun hf hc => q4_evF hF (hf.comp hy) (by simp only [hy0]; exact hc)
  have ev' : ∀ {f : R3 → ℝ} {c : ℝ}, Continuous f → f (v 0) < c → ∀ᶠ t in 𝓝[>] (0 : ℝ), f (y t) < c :=
    fun hf hc => q4_evF' hF (hf.comp hy) (by simp only [hy0]; exact hc)
  have E1 := ev (f := fun z => dist z (v 1)) (continuous_id.dist continuous_const) h01
  have E2 := ev (f := fun z => dist z (v 2)) (continuous_id.dist continuous_const) g2
  have E3 := ev (f := fun z => dist z (v 3)) (continuous_id.dist continuous_const) g3
  have E4 := ev' (f := fun z => dist (v 4) z) (continuous_const.dist continuous_id) h40
  have Et : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ⟨hB, a, b, ha, hb, hab⟩, h1, h2, h3, h4⟩ := (Et.and (hyB.and (E1.and (E2.and (E3.and E4))))).exists
  have h1' : 2 < dist (y t) (v 1) := h1
  have h4' : dist (v 4) (y t) < hiS m 4 := h4
  have hyl : dist (v 4) (v 0) < dist (v 4) (y t) := p6s_dist_lt (hyn t).symm (hyA t ht)
  have hyr : dist (y t) (v 1) < dist (v 0) (v 1) := by
    rw [dist_comm, dist_comm (v 0)]
    exact p6s_dist_lt (hyn t) hB
  have e40 : 2 ≤ dist (v 4) (v 0) := by rw [← v5]; exact (he 4).1
  have hw := p5n_rep0_str hv h.hα h.hβ h.s0 ha hb hab ⟨by rw [hyn t]; exact (hn 0).1, by rw [hyn t]; exact (hn 0).2⟩
    ⟨by linarith, h4'.le⟩ ⟨h1'.le, le_trans hyr.le (he 0).2⟩ (le_of_lt h2) (le_of_lt h3)
  have hτ : tauD (rep0 v (y t)) 5 = tauD v 5 := by
    rw [p5n_tau_str hv h.hα h.hβ h.s0 ha hb hab hw, hyn t, sub_self, zero_mul, add_zero]
  -- the normal form
  have r0 : rep0 v (y t) 0 = y t := rfl
  have r1 : rep0 v (y t) 1 = v 1 := rep0_ne (by norm_num)
  have r2 : rep0 v (y t) 2 = v 2 := rep0_ne (by norm_num)
  have r3 : rep0 v (y t) 3 = v 3 := rep0_ne (by norm_num)
  have r4 : rep0 v (y t) 4 = v 4 := rep0_ne (by norm_num)
  have k412 : 0 < det3 (v 4) (v 1) (v 2) := by
    have h' := h.p1
    rw [h.s0, p5n_dl1, p5n_d0', mul_zero, add_zero] at h'
    exact pos_of_mul_pos_right h' h.hα.le
  have k341 : 0 < det3 (v 3) (v 4) (v 1) := by
    have h' := h.p4
    rw [h.s0, p5n_dl3, p5n_d0'', mul_zero, zero_add] at h'
    exact pos_of_mul_pos_right h' h.hβ.le
  refine ⟨y t, a, b, ⟨hw, ha, hb, h.hγ, h.hδ, ?_, ?_, ?_, ?_, ?_⟩, hτ, hyn t, hyl, hyr, h1', h2, h3⟩
  · rw [r0, r4, r1]; exact hab
  · rw [r2, r1, r3]; exact h.s2
  · rw [r0, r1, r2, hab, p5n_dl1, p5n_d0', mul_zero, add_zero]
    exact mul_pos ha k412
  · rw [r2, r3, r4]; exact h.p3
  · rw [r3, r4, r0, hab, p5n_dl3, p5n_d0'', mul_zero, zero_add]
    exact mul_pos hb k341

end Kepler

#print axioms Kepler.p5n_rep0_str
#print axioms Kepler.p5n_rad0
#print axioms Kepler.p5n_slide0
