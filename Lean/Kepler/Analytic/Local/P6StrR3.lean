import Kepler.Analytic.Local.P6StrR2

/-!
# Straight vertices of hexagons (Section 7): Case II, the edges at non-straight vertices

Let `v` be a minimizer of `τ` on the closed hexagon system with all diagonals `> 3.01`, not planar.

* `p6s_Sbig`: a straight vertex `v 1` with `|v 1| > 2` has both edges of length `2` (radial contraction, after a
  rotation step `p6s_rotA` / `p6s_rotB` if one edge is `2`);
* `p6s_LNN`: the edge between two non-straight vertices has length `2` (`p6s_move1g`);
* `p6s_LNS`: the edge from a non-straight vertex `v 1` to a vertex `v 2` with `|v 2| = 2` has length `2`
  (`p6s_move1g`; the angle at `v 1` is obtuse: by `p6s_obtuse` if `|v 0 - v 1| = 2`, which holds unless `v 0` is
  straight with `|v 0| = 2`, and then `⟨v 0, v 2⟩ < 0`, `p6s_obt2`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

theorem p6s_obt2 {B C S : R3} (hCS : ⟪C, S⟫ ≤ 0) (hBC : 0 < ⟪B, C⟫) (hBS : 0 < ⟪B, S⟫) :
    ‖B‖ ^ 2 * ⟪C, S⟫ < ⟪B, C⟫ * ⟪B, S⟫ := by
  nlinarith [sq_nonneg ‖B‖, mul_pos hBC hBS]

theorem p6s_inner_neg {C S : R3} (hC : ‖C‖ = 2) (hS : ‖S‖ = 2) (d : 3.01 ≤ dist C S) : ⟪C, S⟫ < 0 := by
  have d2 : dist C S ^ 2 = ‖C‖ ^ 2 - 2 * ⟪C, S⟫ + ‖S‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  rw [hC, hS] at d2
  nlinarith

/-- The hypotheses of Case II are invariant under the shifts. -/
theorem p6s_shift_min {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (hmin : ∀ w ∈ PG 6 loP hiP6 3.01, tauD v 6 ≤ tauD w 6)
    (hdg : ∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (v n) (v (n + l))) (hnp : ¬ ∀ s, p6sZ v s) (m : ℕ) :
    (fun n => v (n + m)) ∈ PG 6 loP hiP6 3.01 ∧
      (∀ w ∈ PG 6 loP hiP6 3.01, tauD (fun n => v (n + m)) 6 ≤ tauD w 6) ∧
      (∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (v (n + m)) (v (n + l + m))) ∧
      ¬ ∀ s, p6sZ (fun n => v (n + m)) s := by
  refine ⟨p6s_shift hv m, fun w hw => ?_, fun n l h1 h2 => ?_, p6s_np_shift hv.1 m hnp⟩
  · rw [ps_tauD_shift hv.1 m]; exact hmin w hw
  · rw [show n + l + m = n + m + l by ring]; exact hdg _ _ h1 h2

/-- **The rotation step towards `v 2`** at a straight vertex `v 1` (`τ` unchanged). -/
theorem p6s_rotA {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (hdg : ∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (v n) (v (n + l))) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hS : v 1 = α • v 0 + β • v 2) (h01 : dist (v 0) (v 1) < 2 * h0) (h12 : 2 < dist (v 1) (v 2)) :
    ∃ y : R3, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ y = a • v 0 + b • v 2 ∧ ‖y‖ = ‖v 1‖ ∧
      dist (v 0) (v 1) < dist (v 0) y ∧ 2 < dist y (v 2) ∧ 3.01 < dist y (v 3) ∧ 3.01 < dist y (v 4) ∧
      3.01 < dist (v 5) y ∧ prep 6 v y ∈ PG 6 loP hiP6 3.01 ∧ tauD (prep 6 v y) 6 = tauD v 6 := by
  have hn := hv.2.1
  have v7 : v 7 = v 1 := by simpa using hv.1 1
  have hE0 : 2 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 2 * h0 := p6s_edge hv 0
  have hE1 : 2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 2 * h0 := p6s_edge hv 1
  have g51 : 3.01 < dist (v 5) (v 1) := by
    have := hdg 5 2 le_rfl (by norm_num); rwa [show 5 + 2 = 7 from rfl, v7] at this
  have i10 : 0 ≤ ⟪v 1, v 0⟫ := (p6s_inner_pos (hn 1).1 (hn 0).1 (by rw [dist_comm]; exact hE0.2)).le
  obtain ⟨y, ⟨a, b, ha, hb, hy⟩, ny, k1, k2, k3, k4, k5, k6, k7⟩ :=
    p6s_rot_step (P := v 3) (Q := v 4) (R := v 5) hα hβ hS (p6s_indep_edge hv 1) i10 h01 h12
      (hdg 1 2 le_rfl (by norm_num)) (hdg 1 3 (by norm_num) (by norm_num)) g51
  obtain ⟨hw, htau⟩ := p6s_replS hv hα hβ hS ha hb hy
    ⟨by rw [ny]; exact (hn 1).1, by rw [ny]; exact (hn 1).2⟩ ⟨by linarith [hE0.1], k2.le⟩
    ⟨k3.le, by linarith [hE1.2]⟩ k5.le k6.le k7.le
  refine ⟨y, a, b, ha, hb, hy, ny, k1, k3, k5, k6, k7, hw, ?_⟩
  rw [htau, ny, sub_self, zero_mul, add_zero]

/-- **The rotation step towards `v 0`** at a straight vertex `v 1` (`τ` unchanged). -/
theorem p6s_rotB {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (hdg : ∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (v n) (v (n + l))) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hS : v 1 = α • v 0 + β • v 2) (h12 : dist (v 1) (v 2) < 2 * h0) (h01 : 2 < dist (v 0) (v 1)) :
    ∃ y : R3, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ y = a • v 0 + b • v 2 ∧ ‖y‖ = ‖v 1‖ ∧
      dist (v 1) (v 2) < dist y (v 2) ∧ 2 < dist (v 0) y ∧ 3.01 < dist y (v 3) ∧ 3.01 < dist y (v 4) ∧
      3.01 < dist (v 5) y ∧ prep 6 v y ∈ PG 6 loP hiP6 3.01 ∧ tauD (prep 6 v y) 6 = tauD v 6 := by
  have hn := hv.2.1
  have v7 : v 7 = v 1 := by simpa using hv.1 1
  have hE0 : 2 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 2 * h0 := p6s_edge hv 0
  have hE1 : 2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 2 * h0 := p6s_edge hv 1
  have g51 : 3.01 < dist (v 5) (v 1) := by
    have := hdg 5 2 le_rfl (by norm_num); rwa [show 5 + 2 = 7 from rfl, v7] at this
  have i12 : 0 ≤ ⟪v 1, v 2⟫ := (p6s_inner_pos (hn 1).1 (hn 2).1 hE1.2).le
  have hS2 : v 1 = β • v 2 + α • v 0 := by rw [hS, add_comm]
  obtain ⟨y, ⟨a, b, ha, hb, hy⟩, ny, k1, k2, k3, k4, k5, k6, k7⟩ :=
    p6s_rot_step (P := v 3) (Q := v 4) (R := v 5) hβ hα hS2 (p6s_indep_edge hv 0).symm i12
      (by rw [dist_comm]; exact h12) (by rw [dist_comm]; exact h01)
      (hdg 1 2 le_rfl (by norm_num)) (hdg 1 3 (by norm_num) (by norm_num)) g51
  have hy' : y = b • v 0 + a • v 2 := by rw [hy, add_comm]
  have d0 : 2 < dist (v 0) y := by rw [dist_comm]; exact k3
  have d2 : dist (v 1) (v 2) < dist y (v 2) := by
    rw [dist_comm (v 1) (v 2), dist_comm y (v 2)]; exact k1
  obtain ⟨hw, htau⟩ := p6s_replS hv hα hβ hS hb ha hy'
    ⟨by rw [ny]; exact (hn 1).1, by rw [ny]; exact (hn 1).2⟩
    ⟨d0.le, by rw [dist_comm]; linarith [hE0.2, dist_comm (v 1) (v 0)]⟩
    ⟨by linarith [hE1.1], by rw [dist_comm]; exact k2.le⟩ k5.le k6.le k7.le
  refine ⟨y, b, a, hb, ha, hy', ny, d2, d0, k5, k6, k7, hw, ?_⟩
  rw [htau, ny, sub_self, zero_mul, add_zero]

/-- Radial contraction (`p6s_Srad`) for `prep 6 v y`. -/
theorem p6s_Srad_prep {v : ℕ → R3} {y : R3} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : y = a • v 0 + b • v 2)
    (hw : prep 6 v y ∈ PG 6 loP hiP6 3.01) (hn1 : 2 < ‖y‖) (k1 : 2 < dist (v 0) y) (k2 : 2 < dist y (v 2))
    (k3 : 3.01 < dist y (v 3)) (k4 : 3.01 < dist y (v 4)) (k5 : 3.01 < dist (v 5) y) :
    ∃ w ∈ PG 6 loP hiP6 3.01, tauD w 6 < tauD (prep 6 v y) 6 := by
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := p6s_prep_vals v y
  exact p6s_Srad hw ha hb (by rw [w0, w1, w2]; exact hy) (by rw [w1]; exact hn1)
    (by rw [w0, w1]; exact k1) (by rw [w1, w2]; exact k2) (by rw [w1, w3]; exact k3)
    (by rw [w1, w4]; exact k4) (by rw [w5, w1]; exact k5)

/-- **A straight vertex `v 1` with `|v 1| > 2`** of a minimizer (diagonals `> 3.01`) has both edges `2`. -/
theorem p6s_Sbig {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (hmin : ∀ w ∈ PG 6 loP hiP6 3.01, tauD v 6 ≤ tauD w 6)
    (hdg : ∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (v n) (v (n + l))) (hz : p6sZ v 0) (hn1 : 2 < ‖v 1‖) :
    dist (v 0) (v 1) = 2 ∧ dist (v 1) (v 2) = 2 := by
  have hh : h0 = 1.26 := rfl
  have v7 : v 7 = v 1 := by simpa using hv.1 1
  have hE0 : 2 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 2 * h0 := p6s_edge hv 0
  have hE1 : 2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 2 * h0 := p6s_edge hv 1
  obtain ⟨α, β, hα, hβ, hS⟩ := ps_cone (by norm_num) (fun _ => le_refl (2 : ℝ)) p6s_hi301
    (fun _ => Or.inl le_rfl) (le_refl (3.01 : ℝ)) hv hz
  have hS' : v 1 = α • v 0 + β • v 2 := hS
  have g51 : 3.01 < dist (v 5) (v 1) := by
    have := hdg 5 2 le_rfl (by norm_num); rwa [show 5 + 2 = 7 from rfl, v7] at this
  by_contra hne
  have hgt : 2 < dist (v 0) (v 1) ∨ 2 < dist (v 1) (v 2) := by
    by_contra h
    push Not at h
    exact hne ⟨le_antisymm h.1 hE0.1, le_antisymm h.2 hE1.1⟩
  suffices hlt : ∃ w ∈ PG 6 loP hiP6 3.01, tauD w 6 < tauD v 6 by
    obtain ⟨w, hw, hlt⟩ := hlt
    exact absurd (hmin w hw) (not_le.mpr hlt)
  rcases hE0.1.lt_or_eq with h0g | h0e
  · rcases hE1.1.lt_or_eq with h1g | h1e
    · exact p6s_Srad hv hα hβ hS' hn1 h0g h1g (hdg 1 2 le_rfl (by norm_num))
        (hdg 1 3 (by norm_num) (by norm_num)) g51
    · obtain ⟨y, a, b, ha, hb, hy, ny, k1, k2, k3, k4, k5, hw, htau⟩ :=
        p6s_rotB hv hdg hα hβ hS' (by rw [← h1e, hh]; norm_num) h0g
      obtain ⟨w, hw', hlt⟩ := p6s_Srad_prep ha hb hy hw (by rw [ny]; exact hn1) k2 (by linarith) k3 k4 k5
      exact ⟨w, hw', lt_of_lt_of_eq hlt htau⟩
  · have h1g : 2 < dist (v 1) (v 2) := hgt.resolve_left (fun h => by linarith)
    obtain ⟨y, a, b, ha, hb, hy, ny, k1, k2, k3, k4, k5, hw, htau⟩ :=
      p6s_rotA hv hdg hα hβ hS' (by rw [← h0e, hh]; norm_num) h1g
    obtain ⟨w, hw', hlt⟩ := p6s_Srad_prep ha hb hy hw (by rw [ny]; exact hn1) (by linarith) k2 k3 k4 k5
    exact ⟨w, hw', lt_of_lt_of_eq hlt htau⟩

/-- The determinants for `p6s_move1g` at a non-straight `v 1` (not planar). -/
theorem p6s_mdets {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) (hnp : ¬ ∀ s, p6sZ v s) (z0 : ¬ p6sZ v 0) :
    0 < det3 (v 1) (v 2) (v 5) ∧ 0 < det3 (v 0) (v 1) (v 3) ∧
      ((0 < det3 (v 1) (v 2) (v 4) ∧ 0 < det3 (v 3) (v 4) (v 1)) ∨ (p6sZ v 1 ∧ p6sZ v 2)) ∧
      ((0 < det3 (v 0) (v 1) (v 4) ∧ 0 < det3 (v 4) (v 5) (v 1)) ∨ (p6sZ v 4 ∧ p6sZ v 5)) := by
  have hp := hv.1
  have hdet := hv.2.2.2.2
  have v7 : v 7 = v 1 := by simpa using hp 1
  have Zp : ∀ s, p6sZ v (s + 6) ↔ p6sZ v s := p6sZ_per hp
  have n125 : 0 ≤ det3 (v 1) (v 2) (v 5) := hdet 1 4 (by norm_num) (by norm_num)
  have n013 : 0 ≤ det3 (v 0) (v 1) (v 3) := hdet 0 3 (by norm_num) (by norm_num)
  have n124 : 0 ≤ det3 (v 1) (v 2) (v 4) := hdet 1 3 (by norm_num) (by norm_num)
  have n341 : 0 ≤ det3 (v 3) (v 4) (v 1) := by
    have h := hdet 3 4 (by norm_num) (by norm_num)
    rwa [show 3 + 1 = 4 from rfl, show 3 + 4 = 7 from rfl, v7] at h
  have n014 : 0 ≤ det3 (v 0) (v 1) (v 4) := hdet 0 4 (by norm_num) (by norm_num)
  have n451 : 0 ≤ det3 (v 4) (v 5) (v 1) := by
    have h := hdet 4 3 (by norm_num) (by norm_num)
    rwa [show 4 + 1 = 5 from rfl, show 4 + 3 = 7 from rfl, v7] at h
  refine ⟨lt_of_le_of_ne n125 (Ne.symm fun h => ?_), lt_of_le_of_ne n013 (Ne.symm fun h => ?_), ?_, ?_⟩
  · exact z0 ((Zp 0).mp (p6s_z4n hv hnp 1 h).2)
  · exact z0 (p6s_z3n hv hnp 0 h).1
  · by_cases hz : p6sZ v 1 ∧ p6sZ v 2
    · exact Or.inr hz
    · left
      refine ⟨lt_of_le_of_ne n124 (Ne.symm fun h => hz ?_), lt_of_le_of_ne n341 (Ne.symm fun h => hz ?_)⟩
      · exact p6s_z3n hv hnp 1 h
      · have h' := p6s_z4n hv hnp 3
          (show det3 (v 3) (v (3 + 1)) (v (3 + 4)) = 0 by rw [show 3 + 4 = 7 from rfl, v7]; exact h)
        exact ⟨(Zp 1).mp h'.1, (Zp 2).mp h'.2⟩
  · by_cases hz : p6sZ v 4 ∧ p6sZ v 5
    · exact Or.inr hz
    · left
      refine ⟨lt_of_le_of_ne n014 (Ne.symm fun h => hz ?_), lt_of_le_of_ne n451 (Ne.symm fun h => hz ?_)⟩
      · exact p6s_z4n hv hnp 0 h
      · exact p6s_z3n hv hnp 4
          (show det3 (v 4) (v (4 + 1)) (v (4 + 3)) = 0 by rw [show 4 + 3 = 7 from rfl, v7]; exact h)

set_option maxHeartbeats 1000000 in
/-- **The edge between two non-straight vertices** `v 1`, `v 2` of a minimizer has length `2`. -/
theorem p6s_LNN (h087 : Ineq.Entry0087) {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (hmin : ∀ w ∈ PG 6 loP hiP6 3.01, tauD v 6 ≤ tauD w 6)
    (hdg : ∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (v n) (v (n + l))) (hnp : ¬ ∀ s, p6sZ v s)
    (z0 : ¬ p6sZ v 0) (z1 : ¬ p6sZ v 1) : dist (v 1) (v 2) = 2 := by
  have hdet := hv.2.2.2.2
  have v7 : v 7 = v 1 := by simpa using hv.1 1
  have hE : 2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 2 * h0 := p6s_edge hv 1
  by_contra hne
  have h12 : 2 < dist (v 1) (v 2) := lt_of_le_of_ne hE.1 (Ne.symm hne)
  have c0 : 0 < det3 (v 0) (v 1) (v 2) := lt_of_le_of_ne (hdet 0 2 le_rfl (by norm_num)) (Ne.symm z0)
  have c1 : 0 < det3 (v 1) (v 2) (v 3) := lt_of_le_of_ne (hdet 1 2 le_rfl (by norm_num)) (Ne.symm z1)
  obtain ⟨p125, p013, pA, pB⟩ := p6s_mdets hv hnp z0
  have g51 : 3.01 < dist (v 5) (v 1) := by
    have := hdg 5 2 le_rfl (by norm_num); rwa [show 5 + 2 = 7 from rfl, v7] at this
  obtain ⟨w, hw, hlt⟩ := p6s_move1g h087 hv c0 p125 p013 pA pB (Or.inl c1)
    (hdg 1 2 le_rfl (by norm_num)) (hdg 1 3 (by norm_num) (by norm_num)) g51 h12
  exact absurd (hmin w hw) (not_le.mpr hlt)

set_option maxHeartbeats 1000000 in
/-- **The edge from a non-straight `v 1` to a vertex `v 2` with `|v 2| = 2`** of a minimizer has length `2`. -/
theorem p6s_LNS (h087 : Ineq.Entry0087) {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (hmin : ∀ w ∈ PG 6 loP hiP6 3.01, tauD v 6 ≤ tauD w 6)
    (hdg : ∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (v n) (v (n + l))) (hnp : ¬ ∀ s, p6sZ v s)
    (z0 : ¬ p6sZ v 0) (hn2 : ‖v 2‖ = 2) : dist (v 1) (v 2) = 2 := by
  have hp := hv.1
  have hn := hv.2.1
  have hdet := hv.2.2.2.2
  have v6 : v 6 = v 0 := by simpa using hp 0
  have v7 : v 7 = v 1 := by simpa using hp 1
  have hE : 2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 2 * h0 := p6s_edge hv 1
  have hE0 : 2 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 2 * h0 := p6s_edge hv 0
  have g02 : 3.01 < dist (v 0) (v 2) := hdg 0 2 le_rfl (by norm_num)
  by_contra hne
  have h12 : 2 < dist (v 1) (v 2) := lt_of_le_of_ne hE.1 (Ne.symm hne)
  have c0 : 0 < det3 (v 0) (v 1) (v 2) := lt_of_le_of_ne (hdet 0 2 le_rfl (by norm_num)) (Ne.symm z0)
  obtain ⟨p125, p013, pA, pB⟩ := p6s_mdets hv hnp z0
  have hob : ‖v 1‖ ^ 2 * ⟪v 0, v 2⟫ < ⟪v 1, v 0⟫ * ⟪v 1, v 2⟫ := by
    have e01 : dist (v 0) (v 1) = 2 → ‖v 1‖ ^ 2 * ⟪v 0, v 2⟫ < ⟪v 1, v 0⟫ * ⟪v 1, v 2⟫ := fun h =>
      p6s_obtuse (hn 1) (hn 0) hn2 (by rw [dist_comm]; exact h) hE.2 (by rw [dist_comm]; exact g02.le)
    obtain ⟨hs, hm, hd, hnp'⟩ := p6s_shift_min hv hmin hdg hnp 5
    by_cases z5 : p6sZ v 5
    · rcases (hn 0).1.lt_or_eq with hn0 | hn0
      · have h := p6s_Sbig (v := fun n => v (n + 5)) hs hm hd (by rw [p6sZ_shift]; exact z5)
          (show 2 < ‖v (1 + 5)‖ by rw [show 1 + 5 = 6 from rfl, v6]; exact hn0)
        apply e01
        have h2 : dist (v (1 + 5)) (v (2 + 5)) = 2 := h.2
        rwa [show 1 + 5 = 6 from rfl, show 2 + 5 = 7 from rfl, v6, v7] at h2
      · exact p6s_obt2 (p6s_inner_neg hn0.symm hn2 g02.le).le
          (p6s_inner_pos (hn 1).1 (hn 0).1 (by rw [dist_comm]; exact hE0.2))
          (p6s_inner_pos (hn 1).1 (hn 2).1 hE.2)
    · have h := p6s_LNN (v := fun n => v (n + 5)) h087 hs hm hd hnp' (by rw [p6sZ_shift]; exact z5)
        (by rw [p6sZ_shift]; exact fun h => z0 ((p6sZ_per hp 0).mp h))
      apply e01
      have h2 : dist (v (1 + 5)) (v (2 + 5)) = 2 := h
      rwa [show 1 + 5 = 6 from rfl, show 2 + 5 = 7 from rfl, v6, v7] at h2
  have g51 : 3.01 < dist (v 5) (v 1) := by
    have := hdg 5 2 le_rfl (by norm_num); rwa [show 5 + 2 = 7 from rfl, v7] at this
  obtain ⟨w, hw, hlt⟩ := p6s_move1g h087 hv c0 p125 p013 pA pB (Or.inr hob)
    (hdg 1 2 le_rfl (by norm_num)) (hdg 1 3 (by norm_num) (by norm_num)) g51 h12
  exact absurd (hmin w hw) (not_le.mpr hlt)

/-- `p6s_LNS` in the frame of `v 1` (`|v 1| = 2`) with non-straight `v 0`. -/
theorem p6s_LNS' (h087 : Ineq.Entry0087) {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (hmin : ∀ w ∈ PG 6 loP hiP6 3.01, tauD v 6 ≤ tauD w 6)
    (hdg : ∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (v n) (v (n + l))) (hnp : ¬ ∀ s, p6sZ v s)
    (z5 : ¬ p6sZ v 5) (hn1 : ‖v 1‖ = 2) : dist (v 0) (v 1) = 2 := by
  have hp := hv.1
  have v6 : v 6 = v 0 := by simpa using hp 0
  have v7 : v 7 = v 1 := by simpa using hp 1
  obtain ⟨hs, hm, hd, hnp'⟩ := p6s_shift_min hv hmin hdg hnp 5
  have h := p6s_LNS (v := fun n => v (n + 5)) h087 hs hm hd hnp' (by rw [p6sZ_shift]; exact z5)
    (show ‖v (2 + 5)‖ = 2 by rw [show 2 + 5 = 7 from rfl, v7]; exact hn1)
  have h2 : dist (v (1 + 5)) (v (2 + 5)) = 2 := h
  rwa [show 1 + 5 = 6 from rfl, show 2 + 5 = 7 from rfl, v6, v7] at h2

end Kepler

#print axioms Kepler.p6s_Sbig
#print axioms Kepler.p6s_LNN
#print axioms Kepler.p6s_LNS'
