import Kepler.Analytic.Local.P6StrS2
import Kepler.Analytic.Local.W6T1Stmt

/-!
# Straight vertices of hexagons (Section 7): Case II with separated straight vertices

Let `v` be a minimizer of `τ` on the closed hexagon system with all diagonals `> 3.01` and separated straight
vertices (no two straight vertices adjacent or at distance `2`), the vertex `v 1` straight.

* `p6s_Sedges`: if `|v 5 - v 0| = 2`, both edges at `v 1` have length `2`:
  - `|v 1| > 2`, both edges `> 2`: radial contraction (`p6s_Srad`);
  - `|v 1| > 2`, one edge `= 2 <` the other: a rotation step towards the long edge keeps `τ` (`p6s_rot_step`,
    `p6s_replS`) and makes both edges `> 2`, then radial contraction;
  - `|v 1| = 2`, `|v 0 - v 1| > 2`: `p6s_Snorm2`;
  - `|v 1| = 2`, `|v 0 - v 1| = 2 < |v 1 - v 2|`: a rotation step towards `v 2`, then `p6s_Snorm2`;
* `p6s_IIsep`: **`P6sIIsep`** from `P6T1w`: the edges between non-straight vertices have length `2` (`p6s_Nedge`),
  then the edges at the (at most two, opposite) straight vertices (`p6s_Sedges`), so all edges have length `2`.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

set_option maxHeartbeats 2000000 in
/-- **The edges at a straight vertex** `v 1` of a minimizer (Case II, separated straight vertices) with
`|v 5 - v 0| = 2` have length `2`. -/
theorem p6s_Sedges (h087 : Ineq.Entry0087) {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (hmin : ∀ w ∈ PG 6 loP hiP6 3.01, tauD v 6 ≤ tauD w 6)
    (hdg : ∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (v n) (v (n + l)))
    (hsep : ∀ s, p6sZ v s → ¬ p6sZ v (s + 1) ∧ ¬ p6sZ v (s + 2)) (hz : p6sZ v 0)
    (e5 : dist (v 5) (v 0) = 2) : dist (v 0) (v 1) = 2 ∧ dist (v 1) (v 2) = 2 := by
  have hp := hv.1
  have hn := hv.2.1
  have hdet := hv.2.2.2.2
  have hh : h0 = 1.26 := rfl
  have v6 : v 6 = v 0 := by simpa using hp 0
  have v7 : v 7 = v 1 := by simpa using hp 1
  have v8 : v 8 = v 2 := by simpa using hp 2
  have v9 : v 9 = v 3 := by simpa using hp 3
  have hE0 : 2 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 2 * h0 := p6s_edge hv 0
  have hE1 : 2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 2 * h0 := p6s_edge hv 1
  obtain ⟨α, β, hα, hβ, hS⟩ := ps_cone (by norm_num) (fun _ => le_refl (2 : ℝ)) p6s_hi301
    (fun _ => Or.inl le_rfl) (le_refl (3.01 : ℝ)) hv hz
  have hS' : v 1 = α • v 0 + β • v 2 := hS
  -- diagonals and determinants
  have g13 : 3.01 < dist (v 1) (v 3) := hdg 1 2 le_rfl (by norm_num)
  have g14 : 3.01 < dist (v 1) (v 4) := hdg 1 3 (by norm_num) (by norm_num)
  have g51 : 3.01 < dist (v 5) (v 1) := by
    have := hdg 5 2 le_rfl (by norm_num); rwa [show 5 + 2 = 7 from rfl, v7] at this
  have g02 : 3.01 < dist (v 0) (v 2) := hdg 0 2 le_rfl (by norm_num)
  have g03 : 3.01 < dist (v 0) (v 3) := hdg 0 3 (by norm_num) (by norm_num)
  have g40 : 3.01 < dist (v 4) (v 0) := by
    have := hdg 4 2 le_rfl (by norm_num); rwa [show 4 + 2 = 6 from rfl, v6] at this
  have s0 := p6s_pos_sep hv hsep 0
  have s2 := p6s_pos_sep hv hsep 2
  have s3 := p6s_pos_sep hv hsep 3
  have s5 := p6s_pos_sep hv hsep 5
  have q1 : 0 < det3 (v 0) (v 1) (v 3) := s0.1
  have q2 : 0 < det3 (v 0) (v 1) (v 4) := s0.2
  have q3 : 0 < det3 (v 5) (v 0) (v 2) := by
    have := s5.1; rwa [show 5 + 1 = 6 from rfl, show 5 + 3 = 8 from rfl, v6, v8] at this
  have q4 : 0 < det3 (v 5) (v 0) (v 3) := by
    have := s5.2; rwa [show 5 + 1 = 6 from rfl, show 5 + 4 = 9 from rfl, v6, v9] at this
  have q5 : 0 < det3 (v 3) (v 4) (v 0) := by
    have := s3.1; rwa [show 3 + 1 = 4 from rfl, show 3 + 3 = 6 from rfl, v6] at this
  have q6 : 0 < det3 (v 2) (v 3) (v 0) := by
    have := s2.2; rwa [show 2 + 1 = 3 from rfl, show 2 + 4 = 6 from rfl, v6] at this
  -- `v 0` is not straight
  have z5 : ¬ p6sZ v 5 := fun h => (hsep 5 h).1 ((p6sZ_per hp 0).mpr hz)
  have c0 : 0 < det3 (v 5) (v 0) (v 1) := by
    have h1 := hdet 5 2 le_rfl (by norm_num)
    rw [show 5 + 1 = 6 from rfl, show 5 + 2 = 7 from rfl, v6, v7] at h1
    refine lt_of_le_of_ne h1 (fun h => z5 ?_)
    show det3 (v 5) (v (5 + 1)) (v (5 + 2)) = 0
    rw [show 5 + 1 = 6 from rfl, show 5 + 2 = 7 from rfl, v6, v7]
    exact h.symm
  -- the determinants `det(v 0, v 2, ·)`
  have f3 : 0 < det3 (v 0) (v 2) (v 3) := by
    have e : det3 (v 0) (v 1) (v 3) = β * det3 (v 0) (v 2) (v 3) := by
      rw [hS']; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e] at q1; exact p6s_pos_of_mul hβ q1
  have f4 : 0 < det3 (v 0) (v 2) (v 4) := by
    have e : det3 (v 0) (v 1) (v 4) = β * det3 (v 0) (v 2) (v 4) := by
      rw [hS']; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e] at q2; exact p6s_pos_of_mul hβ q2
  have i10 : 0 ≤ ⟪v 1, v 0⟫ := (p6s_inner_pos (hn 1).1 (hn 0).1 (by rw [dist_comm]; exact hE0.2)).le
  have i12 : 0 ≤ ⟪v 1, v 2⟫ := (p6s_inner_pos (hn 1).1 (hn 2).1 hE1.2).le
  -- a configuration with smaller `τ` contradicts the minimality
  by_contra hne
  have hgt : 2 < dist (v 0) (v 1) ∨ 2 < dist (v 1) (v 2) := by
    by_contra h
    push Not at h
    exact hne ⟨le_antisymm h.1 hE0.1, le_antisymm h.2 hE1.1⟩
  suffices hlt : ∃ w ∈ PG 6 loP hiP6 3.01, tauD w 6 < tauD v 6 by
    obtain ⟨w, hw, hlt⟩ := hlt
    exact absurd (hmin w hw) (not_le.mpr hlt)
  -- the rotation steps (`τ` unchanged)
  have rot2 : dist (v 0) (v 1) = 2 → 2 < dist (v 1) (v 2) → ∃ y : R3, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      y = a • v 0 + b • v 2 ∧ ‖y‖ = ‖v 1‖ ∧ 2 < dist (v 0) y ∧ 2 < dist y (v 2) ∧ 3.01 < dist y (v 3) ∧
      3.01 < dist y (v 4) ∧ 3.01 < dist (v 5) y ∧ prep 6 v y ∈ PG 6 loP hiP6 3.01 ∧
      tauD (prep 6 v y) 6 = tauD v 6 := by
    intro h0e h1g
    obtain ⟨y, ⟨a, b, ha, hb, hy⟩, ny, k1, k2, k3, k4, k5, k6, k7⟩ :=
      p6s_rot_step (P := v 3) (Q := v 4) (R := v 5) hα hβ hS' (p6s_indep_edge hv 1) i10
        (by rw [h0e, hh]; norm_num) h1g g13 g14 g51
    obtain ⟨hw, htau⟩ := p6s_replS hv hα hβ hS' ha hb hy
      ⟨by rw [ny]; exact (hn 1).1, by rw [ny]; exact (hn 1).2⟩ ⟨by linarith, k2.le⟩
      ⟨k3.le, by linarith [hE1.2]⟩ k5.le k6.le k7.le
    refine ⟨y, a, b, ha, hb, hy, ny, by linarith, k3, k5, k6, k7, hw, ?_⟩
    rw [htau, ny, sub_self, zero_mul, add_zero]
  have rot0 : dist (v 1) (v 2) = 2 → 2 < dist (v 0) (v 1) → ∃ y : R3, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      y = a • v 0 + b • v 2 ∧ ‖y‖ = ‖v 1‖ ∧ 2 < dist (v 0) y ∧ 2 < dist y (v 2) ∧ 3.01 < dist y (v 3) ∧
      3.01 < dist y (v 4) ∧ 3.01 < dist (v 5) y ∧ prep 6 v y ∈ PG 6 loP hiP6 3.01 ∧
      tauD (prep 6 v y) 6 = tauD v 6 := by
    intro h1e h0g
    have hS2 : v 1 = β • v 2 + α • v 0 := by rw [hS', add_comm]
    obtain ⟨y, ⟨a, b, ha, hb, hy⟩, ny, k1, k2, k3, k4, k5, k6, k7⟩ :=
      p6s_rot_step (P := v 3) (Q := v 4) (R := v 5) hβ hα hS2 (p6s_indep_edge hv 0).symm i12
        (by rw [dist_comm, h1e, hh]; norm_num) (by rw [dist_comm]; exact h0g) g13 g14 g51
    have hy' : y = b • v 0 + a • v 2 := by rw [hy, add_comm]
    have d0 : 2 < dist (v 0) y := by rw [dist_comm]; exact k3
    have d2 : 2 < dist y (v 2) := by rw [dist_comm]; linarith [dist_comm (v 2) (v 1)]
    obtain ⟨hw, htau⟩ := p6s_replS hv hα hβ hS' hb ha hy'
      ⟨by rw [ny]; exact (hn 1).1, by rw [ny]; exact (hn 1).2⟩
      ⟨d0.le, by rw [dist_comm]; linarith [hE0.2, dist_comm (v 1) (v 0)]⟩
      ⟨d2.le, by rw [dist_comm]; exact k2.le⟩ k5.le k6.le k7.le
    refine ⟨y, b, a, hb, ha, hy', ny, d0, d2, k5, k6, k7, hw, ?_⟩
    rw [htau, ny, sub_self, zero_mul, add_zero]
  -- radial contraction after a rotation step
  have radW : ∀ y : R3, ∀ a b : ℝ, 0 < a → 0 < b → y = a • v 0 + b • v 2 → ‖y‖ = ‖v 1‖ → 2 < dist (v 0) y →
      2 < dist y (v 2) → 3.01 < dist y (v 3) → 3.01 < dist y (v 4) → 3.01 < dist (v 5) y →
      prep 6 v y ∈ PG 6 loP hiP6 3.01 → tauD (prep 6 v y) 6 = tauD v 6 → 2 < ‖v 1‖ →
      ∃ w ∈ PG 6 loP hiP6 3.01, tauD w 6 < tauD v 6 := by
    intro y a b ha hb hy ny k1 k2 k3 k4 k5 hw htau hn1
    obtain ⟨w0, w1, w2, w3, w4, w5⟩ := p6s_prep_vals v y
    obtain ⟨w, hw', hlt⟩ := p6s_Srad hw ha hb (by rw [w0, w1, w2]; exact hy) (by rw [w1, ny]; exact hn1)
      (by rw [w0, w1]; exact k1) (by rw [w1, w2]; exact k2) (by rw [w1, w3]; exact k3)
      (by rw [w1, w4]; exact k4) (by rw [w5, w1]; exact k5)
    exact ⟨w, hw', lt_of_lt_of_eq hlt htau⟩
  rcases (hn 1).1.lt_or_eq with hn1 | hn1
  · -- `|v 1| > 2`
    rcases hE0.1.lt_or_eq with h0g | h0e
    · rcases hE1.1.lt_or_eq with h1g | h1e
      · exact p6s_Srad hv hα hβ hS' hn1 h0g h1g g13 g14 g51
      · obtain ⟨y, a, b, ha, hb, hy, ny, k1, k2, k3, k4, k5, hw, htau⟩ := rot0 h1e.symm h0g
        exact radW y a b ha hb hy ny k1 k2 k3 k4 k5 hw htau hn1
    · have h1g : 2 < dist (v 1) (v 2) := hgt.resolve_left (fun h => by linarith)
      obtain ⟨y, a, b, ha, hb, hy, ny, k1, k2, k3, k4, k5, hw, htau⟩ := rot2 h0e.symm h1g
      exact radW y a b ha hb hy ny k1 k2 k3 k4 k5 hw htau hn1
  · -- `|v 1| = 2`
    rcases hE0.1.lt_or_eq with h0g | h0e
    · exact p6s_Snorm2 h087 hv hn1.symm h0g e5 c0 q1 q2 q3 q4 q5 q6 g02 g03 g40
    · have h1g : 2 < dist (v 1) (v 2) := hgt.resolve_left (fun h => by linarith)
      obtain ⟨y, a, b, ha, hb, hy, ny, k1, k2, k3, k4, k5, hw, htau⟩ := rot2 h0e.symm h1g
      obtain ⟨w0, w1, w2, w3, w4, w5⟩ := p6s_prep_vals v y
      have l0 : ∀ X Y : R3, det3 X Y y = a * det3 X Y (v 0) + b * det3 X Y (v 2) := by
        intro X Y; rw [hy]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have l1 : ∀ X Y : R3, det3 X y Y = a * det3 X (v 0) Y + b * det3 X (v 2) Y := by
        intro X Y; rw [hy]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have z500 : det3 (v 5) (v 0) (v 0) = 0 := by simp only [det3]; ring
      have z003 : det3 (v 0) (v 0) (v 3) = 0 := by simp only [det3]; ring
      have z004 : det3 (v 0) (v 0) (v 4) = 0 := by simp only [det3]; ring
      obtain ⟨w, hw', hlt⟩ := p6s_Snorm2 h087 hw (by rw [w1, ny]; exact hn1.symm) (by rw [w0, w1]; exact k1)
        (by rw [w5, w0]; exact e5)
        (by rw [w5, w0, w1, l0, z500, mul_zero, zero_add]; exact mul_pos hb q3)
        (by rw [w0, w1, w3, l1, z003, mul_zero, zero_add]; exact mul_pos hb f3)
        (by rw [w0, w1, w4, l1, z004, mul_zero, zero_add]; exact mul_pos hb f4)
        (by rw [w5, w0, w2]; exact q3) (by rw [w5, w0, w3]; exact q4) (by rw [w3, w4, w0]; exact q5)
        (by rw [w2, w3, w0]; exact q6) (by rw [w0, w2]; exact g02) (by rw [w0, w3]; exact g03)
        (by rw [w4, w0]; exact g40)
      exact ⟨w, hw', lt_of_lt_of_eq hlt htau⟩

/-- The hypotheses of Case II are invariant under the shifts. -/
theorem p6s_shift_all {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (hmin : ∀ w ∈ PG 6 loP hiP6 3.01, tauD v 6 ≤ tauD w 6)
    (hdg : ∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (v n) (v (n + l)))
    (hsep : ∀ s, p6sZ v s → ¬ p6sZ v (s + 1) ∧ ¬ p6sZ v (s + 2)) (m : ℕ) :
    (fun n => v (n + m)) ∈ PG 6 loP hiP6 3.01 ∧
      (∀ w ∈ PG 6 loP hiP6 3.01, tauD (fun n => v (n + m)) 6 ≤ tauD w 6) ∧
      (∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (v (n + m)) (v (n + l + m))) ∧
      (∀ s, p6sZ (fun n => v (n + m)) s → ¬ p6sZ (fun n => v (n + m)) (s + 1) ∧
        ¬ p6sZ (fun n => v (n + m)) (s + 2)) := by
  refine ⟨p6s_shift hv m, fun w hw => ?_, fun n l h1 h2 => ?_, fun s hs => ?_⟩
  · rw [ps_tauD_shift hv.1 m]; exact hmin w hw
  · rw [show n + l + m = n + m + l by ring]; exact hdg _ _ h1 h2
  · rw [p6sZ_shift] at hs
    rw [p6sZ_shift, p6sZ_shift, show s + 1 + m = s + m + 1 by ring, show s + 2 + m = s + m + 2 by ring]
    exact hsep _ hs

set_option maxHeartbeats 1000000 in
/-- **Case II with separated straight vertices**, the vertex `v 1` straight: all edges have length `2`. -/
theorem p6s_IIsep0 (h087 : Ineq.Entry0087) (hT : P6T1w) {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (hmin : ∀ w ∈ PG 6 loP hiP6 3.01, tauD v 6 ≤ tauD w 6)
    (hdg : ∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (v n) (v (n + l)))
    (hsep : ∀ s, p6sZ v s → ¬ p6sZ v (s + 1) ∧ ¬ p6sZ v (s + 2)) (hz : p6sZ v 0) : 0.712 ≤ tauD v 6 := by
  have hp := hv.1
  have v6 : v 6 = v 0 := by simpa using hp 0
  have v8 : v 8 = v 2 := by simpa using hp 2
  have z1 : ¬ p6sZ v 1 := (hsep 0 hz).1
  have z2 : ¬ p6sZ v 2 := (hsep 0 hz).2
  have z6 : p6sZ v 6 := (p6sZ_per hp 0).mpr hz
  have z4 : ¬ p6sZ v 4 := fun h => (hsep 4 h).2 z6
  have z5 : ¬ p6sZ v 5 := fun h => (hsep 5 h).1 z6
  obtain ⟨hv1, hm1, hd1, hs1⟩ := p6s_shift_all hv hmin hdg hsep 1
  obtain ⟨hv2, hm2, hd2, hs2⟩ := p6s_shift_all hv hmin hdg hsep 2
  obtain ⟨hv3, hm3, hd3, hs3⟩ := p6s_shift_all hv hmin hdg hsep 3
  obtain ⟨hv4, hm4, hd4, hs4⟩ := p6s_shift_all hv hmin hdg hsep 4
  have E2 : dist (v 2) (v 3) = 2 :=
    p6s_Nedge (v := fun n => v (n + 1)) h087 hv1 hm1 hd1 hs1 (by rw [p6sZ_shift]; exact z1)
      (by rw [p6sZ_shift]; exact z2)
  have E5' : dist (v 5) (v 6) = 2 :=
    p6s_Nedge (v := fun n => v (n + 4)) h087 hv4 hm4 hd4 hs4 (by rw [p6sZ_shift]; exact z4)
      (by rw [p6sZ_shift]; exact z5)
  have E5 : dist (v 5) (v 0) = 2 := by rw [← v6]; exact E5'
  obtain ⟨E0, E1⟩ := p6s_Sedges h087 hv hmin hdg hsep hz E5
  have E34 : dist (v 3) (v 4) = 2 ∧ dist (v 4) (v 5) = 2 := by
    by_cases z3 : p6sZ v 3
    · exact p6s_Sedges (v := fun n => v (n + 3)) h087 hv3 hm3 hd3 hs3 (by rw [p6sZ_shift]; exact z3)
        (show dist (v (5 + 3)) (v (0 + 3)) = 2 by rw [show 5 + 3 = 8 from rfl, v8]; exact E2)
    · exact ⟨p6s_Nedge (v := fun n => v (n + 2)) h087 hv2 hm2 hd2 hs2 (by rw [p6sZ_shift]; exact z2)
          (by rw [p6sZ_shift]; exact z3),
        p6s_Nedge (v := fun n => v (n + 3)) h087 hv3 hm3 hd3 hs3 (by rw [p6sZ_shift]; exact z3)
          (by rw [p6sZ_shift]; exact z4)⟩
  apply hT v hv
  intro i
  have hm := pg_rep_mod hp
  have e1 : v i = v (i % 6) := by simpa using hm i 0
  rw [e1, hm i 1]
  obtain ⟨j, hj, hji⟩ : ∃ j, j < 6 ∧ i % 6 = j := ⟨i % 6, Nat.mod_lt _ (by norm_num), rfl⟩
  rw [hji]
  interval_cases j
  · exact E0
  · exact E1
  · exact E2
  · exact E34.1
  · exact E34.2
  · exact E5'

/-- **`P6sIIsep`** (Case II of `P6str`, separated straight vertices) from `P6T1w`. -/
theorem p6s_IIsep (h087 : Ineq.Entry0087) (hT : P6T1w) : P6sIIsep := by
  intro v hv hmin hdg hz hsep
  obtain ⟨s, hs⟩ := hz
  obtain ⟨hv', hm', hd', hs'⟩ := p6s_shift_all hv hmin hdg hsep s
  have h := p6s_IIsep0 h087 hT hv' hm' hd' hs' (by rw [p6sZ_shift]; simpa using hs)
  rwa [ps_tauD_shift hv.1 s] at h

end Kepler

#print axioms Kepler.p6s_Sedges
#print axioms Kepler.p6s_IIsep
