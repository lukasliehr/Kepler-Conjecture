import Kepler.Analytic.Local.P6StrS3

/-!
# Straight vertices of hexagons (Section 7): the vanishing determinants

For a configuration `v` of the closed hexagon system that is not planar (not all vertices straight):

* `p6s_z3`, `p6s_z4` (and the shifted `p6s_z3n`, `p6s_z4n`): a vanishing determinant `det(v n, v (n+1), v (n+3))`
  forces the straight pair `v (n+1)`, `v (n+2)`, and `det(v n, v (n+1), v (n+4)) = 0` the straight pair `v (n-1)`,
  `v n` (the argument of `p6s_pos_sep0`);
* `p6s_cons3`: three consecutive straight vertices make the hexagon planar (`p6s_chord_zero`).

For a planar configuration `τ ≥ 2π - 4σ₀ > 0.712` (`p6s_planar`). `p6s_dg_of`: the diagonals of a periodic
configuration from the nine diagonals `v i v j`, `0 ≤ i < j ≤ 5`.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

theorem p6sZ_mod {v : ℕ → R3} (hp : ∀ n, v (n + 6) = v n) (t : ℕ) : p6sZ v t ↔ p6sZ v (t % 6) := by
  unfold p6sZ
  have hm := pg_rep_mod hp
  have e0 : v t = v (t % 6) := by simpa using hm t 0
  rw [e0, hm t 1, hm t 2]

theorem p6s_allZ_shift {v : ℕ → R3} (hp : ∀ n, v (n + 6) = v n) (m : ℕ)
    (h : ∀ s, p6sZ (fun n => v (n + m)) s) : ∀ s, p6sZ v s := by
  intro s
  have h1 := (p6sZ_shift m (s + 5 * m)).mp (h (s + 5 * m))
  rw [p6sZ_mod hp] at h1 ⊢
  rwa [show (s + 5 * m + m) % 6 = s % 6 by omega] at h1

theorem p6s_np_shift {v : ℕ → R3} (hp : ∀ n, v (n + 6) = v n) (m : ℕ) (hnp : ¬ ∀ s, p6sZ v s) :
    ¬ ∀ s, p6sZ (fun n => v (n + m)) s := fun h => hnp (p6s_allZ_shift hp m h)

set_option maxHeartbeats 1000000 in
/-- `det(v 0, v 1, v 3) = 0` forces the straight pair `v 1`, `v 2`. -/
theorem p6s_z3 {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) (hnp : ¬ ∀ s, p6sZ v s)
    (hz : det3 (v 0) (v 1) (v 3) = 0) : p6sZ v 0 ∧ p6sZ v 1 := by
  have hp := hv.1
  have hn := hv.2.1
  have hd := hv.2.2.2.1
  have hdet := hv.2.2.2.2
  have v6 : v 6 = v 0 := by simpa using hp 0
  have v7 : v 7 = v 1 := by simpa using hp 1
  have v8 : v 8 = v 2 := by simpa using hp 2
  have v9 : v 9 = v 3 := by simpa using hp 3
  have E0 := p6s_edge hv 0
  have i01 : Indep2 (v 0) (v 1) := p6s_indep_edge hv 0
  have hz' : det3 (v 0) (v 3) (v 1) = 0 := by rw [det3_swap23, hz, neg_zero]
  obtain ⟨a, b, hab⟩ := qs_span hz' i01
  have dl : 3.01 ≤ dist (v 0) (v 3) := hd 0 3 (by norm_num) (by norm_num)
  have dl1 : 3.01 ≤ dist (v 1) (v 3) := hd 1 2 le_rfl (by norm_num)
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · exact (qs_cone ha hb hab (hn 0) (hn 3) (hn 1) (by linarith) (by rw [dist_comm]; exact dl1)
        (le_trans E0.2 (p6s_hi301 0))).elim
    · -- `b < 0`: `v 0` is straight and `det(v 1, v 3, v 5) = 0`
      push Not at hb
      exfalso
      have Y0 : 0 ≤ det3 (v 5) (v 0) (v 1) := by
        have h := hdet 5 2 le_rfl (by norm_num)
        rwa [show 5 + 1 = 6 from rfl, show 5 + 2 = 7 from rfl, v6, v7] at h
      have Z0 : 0 ≤ det3 (v 5) (v 0) (v 3) := by
        have h := hdet 5 4 (by norm_num) (by norm_num)
        rwa [show 5 + 1 = 6 from rfl, show 5 + 4 = 9 from rfl, v6, v9] at h
      have eZ : det3 (v 5) (v 0) (v 3) = b * det3 (v 5) (v 0) (v 1) := by
        rw [hab]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hY : det3 (v 5) (v 0) (v 1) = 0 := by
        by_contra hY
        have := mul_neg_of_neg_of_pos hb (lt_of_le_of_ne Y0 (Ne.symm hY))
        linarith
      have hZ : det3 (v 5) (v 0) (v 3) = 0 := by rw [eZ, hY, mul_zero]
      have hz5 : det3 (v 5) (v (5 + 1)) (v (5 + 2)) = 0 := by
        rw [show 5 + 1 = 6 from rfl, show 5 + 2 = 7 from rfl, v6, v7]; exact hY
      obtain ⟨α, β, hα, hβ, h0'⟩ := ps_cone (by norm_num) (fun _ => le_refl (2 : ℝ)) p6s_hi301
        (fun _ => Or.inl le_rfl) (le_refl (3.01 : ℝ)) hv hz5
      rw [show 5 + 1 = 6 from rfl, show 5 + 2 = 7 from rfl, v6, v7] at h0'
      have e : det3 (v 5) (v 0) (v 3) = β * det3 (v 1) (v 3) (v 5) := by
        rw [h0']; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e] at hZ
      have h135 : det3 (v 1) (v 3) (v 5) = 0 := by
        rcases mul_eq_zero.mp hZ with h | h
        · exact absurd h hβ.ne'
        · exact h
      apply hnp
      apply p6s_allZ_shift hp 1
      exact p6s_chord_zero (p6s_shift hv 1) (by show det3 (v (0 + 1)) (v (2 + 1)) (v (4 + 1)) = 0; exact h135)
  · -- `a < 0`: `v 1` and `v 2` are straight
    push Not at ha
    have X0 : 0 ≤ det3 (v 0) (v 1) (v 2) := hdet 0 2 le_rfl (by norm_num)
    have Z0 : 0 ≤ det3 (v 1) (v 2) (v 3) := hdet 1 2 le_rfl (by norm_num)
    have eZ : det3 (v 1) (v 2) (v 3) = a * det3 (v 0) (v 1) (v 2) := by
      rw [hab]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hX : det3 (v 0) (v 1) (v 2) = 0 := by
      by_contra hX
      have := mul_neg_of_neg_of_pos ha (lt_of_le_of_ne X0 (Ne.symm hX))
      linarith
    exact ⟨hX, show det3 (v 1) (v 2) (v 3) = 0 by rw [eZ, hX, mul_zero]⟩

set_option maxHeartbeats 1000000 in
/-- `det(v 0, v 1, v 4) = 0` forces the straight pair `v 5`, `v 0`. -/
theorem p6s_z4 {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) (hnp : ¬ ∀ s, p6sZ v s)
    (hz : det3 (v 0) (v 1) (v 4) = 0) : p6sZ v 4 ∧ p6sZ v 5 := by
  have hp := hv.1
  have hn := hv.2.1
  have hd := hv.2.2.2.1
  have hdet := hv.2.2.2.2
  have v6 : v 6 = v 0 := by simpa using hp 0
  have v7 : v 7 = v 1 := by simpa using hp 1
  have v10 : v 10 = v 4 := by simpa using hp 4
  have E0 := p6s_edge hv 0
  have i01 : Indep2 (v 0) (v 1) := p6s_indep_edge hv 0
  have hz' : det3 (v 0) (v 4) (v 1) = 0 := by rw [det3_swap23, hz, neg_zero]
  obtain ⟨a, b, hab⟩ := qs_span hz' i01
  have dl1 : 3.01 ≤ dist (v 1) (v 4) := hd 1 3 (by norm_num) (by norm_num)
  have dl : 3.01 ≤ dist (v 0) (v 4) := hd 0 4 (by norm_num) (by norm_num)
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · exact (qs_cone ha hb hab (hn 0) (hn 4) (hn 1) (by linarith) (by rw [dist_comm]; exact dl1)
        (le_trans E0.2 (p6s_hi301 0))).elim
    · -- `b < 0`: `v 0` and `v 5` are straight
      push Not at hb
      have Y0 : 0 ≤ det3 (v 5) (v 0) (v 1) := by
        have h := hdet 5 2 le_rfl (by norm_num)
        rwa [show 5 + 1 = 6 from rfl, show 5 + 2 = 7 from rfl, v6, v7] at h
      have Z0 : 0 ≤ det3 (v 5) (v 0) (v 4) := by
        have h := hdet 5 5 (by norm_num) (by norm_num)
        rwa [show 5 + 1 = 6 from rfl, show 5 + 5 = 10 from rfl, v6, v10] at h
      have eZ : det3 (v 5) (v 0) (v 4) = b * det3 (v 5) (v 0) (v 1) := by
        rw [hab]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hY : det3 (v 5) (v 0) (v 1) = 0 := by
        by_contra hY
        have := mul_neg_of_neg_of_pos hb (lt_of_le_of_ne Y0 (Ne.symm hY))
        linarith
      have hZ : det3 (v 5) (v 0) (v 4) = 0 := by rw [eZ, hY, mul_zero]
      refine ⟨?_, ?_⟩
      · show det3 (v 4) (v (4 + 1)) (v (4 + 2)) = 0
        rw [show 4 + 1 = 5 from rfl, show 4 + 2 = 6 from rfl, v6, ← det3_cyc]; exact hZ
      · show det3 (v 5) (v (5 + 1)) (v (5 + 2)) = 0
        rw [show 5 + 1 = 6 from rfl, show 5 + 2 = 7 from rfl, v6, v7]; exact hY
  · -- `a < 0`: `v 1` is straight and `det(v 0, v 2, v 4) = 0`
    push Not at ha
    exfalso
    have X0 : 0 ≤ det3 (v 0) (v 1) (v 2) := hdet 0 2 le_rfl (by norm_num)
    have Z0 : 0 ≤ det3 (v 1) (v 2) (v 4) := hdet 1 3 (by norm_num) (by norm_num)
    have eZ : det3 (v 1) (v 2) (v 4) = a * det3 (v 0) (v 1) (v 2) := by
      rw [hab]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hX : det3 (v 0) (v 1) (v 2) = 0 := by
      by_contra hX
      have := mul_neg_of_neg_of_pos ha (lt_of_le_of_ne X0 (Ne.symm hX))
      linarith
    have hZ : det3 (v 1) (v 2) (v 4) = 0 := by rw [eZ, hX, mul_zero]
    obtain ⟨α, β, hα, hβ, h1⟩ := ps_cone (by norm_num) (fun _ => le_refl (2 : ℝ)) p6s_hi301
      (fun _ => Or.inl le_rfl) (le_refl (3.01 : ℝ)) hv (s := 0) hX
    have h1' : v 1 = α • v 0 + β • v 2 := h1
    have e : det3 (v 1) (v 2) (v 4) = α * det3 (v 0) (v 2) (v 4) := by
      rw [h1']; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e] at hZ
    have h024 : det3 (v 0) (v 2) (v 4) = 0 := by
      rcases mul_eq_zero.mp hZ with h | h
      · exact absurd h hα.ne'
      · exact h
    exact hnp (p6s_chord_zero hv h024)

/-- The shifted `p6s_z3`. -/
theorem p6s_z3n {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) (hnp : ¬ ∀ s, p6sZ v s) (n : ℕ)
    (hz : det3 (v n) (v (n + 1)) (v (n + 3)) = 0) : p6sZ v n ∧ p6sZ v (n + 1) := by
  have h := p6s_z3 (p6s_shift hv n) (p6s_np_shift hv.1 n hnp)
    (by show det3 (v (0 + n)) (v (1 + n)) (v (3 + n)) = 0
        rw [zero_add, show 1 + n = n + 1 by ring, show 3 + n = n + 3 by ring]; exact hz)
  rw [p6sZ_shift, p6sZ_shift, zero_add, show 1 + n = n + 1 by ring] at h
  exact h

/-- The shifted `p6s_z4`. -/
theorem p6s_z4n {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) (hnp : ¬ ∀ s, p6sZ v s) (n : ℕ)
    (hz : det3 (v n) (v (n + 1)) (v (n + 4)) = 0) : p6sZ v (n + 4) ∧ p6sZ v (n + 5) := by
  have h := p6s_z4 (p6s_shift hv n) (p6s_np_shift hv.1 n hnp)
    (by show det3 (v (0 + n)) (v (1 + n)) (v (4 + n)) = 0
        rw [zero_add, show 1 + n = n + 1 by ring, show 4 + n = n + 4 by ring]; exact hz)
  rw [p6sZ_shift, p6sZ_shift, show 4 + n = n + 4 by ring, show 5 + n = n + 5 by ring] at h
  exact h

/-- **Three consecutive straight vertices** make the hexagon planar. -/
theorem p6s_cons3 {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) (h0 : p6sZ v 0) (h1 : p6sZ v 1)
    (h2 : p6sZ v 2) : ∀ s, p6sZ v s := by
  obtain ⟨α, β, hα, hβ, ha⟩ := ps_cone (by norm_num) (fun _ => le_refl (2 : ℝ)) p6s_hi301
    (fun _ => Or.inl le_rfl) (le_refl (3.01 : ℝ)) hv (s := 0) h0
  obtain ⟨ε, ζ, hε, hζ, hc⟩ := ps_cone (by norm_num) (fun _ => le_refl (2 : ℝ)) p6s_hi301
    (fun _ => Or.inl le_rfl) (le_refl (3.01 : ℝ)) hv (s := 2) h2
  have ha' : v 1 = α • v 0 + β • v 2 := ha
  have hc' : v 3 = ε • v 2 + ζ • v 4 := hc
  have h1' : det3 (v 1) (v 2) (v 3) = 0 := h1
  have e : det3 (v 1) (v 2) (v 3) = α * ζ * det3 (v 0) (v 2) (v 4) := by
    rw [ha', hc']; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e] at h1'
  have h024 : det3 (v 0) (v 2) (v 4) = 0 := by
    rcases mul_eq_zero.mp h1' with h | h
    · exact absurd h (mul_pos hα hζ).ne'
    · exact h
  exact p6s_chord_zero hv h024

/-- The angle at a straight vertex is `π`. -/
theorem p6s_dih_pi {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) (n : ℕ) (h : p6sZ v n) :
    dihV (v (n + 1)) (v (n + 2)) (v n) = π := by
  obtain ⟨α, β, hα, hβ, hab⟩ := ps_cone (by norm_num) (fun _ => le_refl (2 : ℝ)) p6s_hi301
    (fun _ => Or.inl le_rfl) (le_refl (3.01 : ℝ)) hv h
  have i12 := p6s_indep_edge hv (n + 1)
  rw [qs_dihV_comm, qs_dihV_pi hα hβ hab i12.ne_zero (perpTo_ne_zero i12)]

/-- **A planar hexagon** has `τ ≥ 2π - 4σ₀ > 0.712`. -/
theorem p6s_planar {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) (h : ∀ s, p6sZ v s) : 0.712 ≤ tauD v 6 := by
  have hn := hv.2.1
  rw [p6s_tauD6]
  have d0 : dihV (v 1) (v 2) (v 0) = π := p6s_dih_pi hv 0 (h 0)
  have d1 : dihV (v 2) (v 3) (v 1) = π := p6s_dih_pi hv 1 (h 1)
  have d2 : dihV (v 3) (v 4) (v 2) = π := p6s_dih_pi hv 2 (h 2)
  have d3 : dihV (v 4) (v 5) (v 3) = π := p6s_dih_pi hv 3 (h 3)
  have d4 : dihV (v 5) (v 6) (v 4) = π := p6s_dih_pi hv 4 (h 4)
  have d5 : dihV (v 6) (v 7) (v 5) = π := p6s_dih_pi hv 5 (h 5)
  rw [d0, d1, d2, d3, d4, d5]
  have hpi := Real.pi_pos
  have m1 := le_mul_of_one_le_left hpi.le (ps_rho_ge (hn 1).1)
  have m2 := le_mul_of_one_le_left hpi.le (ps_rho_ge (hn 2).1)
  have m3 := le_mul_of_one_le_left hpi.le (ps_rho_ge (hn 3).1)
  have m4 := le_mul_of_one_le_left hpi.le (ps_rho_ge (hn 4).1)
  have m5 := le_mul_of_one_le_left hpi.le (ps_rho_ge (hn 5).1)
  have m6 := le_mul_of_one_le_left hpi.le (ps_rho_ge (hn 6).1)
  have hs := sol0_bounds
  have h3 := Real.pi_gt_three
  linarith

/-- The diagonals of a periodic configuration from the nine diagonals. -/
theorem p6s_dg_of {w : ℕ → R3} (hp : ∀ n, w (n + 6) = w n)
    (h02 : 3.01 < dist (w 0) (w 2)) (h03 : 3.01 < dist (w 0) (w 3)) (h04 : 3.01 < dist (w 0) (w 4))
    (h13 : 3.01 < dist (w 1) (w 3)) (h14 : 3.01 < dist (w 1) (w 4)) (h15 : 3.01 < dist (w 1) (w 5))
    (h24 : 3.01 < dist (w 2) (w 4)) (h25 : 3.01 < dist (w 2) (w 5)) (h35 : 3.01 < dist (w 3) (w 5)) :
    ∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (w n) (w (n + l)) := by
  intro n l hl1 hl2
  have hm := pg_rep_mod hp
  have e1 : w n = w (n % 6) := by simpa using hm n 0
  rw [e1, hm n l]
  obtain ⟨j, hj, hji⟩ : ∃ j, j < 6 ∧ n % 6 = j := ⟨_, Nat.mod_lt _ (by norm_num), rfl⟩
  rw [hji]
  have w6 : w 6 = w 0 := by simpa using hp 0
  have w7 : w 7 = w 1 := by simpa using hp 1
  have w8 : w 8 = w 2 := by simpa using hp 2
  have w9 : w 9 = w 3 := by simpa using hp 3
  have hl4 : l ≤ 4 := by omega
  interval_cases j <;> interval_cases l <;> simp only [Nat.reduceAdd, w6, w7, w8, w9] <;>
    first | assumption | (rw [dist_comm]; assumption)

/-- The diagonals of `prep 6 v y`. -/
theorem p6s_dg_prep {v : ℕ → R3} (hp : ∀ n, v (n + 6) = v n)
    (hdg : ∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (v n) (v (n + l))) {y : R3}
    (g3 : 3.01 < dist y (v 3)) (g4 : 3.01 < dist y (v 4)) (g5 : 3.01 < dist (v 5) y) :
    ∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (prep 6 v y n) (prep 6 v y (n + l)) := by
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := p6s_prep_vals v y
  apply p6s_dg_of (prep_per hp y)
  · rw [w0, w2]; exact hdg 0 2 le_rfl (by norm_num)
  · rw [w0, w3]; exact hdg 0 3 (by norm_num) (by norm_num)
  · rw [w0, w4]; exact hdg 0 4 (by norm_num) (by norm_num)
  · rw [w1, w3]; exact g3
  · rw [w1, w4]; exact g4
  · rw [w1, w5, dist_comm]; exact g5
  · rw [w2, w4]; exact hdg 2 2 le_rfl (by norm_num)
  · rw [w2, w5]; exact hdg 2 3 (by norm_num) (by norm_num)
  · rw [w3, w5]; exact hdg 3 2 le_rfl (by norm_num)

end Kepler

#print axioms Kepler.p6s_z3n
#print axioms Kepler.p6s_z4n
#print axioms Kepler.p6s_cons3
#print axioms Kepler.p6s_planar
#print axioms Kepler.p6s_dg_prep
