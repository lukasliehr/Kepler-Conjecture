import Kepler.Analytic.Local.W6T1A

/-!
# Weakly convex hexagons (Section 7): additivity of the dihedral angles

For a configuration `v` of the closed hexagon system `PG 6 loP hiP6 3.01` (straight vertices allowed) the identities
for strictly convex polygons (`tauP_split`) are replaced by the additivity of the dihedral angles:

* **`p6s_dih_add`**: `dihV p a b = dihV p a d + dihV p d b` if `det(p, a, d)`, `det(p, d, b)`, `det(p, a, b) ≥ 0`
  and `dihV p a b > 0` (the only failure of the additivity, `perp a ∥ perp b` with `perp d` opposite, is excluded);
* `p6s_angle_pos`: the interior angles of `v` are `> 0` (`π` at a straight vertex, `ps_cone`);
* `p6s_mid_pos`: if `det(v 0, v 2, v 4) > 0`, the angle at `v 0` between `v 2` and `v 5` is `> 0`;
* `p6s_split_at0`: then the angle at `v 0` is the sum of the angles of the three triangles at `v 0`;
* **`p6s_split6`**: if `det(v 0, v 2, v 4) > 0`, `τ(v)` is the sum of `w6G` (`τ` with dihedral angles,
  `Local/W6T1A.lean`) of the outer triangles `v 1 v 0 v 2`, `v 3 v 2 v 4`, `v 5 v 4 v 0` and of `v 0 v 2 v 4` (the
  slicing of `6T1`, `h6_split`, for weakly convex hexagons).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- **Additivity of the dihedral angle**: `d` between `a` and `b` (as seen from the axis `ℝ p`). -/
theorem p6s_dih_add {p a d b : R3} (hp : p ≠ 0) (ia : Indep2 p a) (id : Indep2 p d) (ib : Indep2 p b)
    (h1 : 0 ≤ det3 p a d) (h2 : 0 ≤ det3 p d b) (h3 : 0 ≤ det3 p a b) (h0 : 0 < dihV p a b) :
    dihV p a b = dihV p a d + dihV p d b := by
  have pa := perpTo_ne_zero ia
  have pd := perpTo_ne_zero id
  have pb := perpTo_ne_zero ib
  rcases h3.lt_or_eq with h3 | h3
  · rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · -- all three determinants positive: the azimuths
        have e1 := azim_eq_dihV ia h1
        have e2 := azim_eq_dihV id h2
        have e3 := azim_eq_dihV ia h3
        have l1 := (azim_pos_lt_pi_iff ia d).2 h1
        have l2 := (azim_pos_lt_pi_iff id b).2 h2
        have l3 := (azim_pos_lt_pi_iff ia b).2 h3
        rcases azim_add ia id ib with h | h
        · rw [← e1, ← e2, ← e3]
          linarith
        · exfalso
          linarith [l1.2, l2.2, l3.1]
      · -- `perp d ∥ perp b`
        have h2' : det3 p b d = 0 := by rw [det3_swap23, ← h2, neg_zero]
        obtain ⟨α, β, hb⟩ := qs_span h2' id
        have eb : perpTo p b = β • perpTo p d := by rw [hb]; exact qs_perp_comb d α β hp
        have e : det3 p a b = β * det3 p a d := by
          rw [hb]
          simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have hβ : 0 < β := by
          by_contra hβ
          push Not at hβ
          have := mul_nonpos_of_nonpos_of_nonneg hβ h1.le
          linarith
        unfold dihV
        rw [eb, angle_smul_right_of_pos _ _ hβ, angle_smul_right_of_pos _ _ hβ, angle_self pd, add_zero]
    · -- `perp d ∥ perp a`
      have h1' : det3 p d a = 0 := by rw [det3_swap23, ← h1, neg_zero]
      obtain ⟨α, β, hd⟩ := qs_span h1' ia
      have ed : perpTo p d = β • perpTo p a := by rw [hd]; exact qs_perp_comb a α β hp
      have e : det3 p d b = β * det3 p a b := by
        rw [hd]
        simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hβ : 0 < β := by
        rcases lt_trichotomy β 0 with hb' | hb' | hb'
        · have := mul_neg_of_neg_of_pos hb' h3
          linarith
        · exfalso
          apply pd
          rw [ed, hb', zero_smul]
        · exact hb'
      unfold dihV
      rw [ed, angle_smul_right_of_pos _ _ hβ, angle_smul_left_of_pos _ _ hβ, angle_self pa, zero_add]
  · -- `det p a b = 0`: a straight angle
    have h3' : det3 p b a = 0 := by rw [det3_swap23, ← h3, neg_zero]
    obtain ⟨α, β, hb⟩ := qs_span h3' ia
    have eb : perpTo p b = β • perpTo p a := by rw [hb]; exact qs_perp_comb a α β hp
    have hβ : β < 0 := by
      rcases lt_trichotomy β 0 with hb' | hb' | hb'
      · exact hb'
      · exfalso
        apply pb
        rw [eb, hb', zero_smul]
      · exfalso
        unfold dihV at h0
        rw [eb, angle_smul_right_of_pos _ _ hb', angle_self pa] at h0
        exact lt_irrefl _ h0
    unfold dihV
    rw [eb, angle_smul_right_of_neg _ _ hβ, angle_smul_right_of_neg _ _ hβ, angle_self_neg_of_nonzero pa,
      angle_neg_right, angle_comm (perpTo p d) (perpTo p a)]
    ring

/-! ## Hexagons -/

theorem p6s_hi301 (n : ℕ) : hiP6 n ≤ 3.01 := by
  show 2 * h0 ≤ 3.01
  rw [show h0 = 1.26 from rfl]
  norm_num

theorem p6s_edge {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) (n : ℕ) :
    2 ≤ dist (v n) (v (n + 1)) ∧ dist (v n) (v (n + 1)) ≤ 2 * h0 := hv.2.2.1 n

theorem p6s_indep_edge {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) (n : ℕ) : Indep2 (v n) (v (n + 1)) := by
  have hn := hv.2.1
  have e := p6s_edge hv n
  have hh : h0 = 1.26 := rfl
  exact SCS.indep_of_dist (hn n).1 (hn n).2 (hn (n + 1)).1 (hn (n + 1)).2 e.1 (by rw [hh] at e; linarith [e.2])

/-- The two neighbours of a vertex are independent (`ps_indep`). -/
theorem p6s_indep_diag {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) (n : ℕ) : Indep2 (v n) (v (n + 2)) := by
  have hn := hv.2.1
  have e0 := p6s_edge hv n
  have e1 := p6s_edge hv (n + 1)
  have d := hv.2.2.2.1 n 2 le_rfl (by norm_num)
  exact ps_indep (hn n) (hn (n + 1)) (hn (n + 2)) (le_trans e0.2 (p6s_hi301 n)) e1.2 d

/-- **The interior angles are positive** (`π` at a straight vertex). -/
theorem p6s_angle_pos {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) (n : ℕ) :
    0 < dihV (v (n + 1)) (v (n + 2)) (v n) := by
  have i12 := p6s_indep_edge hv (n + 1)
  rcases (hv.2.2.2.2 n 2 le_rfl (by norm_num)).lt_or_eq with h | h
  · have h' : 0 < det3 (v (n + 1)) (v (n + 2)) (v n) := by rw [det3_cyc]; exact h
    rw [← azim_eq_dihV i12 h']
    exact ((azim_pos_lt_pi_iff i12 _).2 h').1
  · obtain ⟨α, β, hα, hβ, hab⟩ := ps_cone (by norm_num) (fun _ => le_refl (2 : ℝ)) p6s_hi301
      (fun _ => Or.inl le_rfl) (le_refl (3.01 : ℝ)) hv h.symm
    have i10 : Indep2 (v (n + 1)) (v n) := (p6s_indep_edge hv n).symm
    rw [qs_dihV_comm, qs_dihV_pi hα hβ hab i12.ne_zero (perpTo_ne_zero i12)]
    exact Real.pi_pos

/-- If `det(v 0, v 2, v 4) > 0`, the angle at `v 0` between `v 2` and `v 5` is positive. -/
theorem p6s_mid_pos {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) (hc : 0 < det3 (v 0) (v 2) (v 4)) :
    0 < dihV (v 0) (v 2) (v 5) := by
  have hp := hv.1
  have hn := hv.2.1
  have hd := hv.2.2.2.1
  have hdet := hv.2.2.2.2
  have v6 : v 6 = v 0 := by simpa using hp 0
  have v8 : v 8 = v 2 := by simpa using hp 2
  have i02 : Indep2 (v 0) (v 2) := p6s_indep_diag hv 0
  have i05 : Indep2 (v 0) (v 5) := by
    have h := (p6s_indep_edge hv 5).symm
    rwa [show 5 + 1 = 6 from rfl, v6] at h
  have d025 : 0 ≤ det3 (v 0) (v 2) (v 5) := by
    have h := hdet 5 3 (by norm_num) (by norm_num)
    rw [show 5 + 1 = 6 from rfl, show 5 + 3 = 8 from rfl, v6, v8] at h
    rwa [det3_cyc]
  rcases d025.lt_or_eq with h | h
  · rw [← azim_eq_dihV i02 h]
    exact ((azim_pos_lt_pi_iff i02 _).2 h).1
  · obtain ⟨a, b, hab⟩ := qs_span h.symm i05
    have e2 : perpTo (v 0) (v 2) = b • perpTo (v 0) (v 5) := by
      rw [hab]; exact qs_perp_comb _ a b i05.ne_zero
    rcases lt_trichotomy b 0 with hb | hb | hb
    · unfold dihV
      rw [e2, angle_smul_left_of_neg _ _ hb, angle_neg_self_of_nonzero (perpTo_ne_zero i05)]
      exact Real.pi_pos
    · exfalso
      rw [hb, zero_smul, add_zero] at hab
      apply ps_not_indep_smul a (v 0)
      rw [← hab]
      exact i02.symm
    · exfalso
      have d25 : 3.01 ≤ dist (v 2) (v 5) := hd 2 3 (by norm_num) (by norm_num)
      have d02 : 3.01 ≤ dist (v 0) (v 2) := hd 0 2 (by norm_num) (by norm_num)
      have e50 : dist (v 5) (v 0) ≤ 3.01 := by
        have h' := (p6s_edge hv 5).2
        rw [show 5 + 1 = 6 from rfl, v6] at h'
        exact le_trans h' (p6s_hi301 0)
      rcases le_or_gt 0 a with ha | ha
      · -- `v 2` in the cone of `v 5`, `v 0`
        exact qs_cone hb.le ha (by rw [hab, add_comm]) (hn 5) (hn 2) (hn 0) (by rw [dist_comm]; linarith)
          (by rw [dist_comm]; exact d02) e50
      · -- `v 5` in the cone of `v 0`, `v 2`: the corner at `v 5` would be negative
        have hb0 : b ≠ 0 := hb.ne'
        have e5 : v 5 = (-a / b) • v 0 + (1 / b) • v 2 := by
          rw [hab]
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp
          ring
        have h450 : 0 ≤ det3 (v 4) (v 5) (v 0) := by
          have h' := hdet 4 2 le_rfl (by norm_num)
          rwa [show 4 + 1 = 5 from rfl, show 4 + 2 = 6 from rfl, v6] at h'
        have e : det3 (v 4) (v 5) (v 0) = -(1 / b) * det3 (v 0) (v 2) (v 4) := by
          rw [e5]
          simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have hb1 : 0 < 1 / b := by positivity
        have := mul_pos hb1 hc
        linarith

/-- **The angle at `v 0` splits** along `v 0 v 2` and `v 0 v 4` (if `det(v 0, v 2, v 4) > 0`). -/
theorem p6s_split_at0 {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) (hc : 0 < det3 (v 0) (v 2) (v 4)) :
    dihV (v 0) (v 1) (v 5) = dihV (v 0) (v 1) (v 2) + dihV (v 0) (v 2) (v 4) + dihV (v 0) (v 4) (v 5) := by
  have hp := hv.1
  have hdet := hv.2.2.2.2
  have v6 : v 6 = v 0 := by simpa using hp 0
  have v7 : v 7 = v 1 := by simpa using hp 1
  have v8 : v 8 = v 2 := by simpa using hp 2
  have i01 : Indep2 (v 0) (v 1) := p6s_indep_edge hv 0
  have i02 : Indep2 (v 0) (v 2) := p6s_indep_diag hv 0
  have i04 : Indep2 (v 0) (v 4) := by
    have h := (p6s_indep_diag hv 4).symm
    rwa [show 4 + 2 = 6 from rfl, v6] at h
  have i05 : Indep2 (v 0) (v 5) := by
    have h := (p6s_indep_edge hv 5).symm
    rwa [show 5 + 1 = 6 from rfl, v6] at h
  have d012 : 0 ≤ det3 (v 0) (v 1) (v 2) := hdet 0 2 le_rfl (by norm_num)
  have d025 : 0 ≤ det3 (v 0) (v 2) (v 5) := by
    have h := hdet 5 3 (by norm_num) (by norm_num)
    rw [show 5 + 1 = 6 from rfl, show 5 + 3 = 8 from rfl, v6, v8] at h
    rwa [det3_cyc]
  have d015 : 0 ≤ det3 (v 0) (v 1) (v 5) := by
    have h := hdet 5 2 le_rfl (by norm_num)
    rw [show 5 + 1 = 6 from rfl, show 5 + 2 = 7 from rfl, v6, v7] at h
    rwa [det3_cyc]
  have d045 : 0 ≤ det3 (v 0) (v 4) (v 5) := by
    have h := hdet 4 2 le_rfl (by norm_num)
    rw [show 4 + 1 = 5 from rfl, show 4 + 2 = 6 from rfl, v6] at h
    rwa [← det3_cyc]
  have a0 : 0 < dihV (v 0) (v 1) (v 5) := by
    have h := p6s_angle_pos hv 5
    rwa [show 5 + 1 = 6 from rfl, show 5 + 2 = 7 from rfl, v6, v7] at h
  have s1 := p6s_dih_add i01.ne_zero i01 i02 i05 d012 d025 d015 a0
  have s2 := p6s_dih_add i01.ne_zero i02 i04 i05 hc.le d045 d025 (p6s_mid_pos hv hc)
  rw [s1, s2]
  ring

/-- `τ` (with dihedral angles) of a hexagon, written out. -/
theorem p6s_tauD6 (w : ℕ → R3) :
    tauD w 6 = rho ‖w 1‖ * dihV (w 1) (w 2) (w 0) + rho ‖w 2‖ * dihV (w 2) (w 3) (w 1) +
      rho ‖w 3‖ * dihV (w 3) (w 4) (w 2) + rho ‖w 4‖ * dihV (w 4) (w 5) (w 3) +
      rho ‖w 5‖ * dihV (w 5) (w 6) (w 4) + rho ‖w 6‖ * dihV (w 6) (w 7) (w 5) - 4 * (π + Ineq.sol0) := by
  simp only [tauD, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat]
  ring

/-- The cyclic shifts of the hexagon system. -/
theorem p6s_shift {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) (m : ℕ) :
    (fun n => v (n + m)) ∈ PG 6 loP hiP6 3.01 := pg_shift hv m

/-- **The slicing of `6T1` for weakly convex hexagons** (if `det(v 0, v 2, v 4) > 0`). -/
theorem p6s_split6 {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) (hc : 0 < det3 (v 0) (v 2) (v 4)) :
    tauD v 6 = w6G (v 1) (v 0) (v 2) + w6G (v 3) (v 2) (v 4) + w6G (v 5) (v 4) (v 0) + w6G (v 0) (v 2) (v 4) := by
  have hp := hv.1
  have v6 : v 6 = v 0 := by simpa using hp 0
  have v7 : v 7 = v 1 := by simpa using hp 1
  have v8 : v 8 = v 2 := by simpa using hp 2
  have v9 : v 9 = v 3 := by simpa using hp 3
  have A0 := p6s_split_at0 hv hc
  have A2 : dihV (v 2) (v 3) (v 1) = dihV (v 2) (v 3) (v 4) + dihV (v 2) (v 4) (v 0) + dihV (v 2) (v 0) (v 1) := by
    have hc2 : 0 < det3 (v (0 + 2)) (v (2 + 2)) (v (4 + 2)) := by
      rw [show 0 + 2 = 2 from rfl, show 2 + 2 = 4 from rfl, show 4 + 2 = 6 from rfl, v6, det3_cyc]
      exact hc
    have h := p6s_split_at0 (p6s_shift hv 2) hc2
    simp only [Nat.reduceAdd] at h
    rwa [v6, v7] at h
  have A4 : dihV (v 4) (v 5) (v 3) = dihV (v 4) (v 5) (v 0) + dihV (v 4) (v 0) (v 2) + dihV (v 4) (v 2) (v 3) := by
    have hc4 : 0 < det3 (v (0 + 4)) (v (2 + 4)) (v (4 + 4)) := by
      rw [show 0 + 4 = 4 from rfl, show 2 + 4 = 6 from rfl, show 4 + 4 = 8 from rfl, v6, v8, ← det3_cyc]
      exact hc
    have h := p6s_split_at0 (p6s_shift hv 4) hc4
    simp only [Nat.reduceAdd] at h
    rwa [v6, v8, v9] at h
  rw [p6s_tauD6, v6, v7]
  unfold w6G
  rw [A0, A2, A4, qs_dihV_comm (v 1) (v 2) (v 0), qs_dihV_comm (v 3) (v 4) (v 2), qs_dihV_comm (v 5) (v 0) (v 4),
    qs_dihV_comm (v 0) (v 2) (v 1), qs_dihV_comm (v 2) (v 1) (v 0), qs_dihV_comm (v 2) (v 4) (v 3),
    qs_dihV_comm (v 4) (v 3) (v 2), qs_dihV_comm (v 4) (v 0) (v 5), qs_dihV_comm (v 0) (v 5) (v 4)]
  ring

end Kepler

#print axioms Kepler.p6s_dih_add
#print axioms Kepler.p6s_angle_pos
#print axioms Kepler.p6s_split6
