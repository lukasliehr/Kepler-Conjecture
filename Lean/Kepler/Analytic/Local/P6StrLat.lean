import Kepler.Analytic.Local.P6StrMain
import Kepler.Analytic.Geom.Polar

/-!
# Straight vertices of hexagons (Section 7): moving one vertex

For a configuration `v` of the closed hexagon system `PG 6 loP hiP6 3.01` (straight vertices allowed) and a point
`y`, `prep 6 v y` replaces `v 1` by `y`.

* `p6s_prep_mem`: `prep 6 v y` is again a configuration if `y` satisfies the bounds of `v 1` and the twelve
  determinants containing `y` are `≥ 0` (nine distinct ones);
* `p6s_tau_prep`: then `τ` changes by the change of `w6G` of the triangle `v 1, v 0, v 2` (`p6s_split_cut2`);
* `p6s_tri_lt`: the lateral monotonicity of `τ_tri` (entry `4828966562`, as in `pg_lat1`);
* `p6s_curve`: the lateral curve of `q4_curve` (turning `x` about `ℝ a`), with the sign of a vanishing determinant
  along it (its first order term);
* **`p6s_move1`** (Lemma `lateral motions` (1) at a weakly convex vertex): turning `v 1` about `ℝ v 0` decreases
  `|v 1 - v 2|` and `τ`, if `v 1` is not straight, the determinants of `v` containing `v 1` other than the corners
  at `v 0`, `v 2` are `> 0`, the diagonals at `v 1` exceed `3.01`, and the corner at `v 2` is `> 0` or the angle at
  `v 1` is obtuse. A straight `v 0` becomes convex automatically.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

set_option maxHeartbeats 1000000 in
/-- **Replacing `v 1`**: the conditions on the new vertex. -/
theorem p6s_prep_mem {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) {y : R3}
    (ny : 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * h0) (e0 : 2 ≤ dist (v 0) y ∧ dist (v 0) y ≤ 2 * h0)
    (e2 : 2 ≤ dist y (v 2) ∧ dist y (v 2) ≤ 2 * h0)
    (g3 : 3.01 ≤ dist y (v 3)) (g4 : 3.01 ≤ dist y (v 4)) (g5 : 3.01 ≤ dist (v 5) y)
    (D1 : 0 ≤ det3 y (v 2) (v 3)) (D2 : 0 ≤ det3 y (v 2) (v 4)) (D3 : 0 ≤ det3 y (v 2) (v 5))
    (D5 : 0 ≤ det3 (v 0) y (v 2)) (D6 : 0 ≤ det3 (v 0) y (v 3)) (D7 : 0 ≤ det3 (v 0) y (v 4))
    (D9 : 0 ≤ det3 (v 5) (v 0) y) (D10 : 0 ≤ det3 (v 4) (v 5) y) (D11 : 0 ≤ det3 (v 3) (v 4) y) :
    prep 6 v y ∈ PG 6 loP hiP6 3.01 := by
  have hp := hv.1
  have hn := hv.2.1
  have hd := hv.2.2.2.1
  have hdet := hv.2.2.2.2
  have E := p6s_edge hv
  have v6 : v 6 = v 0 := by simpa using hp 0
  refine pg_mem_of (by norm_num) (fun n => rfl) (fun n => rfl) (prep_per hp y) fun n hn6 => ?_
  interval_cases n
  · refine ⟨hn 0, e0, fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_⟩
    · obtain rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
      · exact hd 0 2 le_rfl (by norm_num)
      · exact hd 0 3 (by norm_num) (by norm_num)
      · exact hd 0 4 (by norm_num) (by norm_num)
    · obtain rfl | rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
      · exact D5
      · exact D6
      · exact D7
      · show 0 ≤ det3 (v 0) y (v 5)
        rw [det3_cyc]; exact D9
  · refine ⟨ny, e2, fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_⟩
    · obtain rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
      · exact g3
      · exact g4
      · show 3.01 ≤ dist y (v 5)
        rw [dist_comm]; exact g5
    · obtain rfl | rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
      · exact D1
      · exact D2
      · exact D3
      · show 0 ≤ det3 y (v 2) (v 6)
        rw [v6, det3_cyc]; exact D5
  · refine ⟨hn 2, E 2, fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_⟩
    · obtain rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
      · exact hd 2 2 le_rfl (by norm_num)
      · exact hd 2 3 (by norm_num) (by norm_num)
      · exact hd 2 4 (by norm_num) (by norm_num)
    · obtain rfl | rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
      · exact hdet 2 2 le_rfl (by norm_num)
      · exact hdet 2 3 (by norm_num) (by norm_num)
      · exact hdet 2 4 (by norm_num) (by norm_num)
      · show 0 ≤ det3 (v 2) (v 3) y
        rw [det3_cyc]; exact D1
  · refine ⟨hn 3, E 3, fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_⟩
    · obtain rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
      · exact hd 3 2 le_rfl (by norm_num)
      · exact hd 3 3 (by norm_num) (by norm_num)
      · show 3.01 ≤ dist (v 3) y
        rw [dist_comm]; exact g3
    · obtain rfl | rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
      · exact hdet 3 2 le_rfl (by norm_num)
      · exact hdet 3 3 (by norm_num) (by norm_num)
      · exact D11
      · exact hdet 3 5 (by norm_num) (by norm_num)
  · refine ⟨hn 4, E 4, fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_⟩
    · obtain rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
      · exact hd 4 2 le_rfl (by norm_num)
      · show 3.01 ≤ dist (v 4) y
        rw [dist_comm]; exact g4
      · exact hd 4 4 (by norm_num) (by norm_num)
    · obtain rfl | rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
      · exact hdet 4 2 le_rfl (by norm_num)
      · exact D10
      · exact hdet 4 4 (by norm_num) (by norm_num)
      · exact hdet 4 5 (by norm_num) (by norm_num)
  · refine ⟨hn 5, E 5, fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_⟩
    · obtain rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
      · exact g5
      · exact hd 5 3 (by norm_num) (by norm_num)
      · exact hd 5 4 (by norm_num) (by norm_num)
    · obtain rfl | rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
      · show 0 ≤ det3 (v 5) (v 6) y
        rw [v6]; exact D9
      · exact hdet 5 3 (by norm_num) (by norm_num)
      · exact hdet 5 4 (by norm_num) (by norm_num)
      · exact hdet 5 5 (by norm_num) (by norm_num)

/-- `τ` after replacing `v 1`: the change of `w6G` of the triangle `v 1, v 0, v 2`. -/
theorem p6s_tau_prep {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) {y : R3}
    (hw : prep 6 v y ∈ PG 6 loP hiP6 3.01) :
    tauD (prep 6 v y) 6 = tauD v 6 + (w6G y (v 0) (v 2) - w6G (v 1) (v 0) (v 2)) := by
  have e : p6sPent (prep 6 v y) = p6sPent v := by
    funext n
    simp only [p6sPent]
    apply prep_ne
    split_ifs <;> omega
  have w0 : prep 6 v y 0 = v 0 := prep_ne (by norm_num)
  have w1 : prep 6 v y 1 = y := prep_one (by norm_num) v y
  have w2 : prep 6 v y 2 = v 2 := prep_ne (by norm_num)
  rw [p6s_split_cut2 hw, p6s_split_cut2 hv, e, w0, w1, w2]
  ring

/-- **The lateral monotonicity** of `τ_tri` (entry `4828966562`): turning `x` about `ℝ a` to `y`, decreasing the
edge to `b`. -/
theorem p6s_tri_lt (h087 : Ineq.Entry0087) {a b x y : R3} (na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 2 * h0)
    (nb : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 2 * h0) (nx : 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * h0) (hy : ‖y‖ = ‖x‖) (hya : dist y a = dist x a)
    (hlt : dist y b < dist x b) (hyb : 2 ≤ dist y b) (hxb : dist x b ≤ 2 * h0)
    (hxa : 2 ≤ dist x a ∧ dist x a ≤ 3.01) (hab : 3 ≤ dist a b) (hdy : det3 a y b ≠ 0) (hdx : det3 a x b ≠ 0) :
    tauTri (sx y a b) < tauTri (sx x a b) := by
  rw [q4_tauTri_cyc y, q4_tauTri_cyc x]
  have hus0 : ‖y - a‖ = ‖x - a‖ := by rw [← dist_eq_norm, ← dist_eq_norm, hya]
  have hD : 0 < (sx a b y).delta := by
    rw [delta_eq, det3_swap23, neg_sq]
    positivity
  have hD' : 0 < (sx a b x).delta := by
    rw [delta_eq, det3_swap23, neg_sq]
    positivity
  simp only [SX.delta, sx, hy, hus0] at hD hD' ⊢
  have h44 : ‖y - b‖ ^ 2 < ‖x - b‖ ^ 2 := by
    have h := hlt
    rw [dist_eq_norm, dist_eq_norm] at h
    exact q4_sq_lt_sq (norm_nonneg _) h
  have hb4 : 4 ≤ ‖y - b‖ ^ 2 := q4_sq_ge4 (by rw [← dist_eq_norm]; exact hyb)
  have b4' : ‖x - b‖ ^ 2 ≤ 6.3504 := q4_sq_le_std (norm_nonneg _) (by rw [← dist_eq_norm]; exact hxb)
  have b5 : 4 ≤ ‖x - a‖ ^ 2 ∧ ‖x - a‖ ^ 2 ≤ 3.01 * 3.01 :=
    ⟨q4_sq_ge4 (by rw [← dist_eq_norm]; exact hxa.1), q4_sq_le301 (norm_nonneg _) (by rw [← dist_eq_norm]; exact hxa.2)⟩
  have b6 : 9 ≤ ‖b - a‖ ^ 2 := q4_sq_ge9 (by rw [← dist_eq_norm, dist_comm]; exact hab)
  have b6' := q4_tri_sq b a
  exact q4_mono' h087 (norm_sq_box na.1 na.2) (norm_sq_box nb.1 nb.2) (norm_sq_box nx.1 nx.2) hb4 h44 b4' b5 b6
    b6' hD hD'

/-- **The lateral curve** (`q4_curve` with `det(a, x, b) > 0`): turning `x` about `ℝ a`; a determinant
`det(y, z, ·)` vanishing at `x` becomes positive if `det(y, z, a × x) > 0`. -/
theorem p6s_curve {a x b : R3} (ha : a ≠ 0) (hd : 0 < det3 a x b) :
    ∃ u : ℝ → R3, Continuous u ∧ u 0 = x ∧ (∀ s, ‖u s‖ = ‖x‖) ∧ (∀ s, dist (u s) a = dist x a) ∧
      (∀ᶠ s in 𝓝[>] (0 : ℝ), dist (u s) b < dist x b) ∧
      ∀ y z : R3, det3 y z x = 0 → 0 < det3 y z (cross a x) → ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < det3 y z (u s) := by
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set q := perpTo a x with hq
  set r : R3 := (1 / ‖a‖) • cross a x with hr
  have haq : ⟪a, q⟫ = 0 := inner_perpTo_self a x ha
  have hqa : ⟪q, a⟫ = 0 := by rw [real_inner_comm]; exact haq
  have har : ⟪a, r⟫ = 0 := by rw [hr, real_inner_smul_right, inner_cross_left, mul_zero]
  have hra : ⟪r, a⟫ = 0 := by rw [real_inner_comm]; exact har
  have hxr : ⟪x, r⟫ = 0 := by rw [hr, real_inner_smul_right, inner_cross_right, mul_zero]
  have hrx : ⟪r, x⟫ = 0 := by rw [real_inner_comm]; exact hxr
  have hqr : ⟪q, r⟫ = 0 := by
    rw [hq, perpTo, inner_sub_left, real_inner_smul_left, hxr, har, mul_zero, sub_zero]
  have hrq' : ⟪r, q⟫ = 0 := by rw [real_inner_comm]; exact hqr
  have hxq : ⟪x, q⟫ = ‖q‖ ^ 2 := by
    have e : x = q + (⟪a, x⟫ / ‖a‖ ^ 2) • a := by rw [hq, perpTo, sub_add_cancel]
    have : ⟪x, q⟫ = ⟪q, q⟫ + (⟪a, x⟫ / ‖a‖ ^ 2) * ⟪a, q⟫ := by
      conv_lhs => rw [e]
      rw [inner_add_left, real_inner_smul_left]
    rw [this, haq, real_inner_self_eq_norm_sq, mul_zero, add_zero]
  have hqx : ⟪q, x⟫ = ‖q‖ ^ 2 := by rw [real_inner_comm]; exact hxq
  have hrr : ‖r‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [hr, norm_smul, mul_pow, norm_cross_sq, hq, norm_perpTo_sq a x ha, Real.norm_eq_abs, sq_abs, div_pow]
    field_simp
  have hrb : 0 < ⟪r, b⟫ := by
    rw [hr, real_inner_smul_left, real_inner_comm, ← det3_eq_inner_cross]
    exact mul_pos (by positivity) hd
  have hnorm : ∀ s, ‖latU x q r s‖ ^ 2 = ‖x‖ ^ 2 := by
    intro s
    have h1 : (1 + s ^ 2) ≠ 0 := by positivity
    rw [← real_inner_self_eq_norm_sq (latU x q r s), latU]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hxq, hqx, hxr, hrx,
      hqr, hrq', real_inner_self_eq_norm_sq x, real_inner_self_eq_norm_sq q, real_inner_self_eq_norm_sq r, hrr]
    field_simp
    ring
  have hinner : ∀ s (c : R3), ⟪latU x q r s, c⟫ =
      ⟪x, c⟫ + (-(2 * s ^ 2) / (1 + s ^ 2)) * ⟪q, c⟫ + (2 * s / (1 + s ^ 2)) * ⟪r, c⟫ := by
    intro s c
    rw [latU, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hsq : ∀ {y z : R3}, ‖y‖ ^ 2 = ‖z‖ ^ 2 → ‖y‖ = ‖z‖ := by
    intro y z h
    rw [← Real.sqrt_sq (norm_nonneg y), h, Real.sqrt_sq (norm_nonneg z)]
  -- the first order term of a determinant
  have hfirst : ∀ (c : R3), 0 < ⟪r, c⟫ → ∀ᶠ s in 𝓝[>] (0 : ℝ),
      0 < (-(2 * s ^ 2) / (1 + s ^ 2)) * ⟪q, c⟫ + (2 * s / (1 + s ^ 2)) * ⟪r, c⟫ := by
    intro c hc
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < ⟪r, c⟫ - s * ⟪q, c⟫ :=
      q4_ev (f := fun s => ⟪r, c⟫ - s * ⟪q, c⟫) (by fun_prop) (by simpa using hc)
    filter_upwards [hev, self_mem_nhdsWithin] with s hs1 hs2
    have hs : 0 < s := hs2
    have h1 : (1 + s ^ 2) ≠ 0 := by positivity
    have e : (-(2 * s ^ 2) / (1 + s ^ 2)) * ⟪q, c⟫ + (2 * s / (1 + s ^ 2)) * ⟪r, c⟫ =
        (2 * s / (1 + s ^ 2)) * (⟪r, c⟫ - s * ⟪q, c⟫) := by
      field_simp
      ring
    rw [e]
    exact mul_pos (by positivity) hs1
  refine ⟨latU x q r, ?_, ?_, fun s => hsq (hnorm s), fun s => ?_, ?_, ?_⟩
  · have h1 : Continuous fun s : ℝ => -(2 * s ^ 2) / (1 + s ^ 2) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun s => by positivity)
    have h2 : Continuous fun s : ℝ => 2 * s / (1 + s ^ 2) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun s => by positivity)
    exact (continuous_const.add (h1.smul continuous_const)).add (h2.smul continuous_const)
  · simp [latU]
  · rw [dist_eq_norm, dist_eq_norm]
    apply hsq
    rw [norm_sub_sq_real, norm_sub_sq_real, hnorm s, hinner s a, hqa, hra, mul_zero, mul_zero, add_zero, add_zero]
  · filter_upwards [hfirst b hrb] with s hpos
    have h2 : dist (latU x q r s) b ^ 2 < dist x b ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, hnorm s, hinner s b]
      linarith
    nlinarith [dist_nonneg (x := latU x q r s) (y := b), dist_nonneg (x := x) (y := b)]
  · intro y z h0 hc
    have hc' : 0 < ⟪r, cross y z⟫ := by
      rw [hr, real_inner_smul_left, ← det3_eq_inner_cross]
      exact mul_pos (by positivity) hc
    filter_upwards [hfirst (cross y z) hc'] with s hpos
    rw [det3_eq_inner_cross, hinner s, ← det3_eq_inner_cross, h0]
    linarith

end Kepler

#print axioms Kepler.p6s_prep_mem
#print axioms Kepler.p6s_tau_prep
#print axioms Kepler.p6s_tri_lt
#print axioms Kepler.p6s_curve
