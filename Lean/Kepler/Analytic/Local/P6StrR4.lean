import Kepler.Analytic.Local.P6StrR3

/-!
# Straight vertices of hexagons (Section 7): Case II, all edges have length `2`

Let `v` be a minimizer of `τ` on the closed hexagon system with all diagonals `> 3.01`, not planar.

* `p6s_LA`: a straight vertex `v 1` with non-straight `v 0` has both edges `2` (`p6s_Sbig`; if `|v 1| = 2`:
  `|v 0 - v 1| = 2` by `p6s_LNS'`, and `|v 1 - v 2| > 2` would allow a rotation step towards `v 2` to a minimizer
  with `|v 0 - v 1| > 2`, contradicting `p6s_LNS'` there);
* `p6s_LB`: a straight vertex `v 1` with straight `v 0` (then `v 5` is not straight, `p6s_cons3`) has
  `|v 1 - v 2| = 2` (`p6s_LA` at `v 0` gives `|v 0 - v 1| = 2`; a rotation step of `v 1` towards `v 2` keeps `v 0`
  straight and contradicts `p6s_LA` at `v 0`);
* `p6s_edges`: all edges have length `2` (`p6s_LNN`, `p6s_LNS`, `p6s_Sbig`, `p6s_LA`, `p6s_LB`);
* **`p6s_IIall`**: with `P6T1w` (and `p6s_planar` for planar hexagons), `τ(v) ≥ 0.712`; hence **`P6sIIrest`**
  (`p6s_IIrest`) and **`P6str`** (`p6s_P6str`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

set_option maxHeartbeats 2000000 in
/-- **A straight vertex `v 1` with non-straight `v 0`** of a minimizer has both edges of length `2`. -/
theorem p6s_LA (h087 : Ineq.Entry0087) {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (hmin : ∀ w ∈ PG 6 loP hiP6 3.01, tauD v 6 ≤ tauD w 6)
    (hdg : ∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (v n) (v (n + l))) (hnp : ¬ ∀ s, p6sZ v s)
    (z5 : ¬ p6sZ v 5) (z0 : p6sZ v 0) : dist (v 0) (v 1) = 2 ∧ dist (v 1) (v 2) = 2 := by
  have hp := hv.1
  have hn := hv.2.1
  have hdet := hv.2.2.2.2
  have hh : h0 = 1.26 := rfl
  have v6 : v 6 = v 0 := by simpa using hp 0
  have v8 : v 8 = v 2 := by simpa using hp 2
  rcases (hn 1).1.lt_or_eq with hn1 | hn1
  · exact p6s_Sbig hv hmin hdg z0 hn1
  have e0 : dist (v 0) (v 1) = 2 := p6s_LNS' h087 hv hmin hdg hnp z5 hn1.symm
  refine ⟨e0, ?_⟩
  by_contra hne
  have hE1 : 2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 2 * h0 := p6s_edge hv 1
  have h12 : 2 < dist (v 1) (v 2) := lt_of_le_of_ne hE1.1 (Ne.symm hne)
  obtain ⟨α, β, hα, hβ, hS⟩ := ps_cone (by norm_num) (fun _ => le_refl (2 : ℝ)) p6s_hi301
    (fun _ => Or.inl le_rfl) (le_refl (3.01 : ℝ)) hv z0
  obtain ⟨y, a, b, ha, hb, hy, ny, k1, k2, k3, k4, k5, hw, htau⟩ :=
    p6s_rotA hv hdg hα hβ hS (by rw [e0, hh]; norm_num) h12
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := p6s_prep_vals v y
  have w6 : prep 6 v y 6 = v 0 := (prep_per hp y 0).trans w0
  have w7 : prep 6 v y 7 = y := (prep_per hp y 1).trans w1
  have hwmin : ∀ x ∈ PG 6 loP hiP6 3.01, tauD (prep 6 v y) 6 ≤ tauD x 6 := fun x hx => by
    rw [htau]; exact hmin x hx
  have hwdg := p6s_dg_prep hp hdg k3 k4 k5
  -- `v 0` stays non-straight: `det(v 5, v 0, y) = b det(v 5, v 0, v 2) > 0`
  have q502 : 0 < det3 (v 5) (v 0) (v 2) := by
    have h := hdet 5 3 (by norm_num) (by norm_num)
    rw [show 5 + 1 = 6 from rfl, show 5 + 3 = 8 from rfl, v6, v8] at h
    refine lt_of_le_of_ne h (Ne.symm fun hz => z5 ?_)
    exact (p6s_z3n hv hnp 5 (show det3 (v 5) (v (5 + 1)) (v (5 + 3)) = 0 by
      rw [show 5 + 1 = 6 from rfl, show 5 + 3 = 8 from rfl, v6, v8]; exact hz)).1
  have z5w : ¬ p6sZ (prep 6 v y) 5 := by
    intro h
    have h' : det3 (prep 6 v y 5) (prep 6 v y 6) (prep 6 v y 7) = 0 := h
    rw [w5, w6, w7, hy] at h'
    have e : det3 (v 5) (v 0) (a • v 0 + b • v 2) = b * det3 (v 5) (v 0) (v 2) := by
      simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e] at h'
    exact (mul_pos hb q502).ne' h'
  have hnpw : ¬ ∀ s, p6sZ (prep 6 v y) s := fun h => z5w (h 5)
  have hn1w : ‖prep 6 v y 1‖ = 2 := by rw [w1, ny]; exact hn1.symm
  have h := p6s_LNS' h087 hw hwmin hwdg hnpw z5w hn1w
  rw [w0, w1] at h
  linarith

set_option maxHeartbeats 2000000 in
/-- **A straight vertex `v 1` with straight `v 0`** of a minimizer has `|v 1 - v 2| = 2`. -/
theorem p6s_LB (h087 : Ineq.Entry0087) {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (hmin : ∀ w ∈ PG 6 loP hiP6 3.01, tauD v 6 ≤ tauD w 6)
    (hdg : ∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (v n) (v (n + l))) (hnp : ¬ ∀ s, p6sZ v s)
    (z5 : p6sZ v 5) (z0 : p6sZ v 0) : dist (v 1) (v 2) = 2 := by
  have hp := hv.1
  have hn := hv.2.1
  have hh : h0 = 1.26 := rfl
  have v6 : v 6 = v 0 := by simpa using hp 0
  have v7 : v 7 = v 1 := by simpa using hp 1
  -- `v 5` is not straight
  have z4 : ¬ p6sZ v 4 := fun h4 => hnp (p6s_allZ_shift hp 4 (p6s_cons3 (p6s_shift hv 4)
    (by rw [p6sZ_shift]; exact h4) (by rw [p6sZ_shift]; exact z5)
    (by rw [p6sZ_shift]; exact (p6sZ_per hp 0).mpr z0)))
  -- `|v 0 - v 1| = 2`
  obtain ⟨hs, hm, hd, hnp'⟩ := p6s_shift_min hv hmin hdg hnp 5
  have hA := p6s_LA (v := fun n => v (n + 5)) h087 hs hm hd hnp'
    (by rw [p6sZ_shift]; exact fun h => z4 ((p6sZ_per hp 4).mp h)) (by rw [p6sZ_shift]; exact z5)
  have e01 : dist (v 0) (v 1) = 2 := by
    have h2 : dist (v (1 + 5)) (v (2 + 5)) = 2 := hA.2
    rwa [show 1 + 5 = 6 from rfl, show 2 + 5 = 7 from rfl, v6, v7] at h2
  rcases (hn 1).1.lt_or_eq with hn1 | hn1
  · exact (p6s_Sbig hv hmin hdg z0 hn1).2
  by_contra hne
  have hE1 : 2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 2 * h0 := p6s_edge hv 1
  have h12 : 2 < dist (v 1) (v 2) := lt_of_le_of_ne hE1.1 (Ne.symm hne)
  obtain ⟨α, β, hα, hβ, hS⟩ := ps_cone (by norm_num) (fun _ => le_refl (2 : ℝ)) p6s_hi301
    (fun _ => Or.inl le_rfl) (le_refl (3.01 : ℝ)) hv z0
  obtain ⟨y, a, b, ha, hb, hy, ny, k1, k2, k3, k4, k5, hw, htau⟩ :=
    p6s_rotA hv hdg hα hβ hS (by rw [e01, hh]; norm_num) h12
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := p6s_prep_vals v y
  have w6 : prep 6 v y 6 = v 0 := (prep_per hp y 0).trans w0
  have w7 : prep 6 v y 7 = y := (prep_per hp y 1).trans w1
  have hwmin : ∀ x ∈ PG 6 loP hiP6 3.01, tauD (prep 6 v y) 6 ≤ tauD x 6 := fun x hx => by
    rw [htau]; exact hmin x hx
  have hwdg := p6s_dg_prep hp hdg k3 k4 k5
  -- `det(v 5, v 0, v 2) = 0`: `v 5, v 0, v 1, v 2` are coplanar
  obtain ⟨α', β', hα', hβ', h0'⟩ := ps_cone (by norm_num) (fun _ => le_refl (2 : ℝ)) p6s_hi301
    (fun _ => Or.inl le_rfl) (le_refl (3.01 : ℝ)) hv z5
  rw [show 5 + 1 = 6 from rfl, show 5 + 2 = 7 from rfl, v6, v7] at h0'
  have z0' : det3 (v 0) (v 1) (v 2) = 0 := z0
  have e1 : det3 (v 0) (v 1) (v 2) = α' * det3 (v 5) (v 1) (v 2) := by
    rw [h0']; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have e2 : det3 (v 5) (v 0) (v 2) = β' * det3 (v 5) (v 1) (v 2) := by
    rw [h0']; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have z512 : det3 (v 5) (v 1) (v 2) = 0 := by
    rw [e1] at z0'
    rcases mul_eq_zero.mp z0' with h | h
    · exact absurd h hα'.ne'
    · exact h
  have z502 : det3 (v 5) (v 0) (v 2) = 0 := by rw [e2, z512, mul_zero]
  -- in `prep 6 v y`, `v 0` is straight and `v 5` is not
  have z5w : p6sZ (prep 6 v y) 5 := by
    show det3 (prep 6 v y 5) (prep 6 v y 6) (prep 6 v y 7) = 0
    rw [w5, w6, w7, hy]
    have e : det3 (v 5) (v 0) (a • v 0 + b • v 2) = b * det3 (v 5) (v 0) (v 2) := by
      simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e, z502, mul_zero]
  have z4w : ¬ p6sZ (prep 6 v y) 4 := by
    intro h
    have h' : det3 (prep 6 v y 4) (prep 6 v y 5) (prep 6 v y 6) = 0 := h
    rw [w4, w5, w6] at h'
    exact z4 (show det3 (v 4) (v (4 + 1)) (v (4 + 2)) = 0 by rw [show 4 + 2 = 6 from rfl, v6]; exact h')
  have hnpw : ¬ ∀ s, p6sZ (prep 6 v y) s := fun h => z4w (h 4)
  obtain ⟨hs', hm', hd', hnp''⟩ := p6s_shift_min hw hwmin hwdg hnpw 5
  have hA' := p6s_LA (v := fun n => prep 6 v y (n + 5)) h087 hs' hm' hd' hnp''
    (by rw [p6sZ_shift]; exact fun h => z4w ((p6sZ_per (prep_per hp y) 4).mp h))
    (by rw [p6sZ_shift]; exact z5w)
  have h2 : dist (prep 6 v y (1 + 5)) (prep 6 v y (2 + 5)) = 2 := hA'.2
  rw [show 1 + 5 = 6 from rfl, show 2 + 5 = 7 from rfl, w6, w7] at h2
  linarith

/-- **The edge `v 1 v 2`** of a minimizer (diagonals `> 3.01`, not planar) has length `2`. -/
theorem p6s_edge12 (h087 : Ineq.Entry0087) {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (hmin : ∀ w ∈ PG 6 loP hiP6 3.01, tauD v 6 ≤ tauD w 6)
    (hdg : ∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (v n) (v (n + l))) (hnp : ¬ ∀ s, p6sZ v s) :
    dist (v 1) (v 2) = 2 := by
  have hn := hv.2.1
  by_cases z0 : p6sZ v 0
  · by_cases z5 : p6sZ v 5
    · exact p6s_LB h087 hv hmin hdg hnp z5 z0
    · exact (p6s_LA h087 hv hmin hdg hnp z5 z0).2
  · by_cases z1 : p6sZ v 1
    · rcases (hn 2).1.lt_or_eq with hn2 | hn2
      · obtain ⟨hs, hm, hd, -⟩ := p6s_shift_min hv hmin hdg hnp 1
        exact (p6s_Sbig (v := fun n => v (n + 1)) hs hm hd (by rw [p6sZ_shift]; exact z1)
          (show 2 < ‖v (1 + 1)‖ from hn2)).1
      · exact p6s_LNS h087 hv hmin hdg hnp z0 hn2.symm
    · exact p6s_LNN h087 hv hmin hdg hnp z0 z1

/-- **All edges** of a minimizer (diagonals `> 3.01`, not planar) have length `2`. -/
theorem p6s_edges (h087 : Ineq.Entry0087) {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (hmin : ∀ w ∈ PG 6 loP hiP6 3.01, tauD v 6 ≤ tauD w 6)
    (hdg : ∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (v n) (v (n + l))) (hnp : ¬ ∀ s, p6sZ v s) :
    ∀ i, dist (v i) (v (i + 1)) = 2 := by
  intro i
  have hp := hv.1
  obtain ⟨hs, hm, hd, hnp'⟩ := p6s_shift_min hv hmin hdg hnp (i + 5)
  have h := p6s_edge12 (v := fun n => v (n + (i + 5))) h087 hs hm hd hnp'
  have h' : dist (v (1 + (i + 5))) (v (2 + (i + 5))) = 2 := h
  rwa [show 1 + (i + 5) = i + 6 by ring, show 2 + (i + 5) = i + 1 + 6 by ring, hp, hp] at h'

/-- **Case II of `P6str`**: a minimizer with all diagonals `> 3.01` has `τ ≥ 0.712` (from `P6T1w`). -/
theorem p6s_IIall (h087 : Ineq.Entry0087) (hT : P6T1w) {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (hmin : ∀ w ∈ PG 6 loP hiP6 3.01, tauD v 6 ≤ tauD w 6)
    (hdg : ∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (v n) (v (n + l))) : 0.712 ≤ tauD v 6 := by
  by_cases hnp : ∀ s, p6sZ v s
  · exact p6s_planar hv hnp
  · exact hT v hv (p6s_edges h087 hv hmin hdg hnp)

/-- **`P6sIIrest`** from `P6T1w`. -/
theorem p6s_IIrest (h087 : Ineq.Entry0087) (hT : P6T1w) : P6sIIrest :=
  fun _ hv hmin hdg _ => p6s_IIall h087 hT hv hmin hdg

/-- **`P6str`** from the closed-set `5M2` and `4M6` bounds, `P6T1w` and the entries `0057`, `0087`. -/
theorem p6s_P6str (G5 : ∀ x ∈ PG 5 loP hiP5 3.01, 0.616 ≤ tauD x 5)
    (G4 : ∀ x ∈ QG lo6 hi6 3.01, 0.513 ≤ tauD x 4) (h057 : Ineq.Entry0057) (h087 : Ineq.Entry0087)
    (hT : P6T1w) : P6str :=
  p6str_of G5 G4 h057 (p6s_IIsep h087 hT) (p6s_IIrest h087 hT)

end Kepler

#print axioms Kepler.p6s_LA
#print axioms Kepler.p6s_LB
#print axioms Kepler.p6s_IIrest
#print axioms Kepler.p6s_P6str
