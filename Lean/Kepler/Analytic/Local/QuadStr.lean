import Kepler.Analytic.Local.QuadStrC
import Kepler.Analytic.Local.QuadT3

/-!
# Straight vertices of `4M6` and Theorem `main-local` (4) (Section 7)

**`q4M6str_of_G`**: `Q4M6str` (a minimizer of `τ` on `4M6` with a vanishing determinant has `τ ≥ 0.477`) from
Lemma `G` (`Q4G`, `Local/QuadG.lean`) and the entries. Let `v` be such a minimizer.

* The vertices `v 0`, `v 1` of the distinguished edge are not straight (`qs_no_str0`, `qs_no_str1`).
* If `v 3` is straight (`qs_core`): `v 3 = α v 2 + β v 0` with `α, β > 0` (the acute angles at `v 0`, `v 2`, entry
  `2485876245a`). If `|v 1 - v 3| = 3.01`, the slice along `v 1 v 3` gives `4T5` (`qs_split`, `q4_T5s`). If
  `|v 1 - v 2| = 2`, this contradicts `Q4G'` (the mirror image of Lemma `G`). Otherwise the lateral motion of `v 1`
  decreases `τ` (`qs_lat`), contradicting minimality.
* If `v 2` is straight, the reflection `qr v` (again a minimizer) has `v 3` straight.

**`main_local_quad4_of_G`**: Theorem `main-local` (4) from the entries and Lemma `G` (proved in
`Local/QuadGProof.lean`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- **A straight vertex `v 3` at a minimizer of `τ` on `4M6`** (assuming the mirror image of Lemma `G`). -/
theorem qs_core (h036 : Ineq.Entry0036) (h037 : Ineq.Entry0037) (h087 : Ineq.Entry0087) (h212 : Ineq.Entry0212)
    (h034 : Ineq.Entry0034) (hG' : Q4G') {v : ℕ → R3} (hv : v ∈ QG lo6 hi6 3.01)
    (hmin : ∀ w ∈ QG lo6 hi6 3.01, tauD v 4 ≤ tauD w 4) (h : det3 (v 2) (v 3) (v 0) = 0) :
    0.477 ≤ tauD v 4 := by
  have hh : h0 = 1.26 := rfl
  have hp := hv.1
  obtain ⟨hn, e01, e12, e23, e30, d02, d13⟩ := qs_data hv
  have hd : 0 < det3 (v 0) (v 1) (v 2) := lt_of_le_of_ne (hv.2.2.2.2 0) (Ne.symm (qs_no_str1 h036 h037 hv))
  have i02 : Indep2 (v 0) (v 2) := indep_of_det13 hd.ne'
  have h0' : v 0 ≠ 0 := i02.ne_zero
  have h2' : v 2 ≠ 0 := i02.symm.ne_zero
  -- `v 3 = α v 2 + β v 0` with `α, β > 0`
  obtain ⟨α, β, hαβ⟩ := qs_span h i02.symm
  have hβ : 0 < β :=
    qs_sign_pos hαβ h2' (perpTo_ne_zero i02.symm)
      (qs_dihV_lt h2' (q4_acute h036 (hn 2) (hn 3) (hn 0) e23 e30 (by rw [dist_comm]; linarith)))
  have hα : 0 < α := by
    have hβα : v 3 = β • v 0 + α • v 2 := by rw [hαβ, add_comm]
    exact qs_sign_pos hβα h0' (perpTo_ne_zero i02)
      (qs_dihV_lt h0' (q4_acute h036 (hn 0) (hn 3) (hn 2) (qs_swap e30) (qs_swap e23) (by linarith)))
  have hi30 : Indep2 (v 3) (v 0) :=
    SCS.indep_of_dist (hn 3).1 (hn 3).2 (hn 0).1 (hn 0).2 e30.1 (by rw [hh] at e30; linarith [e30.2])
  -- a diagonal `3.01`: `4T5`
  rcases eq_or_lt_of_le d13 with h13 | h13
  · have hi13 : Indep2 (v 1) (v 3) :=
      SCS.indep_of_dist (hn 1).1 (hn 1).2 (hn 3).1 (hn 3).2 (by linarith) (by linarith)
    have hs := qs_split hp hα hβ hαβ hd.ne' hi13 hi30
    have := q4_T5s h212 h034 hn e01 e12 e23 e30 h13.symm hs
    linarith
  -- an edge `2` next to the distinguished edge: Lemma `G`
  rcases eq_or_lt_of_le e12.1 with h12 | h12
  · exact (hG' v hv α β hα hβ hαβ hd h12.symm).elim
  -- otherwise the lateral motion of `v 1` decreases `τ`
  obtain ⟨w, hw, hlt⟩ := qs_lat h087 hv hα hβ hαβ hd h13 h12
  linarith [hmin w hw]

/-- **`Q4M6str` from Lemma `G`**: a minimizer of `τ` on `4M6` with a straight vertex has `τ ≥ 0.477`. -/
theorem q4M6str_of_G (h036 : Ineq.Entry0036) (h037 : Ineq.Entry0037) (h087 : Ineq.Entry0087)
    (h212 : Ineq.Entry0212) (h034 : Ineq.Entry0034) (hG : Q4G) : Q4M6str := by
  have hG' := q4G'_of_G hG
  rintro v hv hmin ⟨n, hn⟩
  have hp := hv.1
  have hq : ∀ m q, v (m + 4 * q) = v m := by
    intro m q
    induction q with
    | zero => simp
    | succ q ih => rw [show m + 4 * (q + 1) = (m + 4 * q) + 4 by ring, hp, ih]
  have hm : ∀ j, v (n + j) = v (n % 4 + j) := by
    intro j
    rw [← hq (n % 4 + j) (n / 4)]
    congr 1
    omega
  have hm0 : v n = v (n % 4) := by simpa using hm 0
  rw [hm0, hm 1, hm 2] at hn
  have v4 : v 4 = v 0 := hp 0
  have v5 : v 5 = v 1 := hp 1
  have h4 : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases h : n % 4
  · exact absurd hn (qs_no_str1 h036 h037 hv)
  · -- `v 2` is straight: the reflection has `v 3` straight
    have e : det3 (qr v 2) (qr v 3) (qr v 0) = 0 := by
      rw [qr_2, qr_3, qr_0, v5, qr_det]
      exact hn
    have := qs_core h036 h037 h087 h212 h034 hG' (qr_mem hv) (qr_min hv hmin) e
    rwa [qr_tauD hp] at this
  · have e : det3 (v 2) (v 3) (v 0) = 0 := by
      have h' : det3 (v 2) (v 3) (v 4) = 0 := hn
      rwa [v4] at h'
    exact qs_core h036 h037 h087 h212 h034 hG' hv hmin e
  · have e : det3 (v 3) (v 0) (v 1) = 0 := by
      have h' : det3 (v 3) (v 4) (v 5) = 0 := hn
      rwa [v4, v5] at h'
    exact absurd e (qs_no_str0 h036 h037 hv)

/-- **Theorem `main-local` (4)** (quadrilaterals with a protracted edge and diagonals `≥ √8`: `τ ≥ 0.477`) from the
entries and Lemma `G` (`Q4G`). -/
theorem main_local_quad4_of_G (h057 : Ineq.Entry0057) (h095 : Ineq.Entry0095) (h087 : Ineq.Entry0087)
    (h019 : Ineq.Entry0019) (h212 : Ineq.Entry0212) (h034 : Ineq.Entry0034) (h203 : Ineq.Entry0203)
    (h036 : Ineq.Entry0036) (h037 : Ineq.Entry0037)
    (h083 : Ineq.Entry0083) (h080 : Ineq.Entry0080) (h081 : Ineq.Entry0081) (h078 : Ineq.Entry0078)
    (h079 : Ineq.Entry0079) (h030 : Ineq.Entry0030) (h185 : Ineq.Entry0185) (h820 : Ineq.Entry0820)
    (h821 : Ineq.Entry0821) (h822 : Ineq.Entry0822) (hG : Q4G) :
    ∀ x : ℕ → R3, LFan x 4 → EdgesPro x 4 → DiagGe x 4 √8 → 0.477 ≤ tauP x 4 :=
  main_local_quad4_of_T3 h057 h095 h087 h019 h212 h034 h203
    (q4_T3 h083 h080 h081 h078 h079 h030 h185 h820 h821 h822) (q4M6str_of_G h036 h037 h087 h212 h034 hG)

end Kepler

#print axioms Kepler.qs_core
#print axioms Kepler.q4M6str_of_G
#print axioms Kepler.main_local_quad4_of_G
