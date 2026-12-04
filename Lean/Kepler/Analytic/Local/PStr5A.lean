import Kepler.Analytic.Local.PStrBase

/-!
# `P5str`: the normal form (Section 7, straight vertices at the minimizers of `5M2`)

* `hiS m`: the edge bounds of `5M2` started at the vertex `m` (`hiS m n = hiP5 (n + m)`); the distinguished edge
  is the edge `n` with `(n + m) % 5 = 0`.
* **`P5N hi`**: the normal form of `P5str` for the system `PG 5 loP hi 3.01`: a minimizer whose vertex `v 0` is
  straight, `v 0 = α v 4 + β v 1` with `α, β > 0`, has `τ ≥ 0.616`.
* **`p5str_of_N`**: `P5str` from `P5N (hiS m)` for `1 ≤ m ≤ 5` (`ps_straight` gives a straight vertex `v m`; the
  cyclic shift by `m` moves it to `v 0`).
* `ps5_planar`: the planar case (all corner determinants vanish) has `τ ≥ 1`.
* `ps5_tau`: `τ(v) = τ(Q) + (ρ(|v 0|) - 1) π - σ₀` for the quadrilateral `Q = delP v 5 = (v 1, v 2, v 3, v 4)`.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- The edge bounds of `5M2` started at the vertex `m`. -/
noncomputable def hiS (m : ℕ) : ℕ → ℝ := fun n => hiP5 (n + m)

theorem hiS_per (m n : ℕ) : hiS m (n + 5) = hiS m n := by
  unfold hiS
  rw [show n + 5 + m = n + m + 5 by ring, hiP5_per]

theorem hiP5_le (n : ℕ) : hiP5 n ≤ 3.01 := by
  have hh : h0 = 1.26 := rfl
  unfold hiP5
  split_ifs <;> norm_num [hh]

theorem hiS_le (m n : ℕ) : hiS m n ≤ 3.01 := hiP5_le _

theorem hiS_std (m n : ℕ) : hiS m n ≤ 2 * h0 ∨ hiS m (n + 1) ≤ 2 * h0 := by
  unfold hiS hiP5
  by_cases h : (n + m) % 5 = 0
  · right
    rw [if_neg (by omega)]
  · left
    rw [if_neg h]

theorem loP_two (n : ℕ) : 2 ≤ loP n := le_refl (2 : ℝ)

/-- **The normal form of `P5str`**: a minimizer of `τ` on `PG 5 loP hi 3.01` whose vertex `v 0` is straight. -/
def P5N (hi : ℕ → ℝ) : Prop :=
  ∀ v ∈ PG 5 loP hi 3.01, (∀ w ∈ PG 5 loP hi 3.01, tauD v 5 ≤ tauD w 5) →
    ∀ α β : ℝ, 0 < α → 0 < β → v 0 = α • v 4 + β • v 1 → 0.616 ≤ tauD v 5

/-- **`P5str` from its normal form.** -/
theorem p5str_of_N (hN : ∀ m, 1 ≤ m → m ≤ 5 → P5N (hiS m)) : P5str := by
  intro v hv hmin hdet
  obtain ⟨s, hs5, α, β, hα, hβ, hab⟩ :=
    ps_straight (by norm_num) loP_two hiP5_le (hiS_std 0) (le_refl _) hv hdet
  set m := s + 1 with hm
  have hp := hv.1
  -- the shifted configuration
  have hu : (fun n => v (n + m)) ∈ PG 5 loP (hiS m) 3.01 := pg_shift hv m
  have hτu : tauD (fun n => v (n + m)) 5 = tauD v 5 := ps_tauD_shift hp m
  have hmin' : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD (fun n => v (n + m)) 5 ≤ tauD w 5 := by
    intro w hw
    have hw' := pg_unshift (lo := loP) (fun n => rfl) hiP5_per (show m ≤ 5 by omega)
      (show w ∈ PG 5 (fun n => loP (n + m)) (fun n => hiP5 (n + m)) 3.01 from hw)
    have h1 := hmin _ hw'
    have hwp : ∀ n, w (n + 5) = w n := hw.1
    rw [ps_tauD_shift hwp] at h1
    rw [hτu]
    exact h1
  have e0 : v (0 + m) = v (s + 1) := by rw [hm, zero_add]
  have e4 : v (4 + m) = v s := by rw [hm, show 4 + (s + 1) = s + 5 by ring, hp]
  have e1 : v (1 + m) = v (s + 2) := by rw [hm, show 1 + (s + 1) = s + 2 by ring]
  have h := hN m (by omega) (by omega) _ hu hmin' α β hα hβ
    (show v (0 + m) = α • v (4 + m) + β • v (1 + m) by rw [e0, e4, e1]; exact hab)
  rwa [hτu] at h

/-- **The planar case**: all corner determinants vanish, `τ ≥ 1`. -/
theorem ps5_planar {hi : ℕ → ℝ} (hhi : ∀ n, hi n ≤ 3.01) (hstd : ∀ n, hi n ≤ 2 * h0 ∨ hi (n + 1) ≤ 2 * h0)
    {v : ℕ → R3} (hv : v ∈ PG 5 loP hi 3.01) (h : ∀ s, det3 (v s) (v (s + 1)) (v (s + 2)) = 0) :
    1 ≤ tauD v 5 :=
  ps_planar_one (by norm_num) (by norm_num) loP_two hhi hstd (le_refl _) hv h

/-- The data of a configuration of `PG 5 loP hi 3.01`. -/
theorem ps5_data {hi : ℕ → ℝ} (hhi : ∀ n, hi n ≤ 3.01) {v : ℕ → R3} (hv : v ∈ PG 5 loP hi 3.01) :
    (∀ n, 2 ≤ ‖v n‖ ∧ ‖v n‖ ≤ 2 * h0) ∧ (∀ n, 2 ≤ dist (v n) (v (n + 1)) ∧ dist (v n) (v (n + 1)) ≤ 3.01) ∧
      (∀ n, 3.01 ≤ dist (v n) (v (n + 2))) ∧ (∀ n, 3.01 ≤ dist (v n) (v (n + 3))) :=
  ⟨hv.2.1, fun n => ⟨(hv.2.2.1 n).1, le_trans (hv.2.2.1 n).2 (hhi n)⟩,
    fun n => hv.2.2.2.1 n 2 le_rfl (by norm_num), fun n => hv.2.2.2.1 n 3 (by norm_num) le_rfl⟩

/-- **`τ` in the normal form**: `τ(v) = τ(Q) + (ρ(|v 0|) - 1) π - σ₀` with `Q = (v 1, v 2, v 3, v 4)`. -/
theorem ps5_tau {hi : ℕ → ℝ} (hhi : ∀ n, hi n ≤ 3.01) {v : ℕ → R3} (hv : v ∈ PG 5 loP hi 3.01) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (h0 : v 0 = α • v 4 + β • v 1) :
    tauD v 5 = tauD (delP v 5) 4 + ((rho ‖v 0‖ - 1) * π - Ineq.sol0) := by
  obtain ⟨hn, he, -, -⟩ := ps5_data hhi hv
  have hp := hv.1
  have v5 : v 5 = v 0 := hp 0
  have e4 : 2 ≤ dist (v 4) (v 0) ∧ dist (v 4) (v 0) ≤ 3.01 := by rw [← v5]; exact he 4
  have i04 : Indep2 (v 0) (v 4) :=
    SCS.indep_of_dist (hn 0).1 (hn 0).2 (hn 4).1 (hn 4).2 (by rw [dist_comm]; exact e4.1)
      (by rw [dist_comm]; linarith [e4.2])
  have h1 : v 1 ≠ 0 := by
    intro h
    have := (hn 1).1
    rw [h, norm_zero] at this
    norm_num at this
  exact ps_tau_remove (by norm_num) hp hα hβ h0 i04 h1

end Kepler

#print axioms Kepler.p5str_of_N
#print axioms Kepler.ps5_planar
#print axioms Kepler.ps5_tau
