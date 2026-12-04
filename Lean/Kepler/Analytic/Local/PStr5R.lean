import Kepler.Analytic.Local.PStr5Two

/-!
# `P5str`: the reflection of the normal form (Section 7)

`pr5 v n = -v ((5 - n % 5) % 5)`: the pentagon `(v 0, v 4, v 3, v 2, v 1)` with the signs reversed. It keeps `v 0`
(up to sign) and its straightness (`v 0 = α v 4 + β v 1` becomes `pr5 v 0 = β pr5 v 4 + α pr5 v 1`), exchanges the
neighbours `v 1 ↔ v 4` and `v 2 ↔ v 3`, maps the edge `n` to the edge `4 - n` (so `hiS m` to `hiS (6 - m % 5)`),
keeps all distances, norms, the signs of the determinants (the order and the signs are both reversed) and `τ`
(`pr5_tauD`), and maps minimizers to minimizers (`pr5_mem`, `pr5_min`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- The reflected pentagon. -/
def pr5 (v : ℕ → R3) : ℕ → R3 := fun n => -v ((5 - n % 5) % 5)

theorem pr5_0 (v : ℕ → R3) : pr5 v 0 = -v 0 := rfl
theorem pr5_1 (v : ℕ → R3) : pr5 v 1 = -v 4 := rfl
theorem pr5_2 (v : ℕ → R3) : pr5 v 2 = -v 3 := rfl
theorem pr5_3 (v : ℕ → R3) : pr5 v 3 = -v 2 := rfl
theorem pr5_4 (v : ℕ → R3) : pr5 v 4 = -v 1 := rfl

theorem pr5_per (v : ℕ → R3) (n : ℕ) : pr5 v (n + 5) = pr5 v n := by
  simp only [pr5, Nat.add_mod_right]

theorem pr5_5 (v : ℕ → R3) : pr5 v 5 = -v 0 := by rw [show (5 : ℕ) = 0 + 5 from rfl, pr5_per, pr5_0]
theorem pr5_6 (v : ℕ → R3) : pr5 v 6 = -v 4 := by rw [show (6 : ℕ) = 1 + 5 from rfl, pr5_per, pr5_1]
theorem pr5_7 (v : ℕ → R3) : pr5 v 7 = -v 3 := by rw [show (7 : ℕ) = 2 + 5 from rfl, pr5_per, pr5_2]
theorem pr5_8 (v : ℕ → R3) : pr5 v 8 = -v 2 := by rw [show (8 : ℕ) = 3 + 5 from rfl, pr5_per, pr5_3]

theorem pr5_dist (a b : R3) : dist (-a) (-b) = dist a b := by rw [dist_neg_neg]

theorem hiS_mod (m : ℕ) : hiS m = hiS (m % 5) := by
  funext n
  unfold hiS hiP5
  rw [show (n + m) % 5 = (n + m % 5) % 5 by omega]

/-- The reflected edge bounds. -/
theorem hiS_refl (m n : ℕ) : hiS (6 - m % 5) n = hiS m ((9 - n % 5) % 5) := by
  unfold hiS hiP5
  have h5 : m % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have h5' : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  congr 1
  apply propext
  omega

set_option maxHeartbeats 2000000 in
/-- **The reflection preserves the system** (with the reflected edge bounds). -/
theorem pr5_mem {m : ℕ} {v : ℕ → R3} (hv : v ∈ PG 5 loP (hiS m) 3.01) : pr5 v ∈ PG 5 loP (hiS (6 - m % 5)) 3.01 := by
  obtain ⟨hp, hn, he, hd, hdet⟩ := hv
  have v5 : v 5 = v 0 := by simpa using hp 0
  have v6 : v 6 = v 1 := by simpa using hp 1
  have v7 : v 7 = v 2 := by simpa using hp 2
  have v8 : v 8 = v 3 := by simpa using hp 3
  refine pg_mem_of (by norm_num) (fun n => rfl) (fun n => hiS_per _ n) (pr5_per v) fun n hn5 => ?_
  have hsd : ∀ a b, dist (-v a) (-v b) = dist (v a) (v b) := fun a b => pr5_dist _ _
  have hneg : ∀ a b c : R3, det3 (-a) (-b) (-c) = det3 c b a := qr_det
  -- the edges of `v` in both orders
  have E : ∀ i, 2 ≤ dist (v i) (v (i + 1)) ∧ dist (v i) (v (i + 1)) ≤ hiS m i := he
  interval_cases n
  · refine ⟨by rw [pr5_0, norm_neg]; exact hn 0, ?_, fun l h1 h2 => ?_, fun l h1 h2 => ?_⟩
    · rw [pr5_0, show (0 : ℕ) + 1 = 1 from rfl, pr5_1, hsd, dist_comm, hiS_refl]
      have h := E 4
      rwa [show (4 : ℕ) + 1 = 5 from rfl, v5] at h
    · have hl : l ≤ 3 := by omega
      interval_cases l
      · rw [pr5_0, show (0 : ℕ) + 2 = 2 from rfl, pr5_2, hsd]; exact hd 0 3 (by norm_num) le_rfl
      · rw [pr5_0, show (0 : ℕ) + 3 = 3 from rfl, pr5_3, hsd]; exact hd 0 2 le_rfl (by norm_num)
    · have hl : l ≤ 4 := by omega
      interval_cases l
      · rw [pr5_0, show (0 : ℕ) + 1 = 1 from rfl, show (0 : ℕ) + 2 = 2 from rfl, pr5_1, pr5_2, hneg]
        have h := hdet 3 2 le_rfl (by norm_num)
        rwa [show (3 : ℕ) + 1 = 4 from rfl, show (3 : ℕ) + 2 = 5 from rfl, v5] at h
      · rw [pr5_0, show (0 : ℕ) + 1 = 1 from rfl, show (0 : ℕ) + 3 = 3 from rfl, pr5_1, pr5_3, hneg]
        have h := hdet 2 3 (by norm_num) (by norm_num)
        have e : det3 (v 2) (v 4) (v 0) = det3 (v 4) (v 0) (v 2) := by simp only [det3]; ring
        rw [e]
        have h' := hdet 4 3 (by norm_num) (by norm_num)
        rwa [show (4 : ℕ) + 1 = 5 from rfl, show (4 : ℕ) + 3 = 7 from rfl, v5, v7] at h'
      · rw [pr5_0, show (0 : ℕ) + 1 = 1 from rfl, show (0 : ℕ) + 4 = 4 from rfl, pr5_1, pr5_4, hneg]
        have h := hdet 4 2 le_rfl (by norm_num)
        rw [show (4 : ℕ) + 1 = 5 from rfl, show (4 : ℕ) + 2 = 6 from rfl, v5, v6] at h
        have e : det3 (v 1) (v 4) (v 0) = det3 (v 4) (v 0) (v 1) := by simp only [det3]; ring
        rw [e]; exact h
  · refine ⟨by rw [pr5_1, norm_neg]; exact hn 4, ?_, fun l h1 h2 => ?_, fun l h1 h2 => ?_⟩
    · rw [pr5_1, show (1 : ℕ) + 1 = 2 from rfl, pr5_2, hsd, dist_comm, hiS_refl]; exact E 3
    · have hl : l ≤ 3 := by omega
      interval_cases l
      · rw [pr5_1, show (1 : ℕ) + 2 = 3 from rfl, pr5_3, hsd]
        have h := hd 2 2 le_rfl (by norm_num); rwa [dist_comm] at h
      · rw [pr5_1, show (1 : ℕ) + 3 = 4 from rfl, pr5_4, hsd]
        have h := hd 1 3 (by norm_num) le_rfl; rwa [dist_comm] at h
    · have hl : l ≤ 4 := by omega
      interval_cases l
      · rw [pr5_1, show (1 : ℕ) + 1 = 2 from rfl, show (1 : ℕ) + 2 = 3 from rfl, pr5_2, pr5_3, hneg]
        exact hdet 2 2 le_rfl (by norm_num)
      · rw [pr5_1, show (1 : ℕ) + 1 = 2 from rfl, show (1 : ℕ) + 3 = 4 from rfl, pr5_2, pr5_4, hneg]
        have h := hdet 3 3 (by norm_num) (by norm_num)
        rw [show (3 : ℕ) + 1 = 4 from rfl, show (3 : ℕ) + 3 = 6 from rfl, v6] at h
        have e : det3 (v 1) (v 3) (v 4) = det3 (v 3) (v 4) (v 1) := by simp only [det3]; ring
        rw [e]; exact h
      · rw [pr5_1, show (1 : ℕ) + 1 = 2 from rfl, show (1 : ℕ) + 4 = 5 from rfl, pr5_2, pr5_5, hneg]
        have h := hdet 3 2 le_rfl (by norm_num)
        rw [show (3 : ℕ) + 1 = 4 from rfl, show (3 : ℕ) + 2 = 5 from rfl, v5] at h
        have e : det3 (v 0) (v 3) (v 4) = det3 (v 3) (v 4) (v 0) := by simp only [det3]; ring
        rw [e]; exact h
  · refine ⟨by rw [pr5_2, norm_neg]; exact hn 3, ?_, fun l h1 h2 => ?_, fun l h1 h2 => ?_⟩
    · rw [pr5_2, show (2 : ℕ) + 1 = 3 from rfl, pr5_3, hsd, dist_comm, hiS_refl]; exact E 2
    · have hl : l ≤ 3 := by omega
      interval_cases l
      · rw [pr5_2, show (2 : ℕ) + 2 = 4 from rfl, pr5_4, hsd]
        have h := hd 1 2 le_rfl (by norm_num); rwa [dist_comm] at h
      · rw [pr5_2, show (2 : ℕ) + 3 = 5 from rfl, pr5_5, hsd]
        have h := hd 0 3 (by norm_num) le_rfl; rwa [dist_comm] at h
    · have hl : l ≤ 4 := by omega
      interval_cases l
      · rw [pr5_2, show (2 : ℕ) + 1 = 3 from rfl, show (2 : ℕ) + 2 = 4 from rfl, pr5_3, pr5_4, hneg]
        exact hdet 1 2 le_rfl (by norm_num)
      · rw [pr5_2, show (2 : ℕ) + 1 = 3 from rfl, show (2 : ℕ) + 3 = 5 from rfl, pr5_3, pr5_5, hneg]
        have h := hdet 2 3 (by norm_num) (by norm_num)
        rw [show (2 : ℕ) + 1 = 3 from rfl, show (2 : ℕ) + 3 = 5 from rfl, v5] at h
        have e : det3 (v 0) (v 2) (v 3) = det3 (v 2) (v 3) (v 0) := by simp only [det3]; ring
        rw [e]; exact h
      · rw [pr5_2, show (2 : ℕ) + 1 = 3 from rfl, show (2 : ℕ) + 4 = 6 from rfl, pr5_3, pr5_6, hneg]
        have h := hdet 2 2 le_rfl (by norm_num)
        rw [show (2 : ℕ) + 1 = 3 from rfl, show (2 : ℕ) + 2 = 4 from rfl] at h
        have e : det3 (v 4) (v 2) (v 3) = det3 (v 2) (v 3) (v 4) := by simp only [det3]; ring
        rw [e]; exact h
  · refine ⟨by rw [pr5_3, norm_neg]; exact hn 2, ?_, fun l h1 h2 => ?_, fun l h1 h2 => ?_⟩
    · rw [pr5_3, show (3 : ℕ) + 1 = 4 from rfl, pr5_4, hsd, dist_comm, hiS_refl]; exact E 1
    · have hl : l ≤ 3 := by omega
      interval_cases l
      · rw [pr5_3, show (3 : ℕ) + 2 = 5 from rfl, pr5_5, hsd]
        have h := hd 0 2 le_rfl (by norm_num); rwa [dist_comm] at h
      · rw [pr5_3, show (3 : ℕ) + 3 = 6 from rfl, pr5_6, hsd]
        exact hd 2 2 le_rfl (by norm_num)
    · have hl : l ≤ 4 := by omega
      interval_cases l
      · rw [pr5_3, show (3 : ℕ) + 1 = 4 from rfl, show (3 : ℕ) + 2 = 5 from rfl, pr5_4, pr5_5, hneg]
        exact hdet 0 2 le_rfl (by norm_num)
      · rw [pr5_3, show (3 : ℕ) + 1 = 4 from rfl, show (3 : ℕ) + 3 = 6 from rfl, pr5_4, pr5_6, hneg]
        have h := hdet 1 3 (by norm_num) (by norm_num)
        rw [show (1 : ℕ) + 1 = 2 from rfl, show (1 : ℕ) + 3 = 4 from rfl] at h
        have e : det3 (v 4) (v 1) (v 2) = det3 (v 1) (v 2) (v 4) := by simp only [det3]; ring
        rw [e]; exact h
      · rw [pr5_3, show (3 : ℕ) + 1 = 4 from rfl, show (3 : ℕ) + 4 = 7 from rfl, pr5_4, pr5_7, hneg]
        have h := hdet 1 2 le_rfl (by norm_num)
        rw [show (1 : ℕ) + 1 = 2 from rfl, show (1 : ℕ) + 2 = 3 from rfl] at h
        have e : det3 (v 3) (v 1) (v 2) = det3 (v 1) (v 2) (v 3) := by simp only [det3]; ring
        rw [e]; exact h
  · refine ⟨by rw [pr5_4, norm_neg]; exact hn 1, ?_, fun l h1 h2 => ?_, fun l h1 h2 => ?_⟩
    · rw [pr5_4, show (4 : ℕ) + 1 = 5 from rfl, pr5_5, hsd, dist_comm, hiS_refl]; exact E 0
    · have hl : l ≤ 3 := by omega
      interval_cases l
      · rw [pr5_4, show (4 : ℕ) + 2 = 6 from rfl, pr5_6, hsd]
        have h := hd 1 3 (by norm_num) le_rfl; rwa [show (1 : ℕ) + 3 = 4 from rfl] at h
      · rw [pr5_4, show (4 : ℕ) + 3 = 7 from rfl, pr5_7, hsd]
        have h := hd 1 2 le_rfl (by norm_num); rwa [show (1 : ℕ) + 2 = 3 from rfl] at h
    · have hl : l ≤ 4 := by omega
      interval_cases l
      · rw [pr5_4, show (4 : ℕ) + 1 = 5 from rfl, show (4 : ℕ) + 2 = 6 from rfl, pr5_5, pr5_6, hneg]
        have h := hdet 4 2 le_rfl (by norm_num)
        rw [show (4 : ℕ) + 1 = 5 from rfl, show (4 : ℕ) + 2 = 6 from rfl, v5, v6] at h
        exact h
      · rw [pr5_4, show (4 : ℕ) + 1 = 5 from rfl, show (4 : ℕ) + 3 = 7 from rfl, pr5_5, pr5_7, hneg]
        have h := hdet 0 3 (by norm_num) (by norm_num)
        rw [show (0 : ℕ) + 1 = 1 from rfl, show (0 : ℕ) + 3 = 3 from rfl] at h
        have e : det3 (v 3) (v 0) (v 1) = det3 (v 0) (v 1) (v 3) := by simp only [det3]; ring
        rw [e]; exact h
      · rw [pr5_4, show (4 : ℕ) + 1 = 5 from rfl, show (4 : ℕ) + 4 = 8 from rfl, pr5_5, pr5_8, hneg]
        have h := hdet 0 2 le_rfl (by norm_num)
        rw [show (0 : ℕ) + 1 = 1 from rfl, show (0 : ℕ) + 2 = 2 from rfl] at h
        have e : det3 (v 2) (v 0) (v 1) = det3 (v 0) (v 1) (v 2) := by simp only [det3]; ring
        rw [e]; exact h

/-- **The reflection keeps `τ`.** -/
theorem pr5_tauD {v : ℕ → R3} (hp : ∀ n, v (n + 5) = v n) : tauD (pr5 v) 5 = tauD v 5 := by
  have v5 : v 5 = v 0 := by simpa using hp 0
  have v6 : v 6 = v 1 := by simpa using hp 1
  simp only [tauD, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat,
    pr5_1, pr5_2, pr5_3, pr5_4, pr5_5, pr5_6, pr5_0, v5, v6, norm_neg, qs_dihV_neg]
  rw [qs_dihV_comm (v 4) (v 3) (v 0), qs_dihV_comm (v 3) (v 2) (v 4), qs_dihV_comm (v 2) (v 1) (v 3),
    qs_dihV_comm (v 1) (v 0) (v 2), qs_dihV_comm (v 0) (v 4) (v 1)]
  ring

theorem pr5_pr {v : ℕ → R3} (hp : ∀ n, v (n + 5) = v n) : pr5 (pr5 v) = v := by
  funext n
  have hm := pg_rep_mod hp
  have e0 : v n = v (n % 5) := by simpa using hm n 0
  rw [e0]
  have h5 : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  unfold pr5
  rw [neg_neg]
  congr 1
  omega

theorem hiS_refl2 (m : ℕ) : hiS (6 - (6 - m % 5) % 5) = hiS m := by
  rw [hiS_mod m, hiS_mod (6 - (6 - m % 5) % 5)]
  congr 1
  omega

/-- **The reflection maps minimizers to minimizers.** -/
theorem pr5_min {m : ℕ} {v : ℕ → R3} (hv : v ∈ PG 5 loP (hiS m) 3.01)
    (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5) :
    ∀ w ∈ PG 5 loP (hiS (6 - m % 5)) 3.01, tauD (pr5 v) 5 ≤ tauD w 5 := by
  intro w hw
  have hw' := pr5_mem hw
  rw [hiS_refl2] at hw'
  have h := hmin _ hw'
  rw [pr5_tauD hw.1] at h
  rw [pr5_tauD hv.1]
  exact h

end Kepler

#print axioms Kepler.pr5_mem
#print axioms Kepler.pr5_tauD
#print axioms Kepler.pr5_min
