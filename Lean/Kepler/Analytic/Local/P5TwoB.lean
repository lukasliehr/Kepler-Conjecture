import Kepler.Analytic.Local.P5TwoA
import Kepler.Analytic.Local.PStr5G

/-!
# `P5Two`: a diagonal `3.01` in the non-adjacent normal form (Section 7)

In the normal form `P5TN` (`v 0`, `v 2` straight):

* `v 1 v 3`, `v 4 v 1` are longer than `3.01` (`ps_far`: they are the chords of the straight vertices);
* a diagonal `v 0 v 3`, `v 0 v 2` or `v 2 v 4` of length `3.01` gives `τ ≥ 0.623`: the slices `p5t_split03`,
  `p5t_split02`, `p5t_split24` into a quadrilateral (`≥ 0.513`, `ps_quad513`, the closed-set versions of `4M6`,
  `4M7`, `4M8`, straight vertices allowed) and a triangle with an edge `3.01` (`> 0.11`, `ps_tri011`).

**`p5t_cut`**: if some diagonal is `≤ 3.01`, then `τ ≥ 0.616`.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- Two of three edges of `5M2` are standard. -/
theorem p5t_two_of_three (m : ℕ) {i j k : ℕ} (hi : i < 5) (hj : j < 5) (hk : k < 5) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : (hiS m i ≤ 2 * h0 ∧ hiS m j ≤ 2 * h0) ∨ (hiS m i ≤ 2 * h0 ∧ hiS m k ≤ 2 * h0) ∨
      (hiS m j ≤ 2 * h0 ∧ hiS m k ≤ 2 * h0) := by
  rcases p5t_two_std m hi hj hij with a | a <;> rcases p5t_two_std m hi hk hik with b | b <;>
    rcases p5t_two_std m hj hk hjk with c | c <;> tauto

namespace P5TN

variable {m : ℕ} {v : ℕ → R3} {α β γ δ : ℝ}

/-- The chord `v 1 v 3` of the straight vertex `v 2` is longer than `3.01`. -/
theorem far13 (h : P5TN m v α β γ δ) : 3.01 < dist (v 1) (v 3) := by
  have e1 := h.edge 1
  have e2 := h.edge 2
  exact ps_far h.hγ h.hδ h.s2 (h.nrm 1) (h.nrm 3) (h.nrm 2) (by rw [dist_comm]; exact e1.1) e2.1

/-- The chord `v 4 v 1` of the straight vertex `v 0` is longer than `3.01`. -/
theorem far41 (h : P5TN m v α β γ δ) : 3.01 < dist (v 4) (v 1) := by
  have e0 := h.edge 0
  have e4 := h.e40
  exact ps_far h.hα h.hβ h.s0 (h.nrm 4) (h.nrm 1) (h.nrm 0) (by rw [dist_comm]; exact e4.1) e0.1

end P5TN

variable {m : ℕ} {v : ℕ → R3} {α β γ δ : ℝ}

/-- **A diagonal `v 0 v 3` of length `3.01`**: `τ ≥ 0.623`. -/
theorem p5t_cut03 (h057 : Ineq.Entry0057) (h132 : Ineq.Entry0132)
    (hM6 : ∀ x ∈ QG lo6 hi6 3.01, 0.513 ≤ tauD x 4) (hM7 : ∀ x ∈ QG lo7 hi7 3.01, 0.513 ≤ tauD x 4)
    (hM8 : ∀ x ∈ QG lo8 hi8 3.01, 0.513 ≤ tauD x 4) (h : P5TN m v α β γ δ) (hd : dist (v 0) (v 3) ≤ 3.01) :
    0.616 ≤ tauD v 5 := by
  have hh : (2 : ℝ) * h0 ≤ 3.01 := by rw [show h0 = 1.26 from rfl]; norm_num
  have d03 : dist (v 0) (v 3) = 3.01 := le_antisymm hd h.d03
  have v5 := h.v5
  -- the quadrilateral `v 3, v 0, v 1, v 2`
  have hq : 0.513 ≤ tauD (qd (v 3) (v 0) (v 1) (v 2)) 4 := by
    have hl := p5t_two_of_three m (i := 0) (j := 1) (k := 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    have l0 := h.edge_hi 0
    have l1 := h.edge_hi 1
    have l2 := h.edge_hi 2
    refine ps_quad513 hM6 hM7 hM8 (h.nrm 3) (h.nrm 0) (h.nrm 1) (h.nrm 2)
      ⟨by rw [dist_comm, d03]; exact hh, by rw [dist_comm, d03]⟩ (h.edge 0) (h.edge 1) (h.edge 2) ?_
      (by rw [dist_comm]; exact h.d13) h.d02 ?_ (h.det 0 2 le_rfl (by norm_num)) (h.det 1 2 le_rfl (by norm_num)) ?_
    · rcases hl with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨le_trans l0 a, le_trans l1 b⟩
      · exact Or.inr (Or.inl ⟨le_trans l0 a, le_trans l2 b⟩)
      · exact Or.inr (Or.inr ⟨le_trans l1 a, le_trans l2 b⟩)
    · rw [ps_det_cyc2]
      exact h.det 0 3 (by norm_num) (by norm_num)
    · have t := h.det 2 3 (by norm_num) (by norm_num)
      rwa [show (2 : ℕ) + 3 = 5 from rfl, v5] at t
  -- the triangle `v 4, v 0, v 3`
  have ht : 0.11 < tauTri (sx (v 4) (v 0) (v 3)) := by
    have hs := p5t_two_std m (i := 3) (j := 4) (by norm_num) (by norm_num) (by norm_num)
    have l3 := h.edge_hi 3
    have l4 := h.e40_hi
    have e3 := h.edge 3
    refine ps_tri011 h057 h132 (h.nrm 4) (h.nrm 0) (h.nrm 3) h.e40 ⟨by rw [dist_comm]; exact e3.1,
      by rw [dist_comm]; exact e3.2⟩ ?_ d03
    rcases hs with a | a
    · exact Or.inr (by rw [dist_comm]; exact le_trans l3 a)
    · exact Or.inl (le_trans l4 a)
  rw [p5t_split03 h, qd_rot]
  linarith

/-- **A diagonal `v 0 v 2` of length `3.01`**: `τ ≥ 0.623`. -/
theorem p5t_cut02 (h057 : Ineq.Entry0057) (h132 : Ineq.Entry0132)
    (hM6 : ∀ x ∈ QG lo6 hi6 3.01, 0.513 ≤ tauD x 4) (hM7 : ∀ x ∈ QG lo7 hi7 3.01, 0.513 ≤ tauD x 4)
    (hM8 : ∀ x ∈ QG lo8 hi8 3.01, 0.513 ≤ tauD x 4) (h : P5TN m v α β γ δ) (hd : dist (v 0) (v 2) ≤ 3.01) :
    0.616 ≤ tauD v 5 := by
  have hh : (2 : ℝ) * h0 ≤ 3.01 := by rw [show h0 = 1.26 from rfl]; norm_num
  have d02 : dist (v 0) (v 2) = 3.01 := le_antisymm hd h.d02
  have v5 := h.v5
  -- the quadrilateral `v 0, v 2, v 3, v 4`
  have hq : 0.513 ≤ tauD (qd (v 0) (v 2) (v 3) (v 4)) 4 := by
    have hl := p5t_two_of_three m (i := 2) (j := 3) (k := 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    have l2 := h.edge_hi 2
    have l3 := h.edge_hi 3
    have l4 := h.e40_hi
    refine ps_quad513 hM6 hM7 hM8 (h.nrm 0) (h.nrm 2) (h.nrm 3) (h.nrm 4)
      ⟨by rw [d02]; exact hh, by rw [d02]⟩ (h.edge 2) (h.edge 3) h.e40 ?_ h.d03 h.d24 ?_
      (h.det 2 2 le_rfl (by norm_num)) ?_ ?_
    · rcases hl with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨le_trans l2 a, le_trans l3 b⟩
      · exact Or.inr (Or.inl ⟨le_trans l2 a, le_trans l4 b⟩)
      · exact Or.inr (Or.inr ⟨le_trans l3 a, le_trans l4 b⟩)
    · rw [ps_det_cyc2]
      have t := h.det 2 3 (by norm_num) (by norm_num)
      rwa [show (2 : ℕ) + 3 = 5 from rfl, v5] at t
    · have t := h.det 3 2 le_rfl (by norm_num)
      rwa [show (3 : ℕ) + 1 = 4 from rfl, show (3 : ℕ) + 2 = 5 from rfl, v5] at t
    · have t := h.det 4 3 (by norm_num) (by norm_num)
      have v7 : v 7 = v 2 := by simpa using h.per 2
      rwa [show (4 : ℕ) + 1 = 5 from rfl, show (4 : ℕ) + 3 = 7 from rfl, v5, v7] at t
  -- the triangle `v 1, v 0, v 2`
  have ht : 0.11 < tauTri (sx (v 1) (v 0) (v 2)) := by
    have hs := p5t_two_std m (i := 0) (j := 1) (by norm_num) (by norm_num) (by norm_num)
    have l0 := h.edge_hi 0
    have l1 := h.edge_hi 1
    have e0 := h.edge 0
    refine ps_tri011 h057 h132 (h.nrm 1) (h.nrm 0) (h.nrm 2) ⟨by rw [dist_comm]; exact e0.1,
      by rw [dist_comm]; exact e0.2⟩ (h.edge 1) ?_ d02
    rcases hs with a | a
    · exact Or.inl (by rw [dist_comm]; exact le_trans l0 a)
    · exact Or.inr (le_trans l1 a)
  rw [p5t_split02 h]
  linarith

/-- **A diagonal `v 2 v 4` of length `3.01`**: `τ ≥ 0.623`. -/
theorem p5t_cut24 (h057 : Ineq.Entry0057) (h132 : Ineq.Entry0132)
    (hM6 : ∀ x ∈ QG lo6 hi6 3.01, 0.513 ≤ tauD x 4) (hM7 : ∀ x ∈ QG lo7 hi7 3.01, 0.513 ≤ tauD x 4)
    (hM8 : ∀ x ∈ QG lo8 hi8 3.01, 0.513 ≤ tauD x 4) (h : P5TN m v α β γ δ) (hd : dist (v 2) (v 4) ≤ 3.01) :
    0.616 ≤ tauD v 5 := by
  have hh : (2 : ℝ) * h0 ≤ 3.01 := by rw [show h0 = 1.26 from rfl]; norm_num
  have d24 : dist (v 2) (v 4) = 3.01 := le_antisymm hd h.d24
  have v5 := h.v5
  -- the quadrilateral `v 2, v 4, v 0, v 1`
  have hq : 0.513 ≤ tauD (qd (v 2) (v 4) (v 0) (v 1)) 4 := by
    have hl := p5t_two_of_three m (i := 4) (j := 0) (k := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    have l4 := h.e40_hi
    have l0 := h.edge_hi 0
    have l1 := h.edge_hi 1
    have d41 : 3.01 ≤ dist (v 4) (v 1) := h.far41.le
    refine ps_quad513 hM6 hM7 hM8 (h.nrm 2) (h.nrm 4) (h.nrm 0) (h.nrm 1)
      ⟨by rw [d24]; exact hh, by rw [d24]⟩ h.e40 (h.edge 0) (h.edge 1) ?_ (by rw [dist_comm]; exact h.d02) d41 ?_
      ?_ (h.det 0 2 le_rfl (by norm_num)) (h.det 1 3 (by norm_num) (by norm_num))
    · rcases hl with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨le_trans l4 a, le_trans l0 b⟩
      · exact Or.inr (Or.inl ⟨le_trans l4 a, le_trans l1 b⟩)
      · exact Or.inr (Or.inr ⟨le_trans l0 a, le_trans l1 b⟩)
    · rw [ps_det_cyc2]
      have t := h.det 4 3 (by norm_num) (by norm_num)
      have v7 : v 7 = v 2 := by simpa using h.per 2
      rwa [show (4 : ℕ) + 1 = 5 from rfl, show (4 : ℕ) + 3 = 7 from rfl, v5, v7] at t
    · have t := h.det 4 2 le_rfl (by norm_num)
      have v6 : v 6 = v 1 := by simpa using h.per 1
      rwa [show (4 : ℕ) + 1 = 5 from rfl, show (4 : ℕ) + 2 = 6 from rfl, v5, v6] at t
  -- the triangle `v 3, v 2, v 4`
  have ht : 0.11 < tauTri (sx (v 3) (v 2) (v 4)) := by
    have hs := p5t_two_std m (i := 2) (j := 3) (by norm_num) (by norm_num) (by norm_num)
    have l2 := h.edge_hi 2
    have l3 := h.edge_hi 3
    have e2 := h.edge 2
    refine ps_tri011 h057 h132 (h.nrm 3) (h.nrm 2) (h.nrm 4) ⟨by rw [dist_comm]; exact e2.1,
      by rw [dist_comm]; exact e2.2⟩ (h.edge 3) ?_ d24
    rcases hs with a | a
    · exact Or.inl (by rw [dist_comm]; exact le_trans l2 a)
    · exact Or.inr (le_trans l3 a)
  rw [p5t_split24 h, qd_rot]
  linarith

/-- **A diagonal `≤ 3.01`** in the non-adjacent normal form gives `τ ≥ 0.616`. -/
theorem p5t_cut (h057 : Ineq.Entry0057) (h132 : Ineq.Entry0132)
    (hM6 : ∀ x ∈ QG lo6 hi6 3.01, 0.513 ≤ tauD x 4) (hM7 : ∀ x ∈ QG lo7 hi7 3.01, 0.513 ≤ tauD x 4)
    (hM8 : ∀ x ∈ QG lo8 hi8 3.01, 0.513 ≤ tauD x 4) (h : P5TN m v α β γ δ)
    (hd : dist (v 0) (v 2) ≤ 3.01 ∨ dist (v 0) (v 3) ≤ 3.01 ∨ dist (v 2) (v 4) ≤ 3.01) : 0.616 ≤ tauD v 5 := by
  rcases hd with hd | hd | hd
  · exact p5t_cut02 h057 h132 hM6 hM7 hM8 h hd
  · exact p5t_cut03 h057 h132 hM6 hM7 hM8 h hd
  · exact p5t_cut24 h057 h132 hM6 hM7 hM8 h hd

end Kepler

#print axioms Kepler.p5t_cut
