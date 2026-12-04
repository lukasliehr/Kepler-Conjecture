import Kepler.Analytic.Local.T5Angle
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Lemma `5T1` (Section 7)

**`p5T1`**: a pentagon local fan with all edges `2` and all diagonals `≥ 3.01` has `τ ≥ 0.616` (`P5T1`).

* (a) `t5_ptolemy`: with `x i x (i+2)` a shortest diagonal, Ptolemy's inequality for `x i, x (i+2), x (i+3),
  x (i+4)` gives `|x i - x (i+3)| |x (i+2) - x (i+4)| ≤ 2t + 4`, so the smaller factor `d` has `d² ≤ 2d + 4`, i.e.
  `d ≤ 1 + √5 < 3.237`: a vertex with both diagonals `≤ 3.237`.
* (b) `t5_good`: slicing along the diagonals at `x 0`, `τ = τ(T₁) + τ(S) + τ(T₄)` with `τ(Tᵢ) > τ_d(Tᵢ)`
  (`outer_taud_lt`); step (c) (`t5_angle`: one outer simplex has `Δ ≥ 20`) and the table (`t5_comb`).
-/

namespace Kepler

open Set Filter Topology Real
open scoped RealInnerProductSpace

/-- **Lemma `5T1`**: pentagons with all edges `2` and all diagonals `≥ 3.01`. -/
def P5T1 : Prop :=
  ∀ x : ℕ → R3, LFan x 5 → (∀ i, dist (x i) (x (i + 1)) = 2) → DiagGe x 5 3.01 → 0.616 ≤ tauP x 5

/-- (b) `5T1` when both diagonals at `x 0` are `≤ 3.237`. -/
theorem t5_good (E : T5E) (h030 : Ineq.Entry0030) (h185 : Ineq.Entry0185) (h820 : Ineq.Entry0820)
    (h821 : Ineq.Entry0821) (h822 : Ineq.Entry0822) (h140 : Ineq.Entry0140) (h131 : Ineq.Entry0131)
    (h090 : Ineq.Entry0090) {x : ℕ → R3} (hL : LFan x 5) (hE : ∀ i, dist (x i) (x (i + 1)) = 2)
    (hD : DiagGe x 5 3.01) (h2 : dist (x 0) (x 2) ≤ 3.237) (h3 : dist (x 0) (x 3) ≤ 3.237) :
    0.616 < tauP x 5 := by
  have hc := hL.conv
  have hs : tauP x 5 = tauTri (sx (x 1) (x 0) (x 2)) + tauTri (sx (x 0) (x 2) (x 3)) +
      tauTri (sx (x 4) (x 0) (x 3)) := by
    rw [pent_split hL, q4_split (lfan_pq hL).conv]
    simp only [pq_0, pq_1, pq_2, pq_3]
    rw [hc.x_k, q4_tauTri_cyc (x 2) (x 0) (x 3), tauTri_swap (x 0) (x 2) (x 3)]
    ring
  have hh : (2 : ℝ) * h0 = 2.52 := by rw [show h0 = 1.26 from rfl]; norm_num
  have nz : ∀ i, 2 ≤ ‖x i‖ ∧ ‖x i‖ ≤ 2.52 := fun i => ⟨hL.norm_ge i, by rw [← hh]; exact hL.norm_le i⟩
  have nb : ∀ i, 4 ≤ ‖x i‖ ^ 2 ∧ ‖x i‖ ^ 2 ≤ 6.3504 := fun i => norm_sq_box (hL.norm_ge i) (hL.norm_le i)
  have e01 : dist (x 0) (x 1) = 2 := hE 0
  have e12 : dist (x 1) (x 2) = 2 := hE 1
  have e23 : dist (x 2) (x 3) = 2 := hE 2
  have e34 : dist (x 3) (x 4) = 2 := hE 3
  have e40 : dist (x 4) (x 0) = 2 := by rw [← hc.x_k]; exact hE 4
  have q01 := t5_e2 e01
  have q12 := t5_e2 e12
  have q23 := t5_e2 e23
  have q34 := t5_e2 e34
  have q40 := t5_e2 e40
  have t2 := t5_d2 (hD 0 2 (by norm_num) (by norm_num) (by omega)) h2
  have t3 := t5_d2 (hD 0 3 (by norm_num) (by norm_num) (by omega)) h3
  have s102 : sx (x 1) (x 0) (x 2) = ⟨‖x 1‖ ^ 2, ‖x 0‖ ^ 2, ‖x 2‖ ^ 2, ‖x 2 - x 0‖ ^ 2, 4, 4⟩ := by
    simp only [sx, q12.1, q01.2]
  have s023 : sx (x 0) (x 2) (x 3) = ⟨‖x 0‖ ^ 2, ‖x 2‖ ^ 2, ‖x 3‖ ^ 2, 4, ‖x 3 - x 0‖ ^ 2, ‖x 2 - x 0‖ ^ 2⟩ := by
    simp only [sx, q23.1]
  have s403 : sx (x 4) (x 0) (x 3) = ⟨‖x 4‖ ^ 2, ‖x 0‖ ^ 2, ‖x 3‖ ^ 2, ‖x 3 - x 0‖ ^ 2, 4, 4⟩ := by
    simp only [sx, q34.2, q40.1]
  -- `Δ > 0` for the outer simplices
  have d012 : 0 < det3 (x 0) (x 1) (x 2) := hc.conv0 (l := 2) le_rfl (by norm_num)
  have d034 : 0 < det3 (x 0) (x 3) (x 4) := hc.det0 (j := 3) (by norm_num) (by norm_num)
  have r102 : det3 (x 1) (x 0) (x 2) = -det3 (x 0) (x 1) (x 2) := by unfold det3; ring
  have r403 : det3 (x 4) (x 0) (x 3) = det3 (x 0) (x 3) (x 4) := by unfold det3; ring
  have p1 : 0 < (sx (x 1) (x 0) (x 2)).delta := by
    rw [delta_eq, r102, neg_sq]; have := pow_pos d012 2; linarith
  have p4 : 0 < (sx (x 4) (x 0) (x 3)).delta := by
    rw [delta_eq, r403]; have := pow_pos d034 2; linarith
  -- step (c)
  have h20 := t5_angle h140 h131 h090 h821 hL hE hD h2 h3
  rw [s102, s403] at h20
  rw [s102] at p1
  rw [s403] at p4
  -- `τ > τ_d` for the outer simplices
  have o1 := outer_taud_lt h030 h185 h820 h821 h822 (nb 1) (nb 0) (nb 2) ⟨t2.1, by linarith [t2.2]⟩ p1
  have o4 := outer_taud_lt h030 h185 h820 h821 h822 (nb 4) (nb 0) (nb 3) ⟨t3.1, by linarith [t3.2]⟩ p4
  have z1 : (0 : ℝ) < ‖x 1‖ := by linarith [(nz 1).1]
  have z4 : (0 : ℝ) < ‖x 4‖ := by linarith [(nz 4).1]
  rw [taud_eq_tdf (‖x 0‖ ^ 2) (‖x 2‖ ^ 2) (‖x 2 - x 0‖ ^ 2) z1] at o1
  rw [taud_eq_tdf (‖x 0‖ ^ 2) (‖x 3‖ ^ 2) (‖x 3 - x 0‖ ^ 2) z4] at o4
  have hcomb := t5_comb E (nb 0) (nb 2) (nb 3) t2 t3 (nz 1) (nz 4) p1.le p4.le h20
  rw [hs, s102, s023, s403]
  linarith

theorem t5_quad {d : ℝ} (h : d * d ≤ 2 * d + 4) : d ≤ 3.237 := by nlinarith

/-- (a) **Ptolemy**: a vertex with both diagonals `≤ 3.237`. -/
theorem t5_ptolemy {x : ℕ → R3} (hL : LFan x 5) (hE : ∀ i, dist (x i) (x (i + 1)) = 2) :
    ∃ m, dist (x m) (x (m + 2)) ≤ 3.237 ∧ dist (x m) (x (m + 3)) ≤ 3.237 := by
  have hc := hL.conv
  obtain ⟨i, -, hmin⟩ := Finset.exists_min_image (Finset.range 5) (fun n => dist (x n) (x (n + 2)))
    ⟨0, by simp⟩
  have hm : ∀ n, dist (x i) (x (i + 2)) ≤ dist (x n) (x (n + 2)) := by
    intro n
    have h : dist (x i) (x (i + 2)) ≤ dist (x (n % 5)) (x (n % 5 + 2)) :=
      hmin (n % 5) (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    have e1 : x (n % 5) = x n := (hc.mod n).symm
    have e2 : x (n % 5 + 2) = x (n + 2) := by
      rw [hc.mod (n % 5 + 2), hc.mod (n + 2)]
      congr 1
      omega
    rwa [e1, e2] at h
  have hper : x (i + 5) = x i := hc.per i
  have ea : dist (x (i + 3)) (x (i + 4)) = 2 := hE (i + 3)
  have eb : dist (x (i + 2)) (x (i + 3)) = 2 := hE (i + 2)
  have ec : dist (x i) (x (i + 4)) = 2 := by
    rw [dist_comm, ← hper]
    exact hE (i + 4)
  have da : dist (x i) (x (i + 2)) ≤ dist (x i) (x (i + 3)) := by
    have h := hm (i + 3)
    rwa [show i + 3 + 2 = i + 5 by ring, hper, dist_comm (x (i + 3))] at h
  have db : dist (x i) (x (i + 2)) ≤ dist (x (i + 2)) (x (i + 4)) := hm (i + 2)
  have pt := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist (x i) (x (i + 2)) (x (i + 3)) (x (i + 4))
  rw [ea, eb, ec] at pt
  rcases le_total (dist (x i) (x (i + 3))) (dist (x (i + 2)) (x (i + 4))) with h | h
  · have hq : dist (x i) (x (i + 3)) ≤ 3.237 := by
      apply t5_quad
      nlinarith [dist_nonneg (x := x i) (y := x (i + 3))]
    exact ⟨i, by linarith, hq⟩
  · have hq : dist (x (i + 2)) (x (i + 4)) ≤ 3.237 := by
      apply t5_quad
      nlinarith [dist_nonneg (x := x (i + 2)) (y := x (i + 4))]
    refine ⟨i + 2, ?_, ?_⟩
    · rw [show i + 2 + 2 = i + 4 by ring]
      exact hq
    · rw [show i + 2 + 3 = i + 5 by ring, hper, dist_comm]
      linarith

/-- **Lemma `5T1`** from the entries. -/
theorem p5T1 (h059 : Ineq.Entry0059) (h190 : Ineq.Entry0190) (h192 : Ineq.Entry0192) (h031 : Ineq.Entry0031)
    (h097 : Ineq.Entry0097) (h108 : Ineq.Entry0108) (h101 : Ineq.Entry0101) (h040 : Ineq.Entry0040)
    (h022 : Ineq.Entry0022) (h000 : Ineq.Entry0000) (h010 : Ineq.Entry0010) (h211 : Ineq.Entry0211)
    (h005 : Ineq.Entry0005) (h126 : Ineq.Entry0126) (h030 : Ineq.Entry0030) (h185 : Ineq.Entry0185)
    (h820 : Ineq.Entry0820) (h821 : Ineq.Entry0821) (h822 : Ineq.Entry0822) (h140 : Ineq.Entry0140)
    (h131 : Ineq.Entry0131) (h090 : Ineq.Entry0090) : P5T1 := by
  intro x hL hE hD
  have E : T5E := ⟨h059, h190, h192, h031, h097, h108, h101, h040, h022, h000, h010, h211, h005, h126⟩
  obtain ⟨m, hm2, hm3⟩ := t5_ptolemy hL hE
  obtain ⟨hL', hD', hτ⟩ := p5_shift hL hD m
  rw [← hτ]
  refine (t5_good E h030 h185 h820 h821 h822 h140 h131 h090 hL' (fun i => ?_) hD' ?_ ?_).le
  · show dist (x (i + m)) (x (i + 1 + m)) = 2
    rw [show i + 1 + m = i + m + 1 by ring]
    exact hE (i + m)
  · show dist (x (0 + m)) (x (2 + m)) ≤ 3.237
    rw [zero_add, add_comm 2 m]
    exact hm2
  · show dist (x (0 + m)) (x (3 + m)) ≤ 3.237
    rw [zero_add, add_comm 3 m]
    exact hm3

end Kepler

#print axioms Kepler.p5T1
