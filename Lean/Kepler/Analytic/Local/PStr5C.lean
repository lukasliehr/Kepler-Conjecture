import Kepler.Analytic.Local.PStr5Q
import Kepler.Analytic.Local.PStr5S

/-!
# `P5str`: a diagonal `3.01` at a pentagon with one straight vertex (Section 7)

In the normal form (`v 0 = α v 4 + β v 1`, `α, β > 0`, the other four corner determinants positive), a diagonal of
length `3.01` gives `τ ≥ 0.623`:

* `v 0 v 2` (`ps5_cut02`): the slice `ps5_split02` into the triangle `v 1, v 0, v 2` (`> 0.11`, `ps_tri011`) and the
  quadrilateral `v 0, v 2, v 3, v 4` (`≥ 0.513`, `ps_quad513`);
* `v 2 v 4` (`ps5_cut24`): `τ(v) = τ_tri(v 3, v 2, v 4) + τ(v 1, v 2, v 4, v 0)` (`ps5_tau`, the slice `q4_split13` of
  the strictly convex quadrilateral `v 1, …, v 4` and `qs_tau` for the quadrilateral with the straight vertex `v 0`);
* `v 0 v 3`, `v 1 v 3`: the reflections (`pr5`) of the two cases;
* `v 1 v 4` is longer than `3.01` (`ps_far`).

**`ps5_cut`**: if some diagonal is `≤ 3.01`, then `τ ≥ 0.616`.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

theorem hiS_two (m i j : ℕ) (hi : i < 5) (hj : j < 5) (hij : i ≠ j) : hiS m i ≤ 2 * h0 ∨ hiS m j ≤ 2 * h0 := by
  unfold hiS hiP5
  by_cases h : (i + m) % 5 = 0
  · right
    rw [if_neg (by omega)]
  · left
    rw [if_neg h]

/-- The normal form with the quadrilateral `v 1, …, v 4` strictly convex. -/
structure P5NF (m : ℕ) (v : ℕ → R3) (α β : ℝ) : Prop where
  mem : v ∈ PG 5 loP (hiS m) 3.01
  ha : 0 < α
  hb : 0 < β
  str : v 0 = α • v 4 + β • v 1
  d0 : 0 < det3 (v 0) (v 1) (v 2)
  d1 : 0 < det3 (v 1) (v 2) (v 3)
  d2 : 0 < det3 (v 2) (v 3) (v 4)
  d3 : 0 < det3 (v 3) (v 4) (v 0)

namespace P5NF

variable {m : ℕ} {v : ℕ → R3} {α β : ℝ}

theorem per (h : P5NF m v α β) : ∀ n, v (n + 5) = v n := h.mem.1

theorem v5 (h : P5NF m v α β) : v 5 = v 0 := by simpa using h.per 0
theorem v6 (h : P5NF m v α β) : v 6 = v 1 := by simpa using h.per 1
theorem v7 (h : P5NF m v α β) : v 7 = v 2 := by simpa using h.per 2

theorem nrm (h : P5NF m v α β) (n : ℕ) : 2 ≤ ‖v n‖ ∧ ‖v n‖ ≤ 2 * h0 := h.mem.2.1 n

theorem edge (h : P5NF m v α β) (n : ℕ) : 2 ≤ dist (v n) (v (n + 1)) ∧ dist (v n) (v (n + 1)) ≤ 3.01 :=
  ⟨(h.mem.2.2.1 n).1, le_trans (h.mem.2.2.1 n).2 (hiS_le m n)⟩

theorem edge_hi (h : P5NF m v α β) (n : ℕ) : dist (v n) (v (n + 1)) ≤ hiS m n := (h.mem.2.2.1 n).2

theorem diag (h : P5NF m v α β) (n : ℕ) : 3.01 ≤ dist (v n) (v (n + 2)) := h.mem.2.2.2.1 n 2 le_rfl (by norm_num)

theorem diag3 (h : P5NF m v α β) (n : ℕ) : 3.01 ≤ dist (v n) (v (n + 3)) :=
  h.mem.2.2.2.1 n 3 (by norm_num) le_rfl

theorem det (h : P5NF m v α β) (n l : ℕ) (h1 : 2 ≤ l) (h2 : l + 1 ≤ 5) :
    0 ≤ det3 (v n) (v (n + 1)) (v (n + l)) := h.mem.2.2.2.2 n l h1 h2

/-- The edge `v 4 v 0`. -/
theorem e40 (h : P5NF m v α β) : 2 ≤ dist (v 4) (v 0) ∧ dist (v 4) (v 0) ≤ 3.01 := by
  have e := h.edge 4; rwa [show (4 : ℕ) + 1 = 5 from rfl, h.v5] at e

theorem e40_hi (h : P5NF m v α β) : dist (v 4) (v 0) ≤ hiS m 4 := by
  have e := h.edge_hi 4; rwa [show (4 : ℕ) + 1 = 5 from rfl, h.v5] at e

/-- The quadrilateral determinants. -/
theorem dABC (h : P5NF m v α β) : 0 < det3 (v 4) (v 1) (v 2) := by
  have e : det3 (v 0) (v 1) (v 2) = α * det3 (v 4) (v 1) (v 2) := by
    rw [h.str]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have := h.d0
  rw [e] at this
  exact pos_of_mul_pos_right this h.ha.le

theorem dDAB (h : P5NF m v α β) : 0 < det3 (v 3) (v 4) (v 1) := by
  have e : det3 (v 3) (v 4) (v 0) = β * det3 (v 3) (v 4) (v 1) := by
    rw [h.str]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have := h.d3
  rw [e] at this
  exact pos_of_mul_pos_right this h.hb.le

theorem i04 (h : P5NF m v α β) : Indep2 (v 0) (v 4) :=
  SCS.indep_of_dist (h.nrm 0).1 (h.nrm 0).2 (h.nrm 4).1 (h.nrm 4).2 (by rw [dist_comm]; exact h.e40.1)
    (by rw [dist_comm]; linarith [h.e40.2])

theorem i01 (h : P5NF m v α β) : Indep2 (v 0) (v 1) :=
  SCS.indep_of_dist (h.nrm 0).1 (h.nrm 0).2 (h.nrm 1).1 (h.nrm 1).2 (h.edge 0).1 (by linarith [(h.edge 0).2])

/-- Any two distinct edges: one of them is standard. -/
theorem two_std (h : P5NF m v α β) {i j : ℕ} (hi : i < 5) (hj : j < 5) (hij : i ≠ j) :
    dist (v i) (v (i + 1)) ≤ 2 * h0 ∨ dist (v j) (v (j + 1)) ≤ 2 * h0 := by
  rcases hiS_two m i j hi hj hij with h' | h'
  · exact Or.inl (le_trans (h.edge_hi i) h')
  · exact Or.inr (le_trans (h.edge_hi j) h')

/-- The reflection. -/
theorem refl (h : P5NF m v α β) : P5NF (6 - m % 5) (pr5 v) β α where
  mem := pr5_mem h.mem
  ha := h.hb
  hb := h.ha
  str := by rw [pr5_0, pr5_4, pr5_1, h.str]; module
  d0 := by rw [pr5_0, pr5_1, pr5_2, qr_det]; exact h.d3
  d1 := by rw [pr5_1, pr5_2, pr5_3, qr_det]; exact h.d2
  d2 := by rw [pr5_2, pr5_3, pr5_4, qr_det]; exact h.d1
  d3 := by rw [pr5_3, pr5_4, pr5_0, qr_det]; exact h.d0

end P5NF

set_option maxHeartbeats 1000000 in
/-- **The diagonal `v 0 v 2` of length `3.01`.** -/
theorem ps5_cut02 (h057 : Ineq.Entry0057) (h132 : Ineq.Entry0132) (hM6 : ∀ x ∈ QG lo6 hi6 3.01, 0.513 ≤ tauD x 4)
    (hM7 : ∀ x ∈ QG lo7 hi7 3.01, 0.513 ≤ tauD x 4) (hM8 : ∀ x ∈ QG lo8 hi8 3.01, 0.513 ≤ tauD x 4)
    {m : ℕ} {v : ℕ → R3} {α β : ℝ} (h : P5NF m v α β) (h02 : dist (v 0) (v 2) = 3.01) : 0.616 ≤ tauD v 5 := by
  have hh : h0 = 1.26 := rfl
  have hs := ps5_split02 h.per h.ha h.hb h.str h.dABC h.d1 h.d2 h.i04
  -- the quadrilateral `v 0, v 2, v 3, v 4`
  have hq : subP v 2 5 = qd (v 2) (v 3) (v 4) (v 0) := by
    funext n
    unfold subP qd
    have h4 : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with e | e | e | e <;>
      simp only [show 5 - 2 + 1 = 4 from rfl, e, Nat.add_zero, if_pos, if_neg, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, one_ne_zero, Nat.reduceAdd, Nat.succ_ne_self, reduceCtorEq] <;> norm_num
    exact h.v5
  rw [hq, qd_rot (v 0) (v 2) (v 3) (v 4)] at hs
  have e02 : 2 * h0 ≤ dist (v 0) (v 2) ∧ dist (v 0) (v 2) ≤ 3.01 := by rw [h02, hh]; norm_num
  have e23 := h.edge 2
  have e34 := h.edge 3
  have hQ := ps_quad513 hM6 hM7 hM8 (h.nrm 0) (h.nrm 2) (h.nrm 3) (h.nrm 4) e02 e23 e34 h.e40
    (by
      rcases h.two_std (i := 2) (j := 3) (by norm_num) (by norm_num) (by norm_num) with a | a <;>
        rcases h.two_std (i := 2) (j := 4) (by norm_num) (by norm_num) (by norm_num) with b | b <;>
        rcases h.two_std (i := 3) (j := 4) (by norm_num) (by norm_num) (by norm_num) with c | c <;>
        simp only [show (2 : ℕ) + 1 = 3 from rfl, show (3 : ℕ) + 1 = 4 from rfl, show (4 : ℕ) + 1 = 5 from rfl,
          h.v5] at a b c <;> tauto)
    (h.diag3 0) (h.diag 2)
    (by have t := h.det 2 3 (by norm_num) (by norm_num)
        rw [show (2 : ℕ) + 1 = 3 from rfl, show (2 : ℕ) + 3 = 5 from rfl, h.v5] at t
        have e : det3 (v 0) (v 2) (v 3) = det3 (v 2) (v 3) (v 0) := by simp only [det3]; ring
        rw [e]; exact t)
    h.d2.le h.d3.le
    (by have t := h.det 4 3 (by norm_num) (by norm_num)
        rwa [show (4 : ℕ) + 1 = 5 from rfl, show (4 : ℕ) + 3 = 7 from rfl, h.v5, h.v7] at t)
  -- the triangle `v 1, v 0, v 2`
  have e01 := h.edge 0
  have e12 := h.edge 1
  have hT := ps_tri011 h057 h132 (h.nrm 1) (h.nrm 0) (h.nrm 2) (by rw [dist_comm]; exact e01) e12
    (by
      rcases h.two_std (i := 0) (j := 1) (by norm_num) (by norm_num) (by norm_num) with a | a
      · left; rw [dist_comm]; exact a
      · right; exact a)
    h02
  linarith

set_option maxHeartbeats 1000000 in
/-- **The diagonal `v 2 v 4` of length `3.01`.** -/
theorem ps5_cut24 (h057 : Ineq.Entry0057) (h132 : Ineq.Entry0132) (hM6 : ∀ x ∈ QG lo6 hi6 3.01, 0.513 ≤ tauD x 4)
    (hM7 : ∀ x ∈ QG lo7 hi7 3.01, 0.513 ≤ tauD x 4) (hM8 : ∀ x ∈ QG lo8 hi8 3.01, 0.513 ≤ tauD x 4)
    {m : ℕ} {v : ℕ → R3} {α β : ℝ} (h : P5NF m v α β) (h24 : dist (v 2) (v 4) = 3.01) : 0.616 ≤ tauD v 5 := by
  have hh : h0 = 1.26 := rfl
  have hτ := ps5_tau (hiS_le m) h.mem h.ha h.hb h.str
  -- the strictly convex quadrilateral `v 1, v 2, v 3, v 4`
  have q0 : delP v 5 0 = v 1 := rfl
  have q1 : delP v 5 1 = v 2 := rfl
  have q2 : delP v 5 2 = v 3 := rfl
  have q3 : delP v 5 3 = v 4 := rfl
  have q4 : delP v 5 4 = v 1 := rfl
  have q5 : delP v 5 5 = v 2 := rfl
  have qp : ∀ n, delP v 5 (n + 4) = delP v 5 n := delP_per v 5
  have hc : ConvPoly (delP v 5) 4 := by
    refine pg_conv_of_pos (by norm_num) qp fun n hn l h1 h2 => ?_
    have hl : l = 2 ∨ l = 3 := by omega
    have e3 : ∀ a b c : R3, det3 a b c = det3 c a b := fun a b c => by simp only [det3]; ring
    interval_cases n <;> rcases hl with rfl | rfl
    · exact h.d1
    · rw [show (0 : ℕ) + 1 = 1 from rfl, show (0 : ℕ) + 3 = 3 from rfl, q0, q1, q3, e3]; exact h.dABC
    · exact h.d2
    · rw [show (1 : ℕ) + 1 = 2 from rfl, show (1 : ℕ) + 3 = 4 from rfl, q1, q2, q4, e3]; exact h.d1
    · rw [show (2 : ℕ) + 1 = 3 from rfl, show (2 : ℕ) + 2 = 4 from rfl, q2, q3, q4]; exact h.dDAB
    · rw [show (2 : ℕ) + 1 = 3 from rfl, show (2 : ℕ) + 3 = 5 from rfl, q2, q3, q5, e3]; exact h.d2
    · rw [show (3 : ℕ) + 1 = 4 from rfl, show (3 : ℕ) + 2 = 5 from rfl, q3, q4, q5]; exact h.dABC
    · rw [show (3 : ℕ) + 1 = 4 from rfl, show (3 : ℕ) + 3 = 6 from rfl, q3, q4,
        show delP v 5 6 = v 3 from rfl, e3]
      exact h.dDAB
  have hQ : tauD (delP v 5) 4 = tauTri (sx (v 3) (v 2) (v 4)) + tauTri (sx (v 1) (v 2) (v 4)) := by
    rw [tauD_eq_tauP hc, q4_split13 hc, q1, q2, q3, show delP v 5 0 = v 1 from rfl]
  -- the quadrilateral `v 1, v 2, v 4, v 0` with the straight vertex `v 0`
  have hd : det3 (v 1) (v 2) (v 4) ≠ 0 := by
    have e : det3 (v 1) (v 2) (v 4) = det3 (v 4) (v 1) (v 2) := by simp only [det3]; ring
    rw [e]; exact h.dABC.ne'
  have hW := qs_tau (w := qd (v 1) (v 2) (v 4) (v 0)) (qd_per _ _ _ _) h.ha h.hb
    (by rw [qd_3, qd_2, qd_0]; exact h.str) (by rw [qd_0, qd_1, qd_2]; exact hd)
    (by rw [qd_3, qd_0]; exact h.i01)
  rw [qd_0, qd_1, qd_2, qd_3] at hW
  have hτ' : tauD v 5 = tauTri (sx (v 3) (v 2) (v 4)) + tauD (qd (v 1) (v 2) (v 4) (v 0)) 4 := by
    rw [hτ, hQ, hW, q4_tauTri_cyc (v 1) (v 2) (v 4), tauTri_swap (v 2) (v 1) (v 4)]
    ring
  rw [← qd_rot (v 1) (v 2) (v 4) (v 0)] at hτ'
  -- the bounds
  have e24 : 2 * h0 ≤ dist (v 2) (v 4) ∧ dist (v 2) (v 4) ≤ 3.01 := by rw [h24, hh]; norm_num
  have e01 := h.edge 0
  have e12 := h.edge 1
  have hQ' := ps_quad513 hM6 hM7 hM8 (h.nrm 2) (h.nrm 4) (h.nrm 0) (h.nrm 1) e24 h.e40 e01 e12
    (by
      rcases h.two_std (i := 4) (j := 0) (by norm_num) (by norm_num) (by norm_num) with a | a <;>
        rcases h.two_std (i := 4) (j := 1) (by norm_num) (by norm_num) (by norm_num) with b | b <;>
        rcases h.two_std (i := 0) (j := 1) (by norm_num) (by norm_num) (by norm_num) with c | c <;>
        simp only [show (4 : ℕ) + 1 = 5 from rfl, show (0 : ℕ) + 1 = 1 from rfl, show (1 : ℕ) + 1 = 2 from rfl,
          h.v5] at a b c <;> tauto)
    (by rw [dist_comm]; exact h.diag 0) (by have t := h.diag3 1; rwa [dist_comm] at t)
    (by have t := h.det 4 3 (by norm_num) (by norm_num)
        rw [show (4 : ℕ) + 1 = 5 from rfl, show (4 : ℕ) + 3 = 7 from rfl, h.v5, h.v7] at t
        have e : det3 (v 2) (v 4) (v 0) = det3 (v 4) (v 0) (v 2) := by simp only [det3]; ring
        rw [e]; exact t)
    (by have t := h.det 4 2 le_rfl (by norm_num)
        rwa [show (4 : ℕ) + 1 = 5 from rfl, show (4 : ℕ) + 2 = 6 from rfl, h.v5, h.v6] at t)
    h.d0.le (h.det 1 3 (by norm_num) (by norm_num))
  have e23 := h.edge 2
  have e34 := h.edge 3
  have hT := ps_tri011 h057 h132 (h.nrm 3) (h.nrm 2) (h.nrm 4) (by rw [dist_comm]; exact e23) e34
    (by
      rcases h.two_std (i := 2) (j := 3) (by norm_num) (by norm_num) (by norm_num) with a | a
      · left; rw [dist_comm]; exact a
      · right; exact a)
    h24
  linarith

end Kepler

#print axioms Kepler.ps5_cut02
#print axioms Kepler.ps5_cut24
