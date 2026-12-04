import Kepler.Analytic.Tame.FaceSize
import Kepler.Analytic.Local.Statement

/-!
# The corners of the faces (Section 8: Computation `azim`, the triangle bounds of Computation `table`)

Let `W` be a contravening packing and `x` the boundary walk of a face of `G(W)` with `k` vertices. The corner of
the face at `x (j+1)` has the angle `azim (x (j+1)) (x (j+2)) (x j)`, which is the dihedral angle of the simplex
`{0, x (j+1), x (j+2), x j}` along `0 x (j+1)`, i.e. the function `dihatn_x` of the list at the squared edge
lengths `sx (x (j+1)) (x (j+2)) (x j)` (`Walk.corner_eq_dihatn`).

* `face_lfan`: the boundary of a face is a strictly convex local fan with standard edges and diagonals
  `> 2h0` (`DiagGe`), so Theorem `main-local` applies to it; `τ` of the face is `tauP` of its boundary
  (`tauF_eq_tauP`).
* **Computation `azim`**: `0.852 < ∠ < 1.893` at the corners of triangles (`tri_corner`, entries `5735387903`,
  `5490182221`), `∠ > 1.15` at the corners of the other faces (`big_corner`, entry `2570626711` at the diagonal
  `2h0`, with Lemma `CM` (4): the angle `arccos(Δ₄ / √(υυ))` increases with the diagonal, `dihatn_eq_arccos`;
  `Δ > 0` at the diagonal `2h0` is entry `4717061266`), and `∠ < π` (`corner_lt_pi`).
* The triangle bounds of Computation `table`: for a triangle, `τ` is the function `τ_tri` of the list at the
  simplex of any of its corners (`tri_tau_eq`), and the entries `3296257235`, `8519146937`, `4667071578`,
  `4652969746 1`, `4652969746 2` give `tri_table`.
-/

namespace Kepler

open Set Classical GGraph InnerProductGeometry
open scoped Real RealInnerProductSpace

/-! ## `dihatn` as an arc cosine -/

/-- **The dihedral angle as an arc cosine**: `dihatn = arccos (Δ₄ / √(υ(x₁, x₂, x₆) υ(x₁, x₃, x₅)))` if `Δ > 0`. -/
theorem dihatn_eq_arccos {x1 x2 x3 x4 x5 x6 : ℝ} (hx1 : 0 < x1) (hΔ : 0 < Ineq.delta_x x1 x2 x3 x4 x5 x6) :
    Ineq.dihatn_x x1 x2 x3 x4 x5 x6 =
      Real.arccos (Ineq.delta_x4 x1 x2 x3 x4 x5 x6 / √(ups x1 x2 x6 * ups x1 x3 x5)) := by
  set D4 := Ineq.delta_x4 x1 x2 x3 x4 x5 x6 with hD4
  set D := Ineq.delta_x x1 x2 x3 x4 x5 x6 with hD
  set P := ups x1 x2 x6 * ups x1 x3 x5 with hP
  have hU : P - D4 ^ 2 = 4 * x1 * D := ups_ups_sub x1 x2 x3 x4 x5 x6
  have h4 : 0 < 4 * x1 * D := by positivity
  have hPpos : 0 < P := by nlinarith [sq_nonneg D4]
  set cs := D4 / √P with hcs
  have hsP : 0 < √P := Real.sqrt_pos.mpr hPpos
  have hcs2 : cs ^ 2 < 1 := by
    rw [hcs, div_pow, Real.sq_sqrt hPpos.le, div_lt_one hPpos]
    linarith
  have hcs_mem : cs ∈ Set.Ioo (-1 : ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg (cs + 1), sq_nonneg (cs - 1)]
  have h1cs : 1 - cs ^ 2 = 4 * x1 * D / P := by
    rw [hcs, div_pow, Real.sq_sqrt hPpos.le]
    field_simp
    linarith [hU]
  have hratio : cs / √(1 - cs ^ 2) = D4 / √(4 * x1 * D) := by
    rw [h1cs, Real.sqrt_div h4.le, hcs]
    have h4' : 0 < √(4 * x1 * D) := Real.sqrt_pos.mpr h4
    field_simp
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_eq_arctan hcs_mem, hratio]
  unfold Ineq.dihatn_x
  rw [← hD4, ← hD, neg_div, Real.arctan_neg]
  ring

/-! ## The faces as local fans -/

/-- `τ` of a face is `τ` of its boundary polygon. -/
theorem tauF_eq_tauP {G : GGraph} (hA : G.Adm) {d : R3 × R3} (hd : G.E d.1 d.2) :
    tauF G d = tauP (G.vtx d) (G.per d) := by
  unfold tauF tauP
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [iter_eq]
  unfold GGraph.cornerA
  rw [(walk_of_dart hA hd).prv hA j]

/-- Two vertices of a face that are not consecutive are not joined by an edge. -/
theorem GGraph.Walk.not_edge_diag {G : GGraph} (hA : G.Adm) {x : ℕ → R3} {k : ℕ} (hw : Walk G x k) {i j : ℕ}
    (hij : i + 2 ≤ j) (hjk : j < k) (hn : ¬ (i = 0 ∧ j + 1 = k)) : ¬ G.E (x i) (x j) := by
  intro hE
  have hM := ((hw.shift i).fan hA).2.2.1 (j - i) (by omega) (by omega)
  simp only [zero_add, Nat.sub_add_cancel (show i ≤ j by omega)] at hM
  have hp : x i + x j ∈ ocone2 (x i) (x j) := ⟨1, 1, one_pos, one_pos, by simp⟩
  exact hM _ _ hE _ (ocone2_sub hp) hp

/-- Two vertices of a face that are two apart are distinct (for faces with at least four vertices). -/
theorem GGraph.Walk.ne_two {G : GGraph} (hA : G.Adm) {x : ℕ → R3} {k : ℕ} (hw : Walk G x k) (hk : 4 ≤ k) (j : ℕ) :
    x j ≠ x (j + 2) := by
  intro h
  have h' : x (0 + j) = x (2 + j) := by rw [zero_add, add_comm]; exact h
  have := ((hw.shift j).fan hA).1 0 2 (by omega) (by omega) h'
  omega

variable {W : Finset R3}

/-- **The boundary of a face is a strictly convex local fan** with standard edges and diagonals `> 2h0`. -/
theorem face_lfan (hC : Contravening W) {d : R3 × R3} (hd : (pgraph W).E d.1 d.2) :
    LFan ((pgraph W).vtx d) ((pgraph W).per d) ∧ EdgesStd ((pgraph W).vtx d) ∧
      DiagGe ((pgraph W).vtx d) ((pgraph W).per d) (2 * h0) := by
  have hA := hC.adm
  have hW := hC.pack
  have hw := walk_of_dart hA hd
  have hmem : ∀ j, (pgraph W).vtx d j ∈ W := fun j => hw.mem hA j
  have hdist := (hw.fan hA).1
  refine ⟨⟨ConvPoly.of_walk hA hw, fun i => hW.norm_ge _ (hmem i), fun i => hW.norm_le _ (hmem i),
    fun i j hi hj hij => hW.sep _ (hmem i) _ (hmem j) (fun h => hij (hdist i j hi hj h))⟩,
    fun i => (hw.edge i).2.2.2, fun i j hij hjk hn => ?_⟩
  have hne := hw.not_edge_diag hA hij hjk hn
  by_contra hlt
  push Not at hlt
  exact hne ⟨hmem i, hmem j, fun h => by have := hdist i j (by omega) hjk h; omega, hlt.le⟩

/-! ## The corners -/

/-- The corner at `x (j+1)` is `dihatn_x` of its simplex. -/
theorem GGraph.Walk.corner_eq_dihatn {G : GGraph} (hA : G.Adm) {x : ℕ → R3} {k : ℕ} (hw : Walk G x k) (j : ℕ) :
    azim (x (j + 1)) (x (j + 2)) (x j) =
      Ineq.dihatn_x (sx (x (j + 1)) (x (j + 2)) (x j)).x1 (sx (x (j + 1)) (x (j + 2)) (x j)).x2
        (sx (x (j + 1)) (x (j + 2)) (x j)).x3 (sx (x (j + 1)) (x (j + 2)) (x j)).x4
        (sx (x (j + 1)) (x (j + 2)) (x j)).x5 (sx (x (j + 1)) (x (j + 2)) (x j)).x6 := by
  have hD := hw.corner_det hA j
  rw [azim_eq_dihV (hA.pre.edge_indep _ _ (hw.edge (j + 1))) hD]
  apply dihV_eq_dihatn
  rw [delta_eq]
  exact mul_pos four_pos (pow_pos hD 2)

/-- The squared length of a standard edge lies in `[4, 6.3504]`. -/
theorem sq_box {a b : R3} (h1 : 2 ≤ dist a b) (h2 : dist a b ≤ 2 * h0) : 4 ≤ ‖b - a‖ ^ 2 ∧ ‖b - a‖ ^ 2 ≤ 6.3504 := by
  have e : ‖b - a‖ = dist a b := by rw [dist_comm, dist_eq_norm]
  rw [e]
  have hh0 : h0 = 1.26 := rfl
  constructor <;> nlinarith

theorem norm_sq_box {a : R3} (h1 : 2 ≤ ‖a‖) (h2 : ‖a‖ ≤ 2 * h0) : 4 ≤ ‖a‖ ^ 2 ∧ ‖a‖ ^ 2 ≤ 6.3504 := by
  have hh0 : h0 = 1.26 := rfl
  constructor <;> nlinarith

section Walks

variable {x : ℕ → R3} {k : ℕ}

theorem walk_edge_box (hC : Contravening W) (hw : Walk (pgraph W) x k) (j : ℕ) :
    2 ≤ dist (x j) (x (j + 1)) ∧ dist (x j) (x (j + 1)) ≤ 2 * h0 := by
  have hE := hw.edge j
  exact ⟨hC.pack.sep _ hE.1 _ hE.2.1 hE.2.2.1, hE.2.2.2⟩

theorem walk_norm (hC : Contravening W) (hw : Walk (pgraph W) x k) (j : ℕ) : 2 ≤ ‖x j‖ ∧ ‖x j‖ ≤ 2 * h0 :=
  ⟨hC.pack.norm_ge _ (hw.mem hC.adm j), hC.pack.norm_le _ (hw.mem hC.adm j)⟩

/-- The interior angles of a face are `< π`. -/
theorem corner_lt_pi (hC : Contravening W) (hw : Walk (pgraph W) x k) (j : ℕ) :
    azim (x (j + 1)) (x (j + 2)) (x j) < π := by
  have hD := hw.corner_det hC.adm j
  exact ((azim_pos_lt_pi_iff (hC.adm.pre.edge_indep _ _ (hw.edge (j + 1))) _).mpr hD).2

/-- The six squared lengths of the simplex of a corner of a triangle lie in `[4, 6.3504]`. -/
theorem tri_box (hC : Contravening W) (hw : Walk (pgraph W) x 3) (j : ℕ) :
    (4 ≤ (sx (x (j + 1)) (x (j + 2)) (x j)).x1 ∧ (sx (x (j + 1)) (x (j + 2)) (x j)).x1 ≤ 6.3504) ∧
    (4 ≤ (sx (x (j + 1)) (x (j + 2)) (x j)).x2 ∧ (sx (x (j + 1)) (x (j + 2)) (x j)).x2 ≤ 6.3504) ∧
    (4 ≤ (sx (x (j + 1)) (x (j + 2)) (x j)).x3 ∧ (sx (x (j + 1)) (x (j + 2)) (x j)).x3 ≤ 6.3504) ∧
    (4 ≤ (sx (x (j + 1)) (x (j + 2)) (x j)).x4 ∧ (sx (x (j + 1)) (x (j + 2)) (x j)).x4 ≤ 6.3504) ∧
    (4 ≤ (sx (x (j + 1)) (x (j + 2)) (x j)).x5 ∧ (sx (x (j + 1)) (x (j + 2)) (x j)).x5 ≤ 6.3504) ∧
    (4 ≤ (sx (x (j + 1)) (x (j + 2)) (x j)).x6 ∧ (sx (x (j + 1)) (x (j + 2)) (x j)).x6 ≤ 6.3504) := by
  have h3' : x (j + 3) = x j := hw.per j
  have e4 := walk_edge_box hC hw (j + 2)
  rw [show j + 2 + 1 = j + 3 by ring, h3'] at e4
  have e5 := walk_edge_box hC hw j
  have e6 := walk_edge_box hC hw (j + 1)
  rw [dist_comm] at e5
  rw [show j + 1 + 1 = j + 2 by ring] at e6
  have n1 := walk_norm hC hw (j + 1)
  have n2 := walk_norm hC hw (j + 2)
  have n3 := walk_norm hC hw j
  exact ⟨norm_sq_box n1.1 n1.2, norm_sq_box n2.1 n2.2, norm_sq_box n3.1 n3.2, sq_box e4.1 e4.2, sq_box e5.1 e5.2,
    sq_box e6.1 e6.2⟩

/-- **Computation `azim`, triangles.** -/
theorem tri_corner (h109 : Ineq.Entry0109) (h099 : Ineq.Entry0099) (hC : Contravening W)
    (hw : Walk (pgraph W) x 3) (j : ℕ) :
    0.852 < azim (x (j + 1)) (x (j + 2)) (x j) ∧ azim (x (j + 1)) (x (j + 2)) (x j) < 1.893 := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := tri_box hC hw j
  rw [hw.corner_eq_dihatn hC.adm j]
  have e1 := h109 _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
  have e2 := h099 _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6] at e1 e2
  constructor <;> linarith

/-- `Δ₄` decreases in `x₄`. -/
theorem delta4_anti {x1 x2 x3 x4 x4' x5 x6 : ℝ} (hx1 : 0 ≤ x1) (h : x4' ≤ x4) :
    Ineq.delta_x4 x1 x2 x3 x4 x5 x6 ≤ Ineq.delta_x4 x1 x2 x3 x4' x5 x6 := by
  unfold Ineq.delta_x4
  nlinarith [mul_nonneg hx1 (sub_nonneg.mpr h)]

/-- **Computation `azim`, faces that are not triangles.** -/
theorem big_corner (h041 : Ineq.Entry0041) (h084 : Ineq.Entry0084) (hC : Contravening W)
    (hw : Walk (pgraph W) x k) (h4 : 4 ≤ k) (j : ℕ) : 1.15 < azim (x (j + 1)) (x (j + 2)) (x j) := by
  have hA := hC.adm
  have hmem : ∀ i, x i ∈ W := fun i => hw.mem hA i
  rw [hw.corner_eq_dihatn hA j]
  -- the box of the corner, except `x₄`
  have n1 := walk_norm hC hw (j + 1)
  have n2 := walk_norm hC hw (j + 2)
  have n3 := walk_norm hC hw j
  have b1 := norm_sq_box n1.1 n1.2
  have b2 := norm_sq_box n2.1 n2.2
  have b3 := norm_sq_box n3.1 n3.2
  have e5 := walk_edge_box hC hw j
  have e6 := walk_edge_box hC hw (j + 1)
  rw [dist_comm] at e5
  rw [show j + 1 + 1 = j + 2 by ring] at e6
  have b5 := sq_box e5.1 e5.2
  have b6 := sq_box e6.1 e6.2
  -- the diagonal is longer than `2h0`
  have hdiag : 2 * h0 < dist (x (j + 2)) (x j) := by
    by_contra hle
    push Not at hle
    have hE : (pgraph W).E (x j) (x (j + 2)) :=
      ⟨hmem j, hmem (j + 2), hw.ne_two hA h4 j, by rw [dist_comm]; exact hle⟩
    have hj := (hw.shift j).not_edge_diag hA (i := 0) (j := 2) le_rfl (by omega) (by omega)
    simp only [zero_add] at hj
    rw [add_comm] at hj
    exact hj hE
  have hh0 : h0 = 1.26 := rfl
  set y := sx (x (j + 1)) (x (j + 2)) (x j) with hy
  have b4 : 6.3504 ≤ y.x4 := by
    have e : y.x4 = dist (x (j + 2)) (x j) ^ 2 := by
      simp only [hy, sx]; rw [dist_eq_norm, norm_sub_rev]
    rw [e]
    nlinarith
  -- the comparison simplex with diagonal `2h0`
  have hbox : ∀ t : ℝ, 4 ≤ t ∧ t ≤ 6.3504 → 4 ≤ t ∧ t ≤ 2 * 1.26 * 2 * 1.26 := fun t ht =>
    ⟨ht.1, by linarith [ht.2]⟩
  have hc4 : (2 * 1.26 * 2 * 1.26 : ℝ) ≤ 6.3504 ∧ (6.3504 : ℝ) ≤ 2 * 1.26 * 2 * 1.26 := by norm_num
  have hΔ' := h084 y.x1 y.x2 y.x3 6.3504 y.x5 y.x6 (hbox _ b1) (hbox _ b2) (hbox _ b3) (by norm_num)
    (hbox _ b5) (hbox _ b6)
  have h115 := h041 y.x1 y.x2 y.x3 6.3504 y.x5 y.x6 (hbox _ b1) (hbox _ b2) (hbox _ b3) hc4 (hbox _ b5)
    (hbox _ b6)
  simp only [Ineq.unit6] at hΔ' h115
  have hx1 : 0 < y.x1 := by show 0 < ‖x (j + 1)‖ ^ 2; linarith [b1.1]
  have hΔ : 0 < Ineq.delta_x y.x1 y.x2 y.x3 y.x4 y.x5 y.x6 := by
    have := delta_eq (x (j + 1)) (x (j + 2)) (x j)
    have hD := hw.corner_det hA j
    simp only [SX.delta] at this
    rw [this]
    exact mul_pos four_pos (pow_pos hD 2)
  rw [dihatn_eq_arccos hx1 hΔ]
  rw [dihatn_eq_arccos hx1 (by linarith)] at h115
  have hmono := delta4_anti (x2 := y.x2) (x3 := y.x3) (x5 := y.x5) (x6 := y.x6) hx1.le b4
  have := Real.arccos_le_arccos (div_le_div_of_nonneg_right hmono (Real.sqrt_nonneg
    (ups y.x1 y.x2 y.x6 * ups y.x1 y.x3 y.x5)))
  linarith

/-! ## `τ` of a triangle -/

theorem rho_fun_eq (t : ℝ) : Ineq.rho_fun t = rho t := by
  unfold Ineq.rho_fun rho Ineq.const1
  rw [show (2 : ℝ) * h0 - 2 = 0.52 by norm_num [h0]]
  ring

theorem sqrt_norm_sq (a : R3) : √(‖a‖ ^ 2) = ‖a‖ := Real.sqrt_sq (norm_nonneg a)

theorem sx_cyc (a b c : R3) : sx b c a =
    ⟨(sx a b c).x2, (sx a b c).x3, (sx a b c).x1, (sx a b c).x5, (sx a b c).x6, (sx a b c).x4⟩ := by
  simp only [sx, norm_sub_rev a c, norm_sub_rev a b]

theorem const1_mul_pi : Ineq.const1 * π = Ineq.sol0 := by
  unfold Ineq.const1; field_simp

/-- **`τ` of a triangle is `τ_tri` of the simplex of any of its corners.** -/
theorem tri_tau_eq (hC : Contravening W) (hw : Walk (pgraph W) x 3) (j : ℕ) :
    tauP x 3 = Ineq.rhazimatn_x (sx (x (j + 1)) (x (j + 2)) (x j)).x1 (sx (x (j + 1)) (x (j + 2)) (x j)).x2
        (sx (x (j + 1)) (x (j + 2)) (x j)).x3 (sx (x (j + 1)) (x (j + 2)) (x j)).x4
        (sx (x (j + 1)) (x (j + 2)) (x j)).x5 (sx (x (j + 1)) (x (j + 2)) (x j)).x6 +
      Ineq.rhazim2atn_x (sx (x (j + 1)) (x (j + 2)) (x j)).x1 (sx (x (j + 1)) (x (j + 2)) (x j)).x2
        (sx (x (j + 1)) (x (j + 2)) (x j)).x3 (sx (x (j + 1)) (x (j + 2)) (x j)).x4
        (sx (x (j + 1)) (x (j + 2)) (x j)).x5 (sx (x (j + 1)) (x (j + 2)) (x j)).x6 +
      Ineq.rhazim3atn_x (sx (x (j + 1)) (x (j + 2)) (x j)).x1 (sx (x (j + 1)) (x (j + 2)) (x j)).x2
        (sx (x (j + 1)) (x (j + 2)) (x j)).x3 (sx (x (j + 1)) (x (j + 2)) (x j)).x4
        (sx (x (j + 1)) (x (j + 2)) (x j)).x5 (sx (x (j + 1)) (x (j + 2)) (x j)).x6 -
      (π + Ineq.const1 * π) := by
  have hA := hC.adm
  have hp : ∀ n, x (n + 3) = x n := fun n => hw.per n
  set r : ℕ → ℝ := fun i => rho ‖x (i + 1)‖ * azim (x (i + 1)) (x (i + 2)) (x i) with hr
  have hr3 : ∀ n, r (n + 3) = r n := by
    intro n
    simp only [hr]
    rw [show n + 3 + 1 = (n + 1) + 3 by ring, show n + 3 + 2 = (n + 2) + 3 by ring, hp, hp, hp]
  -- `τ` as the sum of the three terms starting at `j`
  have hm : ∀ n, r n = r (n % 3) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.lt_or_ge n 3 with h | h
      · rw [Nat.mod_eq_of_lt h]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
        rw [hr3, ih m (by omega), Nat.add_mod_right]
  have hsum : tauP x 3 = r j + r (j + 1) + r (j + 2) - (π + Ineq.sol0) := by
    unfold tauP
    have e : ∑ i ∈ Finset.range 3, rho ‖x (i + 1)‖ * azim (x (i + 1)) (x (i + 2)) (x i) = r 0 + r 1 + r 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hr]
    rw [e, hm j, hm (j + 1), hm (j + 2)]
    have : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases h : j % 3
    · rw [show (j + 1) % 3 = 1 by omega, show (j + 2) % 3 = 2 by omega]; push_cast; ring
    · rw [show (j + 1) % 3 = 2 by omega, show (j + 2) % 3 = 0 by omega]; push_cast; ring
    · rw [show (j + 1) % 3 = 0 by omega, show (j + 2) % 3 = 1 by omega]; push_cast; ring
  rw [hsum, const1_mul_pi]
  -- the three terms of `τ_tri`
  have t1 : Ineq.rhazimatn_x (sx (x (j + 1)) (x (j + 2)) (x j)).x1 (sx (x (j + 1)) (x (j + 2)) (x j)).x2
      (sx (x (j + 1)) (x (j + 2)) (x j)).x3 (sx (x (j + 1)) (x (j + 2)) (x j)).x4
      (sx (x (j + 1)) (x (j + 2)) (x j)).x5 (sx (x (j + 1)) (x (j + 2)) (x j)).x6 = r j := by
    simp only [hr]
    unfold Ineq.rhazimatn_x
    rw [← hw.corner_eq_dihatn hA j]
    simp only [sx]
    rw [sqrt_norm_sq, rho_fun_eq]
  have t2 : Ineq.rhazim2atn_x (sx (x (j + 1)) (x (j + 2)) (x j)).x1 (sx (x (j + 1)) (x (j + 2)) (x j)).x2
      (sx (x (j + 1)) (x (j + 2)) (x j)).x3 (sx (x (j + 1)) (x (j + 2)) (x j)).x4
      (sx (x (j + 1)) (x (j + 2)) (x j)).x5 (sx (x (j + 1)) (x (j + 2)) (x j)).x6 = r (j + 1) := by
    simp only [hr]
    unfold Ineq.rhazim2atn_x
    have e := hw.corner_eq_dihatn hA (j + 1)
    rw [show j + 1 + 1 = j + 2 by ring, show j + 1 + 2 = j + 3 by ring, hp j, sx_cyc] at e
    rw [show j + 1 + 1 = j + 2 by ring, show j + 1 + 2 = j + 3 by ring, hp j, e]
    simp only [sx]
    rw [sqrt_norm_sq, rho_fun_eq]
  have t3 : Ineq.rhazim3atn_x (sx (x (j + 1)) (x (j + 2)) (x j)).x1 (sx (x (j + 1)) (x (j + 2)) (x j)).x2
      (sx (x (j + 1)) (x (j + 2)) (x j)).x3 (sx (x (j + 1)) (x (j + 2)) (x j)).x4
      (sx (x (j + 1)) (x (j + 2)) (x j)).x5 (sx (x (j + 1)) (x (j + 2)) (x j)).x6 = r (j + 2) := by
    simp only [hr]
    unfold Ineq.rhazim3atn_x
    have e := hw.corner_eq_dihatn hA (j + 2)
    rw [show j + 2 + 1 = j + 3 by ring, show j + 2 + 2 = (j + 1) + 3 by ring, hp j, hp (j + 1), sx_cyc,
      sx_cyc] at e
    rw [show j + 2 + 1 = j + 3 by ring, show j + 2 + 2 = (j + 1) + 3 by ring, hp j, hp (j + 1), e]
    simp only [sx]
    rw [sqrt_norm_sq, rho_fun_eq]
  rw [t1, t2, t3]

/-- **Computation `table`, triangles**: the bounds of `τ` of a triangle at each of its corners. -/
theorem tri_table (h051 : Ineq.Entry0051) (h204 : Ineq.Entry0204) (h077 : Ineq.Entry0077)
    (h075 : Ineq.Entry0075) (h076 : Ineq.Entry0076) (hC : Contravening W) (hw : Walk (pgraph W) x 3) (j : ℕ) :
    -0.626 * azim (x (j + 1)) (x (j + 2)) (x j) + 0.77 ≤ tauP x 3 ∧
      0.259 * azim (x (j + 1)) (x (j + 2)) (x j) - 0.32 ≤ tauP x 3 ∧
      0.507 * azim (x (j + 1)) (x (j + 2)) (x j) - 0.724 ≤ tauP x 3 ∧
      (0.04 ≤ tauP x 3 ∨ 0.04 / 5 + 0.312 * (azim (x (j + 1)) (x (j + 2)) (x j) - 2 * π / 5) ≤ tauP x 3) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := tri_box hC hw j
  rw [tri_tau_eq hC hw j, hw.corner_eq_dihatn hC.adm j]
  have e1 := h051 _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
  have e2 := h204 _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
  have e3 := h077 _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6] at e1 e2 e3
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rcases le_total (2.1771 * 2.1771) (sx (x (j + 1)) (x (j + 2)) (x j)).x4 with h | h
  · left
    have e4 := h075 _ _ _ _ _ _ b1 b2 b3 ⟨h, b4.2⟩ b5 b6
    simp only [Ineq.unit6] at e4
    linarith
  · right
    have e5 := h076 _ _ _ _ _ _ b1 b2 b3 ⟨b4.1, h⟩ b5 b6
    simp only [Ineq.unit6] at e5
    linarith

end Walks

end Kepler

#print axioms Kepler.face_lfan
#print axioms Kepler.tri_corner
#print axioms Kepler.big_corner
#print axioms Kepler.tri_table
