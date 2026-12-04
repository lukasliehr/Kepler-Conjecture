import Kepler.Analytic.Final.S9Ang
import Kepler.Analytic.Final.S9Const

/-!
# Section 9: the point of the linear program of a realized branch

`zz σ fs`: the value of every variable is its geometric value (`rawV`): `|σ i|`, `|σ a - σ b|`, the interior
angle of the face `j` at the position `t`, this angle times `ρ(|v|)`, the area and `τ` of the face `j`; clamped to
the box of the variable, so that `zz` lies in the box (`zz_inBox`). For a realized branch the clamp does nothing on
the variables that the rows use (`zz_yn`, `zz_ye`, `zz_az`, `zz_rh`, `zz_sol`, `zz_tau`).
-/

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

/-- `x` clamped to `[lo, hi]`. -/
noncomputable def clampI (lo hi x : ℝ) : ℝ := max lo (min hi x)

theorem clampI_eq {lo hi x : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi) : clampI lo hi x = x := by
  unfold clampI; rw [min_eq_right h2, max_eq_right h1]

theorem clampI_mem {lo hi x : ℝ} (h : lo ≤ hi) : lo ≤ clampI lo hi x ∧ clampI lo hi x ≤ hi := by
  unfold clampI
  exact ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

/-- The geometric values of the variables. -/
noncomputable def rawV (σ : ℕ → R3) (fs : List Face) : Var → ℝ
  | .yn i => ‖σ i‖
  | .ye a b => dist (σ a) (σ b)
  | .az j t => (fs[j]?).elim 0 fun P =>
      if t < P.nodes.length then corner (pp σ P.nodes) P.nodes.length t else 0
  | .rh j t => (fs[j]?).elim 0 fun P =>
      if t < P.nodes.length then rho ‖σ (fnode P.nodes t)‖ * corner (pp σ P.nodes) P.nodes.length t else 0
  | .sol j => (fs[j]?).elim 0 fun P =>
      ∑ t ∈ Finset.range P.nodes.length, corner (pp σ P.nodes) P.nodes.length t - (P.nodes.length - 2) * π
  | .tau j => (fs[j]?).elim 0 fun P => tauP (pp σ P.nodes) P.nodes.length

/-- **The point of the linear program.** -/
noncomputable def zz (σ : ℕ → R3) (fs : List Face) (v : Var) : ℝ :=
  clampI ((v.loN : ℝ) / S15) ((v.hiN : ℝ) / S15) (rawV σ fs v)

theorem S15_pos : (0 : ℝ) < S15 := by norm_num [S15]

theorem loN_le_hiN (v : Var) : (v.loN : ℝ) ≤ v.hiN := by
  cases v <;> norm_num [Var.loN, Var.hiN, bYnLo, bYnHi, bYeHi, bAz, bRh, bSol, bTau]

theorem zz_inBox (σ : ℕ → R3) (fs : List Face) : InBox (zz σ fs) := by
  intro v
  have h := clampI_mem (x := rawV σ fs v) (div_le_div_of_nonneg_right (loN_le_hiN v) S15_pos.le)
  unfold zz
  constructor
  · have := (div_le_iff₀ S15_pos).mp h.1; linarith
  · have := (le_div_iff₀ S15_pos).mp h.2; linarith

/-! ## The values on a realized branch -/

theorem zz_yn {fs : List Face} {i : ℕ} (h1 : 2 ≤ ‖σ i‖) (h2 : ‖σ i‖ ≤ 2.52) : zz σ fs (.yn i) = ‖σ i‖ := by
  unfold zz; apply clampI_eq <;> norm_num [Var.loN, Var.hiN, bYnLo, bYnHi, S15, rawV] <;> linarith

theorem zz_ye {fs : List Face} {x y : ℕ} (h1 : 2 ≤ dist (σ x) (σ y)) (h2 : dist (σ x) (σ y) ≤ 3) :
    zz σ fs (.ye x y) = dist (σ x) (σ y) := by
  unfold zz; apply clampI_eq <;> norm_num [Var.loN, Var.hiN, bYnLo, bYeHi, S15, rawV] <;> linarith

theorem zz_yE {fs : List Face} {x y : ℕ} (h1 : 2 ≤ dist (σ x) (σ y)) (h2 : dist (σ x) (σ y) ≤ 3) :
    zz σ fs (yE x y) = dist (σ x) (σ y) := by
  unfold yE
  rw [sel_eq]
  split_ifs
  · exact zz_ye h1 h2
  · rw [dist_comm] at h1 h2 ⊢; exact zz_ye h1 h2

theorem rho_ge {y : ℝ} (hy : 2 ≤ y) : 1 ≤ rho y := by
  unfold rho
  have := Ineq.sol0
  have hs : 0 < Ineq.sol0 / π := by have := c1_lo; linarith
  have : 0 ≤ (y - 2) / (2 * h0 - 2) := div_nonneg (by linarith) (by rw [h0_val]; norm_num)
  nlinarith

theorem rho_le {y : ℝ} (hy : y ≤ 2.52) : rho y ≤ 1 + Ineq.sol0 / π := by
  unfold rho
  have hs : 0 < Ineq.sol0 / π := by have := c1_lo; linarith
  have : (y - 2) / (2 * h0 - 2) ≤ 1 := by rw [div_le_one (by rw [h0_val]; norm_num)]; rw [h0_val]; linarith
  nlinarith

theorem rho_eq (y : ℝ) : rho y = 1 + Ineq.sol0 / π * ((y - 2) / 0.52) := by
  unfold rho; rw [h0_val]; norm_num

/-- The corners of a piece. -/
theorem PF.corner_pos {P : Face} (hp : PF W n σ P) (t : ℕ) :
    0 < corner (pp σ P.nodes) P.nodes.length t ∧ corner (pp σ P.nodes) P.nodes.length t < π :=
  hp.conv.s9_corner_pos t

theorem PF.norm (hR : Realizes W a n σ) (hC : Contravening W) {P : Face} (hp : PF W n σ P) (t : ℕ) :
    2 ≤ ‖σ (fnode P.nodes t)‖ ∧ ‖σ (fnode P.nodes t)‖ ≤ 2.52 := by
  have hne : P.nodes ≠ [] := by intro e; have := hp.k3; rw [e] at this; simp at this
  have hl := hp.lt _ (fnode_mem hne t)
  exact ⟨RealizesF.norm_ge hR hC hl, RealizesF.norm_le hR hC hl⟩

theorem zz_az {fs : List Face} {j t : ℕ} {P : Face} (hP : fs[j]? = some P) (ht : t < P.nodes.length)
    (hp : PF W n σ P) : zz σ fs (.az j t) = corner (pp σ P.nodes) P.nodes.length t := by
  have hc := hp.corner_pos t
  have hb := k_bAz
  unfold zz
  rw [show rawV σ fs (.az j t) = corner (pp σ P.nodes) P.nodes.length t by simp [rawV, hP, ht]]
  apply clampI_eq
  · norm_num [Var.loN]; exact hc.1.le
  · rw [le_div_iff₀ S15_pos]; norm_num [Var.hiN] at hb ⊢; nlinarith [S15_pos]

theorem zz_rh (hR : Realizes W a n σ) (hC : Contravening W) {fs : List Face} {j t : ℕ} {P : Face}
    (hP : fs[j]? = some P) (ht : t < P.nodes.length) (hp : PF W n σ P) :
    zz σ fs (.rh j t) = rho ‖σ (fnode P.nodes t)‖ * corner (pp σ P.nodes) P.nodes.length t := by
  have hc := hp.corner_pos t
  have hnm := hp.norm hR hC t
  have hr1 := rho_ge hnm.1
  have hr2 := rho_le hnm.2
  have hb := k_bRh
  have hπ : π * (Ineq.sol0 / π) = Ineq.sol0 := by field_simp
  unfold zz
  rw [show rawV σ fs (.rh j t) = rho ‖σ (fnode P.nodes t)‖ * corner (pp σ P.nodes) P.nodes.length t by
    simp [rawV, hP, ht]]
  apply clampI_eq
  · norm_num [Var.loN]; nlinarith
  · rw [le_div_iff₀ S15_pos]
    norm_num [Var.hiN] at hb ⊢
    have h1 : rho ‖σ (fnode P.nodes t)‖ * corner (pp σ P.nodes) P.nodes.length t ≤ (1 + Ineq.sol0 / π) * π := by
      apply mul_le_mul hr2 hc.2.le hc.1.le (by linarith)
    have h2 : (1 + Ineq.sol0 / π) * π = π + Ineq.sol0 := by rw [add_mul, one_mul, mul_comm, hπ]
    rw [h2] at h1
    have := S15_pos
    nlinarith

theorem zz_sol {fs : List Face} {j : ℕ} {P : Face} (hP : fs[j]? = some P) (hp : PF W n σ P) :
    zz σ fs (.sol j) = ∑ t ∈ Finset.range P.nodes.length, corner (pp σ P.nodes) P.nodes.length t -
      (P.nodes.length - 2) * π := by
  have h0 := hp.conv.s9_area_nonneg
  have h1 := hp.conv.s9_area_le
  have hb := k_bSol
  unfold zz
  rw [show rawV σ fs (.sol j) = ∑ t ∈ Finset.range P.nodes.length, corner (pp σ P.nodes) P.nodes.length t -
    (P.nodes.length - 2) * π by simp [rawV, hP]]
  apply clampI_eq
  · norm_num [Var.loN]; linarith
  · rw [le_div_iff₀ S15_pos]; norm_num [Var.hiN] at hb ⊢; have := Real.pi_pos; nlinarith [S15_pos]

theorem zz_tau {fs : List Face} {j : ℕ} {P : Face} (hP : fs[j]? = some P) (hp : PF W n σ P) :
    zz σ fs (.tau j) = tauP (pp σ P.nodes) P.nodes.length := by
  have h0 := hp.tau0
  have h1 := hp.tau1
  unfold zz
  rw [show rawV σ fs (.tau j) = tauP (pp σ P.nodes) P.nodes.length by simp [rawV, hP]]
  apply clampI_eq
  · norm_num [Var.loN]; exact h0
  · norm_num [Var.hiN, bTau, S15]; linarith

/-! ## The rows of a dart, of a face, of a condition -/

theorem dartRow_some {br : Branch} {j t : ℕ} {c : Dart → Bool} {r : Dart → Row} {row : Row}
    (h : dartRow br j t c r = some row) :
    ∃ P, br.faces[j]? = some P ∧ t < P.nodes.length ∧ c (dartOf j t P P.nodes.length) = true ∧
      row = r (dartOf j t P P.nodes.length) := by
  unfold dartRow at h
  rw [withDart_eq] at h
  cases hP : br.faces[j]? with
  | none => rw [hP] at h; simp at h
  | some P =>
    rw [hP] at h
    simp only [Option.elim] at h
    split_ifs at h with ht
    · rw [sel_eq] at h
      split_ifs at h with hc
      · exact ⟨P, rfl, ht, hc, (Option.some.inj h).symm⟩

theorem faceRow_some {br : Branch} {j b : ℕ} {r : Face → ℕ → Option Row} {row : Row}
    (h : faceRow br j b r = some row) :
    b = 0 ∧ ∃ P, br.faces[j]? = some P ∧ r P P.nodes.length = some row := by
  unfold faceRow at h
  rw [sel_eq, nbeq_eq] at h
  split_ifs at h with hb
  · simp only [decide_eq_true_eq] at hb
    rw [withFace_eq] at h
    cases hP : br.faces[j]? with
    | none => rw [hP] at h; simp at h
    | some P =>
      rw [hP] at h
      simp only [Option.elim, frc_eq, len_eq] at h
      exact ⟨hb, P, rfl, h⟩

theorem rowIf_some {c : Bool} {r row : Row} (h : rowIf c r = some row) : c = true ∧ row = r := by
  unfold rowIf at h
  rw [sel_eq] at h
  split_ifs at h with hc
  · exact ⟨hc, (Option.some.inj h).symm⟩

theorem getElem_mem' {fs : List Face} {j : ℕ} {P : Face} (h : fs[j]? = some P) : P ∈ fs :=
  List.mem_of_getElem? h

end Kepler.S9

#print axioms Kepler.S9.zz_inBox
#print axioms Kepler.S9.zz_rh
