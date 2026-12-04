import Kepler.Analytic.Final.S9FamBox

/-!
# Section 9: the squared lengths of the simplex of a dart

For a dart at the position `t` of a face `P` of a realized branch, the coordinates of `dsx σ P.nodes t` (the
squared edge lengths of the simplex `{0, v, v₊, v₋}`) in terms of the nodes and edges of `P`, and their bounds
from the classes of the nodes and edges (`2.18² = 4.7524`, `2.36² = 5.5696`, `2.25² = 5.0625`), the kinds of the
pieces and the flags. `ntDart`: the darts of all pieces satisfy `NTV`.
-/

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

theorem dsx_x1 (σ : ℕ → R3) (l : List ℕ) (t : ℕ) : (dsx σ l t).x1 = ‖σ (fnode l t)‖ ^ 2 := rfl
theorem dsx_x2 (σ : ℕ → R3) (l : List ℕ) (t : ℕ) : (dsx σ l t).x2 = ‖σ (fnode l (t + 1))‖ ^ 2 := rfl
theorem dsx_x3 (σ : ℕ → R3) (l : List ℕ) (t : ℕ) :
    (dsx σ l t).x3 = ‖σ (fnode l (t + (l.length - 1)))‖ ^ 2 := rfl
theorem dsx_x4 (σ : ℕ → R3) (l : List ℕ) (t : ℕ) :
    (dsx σ l t).x4 = D σ l (t + 1) (t + (l.length - 1)) ^ 2 := by
  show ‖_ - _‖ ^ 2 = _; unfold D; rw [dist_comm, dist_eq_norm]
theorem dsx_x5 (σ : ℕ → R3) (l : List ℕ) (t : ℕ) :
    (dsx σ l t).x5 = D σ l (t + (l.length - 1)) t ^ 2 := by
  show ‖_ - _‖ ^ 2 = _; unfold D; rw [dist_eq_norm]
theorem dsx_x6 (σ : ℕ → R3) (l : List ℕ) (t : ℕ) : (dsx σ l t).x6 = D σ l t (t + 1) ^ 2 := by
  show ‖_ - _‖ ^ 2 = _; unfold D; rw [dist_comm, dist_eq_norm]

theorem sq_le {lo d : ℝ} (h0 : 0 ≤ lo) (h : lo ≤ d) : lo ^ 2 ≤ d ^ 2 := by nlinarith
theorem le_sq {d hi : ℝ} (h0 : 0 ≤ d) (h : d ≤ hi) : d ^ 2 ≤ hi ^ 2 := by nlinarith

/-- The edges of a dart. -/
theorem D_prev (σ : ℕ → R3) {l : List ℕ} (hl : 0 < l.length) (t : ℕ) :
    D σ l (t + (l.length - 1)) t = D σ l (t + (l.length - 1)) (t + (l.length - 1) + 1) := by
  unfold D; rw [fnode_prev l t hl]

/-! ## Node and edge classes -/

section Facts

variable (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br)
include hR hC h

theorem nsq_lo {v : ℕ} (hv : nb br.lo v = true) : ‖σ v‖ ^ 2 ≤ 4.7524 := by
  obtain ⟨hn, h2⟩ := h.lo v hv
  have := RealizesF.norm_ge hR hC hn; nlinarith

theorem nsq_hi {v : ℕ} (hv : nb br.hi v = true) : 4.7524 ≤ ‖σ v‖ ^ 2 := by
  obtain ⟨hn, h2⟩ := h.hi v hv
  nlinarith

theorem nsq_mid {v : ℕ} (hv : nb br.mid v = true) : ‖σ v‖ ^ 2 ≤ 5.5696 := by
  obtain ⟨hh, h2⟩ := h.mid v hv
  obtain ⟨hn, -⟩ := h.hi v hh
  have := RealizesF.norm_ge hR hC hn; nlinarith

theorem nsq_top {v : ℕ} (hv : nb br.top v = true) : 5.5696 ≤ ‖σ v‖ ^ 2 := by
  obtain ⟨-, h2⟩ := h.top v hv
  nlinarith

theorem dsq_long {u w : ℕ} (hu : u < n) (hw : w < n) (hv : nb br.long (ecode u w) = true) :
    5.0625 ≤ dist (σ u) (σ w) ^ 2 := by
  have := h.long u w hu hw hv; nlinarith

theorem dsq_short {u w : ℕ} (hu : u < n) (hw : w < n) (hv : nb br.short (ecode u w) = true) :
    dist (σ u) (σ w) ^ 2 ≤ 5.0625 := by
  have := h.short u w hu hw hv
  have := dist_nonneg (x := σ u) (y := σ w)
  nlinarith

end Facts

/-! ## The darts of all pieces -/

theorem ntDart (hR : Realizes W a n σ) (hC : Contravening W) {fs : List Face} {j t : ℕ} {P : Face}
    (hP : fs[j]? = some P) (ht : t < P.nodes.length) (hp : PF W n σ P) :
    NTV (fun s => zz σ fs (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) := by
  have hc := hp.conv
  have hnm := hp.norm hR hC t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show zz σ fs (.az j t) = _
    rw [zz_az hP ht hp, hc.s9_corner_dih]; rfl
  · rw [dv_y1 hR hC ht hp, dsx_x1, sqrt_norm_sq]
  · rw [dv_y2 hR hC hp, dsx_x2, sqrt_norm_sq]
  · rw [dv_y3 hR hC hp, dsx_x3, sqrt_norm_sq]
  · rw [dv_y5 ht hp, dsx_x5]; unfold D; rw [Real.sqrt_sq dist_nonneg]
  · rw [dv_y6 ht hp, dsx_x6]; unfold D; rw [Real.sqrt_sq dist_nonneg]
  · rw [dsx_x1]; nlinarith [hnm.1]
  · have hd := hc.corner_det (t + (P.nodes.length - 1))
    have h3 := hp.k3
    rw [show t + (P.nodes.length - 1) + 1 = t + P.nodes.length by omega,
      show t + (P.nodes.length - 1) + 2 = (t + 1) + P.nodes.length by omega, hc.per, hc.per] at hd
    have := delta_eq (pp σ P.nodes t) (pp σ P.nodes (t + 1)) (pp σ P.nodes (t + (P.nodes.length - 1)))
    show 0 < (sx (pp σ P.nodes t) (pp σ P.nodes (t + 1)) (pp σ P.nodes (t + (P.nodes.length - 1)))).delta
    rw [this]; positivity

/-- The diagonal opposite to a corner. -/
theorem diag_corner {x : ℕ → R3} {k : ℕ} (hk : 4 ≤ k) (hper : ∀ m, x (m + k) = x m) {c : ℝ} (hD : DiagGe x k c)
    (t : ℕ) : c ≤ dist (x (t + 1)) (x (t + (k - 1))) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.lt_or_ge t k with ht | ht
    · rcases (show t = 0 ∨ (1 ≤ t ∧ t ≤ k - 2) ∨ t = k - 1 by omega) with rfl | ⟨h1, h2⟩ | rfl
      · simp only [zero_add]; exact hD 1 (k - 1) (by omega) (by omega) (by omega)
      · rw [show t + (k - 1) = (t - 1) + k by omega, hper, dist_comm]
        exact hD (t - 1) (t + 1) (by omega) (by omega) (by omega)
      · rw [show k - 1 + 1 = 0 + k by omega, hper, show k - 1 + (k - 1) = (k - 2) + k by omega, hper]
        exact hD 0 (k - 2) (by omega) (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q, t = q + k := ⟨t - k, by omega⟩
      rw [show q + k + 1 = (q + 1) + k by ring, hper, show q + k + (k - 1) = (q + (k - 1)) + k by omega, hper]
      exact ih q (by omega)

end Kepler.S9
