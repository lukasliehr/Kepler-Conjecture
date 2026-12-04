import Kepler.Analytic.Final.S9FamFacts

/-!
# Section 9: the kinds of darts of the families

For every kind `s` of darts used by a family (the index sets of `body.mod`), a dart of the kind `s` of a realized
branch satisfies `TriV` (triangles) or `NTV` (the kinds `dartX`, `dartY`, `dart4_diag3`, `apexf4`, `apexff4`,
`apexf5`, `apexff5`, whose families set the diagonal to a constant) at the simplex `dsx σ P.nodes t` of the dart,
and this simplex lies in the box `KB_s` of the kind (`kind_<s>`). The boxes are read off from the kinds as in
Section 9: the node classes give `2.18² = 4.7524`, `2.36² = 5.5696`, the edge classes `2.25² = 5.0625`, small
triangles have edges `≤ 2.25`, the cut edges of flat and super-flat triangles lie in `[2h0, √8]`, `[√8, 3]`.
-/

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

section Kinds

variable (hML : MainLocal) (h138 : Ineq.Entry0138) (h088 : Ineq.Entry0088) (h194 : Ineq.Entry0194)
  (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br)
  {j t : ℕ} {P : Face} (hP : br.faces[j]? = some P) (ht : t < P.nodes.length)
include hML h138 h088 h194 hR hC h hP ht

/-! ### The squared lengths -/

theorem kx1 : (4 : ℝ) ≤ (dsx σ P.nodes t).x1 ∧ (dsx σ P.nodes t).x1 ≤ 6.3504 := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  have := hp.norm hR hC t; rw [dsx_x1]; constructor <;> nlinarith

theorem kx2 : (4 : ℝ) ≤ (dsx σ P.nodes t).x2 ∧ (dsx σ P.nodes t).x2 ≤ 6.3504 := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  have := hp.norm hR hC (t + 1); rw [dsx_x2]; constructor <;> nlinarith

theorem kx3 : (4 : ℝ) ≤ (dsx σ P.nodes t).x3 ∧ (dsx σ P.nodes t).x3 ≤ 6.3504 := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  have := hp.norm hR hC (t + (P.nodes.length - 1)); rw [dsx_x3]; constructor <;> nlinarith

theorem kn (i : ℕ) : fnode P.nodes i < n := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  have hne : P.nodes ≠ [] := by intro e; have := hp.k3; rw [e] at this; simp at this
  exact hp.lt _ (fnode_mem hne i)

theorem kx1c : (nb br.lo (fnode P.nodes t) = true → (dsx σ P.nodes t).x1 ≤ 4.7524) ∧
    (nb br.hi (fnode P.nodes t) = true → (4.7524 : ℝ) ≤ (dsx σ P.nodes t).x1) ∧
    (nb br.mid (fnode P.nodes t) = true → (dsx σ P.nodes t).x1 ≤ 5.5696) ∧
    (nb br.top (fnode P.nodes t) = true → (5.5696 : ℝ) ≤ (dsx σ P.nodes t).x1) :=
  ⟨nsq_lo hR hC h, nsq_hi hR hC h, nsq_mid hR hC h, nsq_top hR hC h⟩

theorem kx2c : (nb br.lo (fnode P.nodes (t + 1)) = true → (dsx σ P.nodes t).x2 ≤ 4.7524) ∧
    (nb br.hi (fnode P.nodes (t + 1)) = true → (4.7524 : ℝ) ≤ (dsx σ P.nodes t).x2) :=
  ⟨nsq_lo hR hC h, nsq_hi hR hC h⟩

theorem kx3c : (nb br.lo (fnode P.nodes (t + (P.nodes.length - 1))) = true → (dsx σ P.nodes t).x3 ≤ 4.7524) ∧
    (nb br.hi (fnode P.nodes (t + (P.nodes.length - 1))) = true → (4.7524 : ℝ) ≤ (dsx σ P.nodes t).x3) :=
  ⟨nsq_lo hR hC h, nsq_hi hR hC h⟩

/-- The edge `v v₊` (`x₆`). -/
theorem kx6 : (4 : ℝ) ≤ (dsx σ P.nodes t).x6 ∧ (dsx σ P.nodes t).x6 = D σ P.nodes t (t + 1) ^ 2 ∧
    (nb br.long (ecode (fnode P.nodes t) (fnode P.nodes (t + 1))) = true → (5.0625 : ℝ) ≤ (dsx σ P.nodes t).x6) ∧
    (nb br.short (ecode (fnode P.nodes t) (fnode P.nodes (t + 1))) = true → (dsx σ P.nodes t).x6 ≤ 5.0625) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  have he := hp.edge t
  refine ⟨by rw [dsx_x6]; nlinarith, dsx_x6 σ P.nodes t, fun hl => ?_, fun hs => ?_⟩
  · rw [dsx_x6]; exact dsq_long hR hC h (kn hML h138 h088 h194 hR hC h hP ht t)
      (kn hML h138 h088 h194 hR hC h hP ht (t + 1)) hl
  · rw [dsx_x6]; exact dsq_short hR hC h (kn hML h138 h088 h194 hR hC h hP ht t)
      (kn hML h138 h088 h194 hR hC h hP ht (t + 1)) hs

/-- The edge `v₋ v` (`x₅`). -/
theorem kx5 : (4 : ℝ) ≤ (dsx σ P.nodes t).x5 ∧
    (dsx σ P.nodes t).x5 = D σ P.nodes (t + (P.nodes.length - 1)) (t + (P.nodes.length - 1) + 1) ^ 2 ∧
    (nb br.long (ecode (fnode P.nodes (t + (P.nodes.length - 1))) (fnode P.nodes t)) = true →
      (5.0625 : ℝ) ≤ (dsx σ P.nodes t).x5) ∧
    (nb br.short (ecode (fnode P.nodes (t + (P.nodes.length - 1))) (fnode P.nodes t)) = true →
      (dsx σ P.nodes t).x5 ≤ 5.0625) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  have hk : 0 < P.nodes.length := by have := hp.k3; omega
  have he := hp.edge (t + (P.nodes.length - 1))
  have e5 : (dsx σ P.nodes t).x5 = D σ P.nodes (t + (P.nodes.length - 1)) (t + (P.nodes.length - 1) + 1) ^ 2 := by
    rw [dsx_x5, D_prev σ hk]
  refine ⟨by rw [e5]; nlinarith, e5, fun hl => ?_, fun hs => ?_⟩
  · rw [dsx_x5]; exact dsq_long hR hC h (kn hML h138 h088 h194 hR hC h hP ht _)
      (kn hML h138 h088 h194 hR hC h hP ht t) hl
  · rw [dsx_x5]; exact dsq_short hR hC h (kn hML h138 h088 h194 hR hC h hP ht _)
      (kn hML h138 h088 h194 hR hC h hP ht t) hs

/-- For a triangle, `x₄` is the edge `v₊ v₋`. -/
theorem kx4 (hl : P.nodes.length = 3) : (4 : ℝ) ≤ (dsx σ P.nodes t).x4 ∧
    (dsx σ P.nodes t).x4 = D σ P.nodes (t + 1) (t + 1 + 1) ^ 2 ∧
    (nb br.long (ecode (fnode P.nodes (t + 1)) (fnode P.nodes (t + 2))) = true → (5.0625 : ℝ) ≤ (dsx σ P.nodes t).x4) ∧
    (nb br.short (ecode (fnode P.nodes (t + 1)) (fnode P.nodes (t + 2))) = true → (dsx σ P.nodes t).x4 ≤ 5.0625) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  have he := hp.edge (t + 1)
  have e4 : (dsx σ P.nodes t).x4 = D σ P.nodes (t + 1) (t + 1 + 1) ^ 2 := by rw [dsx_x4, hl]
  have e4' : (dsx σ P.nodes t).x4 = dist (σ (fnode P.nodes (t + 1))) (σ (fnode P.nodes (t + 2))) ^ 2 := by
    rw [e4]; rfl
  refine ⟨by rw [e4]; nlinarith, e4, fun hlg => ?_, fun hs => ?_⟩
  · rw [e4']; exact dsq_long hR hC h (kn hML h138 h088 h194 hR hC h hP ht _)
      (kn hML h138 h088 h194 hR hC h hP ht _) hlg
  · rw [e4']; exact dsq_short hR hC h (kn hML h138 h088 h194 hR hC h hP ht _)
      (kn hML h138 h088 h194 hR hC h hP ht _) hs

/-- The edges of a face of the graph are at most `2h0`. -/
theorem kface (hf : P.kind.isFace = true) : ∀ i, D σ P.nodes i (i + 1) ^ 2 ≤ 6.3504 := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  obtain ⟨hE, -, -⟩ := hp.face hf
  intro i
  have h1 := hE i
  have h2 := (hp.edge i).1
  unfold pp at h1; rw [h0_val] at h1
  unfold D at h2 ⊢; nlinarith

/-- The edges of a small triangle are at most `2.25`. -/
theorem ksmall (hs : P.small = true) : ∀ i, D σ P.nodes i (i + 1) ^ 2 ≤ 5.0625 := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  intro i
  have h1 := small_edge hR hC h (getElem_mem' hP) hs i
  have h2 := (hp.edge i).1
  nlinarith

/-- A big triangle has perimeter at least `6.25`. -/
theorem kbig (hb : P.big = true) (hl : P.nodes.length = 3) :
    (6.25 : ℝ) ≤ √(dsx σ P.nodes t).x4 + √(dsx σ P.nodes t).x5 + √(dsx σ P.nodes t).x6 := by
  obtain ⟨-, -, hper⟩ := h.big P (getElem_mem' hP) hb
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  obtain ⟨-, e4, -⟩ := kx4 hML h138 h088 h194 hR hC h hP ht hl
  obtain ⟨-, e5, -⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨-, e6, -⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  rw [e4, e5, e6, Real.sqrt_sq (by unfold D; exact dist_nonneg), Real.sqrt_sq (by unfold D; exact dist_nonneg),
    Real.sqrt_sq (by unfold D; exact dist_nonneg)]
  rw [hl] at e5 ⊢
  have := perim_cyc σ hl t
  rw [show t + 1 + 1 = t + 2 by ring, show t + (3 - 1) = t + 2 by rfl, show t + 2 + 1 = t + 3 by ring]
  linarith

end Kinds

end Kepler.S9
