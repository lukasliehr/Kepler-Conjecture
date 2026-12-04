import Kepler.Analytic.Final.S9Poly
import Kepler.Analytic.Final.S9Cut

/-!
# Section 9: pieces — the common part

* `PF W n σ P`: the facts about a face `P` of a branch (a piece of a face of `a`) that the rows of the linear
  program use: the piece is a strictly convex local fan with at most six vertices and edges `≤ 3`, `0 ≤ τ ≤ 1.541`,
  and the facts of its kind (the bounds of Section 9 for faces of the graph, for the pentagons of (Pa), (Ha), the
  quadrilaterals of (Qc), (Pb), and for the flat, super-flat and A-triangles).
* `angAt σ l v`: the sum of the interior angles of the polygon `l` at its node `v`.
* tools: rotated faces, triangle pieces, sub-polygons.
-/

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

/-- **The facts about a piece.** -/
structure PF (W : Finset R3) (n : ℕ) (σ : ℕ → R3) (P : Face) : Prop where
  k3 : 3 ≤ P.nodes.length
  k6 : P.nodes.length ≤ 6
  lt : ∀ v ∈ P.nodes, v < n
  nodup : P.nodes.Nodup
  conv : ConvPoly (pp σ P.nodes) P.nodes.length
  lfan : LFan (pp σ P.nodes) P.nodes.length
  edge3 : ∀ t, D σ P.nodes t (t + 1) ≤ 3
  tau0 : 0 ≤ tauP (pp σ P.nodes) P.nodes.length
  tau1 : tauP (pp σ P.nodes) P.nodes.length ≤ 1.541
  face : P.kind.isFace = true → EdgesStd (pp σ P.nodes) ∧ DiagGe (pp σ P.nodes) P.nodes.length (2 * h0) ∧
    dLoc P.nodes.length ≤ tauP (pp σ P.nodes) P.nodes.length
  ffree : P.kind = .flatFree → P.nodes.length = 5 → 0.616 ≤ tauP (pp σ P.nodes) 5
  diag3 : P.kind = .diag3 → P.nodes.length = 4 ∧ DiagGe (pp σ P.nodes) 4 3 ∧ 0.467 ≤ tauP (pp σ P.nodes) 4
  ff : P.kind = .ff → P.nodes.length = 3 ∧ 2 * h0 ≤ D σ P.nodes 1 2 ∧ D σ P.nodes 1 2 ≤ √8 ∧
    D σ P.nodes 0 1 ≤ 2 * h0 ∧ D σ P.nodes 2 0 ≤ 2 * h0
  sf : P.kind = .sf → P.nodes.length = 3 ∧ √8 ≤ D σ P.nodes 1 2 ∧ D σ P.nodes 1 2 ≤ 3 ∧
    D σ P.nodes 0 1 ≤ 2 * h0 ∧ D σ P.nodes 2 0 ≤ 2 * h0
  af : P.kind = .af → P.nodes.length = 3 ∧ D σ P.nodes 1 2 ≤ 2 * h0 ∧ 2 * h0 ≤ D σ P.nodes 0 1 ∧
    D σ P.nodes 0 1 ≤ √8 ∧ 2 * h0 ≤ D σ P.nodes 2 0 ∧ D σ P.nodes 2 0 ≤ √8
  apex4 : P.kind = .apex4 → P.nodes.length = 4 ∧ 2 * h0 ≤ D σ P.nodes 1 2 ∧ D σ P.nodes 1 2 ≤ √8 ∧
    D σ P.nodes 0 1 ≤ 2 * h0 ∧ D σ P.nodes 2 3 ≤ 2 * h0 ∧ D σ P.nodes 3 0 ≤ 2 * h0 ∧
    √8 ≤ D σ P.nodes 0 2 ∧ √8 ≤ D σ P.nodes 1 3
  apex5 : P.kind = .apex5 → P.nodes.length = 5 ∧ 2 * h0 ≤ D σ P.nodes 1 2 ∧ D σ P.nodes 1 2 ≤ √8 ∧
    D σ P.nodes 0 1 ≤ 2 * h0 ∧ D σ P.nodes 2 3 ≤ 2 * h0 ∧ D σ P.nodes 3 4 ≤ 2 * h0 ∧ D σ P.nodes 4 0 ≤ 2 * h0 ∧
    DiagGe (pp σ P.nodes) 5 (2 * h0)
  tau4 : P.kind = .apex4 → 0.477 ≤ tauP (pp σ P.nodes) 4
  tau5 : P.kind = .apex5 → 0.616 ≤ tauP (pp σ P.nodes) 5

/-- The sum of the interior angles of the polygon `l` at its node `v`. -/
noncomputable def angAt (σ : ℕ → R3) (l : List ℕ) (v : ℕ) : ℝ :=
  ∑ t ∈ Finset.range l.length, if l.getD t 0 = v then corner (pp σ l) l.length t else 0

/-! ## Distances and edges -/

theorem D_eq (σ : ℕ → R3) (l : List ℕ) (i j : ℕ) : D σ l i j = dist (pp σ l i) (pp σ l j) := rfl

theorem D_succ_mod (σ : ℕ → R3) (l : List ℕ) (t : ℕ) (hl : 0 < l.length) :
    D σ l t (t + 1) = D σ l (t % l.length) (t % l.length + 1) := by
  rw [← D_mod σ l t (t + 1), ← D_mod σ l (t % l.length) (t % l.length + 1), Nat.mod_mod]
  congr 1
  rw [Nat.add_mod t 1, Nat.add_mod (t % l.length) 1, Nat.mod_mod]

/-- An edge bound for all edges from the bound for the edges at the positions `0, …, k-1`. -/
theorem edges_of (σ : ℕ → R3) (l : List ℕ) (c : ℝ) (hl : 0 < l.length)
    (h : ∀ s, s < l.length → D σ l s (s + 1) ≤ c) (t : ℕ) : D σ l t (t + 1) ≤ c := by
  rw [D_succ_mod σ l t hl]; exact h _ (Nat.mod_lt _ hl)

/-! ## Rotated faces -/

theorem pp_rotl (σ : ℕ → R3) {F : List ℕ} {r : ℕ} (hr : r < F.length) :
    pp σ (rotl F r) = fun t => pp σ F (t + r) := by
  funext t; unfold pp; rw [fnode_rotl hr]

theorem walk_rotl (hR : Realizes W a n σ) {F : List ℕ} (hF : F ∈ a) {r : ℕ} (hr : r < F.length) :
    Walk (pgraph W) (pp σ (rotl F r)) (rotl F r).length := by
  rw [pp_rotl σ hr, rotl_length F hr.le]
  exact (RealizesF.walk hR hF).shift r

theorem nodup_rotl {F : List ℕ} (hF : F.Nodup) (r : ℕ) : (rotl F r).Nodup := by
  unfold rotl
  have := (List.take_append_drop r F) ▸ hF
  rw [List.nodup_append] at this ⊢
  obtain ⟨h1, h2, h3⟩ := this
  refine ⟨h2, h1, ?_⟩
  intro x hx y hy
  exact (h3 y hy x hx).symm

theorem tauP_rotl (σ : ℕ → R3) {F : List ℕ} {r : ℕ} (hr : r < F.length) (hc : ConvPoly (pp σ F) F.length) :
    tauP (pp σ (rotl F r)) (rotl F r).length = tauP (pp σ F) F.length := by
  rw [pp_rotl σ hr, rotl_length F hr.le]
  exact tauP_shift hc r

theorem angAt_rotl (σ : ℕ → R3) {F : List ℕ} {r : ℕ} (hr : r < F.length) (v : ℕ) :
    angAt σ (rotl F r) v = angAt σ F v := by
  unfold angAt
  rw [rotl_length F hr.le]
  have hk : 0 < F.length := by omega
  set k := F.length with hkdef
  have hf : ∀ t, (rotl F r).getD t 0 = fnode F (t + r) ∨ k ≤ t := by
    intro t
    rcases lt_or_ge t k with ht | ht
    · left
      rw [← fnode_rotl hr, fnode_lt (by rw [rotl_length F hr.le]; exact ht)]
    · right; exact ht
  set g : ℕ → ℝ := fun t => if fnode F t = v then corner (pp σ F) k t else 0 with hg
  have hgp : ∀ i, g (i + k) = g i := by
    intro i
    simp only [hg]
    rw [fnode_add_len]
    unfold corner
    rw [show i + k + 1 = (i + 1) + k by ring, show i + k + (k - 1) = (i + (k - 1)) + k by ring]
    unfold pp
    rw [fnode_add_len, fnode_add_len, fnode_add_len]
  have e1 : ∑ t ∈ Finset.range k, (if (rotl F r).getD t 0 = v then corner (pp σ (rotl F r)) k t else 0) =
      ∑ t ∈ Finset.range k, g (t + r) := by
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_range.mp ht
    simp only [hg]
    rw [← fnode_lt (by rw [rotl_length F hr.le]; exact ht'), fnode_rotl hr, pp_rotl σ hr]
    unfold corner
    beta_reduce
    rw [show t + 1 + r = t + r + 1 by ring, show t + (k - 1) + r = t + r + (k - 1) by ring]
  have e2 : ∑ t ∈ Finset.range k, (if F.getD t 0 = v then corner (pp σ F) k t else 0) =
      ∑ t ∈ Finset.range k, g t := by
    apply Finset.sum_congr rfl
    intro t ht
    simp only [hg]
    rw [fnode_lt (Finset.mem_range.mp ht)]
  rw [e1, e2, sum_range_shift_periodic g hgp r]

/-! ## Nodes of a realized face -/

theorem lfan_of_nodup (hR : Realizes W a n σ) (hC : Contravening W) {l : List ℕ} (hl : ∀ v ∈ l, v < n)
    (hnd : l.Nodup) (hc : ConvPoly (pp σ l) l.length) : LFan (pp σ l) l.length := by
  have hne : l ≠ [] := by intro e; have := hc.three; rw [e] at this; simp at this
  refine ⟨hc, fun i => RealizesF.norm_ge hR hC (hl _ (fnode_mem hne i)),
    fun i => ?_, fun i j hi hj hij => ?_⟩
  · show ‖σ (fnode l i)‖ ≤ 2 * h0
    have := RealizesF.norm_le hR hC (hl _ (fnode_mem hne i)); rw [h0_val]; linarith
  · apply RealizesF.sep hR hC (hl _ (fnode_mem hne i)) (hl _ (fnode_mem hne j))
    intro e
    rw [fnode_lt hi, fnode_lt hj, getD_lt hi, getD_lt hj] at e
    exact hij ((List.Nodup.getElem_inj_iff hnd).mp e)

/-- The polygon of a list `[u, v, w]`. -/
theorem pp3 (σ : ℕ → R3) (u v w : ℕ) (t : ℕ) :
    pp σ [u, v, w] t = pp σ [u, v, w] (t % 3) := by rw [← pp_mod]; rfl

theorem tri_conv_of (σ : ℕ → R3) {u v w : ℕ} (hd : 0 < det3 (σ u) (σ v) (σ w)) : ConvPoly (pp σ [u, v, w]) 3 :=
  tri_conv (fun m => pp_add_len σ [u, v, w] m) hd

/-- `τ` of a triangle piece is `τ_tri` of the simplex at its first node. -/
theorem tri_tau (σ : ℕ → R3) {u v w : ℕ} (hd : 0 < det3 (σ u) (σ v) (σ w)) :
    tauP (pp σ [u, v, w]) 3 = tauTri (sx (σ u) (σ v) (σ w)) := by
  have e := ConvPoly.tri_tau_eq (tri_conv_of σ hd) 2
  have h3 : pp σ [u, v, w] (2 + 1) = σ u := by simp [pp, fnode]
  have h4 : pp σ [u, v, w] (2 + 2) = σ v := by simp [pp, fnode]
  have h2 : pp σ [u, v, w] 2 = σ w := by simp [pp, fnode]
  rw [h3, h4, h2] at e
  exact e

end Kepler.S9
