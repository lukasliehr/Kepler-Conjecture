import Kepler.Analytic.Annulus.Basic
import Kepler.Analytic.Graph.Cover

/-!
# The plane graph of a packing in the annulus, and Lemma `target`

`pgraph W`: the nodes are the points of `W`, the edges the pairs at distance `≤ 2 h0`. By Lemma `planar`
(`Annulus/Basic.lean`) it is an admissible graph up to surroundedness (`pgraph_pre`); for a contravening packing
every node is surrounded (Definition `contravening`), and then the theory of `Graph/` applies: its faces are
convex spherical polygons tiling the sphere, and Euler's formula holds.

`tauF G d`: the weight `τ` of the face of the dart `d`, `Σ ρ(|v_i|) ∠_i - (π + σ₀)(k - 2)`.
**Lemma `target`** (`target`): `Σ_F τ(F) = τ₀ + 2 σ₀ (12 - 𝓛(W))`; the sum over the faces is the sum over the
darts `d` of `τ(face of d) / (length of the face)`.
-/

namespace Kepler

open Set Classical GGraph
open scoped Real RealInnerProductSpace

open Ineq in
/-- The plane graph of a packing in the annulus. -/
noncomputable def pgraph (W : Finset R3) : GGraph := ⟨W, fun a b => a ∈ W ∧ b ∈ W ∧ a ≠ b ∧ dist a b ≤ 2 * h0⟩

/-- **Lemma `planar`**: the plane graph of a packing in the annulus is admissible, up to surroundedness. -/
theorem pgraph_pre {W : Finset R3} (hW : PackB W) : (pgraph W).Pre where
  ne_zero a ha h := by have := hW.norm_ge a ha; rw [h, norm_zero] at this; norm_num at this
  ray_ne a ha b hb hab c hc := not_pos_parallel hW ha hb hab hc
  symm a b h := ⟨h.2.1, h.1, h.2.2.1.symm, by rw [dist_comm]; exact h.2.2.2⟩
  edge_mem a b h := ⟨h.1, h.2.1, h.2.2.1⟩
  edge_indep a b h := indep_of_edge hW h.1 h.2.1 h.2.2.1 h.2.2.2
  node_off_edge a b c h hc hca hcb := not_mem_cone2 hW h.1 h.2.1 hc h.2.2.1 h.2.2.2 hca hcb
  edges_disjoint a b a' b' h h' h1 h2 h3 h4 :=
    cone2_inter_disjoint hW h.1 h.2.1 h'.1 h'.2.1 h.2.2.1 h.2.2.2 h'.2.2.1 h'.2.2.2 h1 h2 h3 h4
  edges_common a b b' h h' hbb' x hx := by
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨r, hr, e⟩ := cone2_inter_common hW h.1 h.2.1 h'.2.1 h.2.2.1 h.2.2.2 h'.2.2.1 h'.2.2.2 hbb' hx1 hx2
    exact ⟨r, hr, e⟩

/-- `ρ(y) = 1 + (σ₀/π) (y - 2)/(2 h0 - 2)`. -/
noncomputable def rho (y : ℝ) : ℝ := 1 + Ineq.sol0 / π * ((y - 2) / (2 * h0 - 2))

/-- The weight `τ` of the face of a dart. -/
noncomputable def tauF (G : GGraph) (d : R3 × R3) : ℝ :=
  ∑ j ∈ Finset.range (G.per d), rho ‖(G.step^[j] d).2‖ * G.cornerA (G.step^[j] d) -
    (π + Ineq.sol0) * (G.per d - 2)

/-- **Lemma `target`.** -/
theorem target {W : Finset R3} (hW : PackB W) (hA : (pgraph W).Adm) (hne : W.Nonempty) :
    ∑ d ∈ (pgraph W).darts, tauF (pgraph W) d / (pgraph W).per d =
      Ineq.tau0 + 2 * Ineq.sol0 * (12 - calLW W) := by
  set G := pgraph W with hGdef
  have e1 : ∀ d ∈ G.darts, tauF G d / G.per d =
      (∑ j ∈ Finset.range (G.per d), (fun e : R3 × R3 => rho ‖e.2‖ * G.cornerA e) (G.step^[j] d)) / G.per d -
        (π + Ineq.sol0) + 2 * (π + Ineq.sol0) * (1 / G.per d) := by
    intro d hd
    have hk : (0 : ℝ) < G.per d := by exact_mod_cast per_pos hA ((mem_darts hA.pre).mp hd)
    unfold tauF
    field_simp
    ring
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_avg hA (fun e : R3 × R3 => rho ‖e.2‖ * G.cornerA e), ← Finset.mul_sum,
    sum_inv_per hA, Finset.sum_const, nsmul_eq_mul]
  have hsc := sum_corner hA (fun b => rho ‖b‖)
  rw [show (∑ d ∈ G.darts, (fun e : R3 × R3 => rho ‖e.2‖ * G.cornerA e) d) =
    ∑ d ∈ G.darts, (fun b => rho ‖b‖) d.2 * G.cornerA d from rfl, hsc]
  have heu := euler hA hne
  have hN : G.N = W := rfl
  rw [hN] at heu ⊢
  have h01 : h0 - 1 ≠ 0 := by norm_num [h0]
  have h02 : 2 * h0 - 2 ≠ 0 := by norm_num [h0]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hrho : ∑ b ∈ W, rho ‖b‖ * (2 * π) = 2 * π * W.card + 2 * Ineq.sol0 * (W.card - calLW W) := by
    have : ∀ b ∈ W, rho ‖b‖ * (2 * π) = 2 * π + 2 * Ineq.sol0 * (1 - Lfun (‖b‖ / 2)) := by
      intro b hb
      rw [Lfun_of_le (by linarith [hW.norm_le b hb])]
      unfold rho
      field_simp
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, calLW]
    ring
  have hD : (G.darts.card : ℝ) = 2 * W.card + 2 * G.faces.card - 4 := by linarith
  rw [hrho, Ineq.tau0, hD]
  ring

end Kepler

#print axioms Kepler.target
#print axioms Kepler.GGraph.euler
#print axioms Kepler.GGraph.fint_disjoint
#print axioms Kepler.GGraph.cover
