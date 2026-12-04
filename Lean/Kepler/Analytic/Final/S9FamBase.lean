import Kepler.Analytic.Final.S9Head5

/-!
# Section 9: the inequality families — the common part

* `evalS v L`: the value of the list of terms `L` of a family when the quantities of the dart have the values `v`;
* `TriV v X`: the quantities of a dart of a triangle are the functions of the list at the squared edge lengths `X`
  of the simplex of the dart (`azim = dihatn_x X`, `azim2 = dih2atn_x X`, …, `y1 = √x₁`, …, `τ = τ_tri X`,
  `sol = dihatn + dih2atn + dih3atn - π`);
* `NTV v X`: for a dart of a polygon with more vertices, the angle and the lengths at the corner;
* `triDart`: the darts of the triangles of a realized branch satisfy `TriV`;
* `dih_mono`: the angle increases with the opposite edge (Lemma `CM` (4)).
-/

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

/-- The value of a list of terms of a family. -/
noncomputable def evalS (v : Sym → ℝ) (L : List (Sym × ℕ)) : ℝ := (L.map fun sc => (sc.2 : ℝ) * v sc.1).sum

theorem evalT_symTerms (z : Var → ℝ) (d : Dart) (L : List (Sym × ℕ)) :
    evalT z (symTerms d L) = evalS (fun s => z (s.var d)) L := by
  induction L with
  | nil => show evalT z [] = _; simp [evalS]
  | cons sc L ih =>
    show evalT z ((sc.1.var d, sc.2) :: symTerms d L) = _
    rw [evalT_cons, ih]; simp [evalS]

/-- **The quantities of a dart of a triangle** at the simplex `X`. -/
structure TriV (v : Sym → ℝ) (X : SX) : Prop where
  azim : v .azim = Ineq.dihatn_x X.x1 X.x2 X.x3 X.x4 X.x5 X.x6
  azim2 : v .azim2 = Ineq.dih2atn_x X.x1 X.x2 X.x3 X.x4 X.x5 X.x6
  azim3 : v .azim3 = Ineq.dih3atn_x X.x1 X.x2 X.x3 X.x4 X.x5 X.x6
  rhazim : v .rhazim = Ineq.rhazimatn_x X.x1 X.x2 X.x3 X.x4 X.x5 X.x6
  rhazim2 : v .rhazim2 = Ineq.rhazim2atn_x X.x1 X.x2 X.x3 X.x4 X.x5 X.x6
  rhazim3 : v .rhazim3 = Ineq.rhazim3atn_x X.x1 X.x2 X.x3 X.x4 X.x5 X.x6
  y1 : v .y1 = √X.x1
  y2 : v .y2 = √X.x2
  y3 : v .y3 = √X.x3
  y4 : v .y4 = √X.x4
  y5 : v .y5 = √X.x5
  y6 : v .y6 = √X.x6
  tau : v .tau = Ineq.rhazimatn_x X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 + Ineq.rhazim2atn_x X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 +
    Ineq.rhazim3atn_x X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 - (π + Ineq.const1 * π)
  sol : v .sol = Ineq.dihatn_x X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 + Ineq.dih2atn_x X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 +
    Ineq.dih3atn_x X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 - π

/-- **The quantities of a dart of a polygon** at the simplex `X` of its corner (`x₄` the diagonal). -/
structure NTV (v : Sym → ℝ) (X : SX) : Prop where
  azim : v .azim = Ineq.dihatn_x X.x1 X.x2 X.x3 X.x4 X.x5 X.x6
  y1 : v .y1 = √X.x1
  y2 : v .y2 = √X.x2
  y3 : v .y3 = √X.x3
  y5 : v .y5 = √X.x5
  y6 : v .y6 = √X.x6
  x1pos : 0 < X.x1
  delta : 0 < Ineq.delta_x X.x1 X.x2 X.x3 X.x4 X.x5 X.x6

/-! ## Exchanging the two neighbours of the corner -/

theorem sw_dih1 (X : SX) : Ineq.dihatn_x X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 = Ineq.dihatn_x X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 :=
  dihatn_swap _ _ _ _ _ _

theorem sw_dih2 (X : SX) : Ineq.dih2atn_x X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 = Ineq.dih3atn_x X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 := by
  unfold Ineq.dih2atn_x Ineq.dih3atn_x; exact dihatn_swap _ _ _ _ _ _

theorem sw_dih3 (X : SX) : Ineq.dih3atn_x X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 = Ineq.dih2atn_x X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 := by
  unfold Ineq.dih2atn_x Ineq.dih3atn_x; exact dihatn_swap _ _ _ _ _ _

theorem sw_rh1 (X : SX) :
    Ineq.rhazimatn_x X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 = Ineq.rhazimatn_x X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 := by
  unfold Ineq.rhazimatn_x; rw [dihatn_swap]

theorem sw_rh2 (X : SX) :
    Ineq.rhazim2atn_x X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 = Ineq.rhazim3atn_x X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 := by
  unfold Ineq.rhazim2atn_x Ineq.rhazim3atn_x; rw [dihatn_swap]

theorem sw_rh3 (X : SX) :
    Ineq.rhazim3atn_x X.x1 X.x3 X.x2 X.x4 X.x6 X.x5 = Ineq.rhazim2atn_x X.x1 X.x2 X.x3 X.x4 X.x5 X.x6 := by
  unfold Ineq.rhazim2atn_x Ineq.rhazim3atn_x; rw [dihatn_swap]

/-! ## The angle increases with the opposite edge -/

/-- **Lemma `CM` (4)**: if `Δ > 0` at `x₄ = c ≤ x₄` and at `x₄`, the angle at `c` is at most the angle at `x₄`. -/
theorem dih_mono {x1 x2 x3 x4 x5 x6 c : ℝ} (hx1 : 0 < x1) (hΔ : 0 < Ineq.delta_x x1 x2 x3 x4 x5 x6)
    (hΔc : 0 < Ineq.delta_x x1 x2 x3 c x5 x6) (hc : c ≤ x4) :
    Ineq.dihatn_x x1 x2 x3 c x5 x6 ≤ Ineq.dihatn_x x1 x2 x3 x4 x5 x6 := by
  rw [dihatn_eq_arccos hx1 hΔ, dihatn_eq_arccos hx1 hΔc]
  apply Real.arccos_le_arccos
  exact div_le_div_of_nonneg_right (delta4_anti hx1.le hc) (Real.sqrt_nonneg _)

/-! ## The darts of the triangles -/

theorem corner_mod {x : ℕ → R3} {k : ℕ} (hw : ConvPoly x k) (s : ℕ) : corner x k (s % k) = corner x k s := by
  have h3 := hw.three
  unfold corner
  rw [hw.mod (s % k), Nat.mod_mod, ← hw.mod s, hw.mod (s % k + 1), hw.mod (s + 1), Nat.add_mod (s % k), Nat.mod_mod,
    ← Nat.add_mod, hw.mod (s % k + (k - 1)), hw.mod (s + (k - 1)), Nat.add_mod (s % k), Nat.mod_mod, ← Nat.add_mod]

/-- The simplex of the dart at the position `t` of a piece. -/
noncomputable def dsx (σ : ℕ → R3) (l : List ℕ) (t : ℕ) : SX :=
  sx (σ (fnode l t)) (σ (fnode l (t + 1))) (σ (fnode l (t + (l.length - 1))))

/-- **The darts of a triangle piece.** -/
theorem triDart (hR : Realizes W a n σ) (hC : Contravening W) {fs : List Face} {j t : ℕ} {P : Face}
    (hP : fs[j]? = some P) (ht : t < P.nodes.length) (hp : PF W n σ P) (hl : P.nodes.length = 3) :
    TriV (fun s => zz σ fs (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) := by
  have hc := hp.conv
  have hp3 : ∀ m, (pp σ P.nodes) (m + 3) = pp σ P.nodes m := fun m => by rw [← hl]; exact pp_add_len σ P.nodes m
  have e2 : fnode P.nodes (t + (P.nodes.length - 1)) = fnode P.nodes (t + 2) := by rw [hl]
  have hX : dsx σ P.nodes t = sx ((pp σ P.nodes) t) ((pp σ P.nodes) (t + 1)) ((pp σ P.nodes) (t + 2)) := by
    unfold dsx; rw [e2]; rfl
  have c0 : corner (pp σ P.nodes) P.nodes.length t = Ineq.dihatn_x (dsx σ P.nodes t).x1 (dsx σ P.nodes t).x2
      (dsx σ P.nodes t).x3 (dsx σ P.nodes t).x4 (dsx σ P.nodes t).x5 (dsx σ P.nodes t).x6 := by
    rw [hc.s9_corner_dih, hl, hX]; rfl
  have c1 : corner (pp σ P.nodes) P.nodes.length ((t + 1) % P.nodes.length) = Ineq.dih2atn_x (dsx σ P.nodes t).x1
      (dsx σ P.nodes t).x2 (dsx σ P.nodes t).x3 (dsx σ P.nodes t).x4 (dsx σ P.nodes t).x5 (dsx σ P.nodes t).x6 := by
    rw [corner_mod hc, hc.s9_corner_dih, hl, hX]
    simp only [show t + 1 + 1 = t + 2 by ring, show t + 1 + (3 - 1) = t + 3 by ring, hp3]
    rw [sx_cyc]; rfl
  have c2 : corner (pp σ P.nodes) P.nodes.length ((t + (P.nodes.length - 1)) % P.nodes.length) = Ineq.dih3atn_x
      (dsx σ P.nodes t).x1 (dsx σ P.nodes t).x2 (dsx σ P.nodes t).x3 (dsx σ P.nodes t).x4 (dsx σ P.nodes t).x5
      (dsx σ P.nodes t).x6 := by
    rw [corner_mod hc, hc.s9_corner_dih, hl, hX]
    simp only [show t + (3 - 1) = t + 2 by ring, show t + 2 + 1 = t + 3 by ring,
      show t + 2 + (3 - 1) = (t + 1) + 3 by ring, hp3]
    rw [sx_cyc, sx_cyc]; rfl
  have nx : ∀ m, ‖pp σ P.nodes m‖ = √(‖pp σ P.nodes m‖ ^ 2) := fun m => (sqrt_norm_sq _).symm
  have hk1 : (t + 1) % P.nodes.length < P.nodes.length := Nat.mod_lt _ (by omega)
  have hk2 : (t + (P.nodes.length - 1)) % P.nodes.length < P.nodes.length := Nat.mod_lt _ (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show zz σ fs (.az j t) = _; rw [zz_az hP ht hp, c0]
  · show zz σ fs (.az j ((t + 1) % P.nodes.length)) = _; rw [zz_az hP hk1 hp, c1]
  · show zz σ fs (.az j ((t + (P.nodes.length - 1)) % P.nodes.length)) = _; rw [zz_az hP hk2 hp, c2]
  · show zz σ fs (.rh j t) = _
    rw [zz_rh hR hC hP ht hp, c0]
    unfold Ineq.rhazimatn_x
    rw [rho_fun_eq, hX]; simp only [sx]; rw [sqrt_norm_sq]; rfl
  · show zz σ fs (.rh j ((t + 1) % P.nodes.length)) = _
    rw [zz_rh hR hC hP hk1 hp, c1, fnode_mod]
    unfold Ineq.rhazim2atn_x Ineq.dih2atn_x
    rw [rho_fun_eq, hX]; simp only [sx]; rw [sqrt_norm_sq]; rfl
  · show zz σ fs (.rh j ((t + (P.nodes.length - 1)) % P.nodes.length)) = _
    rw [zz_rh hR hC hP hk2 hp, c2, fnode_mod, e2]
    unfold Ineq.rhazim3atn_x Ineq.dih3atn_x
    rw [rho_fun_eq, hX]; simp only [sx]; rw [sqrt_norm_sq]; rfl
  · rw [dv_y1 hR hC ht hp, hX]; simp only [sx]; rw [sqrt_norm_sq]; rfl
  · rw [dv_y2 hR hC hp, hX]; simp only [sx]; rw [sqrt_norm_sq]; rfl
  · rw [dv_y3 hR hC hp, e2, hX]; simp only [sx]; rw [sqrt_norm_sq]; rfl
  · rw [dv_y4 hp, hX]; simp only [sx]; rw [sqrt_norm_sq]; unfold D; rw [dist_comm, dist_eq_norm]; rfl
  · rw [dv_y5 ht hp, e2, hX]; simp only [sx]; rw [sqrt_norm_sq, dist_eq_norm]; rfl
  · rw [dv_y6 ht hp, hX]; simp only [sx]; rw [sqrt_norm_sq]; unfold D; rw [dist_comm, dist_eq_norm]; rfl
  · rw [dv_tau hP hp, hl, ConvPoly.tri_tau_eq (hl ▸ hc) (t + 2)]
    rw [show t + 2 + 1 = t + 3 by ring, show t + 2 + 2 = (t + 1) + 3 by ring, hp3, hp3, ← hX]
    rfl
  · rw [dv_sol hP hp, hl]
    have e : ∑ s ∈ Finset.range 3, corner (pp σ P.nodes) 3 s = corner (pp σ P.nodes) 3 t + corner (pp σ P.nodes) 3 ((t + 1) % 3) +
        corner (pp σ P.nodes) 3 ((t + (3 - 1)) % 3) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have hc3 : ConvPoly (pp σ P.nodes) 3 := hl ▸ hc
      rw [corner_mod hc3 (t + 1), corner_mod hc3 (t + (3 - 1))]
      have : t % 3 < 3 := Nat.mod_lt _ (by norm_num)
      rw [← corner_mod hc3 t, ← corner_mod hc3 (t + 1), ← corner_mod hc3 (t + (3 - 1))]
      interval_cases h : t % 3
      · rw [show (t + 1) % 3 = 1 by omega, show (t + (3 - 1)) % 3 = 2 by omega]
      · rw [show (t + 1) % 3 = 2 by omega, show (t + (3 - 1)) % 3 = 0 by omega]; ring
      · rw [show (t + 1) % 3 = 0 by omega, show (t + (3 - 1)) % 3 = 1 by omega]; ring
    rw [e]
    rw [hl] at c0 c1 c2
    rw [c0, c1, c2]
    push_cast; ring

end Kepler.S9

#print axioms Kepler.S9.triDart
