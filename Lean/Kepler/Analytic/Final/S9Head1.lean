import Kepler.Analytic.Final.S9Z

/-!
# Section 9: the rows of `head.mod` (first part)

For a realized branch `br`, every row of the following kinds holds at the point `zz σ br.faces`:

* (L1): the angle sums at the nodes (`azimSum`, `rhazimSum`), the area and `τ` of the faces (`sol`, `tau`);
* (L2): `azim ≤ rhazim ≤ ρ(2.52) azim` and the bounds with `ρ(2.18)` (`RHA`, `RHB`, `RHBLO`, `RHBHI`), the classes
  of the nodes and edges and the perimeters of the triangles (`yy1`–`yy16`);
* (L3): `main`;
* (L4): the bounds on `τ` of the faces and the pieces (`tauStd`, `tauB5h`, `tauB4h`, `tau5h`).
-/

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

/-! ## Edges of pieces -/

theorem PF.edge {P : Face} (hp : PF W n σ P) (t : ℕ) : 2 ≤ D σ P.nodes t (t + 1) ∧ D σ P.nodes t (t + 1) ≤ 3 := by
  refine ⟨lfan_sep_mod hp.lfan ?_, hp.edge3 t⟩
  have hk := hp.k3
  intro e
  rw [Nat.add_mod] at e
  have h1 : 1 % P.nodes.length = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1] at e
  have h2 : t % P.nodes.length < P.nodes.length := Nat.mod_lt _ (by omega)
  rcases (show t % P.nodes.length + 1 < P.nodes.length ∨ t % P.nodes.length + 1 = P.nodes.length by omega) with
    h3 | h3
  · rw [Nat.mod_eq_of_lt h3] at e; omega
  · rw [h3, Nat.mod_self] at e; omega

theorem fnode_prev (l : List ℕ) (t : ℕ) (hl : 0 < l.length) : fnode l (t + (l.length - 1) + 1) = fnode l t := by
  rw [show t + (l.length - 1) + 1 = t + l.length by omega, fnode_add_len]

theorem PF.edge_prev {P : Face} (hp : PF W n σ P) (t : ℕ) :
    2 ≤ dist (σ (fnode P.nodes (t + (P.nodes.length - 1)))) (σ (fnode P.nodes t)) ∧
      dist (σ (fnode P.nodes (t + (P.nodes.length - 1)))) (σ (fnode P.nodes t)) ≤ 3 := by
  have := hp.edge (t + (P.nodes.length - 1))
  unfold D at this
  rwa [fnode_prev _ _ (by have := hp.k3; omega)] at this

theorem PF.edge_next {P : Face} (hp : PF W n σ P) (t : ℕ) :
    2 ≤ dist (σ (fnode P.nodes (t + 1))) (σ (fnode P.nodes (t + 2))) ∧
      dist (σ (fnode P.nodes (t + 1))) (σ (fnode P.nodes (t + 2))) ≤ 3 :=
  hp.edge (t + 1)

/-! ## Sums over the darts at a node -/

theorem nodeSum_az (hML : MainLocal) (h138 : Ineq.Entry0138) (h088 : Ineq.Entry0088) (h194 : Ineq.Entry0194)
    (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br) (i : ℕ) :
    nodeSum (fun j s => zz σ br.faces (.az j s)) i br.faces 0 = (br.faces.map fun P => angAt σ P.nodes i).sum := by
  suffices key : ∀ (fs : List Face) (j0 : ℕ), (∀ q, br.faces[j0 + q]? = fs[q]?) → (∀ P ∈ fs, P ∈ br.faces) →
      nodeSum (fun j s => zz σ br.faces (.az j s)) i fs j0 = (fs.map fun P => angAt σ P.nodes i).sum from
    key br.faces 0 (fun q => by rw [zero_add]) (fun P hP => hP)
  intro fs
  induction fs with
  | nil => intro _ _ _; rfl
  | cons f fs ih =>
    intro j0 hq hm
    have hf : br.faces[j0]? = some f := by have := hq 0; rwa [add_zero] at this
    have hp := h.pf hML h138 h088 h194 hR hC (hm f List.mem_cons_self)
    rw [nodeSum, List.map_cons, List.sum_cons, ih (j0 + 1) (fun q => by rw [add_assoc, add_comm 1 q]; exact hq (q + 1))
      (fun P hP => hm P (List.mem_cons_of_mem _ hP))]
    congr 1
    unfold angAt
    apply Finset.sum_congr rfl
    intro s hs
    rw [zz_az hf (Finset.mem_range.mp hs) hp]

theorem nodeSum_rh (hML : MainLocal) (h138 : Ineq.Entry0138) (h088 : Ineq.Entry0088) (h194 : Ineq.Entry0194)
    (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br) (i : ℕ) :
    nodeSum (fun j s => zz σ br.faces (.rh j s)) i br.faces 0 =
      rho ‖σ i‖ * (br.faces.map fun P => angAt σ P.nodes i).sum := by
  suffices key : ∀ (fs : List Face) (j0 : ℕ), (∀ q, br.faces[j0 + q]? = fs[q]?) → (∀ P ∈ fs, P ∈ br.faces) →
      nodeSum (fun j s => zz σ br.faces (.rh j s)) i fs j0 = rho ‖σ i‖ * (fs.map fun P => angAt σ P.nodes i).sum from
    key br.faces 0 (fun q => by rw [zero_add]) (fun P hP => hP)
  intro fs
  induction fs with
  | nil => intro _ _ _; simp [nodeSum]
  | cons f fs ih =>
    intro j0 hq hm
    have hf : br.faces[j0]? = some f := by have := hq 0; rwa [add_zero] at this
    have hp := h.pf hML h138 h088 h194 hR hC (hm f List.mem_cons_self)
    rw [nodeSum, List.map_cons, List.sum_cons, ih (j0 + 1) (fun q => by rw [add_assoc, add_comm 1 q]; exact hq (q + 1))
      (fun P hP => hm P (List.mem_cons_of_mem _ hP)), mul_add]
    congr 1
    unfold angAt
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    have hs' := Finset.mem_range.mp hs
    rw [zz_rh hR hC hf hs' hp]
    split_ifs with he
    · rw [fnode_lt hs', he]
    · ring

theorem nodeTerms_ne {mk : ℕ → ℕ → Var} {c i : ℕ} {fs : List Face} {j0 : ℕ}
    (h : nonempty (nodeTerms mk c i fs j0) = true) : ∃ P ∈ fs, i ∈ P.nodes := by
  rw [nonempty_iff] at h
  by_contra hc
  push Not at hc
  apply h
  clear h
  induction fs generalizing j0 with
  | nil => rfl
  | cons f fs ih =>
    show posTerms (mk j0) c i f.nodes 0 (nodeTerms mk c i fs (Nat.add j0 1)) = []
    have hf : i ∉ f.nodes := hc f List.mem_cons_self
    have : ∀ (l : List ℕ) (t : ℕ) (acc : List (Var × ℕ)), i ∉ l → posTerms (mk j0) c i l t acc = acc := by
      intro l
      induction l with
      | nil => intro _ _ _; rfl
      | cons x l ihl =>
        intro t acc hx
        show sel (Nat.beq x i) _ (posTerms (mk j0) c i l (Nat.add t 1) acc) = acc
        rw [sel_eq, nbeq_eq, if_neg (by simp only [decide_eq_true_eq]; intro e; exact hx (e ▸ List.mem_cons_self))]
        exact ihl _ _ (fun hm => hx (List.mem_cons_of_mem _ hm))
    rw [this _ _ _ hf]
    exact ih (fun P hP => hc P (List.mem_cons_of_mem _ hP))

/-! ## The rows -/

section Rows

variable (hML : MainLocal) (h138 : Ineq.Entry0138) (h088 : Ineq.Entry0088) (h194 : Ineq.Entry0194)
  (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br)
include hML h138 h088 h194 hR hC h

theorem angle_br {i : ℕ} (hi : i < n) : (br.faces.map fun P => angAt σ P.nodes i).sum = 2 * π := by
  rw [h.angSum hML h138 h088 h194 hR hC i, angle_total hR hC hi]

theorem row_azimSum {x b : ℕ} {r : Row} (hlo : headRow .azimSumLo br x b = some r ∨ headRow .azimSumHi br x b = some r) :
    r.holds (zz σ br.faces) := by
  have hc := cD_pos
  have k1 := k_c2PiL
  have k2 := k_c2PiU
  rcases hlo with hr | hr
  · obtain ⟨hc', rfl⟩ := rowIf_some hr
    rw [band_eq, Bool.and_eq_true] at hc'
    obtain ⟨P, hP, hx⟩ := nodeTerms_ne hc'.2
    have hxn := h.node_lt hR hC hP hx
    unfold Row.holds
    simp only [evalT_nil, sub_zero, Nat.cast_zero]
    rw [evalT_nodeTerms, nodeSum_az hML h138 h088 h194 hR hC h, angle_br hML h138 h088 h194 hR hC h hxn]
    linarith
  · obtain ⟨hc', rfl⟩ := rowIf_some hr
    rw [band_eq, Bool.and_eq_true] at hc'
    obtain ⟨P, hP, hx⟩ := nodeTerms_ne hc'.2
    have hxn := h.node_lt hR hC hP hx
    unfold Row.holds
    simp only [evalT_nil, zero_sub, Nat.cast_zero]
    rw [evalT_nodeTerms, nodeSum_az hML h138 h088 h194 hR hC h, angle_br hML h138 h088 h194 hR hC h hxn]
    linarith

theorem row_rhazimSum {x b : ℕ} {r : Row}
    (hlo : headRow .rhazimSumLo br x b = some r ∨ headRow .rhazimSumHi br x b = some r) :
    r.holds (zz σ br.faces) := by
  have hc := cD_pos
  rcases hlo with hr | hr
  · obtain ⟨hc', rfl⟩ := rowIf_some hr
    rw [band_eq, Bool.and_eq_true] at hc'
    obtain ⟨P, hP, hx⟩ := nodeTerms_ne hc'.2
    have hxn := h.node_lt hR hC hP hx
    have hn1 := RealizesF.norm_ge hR hC hxn
    have hn2 := RealizesF.norm_le hR hC hxn
    unfold Row.holds
    simp only [evalT_cons, evalT_nil, add_zero]
    rw [evalT_nodeTerms, nodeSum_rh hML h138 h088 h194 hR hC h, angle_br hML h138 h088 h194 hR hC h hxn,
      zz_yn hn1 hn2, rho_eq]
    have e : (1 + Ineq.sol0 / π * ((‖σ x‖ - 2) / 0.52)) * (2 * π) = 2 * π + 2 * Ineq.sol0 * ((‖σ x‖ - 2) / 0.52) := by
      field_simp
    have := k_rhzLo hn1
    rw [e]
    nlinarith
  · obtain ⟨hc', rfl⟩ := rowIf_some hr
    rw [band_eq, Bool.and_eq_true] at hc'
    obtain ⟨P, hP, hx⟩ := nodeTerms_ne hc'.2
    have hxn := h.node_lt hR hC hP hx
    have hn1 := RealizesF.norm_ge hR hC hxn
    have hn2 := RealizesF.norm_le hR hC hxn
    unfold Row.holds
    simp only [evalT_cons, evalT_nil, add_zero]
    rw [evalT_nodeTerms, nodeSum_rh hML h138 h088 h194 hR hC h, angle_br hML h138 h088 h194 hR hC h hxn,
      zz_yn hn1 hn2, rho_eq]
    have e : (1 + Ineq.sol0 / π * ((‖σ x‖ - 2) / 0.52)) * (2 * π) = 2 * π + 2 * Ineq.sol0 * ((‖σ x‖ - 2) / 0.52) := by
      field_simp
    have := k_rhzHi hn1
    rw [e]
    nlinarith

end Rows

end Kepler.S9
