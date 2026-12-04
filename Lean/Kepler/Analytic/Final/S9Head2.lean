import Kepler.Analytic.Final.S9Head1

/-!
# Section 9: the rows of `head.mod` (second part)

The values of the quantities of a dart at the point `zz` (`dv_*`), and the rows of the faces (`sol`, `tau`,
`tauStd`, `tauB5h`, `tauB4h`, `tau5h`), of the darts (`RHA`, `RHB`, `RHBLO`, `RHBHI`, `yy1`, `yy2`, `yy8`–`yy16`), of
the nodes (`yy3`–`yy7`) and `main`.
-/

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

/-! ## The quantities of a dart -/

section Dart

variable {fs : List Face} {j t : ℕ} {P : Face}

theorem dv_y1 (hR : Realizes W a n σ) (hC : Contravening W) (ht : t < P.nodes.length) (hp : PF W n σ P) :
    zz σ fs (Sym.y1.var (dartOf j t P P.nodes.length)) = ‖σ (fnode P.nodes t)‖ := by
  show zz σ fs (.yn (dartOf j t P P.nodes.length).i) = _
  rw [dartOf_i j t P ht]; exact zz_yn (hp.norm hR hC t).1 (hp.norm hR hC t).2

theorem dv_y2 (hR : Realizes W a n σ) (hC : Contravening W) (hp : PF W n σ P) :
    zz σ fs (Sym.y2.var (dartOf j t P P.nodes.length)) = ‖σ (fnode P.nodes (t + 1))‖ := by
  show zz σ fs (.yn (dartOf j t P P.nodes.length).i2) = _
  rw [dartOf_i2]; exact zz_yn (hp.norm hR hC _).1 (hp.norm hR hC _).2

theorem dv_y3 (hR : Realizes W a n σ) (hC : Contravening W) (hp : PF W n σ P) :
    zz σ fs (Sym.y3.var (dartOf j t P P.nodes.length)) =
    ‖σ (fnode P.nodes (t + (P.nodes.length - 1)))‖ := by
  show zz σ fs (.yn (dartOf j t P P.nodes.length).i3) = _
  rw [dartOf_i3]; exact zz_yn (hp.norm hR hC _).1 (hp.norm hR hC _).2

theorem dv_y4 (hp : PF W n σ P) :
    zz σ fs (Sym.y4.var (dartOf j t P P.nodes.length)) = D σ P.nodes (t + 1) (t + 2) := by
  show zz σ fs (yE (dartOf j t P P.nodes.length).i2 (dartOf j t P P.nodes.length).i4) = _
  rw [dartOf_i2, dartOf_i4]; exact zz_yE (hp.edge (t + 1)).1 (hp.edge (t + 1)).2

theorem dv_y5 (ht : t < P.nodes.length) (hp : PF W n σ P) :
    zz σ fs (Sym.y5.var (dartOf j t P P.nodes.length)) =
    dist (σ (fnode P.nodes (t + (P.nodes.length - 1)))) (σ (fnode P.nodes t)) := by
  show zz σ fs (yE (dartOf j t P P.nodes.length).i3 (dartOf j t P P.nodes.length).i) = _
  rw [dartOf_i3, dartOf_i j t P ht]; exact zz_yE (hp.edge_prev t).1 (hp.edge_prev t).2

theorem dv_y6 (ht : t < P.nodes.length) (hp : PF W n σ P) :
    zz σ fs (Sym.y6.var (dartOf j t P P.nodes.length)) = D σ P.nodes t (t + 1) := by
  show zz σ fs (yE (dartOf j t P P.nodes.length).i (dartOf j t P P.nodes.length).i2) = _
  rw [dartOf_i j t P ht, dartOf_i2]; exact zz_yE (hp.edge t).1 (hp.edge t).2

theorem dv_azim (hP : fs[j]? = some P) (ht : t < P.nodes.length) (hp : PF W n σ P) :
    zz σ fs (Sym.azim.var (dartOf j t P P.nodes.length)) = corner (pp σ P.nodes) P.nodes.length t :=
  zz_az hP ht hp

theorem dv_rhazim (hR : Realizes W a n σ) (hC : Contravening W) (hP : fs[j]? = some P) (ht : t < P.nodes.length)
    (hp : PF W n σ P) : zz σ fs (Sym.rhazim.var (dartOf j t P P.nodes.length)) =
    rho ‖σ (fnode P.nodes t)‖ * corner (pp σ P.nodes) P.nodes.length t :=
  zz_rh hR hC hP ht hp

theorem dv_tau (hP : fs[j]? = some P) (hp : PF W n σ P) :
    zz σ fs (Sym.tau.var (dartOf j t P P.nodes.length)) = tauP (pp σ P.nodes) P.nodes.length :=
  zz_tau hP hp

theorem dv_sol (hP : fs[j]? = some P) (hp : PF W n σ P) :
    zz σ fs (Sym.sol.var (dartOf j t P P.nodes.length)) =
    ∑ s ∈ Finset.range P.nodes.length, corner (pp σ P.nodes) P.nodes.length s - (P.nodes.length - 2) * π :=
  zz_sol hP hp

end Dart

theorem perim_cyc (σ : ℕ → R3) {l : List ℕ} (hl : l.length = 3) (t : ℕ) :
    D σ l t (t + 1) + D σ l (t + 1) (t + 2) + D σ l (t + 2) (t + 3) = perim σ l := by
  unfold perim
  rw [← D_mod σ l t (t + 1), ← D_mod σ l (t + 1) (t + 2), ← D_mod σ l (t + 2) (t + 3), hl]
  have : t % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases h : t % 3
  · rw [show (t + 1) % 3 = 1 by omega, show (t + 2) % 3 = 2 by omega, show (t + 3) % 3 = 0 by omega]
  · rw [show (t + 1) % 3 = 2 by omega, show (t + 2) % 3 = 0 by omega, show (t + 3) % 3 = 1 by omega]; ring
  · rw [show (t + 1) % 3 = 0 by omega, show (t + 2) % 3 = 1 by omega, show (t + 3) % 3 = 2 by omega]; ring

theorem fnode_k3 {l : List ℕ} (hl : l.length = 3) (t : ℕ) : fnode l (t + (l.length - 1)) = fnode l (t + 2) := by
  rw [hl]

/-! ## The rows -/

theorem cast_k2 {k : ℕ} (hk : 3 ≤ k) (c : ℕ) : ((Nat.mul (Nat.sub k 2) c : ℕ) : ℝ) = ((k : ℝ) - 2) * c := by
  rw [nmul, nsub, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring

section Rows

variable (hML : MainLocal) (h138 : Ineq.Entry0138) (h088 : Ineq.Entry0088) (h194 : Ineq.Entry0194)
  (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br)
include hML h138 h088 h194 hR hC h

theorem row_face {h' : Head} {x b : ℕ} {r : Row}
    (hh : h' = .solLo ∨ h' = .solHi ∨ h' = .tauLo ∨ h' = .tauHi) (hr : headRow h' br x b = some r) :
    r.holds (zz σ br.faces) := by
  have hc := cD_pos
  rcases hh with rfl | rfl | rfl | rfl <;>
  · obtain ⟨-, P, hP, hrow⟩ := faceRow_some hr
    have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
    have hk := hp.k3
    simp only [Option.some.injEq] at hrow
    subst hrow
    unfold Row.holds
    simp only [evalT_cons, evalT_nil, add_zero, evalT_faceTerms, zero_add, Nat.cast_zero, cast_k2 hk]
    have hsum : ∀ g : ℕ → ℝ, ∑ s ∈ Finset.range P.nodes.length, (cD : ℝ) * g s =
        (cD : ℝ) * ∑ s ∈ Finset.range P.nodes.length, g s := fun g => by rw [Finset.mul_sum]
    first
    | (rw [Finset.sum_congr rfl (fun s hs => by rw [zz_az hP (Finset.mem_range.mp hs) hp]), hsum, zz_sol hP hp])
    | (rw [Finset.sum_congr rfl (fun s hs => by rw [zz_rh hR hC hP (Finset.mem_range.mp hs) hp]), hsum, zz_tau hP hp,
        hp.conv.s9_tauP_corner])
    have hk2 : (0 : ℝ) ≤ (P.nodes.length : ℝ) - 2 := by
      have : (3 : ℝ) ≤ P.nodes.length := by exact_mod_cast hk
      linarith
    try simp only [pp]
    first
    | (have := mul_le_mul_of_nonneg_left k_cPiU hk2; have := mul_le_mul_of_nonneg_left k_cPiL hk2; nlinarith)
    | (have := mul_le_mul_of_nonneg_left k_cPiSolU hk2; have := mul_le_mul_of_nonneg_left k_cPiSolL hk2; nlinarith)

end Rows

end Kepler.S9
