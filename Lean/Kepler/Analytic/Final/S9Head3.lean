import Kepler.Analytic.Final.S9Head2

/-!
# Section 9: the rows of `head.mod` (third part)

`RHA`, `RHB`, `RHBLO`, `RHBHI`, `yy1`–`yy16`, `tauStd`, `tauB5h`, `tauB4h`, `tau5h`, `main`.
-/

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

theorem isFF_iff (k : FKind) : k.isFF = true ↔ k = .ff := by cases k <;> simp [FKind.isFF]
theorem isSF_iff (k : FKind) : k.isSF = true ↔ k = .sf := by cases k <;> simp [FKind.isSF]
theorem isAF_iff (k : FKind) : k.isAF = true ↔ k = .af := by cases k <;> simp [FKind.isAF]
theorem isApex4_iff (k : FKind) : k.isApex4 = true ↔ k = .apex4 := by cases k <;> simp [FKind.isApex4]
theorem isApex5_iff (k : FKind) : k.isApex5 = true ↔ k = .apex5 := by cases k <;> simp [FKind.isApex5]
theorem isFlatFree_iff (k : FKind) : k.isFlatFree = true ↔ k = .flatFree := by
  cases k <;> simp [FKind.isFlatFree]
theorem isDiag3_iff (k : FKind) : k.isDiag3 = true ↔ k = .diag3 := by cases k <;> simp [FKind.isDiag3]

theorem apexOf_iff (d : Dart) (kd : Bool) (t : ℕ) : apexOf d kd t = true ↔ kd = true ∧ d.t = t := by
  unfold apexOf; rw [band_eq, Bool.and_eq_true, nbeq]

theorem D_succ_mod3 (σ : ℕ → R3) {l : List ℕ} (hl : l.length = 3) (i : ℕ) : D σ l (i + 3) (i + 4) = D σ l i (i + 1) := by
  have e1 : fnode l (i + 3) = fnode l i := by rw [show i + 3 = i + l.length by rw [hl], fnode_add_len]
  have e2 : fnode l (i + 4) = fnode l (i + 1) := by
    rw [show i + 4 = (i + 1) + l.length by rw [hl], fnode_add_len]
  unfold D; rw [e1, e2]

theorem dj (j t : ℕ) (P : Face) (k : ℕ) : (dartOf j t P k).j = j := rfl
theorem dt (j t : ℕ) (P : Face) (k : ℕ) : (dartOf j t P k).t = t := rfl
theorem dkind (j t : ℕ) (P : Face) (k : ℕ) : (dartOf j t P k).kind = P.kind := rfl
theorem dk (j t : ℕ) (P : Face) (k : ℕ) : (dartOf j t P k).k = k := rfl
theorem dbig (j t : ℕ) (P : Face) (k : ℕ) : (dartOf j t P k).big = P.big := rfl
theorem dsmall (j t : ℕ) (P : Face) (k : ℕ) : (dartOf j t P k).small = P.small := rfl

section Rows

variable (hML : MainLocal) (h138 : Ineq.Entry0138) (h088 : Ineq.Entry0088) (h194 : Ineq.Entry0194)
  (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br)
include hML h138 h088 h194 hR hC h

theorem row_RHA {x b : ℕ} {r : Row} (hr : headRow .RHA br x b = some r) : r.holds (zz σ br.faces) := by
  have hc := cD_pos
  obtain ⟨P, hP, ht, -, rfl⟩ := dartRow_some hr
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  have hcor := hp.corner_pos b
  have hr1 := rho_ge (hp.norm hR hC b).1
  unfold Row.holds
  simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, sub_zero, dj, dt]
  rw [zz_rh hR hC hP ht hp, zz_az hP ht hp]
  have := mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hr1)) hcor.1.le
  nlinarith

theorem row_RHB {x b : ℕ} {r : Row} (hr : headRow .RHB br x b = some r) : r.holds (zz σ br.faces) := by
  have hc := cD_pos
  obtain ⟨P, hP, ht, -, rfl⟩ := dartRow_some hr
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  have hcor := hp.corner_pos b
  have hr2 := rho_le (hp.norm hR hC b).2
  have k := k_cRhb
  unfold Row.holds
  simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, sub_zero, dj, dt]
  rw [zz_rh hR hC hP ht hp, zz_az hP ht hp]
  have : (cD : ℝ) * rho ‖σ (fnode P.nodes b)‖ ≤ cRhb := by nlinarith
  nlinarith

theorem row_RHBLO {x b : ℕ} {r : Row} (hr : headRow .RHBLO br x b = some r) : r.holds (zz σ br.faces) := by
  have hc := cD_pos
  obtain ⟨P, hP, ht, hcd, rfl⟩ := dartRow_some hr
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  have hcor := hp.corner_pos b
  rw [dartOf_i x b P ht] at hcd
  have hlo := (h.lo _ hcd).2
  have hr1 := c1_lo
  have k := k_cRhoU
  unfold Row.holds
  simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, sub_zero, dj, dt]
  rw [zz_rh hR hC hP ht hp, zz_az hP ht hp, rho_eq]
  have e : Ineq.sol0 / π * ((‖σ (fnode P.nodes b)‖ - 2) / 0.52) ≤ Ineq.sol0 / π * (18 / 52) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith); rw [div_le_iff₀ (by norm_num)]; linarith
  have : (cD : ℝ) * (1 + Ineq.sol0 / π * ((‖σ (fnode P.nodes b)‖ - 2) / 0.52)) ≤ cRhoU := by nlinarith
  nlinarith

theorem row_RHBHI {x b : ℕ} {r : Row} (hr : headRow .RHBHI br x b = some r) : r.holds (zz σ br.faces) := by
  have hc := cD_pos
  obtain ⟨P, hP, ht, hcd, rfl⟩ := dartRow_some hr
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  have hcor := hp.corner_pos b
  rw [dartOf_i x b P ht] at hcd
  have hhi := (h.hi _ hcd).2
  have hr1 := c1_lo
  have k := k_cRhoL
  unfold Row.holds
  simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, sub_zero, dj, dt]
  rw [zz_rh hR hC hP ht hp, zz_az hP ht hp, rho_eq]
  have e : Ineq.sol0 / π * (18 / 52) ≤ Ineq.sol0 / π * ((‖σ (fnode P.nodes b)‖ - 2) / 0.52) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith); rw [le_div_iff₀ (by norm_num)]; linarith
  have : (cRhoL : ℝ) ≤ cD * (1 + Ineq.sol0 / π * ((‖σ (fnode P.nodes b)‖ - 2) / 0.52)) := by nlinarith
  nlinarith

end Rows

end Kepler.S9
