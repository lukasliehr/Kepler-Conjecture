import Kepler.Analytic.Graph.Face

/-!
# Convex spherical polygons (Lemma `girard` of the text)

A *convex polygon* (`ConvPoly x k`): a `k`-periodic sequence `x` (`k ≥ 3`) with `det(x j, x (j+1), x (j+l)) > 0`
for `2 ≤ l ≤ k - 1`. Its cone `wcone x k` (the intersection of the half-spaces `det(x j, x (j+1), ·) ≥ 0`) is the
union of the triangles of the fan from `x 0`, and (**Girard's formula**, `ConvPoly.solid_wcone`) its solid angle
is the sum of the interior angles `azim(x (j+1), x (j+2), x j)` minus `(k - 2) π`.

The proofs are those of `Graph/Face.lean` for facial walks, with the fan facts derived from convexity alone.
-/

namespace Kepler

open Set Classical GGraph MeasureTheory
open scoped Real RealInnerProductSpace

/-- A convex polygon. -/
structure ConvPoly (x : ℕ → R3) (k : ℕ) : Prop where
  three : 3 ≤ k
  per : ∀ n, x (n + k) = x n
  convex : ∀ j l, 2 ≤ l → l + 1 ≤ k → 0 < det3 (x j) (x (j + 1)) (x (j + l))

namespace ConvPoly

variable {x : ℕ → R3} {k : ℕ}

theorem per_mul (hw : ConvPoly x k) (n q : ℕ) : x (n + k * q) = x n := by
  induction q with
  | zero => simp
  | succ q ih => rw [show n + k * (q + 1) = (n + k * q) + k by ring, hw.per, ih]

theorem mod (hw : ConvPoly x k) (n : ℕ) : x n = x (n % k) := by
  conv_lhs => rw [← Nat.mod_add_div n k]
  exact hw.per_mul _ _

theorem mod_succ (hw : ConvPoly x k) (n : ℕ) : x (n % k + 1) = x (n + 1) := by
  rw [hw.mod (n % k + 1), hw.mod (n + 1), Nat.add_mod (n % k), Nat.mod_mod, ← Nat.add_mod]

theorem x_k (hw : ConvPoly x k) : x k = x 0 := by simpa using hw.per 0

theorem x_k1 (hw : ConvPoly x k) : x (k + 1) = x 1 := by
  have := hw.per 1
  rwa [add_comm] at this

theorem det_pos (hw : ConvPoly x k) {i l : ℕ} (hi : i < k) (hl : l < k) (h1 : l ≠ i)
    (h2 : l ≠ i + 1) (h3 : ¬ (i + 1 = k ∧ l = 0)) : 0 < det3 (x i) (x (i + 1)) (x l) := by
  rcases lt_or_gt_of_ne h1 with h | h
  · have := hw.convex i (l + k - i) (by omega) (by omega)
    rwa [show i + (l + k - i) = l + k by omega, hw.per] at this
  · have := hw.convex i (l - i) (by omega) (by omega)
    rwa [show i + (l - i) = l by omega] at this

theorem det_nonneg (hw : ConvPoly x k) (i l : ℕ) : 0 ≤ det3 (x i) (x (i + 1)) (x l) := by
  have hk : 0 < k := by have := hw.three; omega
  rw [hw.mod i, ← hw.mod_succ i, hw.mod l]
  have hi : i % k < k := Nat.mod_lt _ hk
  have hl : l % k < k := Nat.mod_lt _ hk
  rcases lt_trichotomy (l % k) (i % k) with h | h | h
  · rcases (show l % k + k = i % k + 1 ∨ 2 ≤ l % k + k - i % k by omega) with h1 | h1
    · rw [← hw.per (l % k), h1, det3_self23]
    · have := hw.convex (i % k) _ h1 (by omega)
      rw [show i % k + (l % k + k - i % k) = l % k + k by omega, hw.per] at this
      exact this.le
  · rw [h, det3_self13]
  · rcases (show l % k = i % k + 1 ∨ 2 ≤ l % k - i % k by omega) with h1 | h1
    · rw [h1, det3_self23]
    · have := hw.convex (i % k) _ h1 (by omega)
      rw [show i % k + (l % k - i % k) = l % k by omega] at this
      exact this.le

theorem indep_succ (hw : ConvPoly x k) (n : ℕ) : Indep2 (x n) (x (n + 1)) :=
  indep_of_det12 (hw.convex n 2 le_rfl (by have := hw.three; omega)).ne'

theorem corner_det (hw : ConvPoly x k) (n : ℕ) : 0 < det3 (x (n + 1)) (x (n + 2)) (x n) := by
  have h3 := hw.three
  have := hw.convex (n + 1) (k - 1) (by omega) (by omega)
  rwa [show n + 1 + 1 = n + 2 by ring, show n + 1 + (k - 1) = n + k by omega, hw.per] at this

theorem det0 (hw : ConvPoly x k) {j : ℕ} (h1 : 1 ≤ j) (h2 : j + 2 ≤ k) :
    0 < det3 (x 0) (x j) (x (j + 1)) := by
  have := hw.convex j (k - j) (by omega) (by omega)
  rw [show j + (k - j) = k by omega, hw.x_k] at this
  rwa [← det3_cyc]

theorem conv0 (hw : ConvPoly x k) {l : ℕ} (h1 : 2 ≤ l) (h2 : l + 1 ≤ k) : 0 < det3 (x 0) (x 1) (x l) := by
  have := hw.convex 0 l h1 h2
  simpa using this

theorem indep0 (hw : ConvPoly x k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i + 1 ≤ k) : Indep2 (x 0) (x i) := by
  rcases (show i = 1 ∨ 2 ≤ i by omega) with rfl | h
  · exact hw.indep_succ 0
  · exact indep_of_det13 (hw.conv0 h h2).ne'

theorem corner0_azim (hw : ConvPoly x k) :
    0 < azim (x 0) (x 1) (x (k - 1)) ∧ azim (x 0) (x 1) (x (k - 1)) < π :=
  (azim_pos_lt_pi_iff (hw.indep_succ 0) _).2 (hw.conv0 (by have := hw.three; omega) (by have := hw.three; omega))

theorem phi_lt (hw : ConvPoly x k) {j : ℕ} (h1 : 1 ≤ j) (h2 : j + 1 ≤ k) : azim (x 0) (x 1) (x j) < π := by
  rcases (show j = 1 ∨ 2 ≤ j by omega) with rfl | h
  · rw [azim_self (hw.indep_succ 0)]; exact Real.pi_pos
  · exact ((azim_pos_lt_pi_iff (hw.indep_succ 0) _).2 (hw.conv0 h h2)).2

/-- The azimuths of the fan from `x 0` add up. -/
theorem fan_add (hw : ConvPoly x k) {j : ℕ} (h1 : 1 ≤ j) (h2 : j + 2 ≤ k) :
    azim (x 0) (x 1) (x (j + 1)) = azim (x 0) (x 1) (x j) + azim (x 0) (x j) (x (j + 1)) := by
  have hT := hw.det0 h1 h2
  have hi0 := hw.indep0 h1 (by omega)
  have hi1 := hw.indep0 (show 1 ≤ j + 1 by omega) (by omega)
  obtain ⟨g1, g2⟩ := (azim_pos_lt_pi_iff hi0 _).2 hT
  have hφ := hw.phi_lt h1 (by omega)
  have hφ1 := (azim_mem (x 0) (x 1) (x (j + 1))).1
  rcases azim_add (hw.indep_succ 0) hi0 hi1 with e | e
  · exact e.symm
  · linarith

theorem phi_diff (hw : ConvPoly x k) {i l : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ l) (h3 : l + 1 ≤ k) :
    azim (x 0) (x i) (x l) = azim (x 0) (x 1) (x l) - azim (x 0) (x 1) (x i) := by
  revert h3
  induction l, h2 using Nat.le_induction with
  | base => intro h3; rw [azim_self (hw.indep0 h1 h3)]; ring
  | succ l hil ih =>
    intro h3
    have hadd := hw.fan_add (show 1 ≤ l by omega) (by omega)
    have ih' := ih (by omega)
    have hi0 := hw.indep0 h1 (by omega)
    have hl0 := hw.indep0 (show 1 ≤ l by omega) (by omega)
    have hl1 := hw.indep0 (show 1 ≤ l + 1 by omega) h3
    rcases azim_add hi0 hl0 hl1 with e | e
    · linarith
    · have := (azim_mem (x 0) (x i) (x (l + 1))).1
      have := (azim_mem (x 0) (x 1) (x (l + 1))).2
      have := (azim_mem (x 0) (x 1) (x i)).1
      linarith

theorem phi_le (hw : ConvPoly x k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i + 1 ≤ k) :
    azim (x 0) (x 1) (x i) ≤ azim (x 0) (x 1) (x (k - 1)) := by
  have := hw.phi_diff h1 (show i ≤ k - 1 by omega) (by have := hw.three; omega)
  have := (azim_mem (x 0) (x i) (x (k - 1))).1
  linarith

theorem det0_nonneg (hw : ConvPoly x k) {i l : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ l) (h3 : l + 1 ≤ k) :
    0 ≤ det3 (x 0) (x i) (x l) := by
  apply det_nonneg_of_azim (hw.indep0 h1 (by omega)) (hw.indep0 (by omega) h3)
  rw [hw.phi_diff h1 h2 h3]
  have := hw.phi_le (show 1 ≤ l by omega) h3
  have := (azim_mem (x 0) (x 1) (x i)).1
  have := hw.corner0_azim.2
  linarith

/-! ## The cone is the union of the fan -/

theorem tri_sub (hw : ConvPoly x k) {j : ℕ} (h1 : 1 ≤ j) (h2 : j + 2 ≤ k) :
    triCone (x 0) (x j) (x (j + 1)) ⊆ wcone x k := by
  intro p hp i _
  have hTd := hw.det0 h1 h2
  obtain ⟨c1, c2, c3⟩ := hp
  have hcr := cramer (x 0) (x j) (x (j + 1)) p
  have e := congrArg (det3 (x i) (x (i + 1))) hcr
  rw [det3_smul3, det3_lin3_3] at e
  have k0 := hw.det_nonneg i 0
  have kj := hw.det_nonneg i j
  have kj1 := hw.det_nonneg i (j + 1)
  have hsum : det3 (x 0) (x j) (x (j + 1)) * (det3 (x 0) (x j) (x (j + 1)) * det3 (x i) (x (i + 1)) p) =
      (det3 (x 0) (x j) (x (j + 1)) * det3 p (x j) (x (j + 1))) * det3 (x i) (x (i + 1)) (x 0) +
      (det3 (x 0) (x j) (x (j + 1)) * det3 (x 0) p (x (j + 1))) * det3 (x i) (x (i + 1)) (x j) +
      (det3 (x 0) (x j) (x (j + 1)) * det3 (x 0) (x j) p) * det3 (x i) (x (i + 1)) (x (j + 1)) := by
    rw [e]; ring
  have : 0 ≤ det3 (x 0) (x j) (x (j + 1)) * (det3 (x 0) (x j) (x (j + 1)) * det3 (x i) (x (i + 1)) p) := by
    rw [hsum]
    exact add_nonneg (add_nonneg (mul_nonneg c1 k0) (mul_nonneg c2 kj)) (mul_nonneg c3 kj1)
  exact (mul_nonneg_iff_of_pos_left hTd).mp ((mul_nonneg_iff_of_pos_left hTd).mp this)

theorem sub_tri (hw : ConvPoly x k) {p : R3} (hp : p ∈ wcone x k) :
    ∃ j, 1 ≤ j ∧ j + 2 ≤ k ∧ p ∈ triCone (x 0) (x j) (x (j + 1)) := by
  have h3 := hw.three
  have hf : Indep2 (x 0) (x 1) := hw.indep_succ 0
  obtain ⟨a1, a2⟩ := hw.corner0_azim
  have hx0 : x 0 ≠ 0 := hf.ne_zero
  by_cases hip : Indep2 (x 0) p
  · have h0 : 0 ≤ det3 (x 0) (x 1) p := hp 0 (by omega)
    have hL : 0 ≤ det3 (x 0) p (x (k - 1)) := by
      have := hp (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega, hw.x_k] at this
      rw [det3_cyc]
      exact this
    have hl : Indep2 (x 0) (x (k - 1)) := hw.indep0 (by omega) (by omega)
    have hψπ := azim_le_pi hf hip h0
    have hqπ := azim_le_pi hip hl hL
    have hψA : azim (x 0) (x 1) p ≤ azim (x 0) (x 1) (x (k - 1)) := by
      rcases azim_add hf hip hl with e | e
      · linarith [(azim_mem (x 0) p (x (k - 1))).1]
      · linarith
    have hP1 : azim (x 0) (x 1) (x 1) ≤ azim (x 0) (x 1) p := by
      rw [azim_self hf]; exact (azim_mem _ _ _).1
    have hj1 := Nat.le_findGreatest (P := fun i => azim (x 0) (x 1) (x i) ≤ azim (x 0) (x 1) p)
      (show 1 ≤ k - 2 by omega) hP1
    have hjk := Nat.findGreatest_le (P := fun i => azim (x 0) (x 1) (x i) ≤ azim (x 0) (x 1) p) (k - 2)
    have hφj := Nat.findGreatest_spec (P := fun i => azim (x 0) (x 1) (x i) ≤ azim (x 0) (x 1) p)
      (show 1 ≤ k - 2 by omega) hP1
    have hgr : ∀ n, Nat.findGreatest (fun i => azim (x 0) (x 1) (x i) ≤ azim (x 0) (x 1) p) (k - 2) < n →
        n ≤ k - 2 → ¬ azim (x 0) (x 1) (x n) ≤ azim (x 0) (x 1) p := fun n h1 h2 =>
      Nat.findGreatest_is_greatest h1 h2
    generalize Nat.findGreatest (fun i => azim (x 0) (x 1) (x i) ≤ azim (x 0) (x 1) p) (k - 2) = j
      at hj1 hjk hφj hgr
    beta_reduce at hφj
    have hφj1 : azim (x 0) (x 1) p ≤ azim (x 0) (x 1) (x (j + 1)) := by
      rcases (show j + 1 ≤ k - 2 ∨ j = k - 2 by omega) with h | h
      · exact (not_le.mp (hgr (j + 1) (by omega) h)).le
      · rw [h, show k - 2 + 1 = k - 1 by omega]; exact hψA
    refine ⟨j, hj1, by omega, ?_⟩
    have hTd := hw.det0 hj1 (by omega)
    have hij := hw.indep0 hj1 (by omega)
    have hij1 := hw.indep0 (show 1 ≤ j + 1 by omega) (by omega)
    have hφj0 := (azim_mem (x 0) (x 1) (x j)).1
    have hφle := hw.phi_le (show 1 ≤ j + 1 by omega) (by omega)
    have c3 : 0 ≤ det3 (x 0) (x j) p := by
      apply det_nonneg_of_azim hij hip
      rcases azim_add hf hij hip with e | e
      · linarith
      · have := (azim_mem (x 0) (x j) p).2
        linarith
    have c2 : 0 ≤ det3 (x 0) p (x (j + 1)) := by
      apply det_nonneg_of_azim hip hij1
      rcases azim_add hf hip hij1 with e | e
      · linarith [(azim_mem (x 0) (x 1) p).1]
      · have := (azim_mem (x 0) p (x (j + 1))).2
        linarith
    have c1 : 0 ≤ det3 p (x j) (x (j + 1)) := by rw [← det3_cyc]; exact hp j (by omega)
    exact ⟨mul_nonneg hTd.le c1, mul_nonneg hTd.le c2, mul_nonneg hTd.le c3⟩
  · have hpc := smul_of_not_indep hx0 hip
    set c := ⟪x 0, p⟫ / ‖x 0‖ ^ 2
    have hpos : 0 < det3 (x 1) (x 2) (x 0) := hw.corner_det 0
    have hc : 0 ≤ c := by
      have := hp 1 (by omega)
      rw [hpc, det3_smul3] at this
      exact nonneg_of_mul_nonneg_left this hpos
    have hT1 := hw.det0 le_rfl (show 1 + 2 ≤ k by omega)
    refine ⟨1, le_rfl, by omega, ?_⟩
    rw [hpc]
    refine ⟨?_, ?_, ?_⟩
    · rw [det3_smul1]
      exact mul_nonneg hT1.le (mul_nonneg hc hT1.le)
    · rw [det3_smul2, det3_self12, mul_zero, mul_zero]
    · rw [det3_smul3, det3_self13, mul_zero, mul_zero]

theorem wcone_eq (hw : ConvPoly x k) : wcone x k = fanU x (k - 2) := by
  ext p
  rw [mem_fanU]
  constructor
  · intro hp
    obtain ⟨j, h1, h2, h⟩ := hw.sub_tri hp
    exact ⟨j, h1, by omega, h⟩
  · rintro ⟨j, h1, h2, h⟩
    exact hw.tri_sub h1 (by omega) h

/-! ## Girard's formula -/

theorem dihV_tri (hw : ConvPoly x k) {j : ℕ} (h1 : 1 ≤ j) (h2 : j + 2 ≤ k) :
    dihV (x 0) (x j) (x (j + 1)) = azim (x 0) (x j) (x (j + 1)) ∧
    dihV (x j) (x (j + 1)) (x 0) = azim (x j) (x (j + 1)) (x 0) ∧
    dihV (x (j + 1)) (x 0) (x j) = azim (x (j + 1)) (x 0) (x j) := by
  have hT := hw.det0 h1 h2
  have e1 : det3 (x j) (x (j + 1)) (x 0) = det3 (x 0) (x j) (x (j + 1)) := det3_cyc _ _ _
  have e2 : det3 (x (j + 1)) (x 0) (x j) = det3 (x 0) (x j) (x (j + 1)) := by rw [det3_cyc, det3_cyc]
  refine ⟨(azim_eq_dihV (indep_of_det12 hT.ne') hT).symm, ?_, ?_⟩
  · rw [← e1] at hT
    exact (azim_eq_dihV (indep_of_det12 hT.ne') hT).symm
  · rw [← e2] at hT
    exact (azim_eq_dihV (indep_of_det12 hT.ne') hT).symm

theorem solid_fanU (hw : ConvPoly x k) {m : ℕ} (h1 : 1 ≤ m) (h2 : m + 2 ≤ k) :
    solid (fanU x m) = azim (x 0) (x 1) (x (m + 1)) +
      ∑ j ∈ Finset.range m, azim (x (j + 1)) (x (j + 2)) (x j) + azim (x (m + 1)) (x 0) (x m) - m * π := by
  revert h2
  induction m, h1 using Nat.le_induction with
  | base =>
    intro h2
    have hT := hw.det0 le_rfl h2
    obtain ⟨d1, d2, d3⟩ := hw.dihV_tri le_rfl h2
    show solid (∅ ∪ triCone (x 0) (x 1) (x 2)) = _
    rw [empty_union, solid_triCone _ _ _ hT.ne', d1, d2, d3]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_one]
    ring_nf
  | succ m hm ih =>
    intro h2
    have ihm := ih (by omega)
    have hT := hw.det0 (show 1 ≤ m + 1 by omega) h2
    have hadd := hw.fan_add (show 1 ≤ m + 1 by omega) h2
    have hTm := hw.det0 hm (by omega)
    obtain ⟨d1, d2, d3⟩ := hw.dihV_tri (show 1 ≤ m + 1 by omega) h2
    have hnull : volume (fanU x m ∩ triCone (x 0) (x (m + 1)) (x (m + 2))) = 0 := by
      apply measure_mono_null (t := {p | det3 p (x 0) (x (m + 1)) = 0})
      · rintro p ⟨hp1, hp2⟩
        show det3 p (x 0) (x (m + 1)) = 0
        rw [← det3_cyc]
        obtain ⟨j, hj1, hj2, hpj⟩ := mem_fanU.mp hp1
        have hTj := hw.det0 hj1 (by omega)
        apply le_antisymm
        · obtain ⟨c1, c2, c3⟩ := hpj
          have hcr := cramer (x 0) (x j) (x (j + 1)) p
          have e := congrArg (det3 (x 0) (x (m + 1))) hcr
          rw [det3_smul3, det3_lin3_3, det3_self13, mul_zero, zero_add] at e
          have n1 : det3 (x 0) (x (m + 1)) (x j) ≤ 0 := by
            rw [det3_swap23]; linarith [hw.det0_nonneg hj1 (show j ≤ m + 1 by omega) (by omega)]
          have n2 : det3 (x 0) (x (m + 1)) (x (j + 1)) ≤ 0 := by
            rw [det3_swap23]
            linarith [hw.det0_nonneg (show 1 ≤ j + 1 by omega) (show j + 1 ≤ m + 1 by omega) (by omega)]
          have hs : det3 (x 0) (x j) (x (j + 1)) * (det3 (x 0) (x j) (x (j + 1)) * det3 (x 0) (x (m + 1)) p) =
              (det3 (x 0) (x j) (x (j + 1)) * det3 (x 0) p (x (j + 1))) * det3 (x 0) (x (m + 1)) (x j) +
              (det3 (x 0) (x j) (x (j + 1)) * det3 (x 0) (x j) p) * det3 (x 0) (x (m + 1)) (x (j + 1)) := by
            rw [e]; ring
          have : det3 (x 0) (x j) (x (j + 1)) * (det3 (x 0) (x j) (x (j + 1)) * det3 (x 0) (x (m + 1)) p) ≤ 0 := by
            rw [hs]
            exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos c2 n1) (mul_nonpos_of_nonneg_of_nonpos c3 n2)
          by_contra hc
          push Not at hc
          have := mul_pos hTj (mul_pos hTj hc)
          linarith
        · exact nonneg_of_mul_nonneg_right hp2.2.2 hT
      · have hD : det3 (x (m + 2)) (x 0) (x (m + 1)) ≠ 0 := by rw [det3_cyc, det3_cyc]; exact hT.ne'
        exact volume_det_zero _ _ _ hD
    show solid (fanU x m ∪ triCone (x 0) (x (m + 1)) (x (m + 2))) = _
    rw [solid_union (measurableSet_triCone _ _ _) hnull, ihm, solid_triCone _ _ _ hT.ne', d1, d2, d3,
      Finset.sum_range_succ]
    have hcorner : azim (x (m + 1)) (x (m + 2)) (x 0) + azim (x (m + 1)) (x 0) (x m) =
        azim (x (m + 1)) (x (m + 2)) (x m) := by
      have hr := hw.indep_succ (m + 1)
      have hs := (hw.indep_succ m).symm
      have hD1 : 0 < det3 (x (m + 1)) (x (m + 2)) (x 0) := by rw [det3_cyc]; exact hT
      have hD2 : 0 < det3 (x (m + 1)) (x 0) (x m) := by
        rw [det3_cyc (x m) (x (m + 1)) (x 0), det3_cyc]; exact hTm
      have ho := indep_of_det12 hD2.ne'
      obtain ⟨k1, k2⟩ := (azim_pos_lt_pi_iff hr _).2 hD1
      obtain ⟨k3, k4⟩ := (azim_pos_lt_pi_iff ho _).2 hD2
      obtain ⟨k5, k6⟩ := (azim_pos_lt_pi_iff hr _).2 (hw.corner_det m)
      rcases azim_add hr ho hs with e | e
      · exact e
      · linarith
    rw [show m + 1 + 1 = m + 2 by ring] at hadd ⊢
    rw [hadd]
    push_cast
    linarith [hcorner]

/-- **Girard's formula** for a convex polygon. -/
theorem solid_wcone (hw : ConvPoly x k) :
    solid (wcone x k) = ∑ j ∈ Finset.range k, azim (x (j + 1)) (x (j + 2)) (x j) - (k - 2) * π := by
  have h3 := hw.three
  rw [hw.wcone_eq, hw.solid_fanU (by omega) (by omega)]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  rw [show k' + 2 - 2 = k' by omega, show k' + 1 = k' + 2 - 1 by omega, Finset.sum_range_succ,
    Finset.sum_range_succ]
  have e1 : x (k' + 2) = x 0 := hw.x_k
  have e2 : x (k' + 2 + 1) = x 1 := hw.x_k1
  rw [show k' + 1 + 1 = k' + 2 by ring, show k' + 1 + 2 = k' + 2 + 1 by ring, e1, e2,
    show k' + 2 - 1 = k' + 1 by omega]
  push_cast
  ring

/-- A facial walk of an admissible graph is a convex polygon. -/
theorem of_walk {G : GGraph} (hG : G.Adm) (hw : Walk G x k) : ConvPoly x k :=
  ⟨hw.three, hw.per, fun j _ hl1 hl2 => hw.convex hG j hl1 hl2⟩

end ConvPoly

end Kepler

#print axioms Kepler.ConvPoly.solid_wcone
