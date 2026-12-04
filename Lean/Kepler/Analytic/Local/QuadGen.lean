import Kepler.Analytic.Local.QuadDeform

/-!
# Quadrilateral systems with arbitrary edge bounds (Section 7: the sets `𝔹_s` for `k = 4`)

`QG lo hi dl`: the `4`-periodic configurations with norms in `[2, 2h₀]`, the edges `lo n ≤ |v n - v (n+1)| ≤ hi n`,
the diagonals `≥ dl` and `det(v n, v (n+1), v (n+2)) ≥ 0` (the closed conditions of the limits of strictly convex
quadrilaterals). `QK` of `4I2` is `QG 2 2h₀ 3`; the system `4M6` is `QG lo6 hi6 3.01` (`Local/QuadM6.lean`).

* `qg_isCompact`, `qg_exists_min`: compactness and the existence of a minimizer of `τ` (`tauD`), if the edges are in
  `[2, 4)`.
* `qg_shift`: the cyclic shifts (with the shifted bounds).
* **`qg_move`**: moving the vertex `v 1` of a strictly convex configuration along a curve `u` with `|u s| = |v 1|`:
  for `s` near `0` (in any filter below `𝓝 0`), as long as the two edges at `v 1` satisfy their bounds, the new
  configuration is in `QG`, strictly convex, and `τ` changes by the change of `τ_tri` of the triangle `v 1, v 0, v 2`.
* `qg_unshift`: undoing a shift (for periodic bounds).
-/

namespace Kepler

open Set Filter Topology
open scoped Real RealInnerProductSpace

/-- **The configurations of a quadrilateral system** with the edge bounds `lo n`, `hi n` and the diagonals `≥ dl`. -/
def QG (lo hi : ℕ → ℝ) (dl : ℝ) : Set (ℕ → R3) :=
  {v | (∀ n, v (n + 4) = v n) ∧ (∀ n, 2 ≤ ‖v n‖ ∧ ‖v n‖ ≤ 2 * h0) ∧
    (∀ n, lo n ≤ dist (v n) (v (n + 1)) ∧ dist (v n) (v (n + 1)) ≤ hi n) ∧
    (∀ n, dl ≤ dist (v n) (v (n + 2))) ∧ (∀ n, 0 ≤ det3 (v n) (v (n + 1)) (v (n + 2)))}

section QG

variable {lo hi : ℕ → ℝ} {dl : ℝ}

theorem qg_isClosed : IsClosed (QG lo hi dl) := by
  have e : QG lo hi dl = ((((⋂ n, {v : ℕ → R3 | v (n + 4) = v n}) ∩
      (⋂ n, {v : ℕ → R3 | 2 ≤ ‖v n‖ ∧ ‖v n‖ ≤ 2 * h0})) ∩
      (⋂ n, {v : ℕ → R3 | lo n ≤ dist (v n) (v (n + 1)) ∧ dist (v n) (v (n + 1)) ≤ hi n})) ∩
      (⋂ n, {v : ℕ → R3 | dl ≤ dist (v n) (v (n + 2))})) ∩
      (⋂ n, {v : ℕ → R3 | 0 ≤ det3 (v n) (v (n + 1)) (v (n + 2))}) := by
    ext v
    simp only [QG, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    tauto
  have hdc : Continuous (fun p : R3 × R3 × R3 => det3 p.1 p.2.1 p.2.2) := by
    unfold det3
    fun_prop
  rw [e]
  refine (((IsClosed.inter ?_ ?_).inter ?_).inter ?_).inter ?_
  · exact isClosed_iInter fun n => isClosed_eq (continuous_apply _) (continuous_apply _)
  · exact isClosed_iInter fun n => (isClosed_le continuous_const (continuous_norm.comp (continuous_apply n))).inter
      (isClosed_le (continuous_norm.comp (continuous_apply n)) continuous_const)
  · exact isClosed_iInter fun n =>
      (isClosed_le continuous_const ((continuous_apply n).dist (continuous_apply (n + 1)))).inter
      (isClosed_le ((continuous_apply n).dist (continuous_apply (n + 1))) continuous_const)
  · exact isClosed_iInter fun n => isClosed_le continuous_const ((continuous_apply n).dist (continuous_apply (n + 2)))
  · refine isClosed_iInter fun n => isClosed_le continuous_const ?_
    exact hdc.comp (f := fun w : ℕ → R3 => (w n, w (n + 1), w (n + 2)))
      ((continuous_apply n).prodMk ((continuous_apply (n + 1)).prodMk (continuous_apply (n + 2))))

theorem qg_isCompact : IsCompact (QG lo hi dl) := by
  have hK : IsCompact (Set.pi univ fun _ : ℕ => Metric.closedBall (0 : R3) (2 * h0)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  apply hK.of_isClosed_subset qg_isClosed
  intro v hv i _
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact (hv.2.1 i).2

/-- **`τ` (`tauD`) attains its minimum on `QG`** if the edges lie in `[2, 4)`. -/
theorem qg_exists_min (hlo : ∀ n, 2 ≤ lo n) (hhi : ∀ n, hi n < 4) (hne : (QG lo hi dl).Nonempty) :
    ∃ v ∈ QG lo hi dl, ∀ w ∈ QG lo hi dl, tauD v 4 ≤ tauD w 4 := by
  have hind : ∀ v ∈ QG lo hi dl, ∀ j, Indep2 (v j) (v (j + 1)) := by
    intro v hv j
    obtain ⟨n1, n2⟩ := hv.2.1 j
    obtain ⟨m1, m2⟩ := hv.2.1 (j + 1)
    obtain ⟨d1, d2⟩ := hv.2.2.1 j
    exact SCS.indep_of_dist n1 n2 m1 m2 (le_trans (hlo j) d1) (lt_of_le_of_lt d2 (hhi j))
  have hcont : ContinuousOn (fun w => tauD w 4) (QG lo hi dl) := by
    intro v hv
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_tauD fun i _ => ⟨hind v hv (i + 1), (hind v hv i).symm⟩
  obtain ⟨v, hv, hmin⟩ := qg_isCompact.exists_isMinOn hne hcont
  exact ⟨v, hv, fun w hw => hmin hw⟩

/-- The cyclic shifts. -/
theorem qg_shift {v : ℕ → R3} (hv : v ∈ QG lo hi dl) (m : ℕ) :
    (fun n => v (n + m)) ∈ QG (fun n => lo (n + m)) (fun n => hi (n + m)) dl := by
  obtain ⟨hp, hn, he, hd, hdet⟩ := hv
  refine ⟨fun n => ?_, fun n => hn _, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · show v (n + 4 + m) = v (n + m)
    rw [show n + 4 + m = n + m + 4 by ring, hp]
  · show lo (n + m) ≤ dist (v (n + m)) (v (n + 1 + m)) ∧ dist (v (n + m)) (v (n + 1 + m)) ≤ hi (n + m)
    rw [show n + 1 + m = n + m + 1 by ring]
    exact he _
  · show dl ≤ dist (v (n + m)) (v (n + 2 + m))
    rw [show n + 2 + m = n + m + 2 by ring]
    exact hd _
  · show 0 ≤ det3 (v (n + m)) (v (n + 1 + m)) (v (n + 2 + m))
    rw [show n + 1 + m = n + m + 1 by ring, show n + 2 + m = n + m + 2 by ring]
    exact hdet _

/-- Undoing the shift by `m ≤ 4` (for periodic bounds). -/
theorem qg_unshift (hlo : ∀ n, lo (n + 4) = lo n) (hhi : ∀ n, hi (n + 4) = hi n) {m : ℕ} (hm : m ≤ 4)
    {w : ℕ → R3} (hw : w ∈ QG (fun n => lo (n + m)) (fun n => hi (n + m)) dl) :
    (fun n => w (n + (4 - m))) ∈ QG lo hi dl := by
  have h := qg_shift hw (4 - m)
  have el : (fun n => lo (n + (4 - m) + m)) = lo := funext fun n => by rw [show n + (4 - m) + m = n + 4 by omega, hlo]
  have eh : (fun n => hi (n + (4 - m) + m)) = hi := funext fun n => by rw [show n + (4 - m) + m = n + 4 by omega, hhi]
  rwa [el, eh] at h

/-- A periodic sequence is in `QG` (with periodic bounds) if the conditions hold at `0, 1, 2, 3`. -/
theorem qg_mem_of (hlo : ∀ n, lo (n + 4) = lo n) (hhi : ∀ n, hi (n + 4) = hi n) {w : ℕ → R3}
    (hp : ∀ n, w (n + 4) = w n)
    (c : ∀ n < 4, (2 ≤ ‖w n‖ ∧ ‖w n‖ ≤ 2 * h0) ∧
      (lo n ≤ dist (w n) (w (n + 1)) ∧ dist (w n) (w (n + 1)) ≤ hi n) ∧
      dl ≤ dist (w n) (w (n + 2)) ∧ 0 ≤ det3 (w n) (w (n + 1)) (w (n + 2))) : w ∈ QG lo hi dl := by
  have hq : ∀ (f : ℕ → R3), (∀ n, f (n + 4) = f n) → ∀ m q, f (m + 4 * q) = f m := by
    intro f hf m q
    induction q with
    | zero => simp
    | succ q ih => rw [show m + 4 * (q + 1) = (m + 4 * q) + 4 by ring, hf, ih]
  have hqr : ∀ (f : ℕ → ℝ), (∀ n, f (n + 4) = f n) → ∀ m q, f (m + 4 * q) = f m := by
    intro f hf m q
    induction q with
    | zero => simp
    | succ q ih => rw [show m + 4 * (q + 1) = (m + 4 * q) + 4 by ring, hf, ih]
  have hm : ∀ n j, w (n + j) = w (n % 4 + j) := by
    intro n j
    rw [← hq w hp (n % 4 + j) (n / 4)]
    congr 1
    omega
  have hm0 : ∀ n, w n = w (n % 4) := fun n => by simpa using hm n 0
  have hl : ∀ n, lo n = lo (n % 4) := by
    intro n
    rw [← hqr lo hlo (n % 4) (n / 4)]
    congr 1
    omega
  have hh : ∀ n, hi n = hi (n % 4) := by
    intro n
    rw [← hqr hi hhi (n % 4) (n / 4)]
    congr 1
    omega
  have h4 : ∀ n, n % 4 < 4 := fun n => Nat.mod_lt _ (by norm_num)
  refine ⟨hp, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · rw [hm0 n]
    exact (c _ (h4 n)).1
  · rw [hm0 n, hm n 1, hl n, hh n]
    exact (c _ (h4 n)).2.1
  · rw [hm0 n, hm n 2]
    exact (c _ (h4 n)).2.2.1
  · rw [hm0 n, hm n 1, hm n 2]
    exact (c _ (h4 n)).2.2.2

end QG

/-- A periodic sequence with positive determinants `det(v n, v (n+1), v (n+2))` is a convex quadrilateral. -/
theorem q4_conv_of_pos {v : ℕ → R3} (hp : ∀ n, v (n + 4) = v n)
    (pos : ∀ n, 0 < det3 (v n) (v (n + 1)) (v (n + 2))) : ConvPoly v 4 := by
  refine ⟨by norm_num, hp, fun j l hl1 hl2 => ?_⟩
  have hl3 : l ≤ 3 := by omega
  interval_cases l
  · exact pos j
  · have h := pos (j + 3)
    rw [show j + 3 + 1 = j + 4 by ring, show j + 3 + 2 = j + 1 + 4 by ring, hp, hp] at h
    rw [det3_cyc]
    exact h

/-- A periodic sequence with positive determinants at `0, 1, 2, 3` is a convex quadrilateral. -/
theorem q4_conv_of_pos4 {v : ℕ → R3} (hp : ∀ n, v (n + 4) = v n) (h0 : 0 < det3 (v 0) (v 1) (v 2))
    (h1 : 0 < det3 (v 1) (v 2) (v 3)) (h2 : 0 < det3 (v 2) (v 3) (v 4)) (h3 : 0 < det3 (v 3) (v 4) (v 5)) :
    ConvPoly v 4 := by
  have hq : ∀ m q, v (m + 4 * q) = v m := by
    intro m q
    induction q with
    | zero => simp
    | succ q ih => rw [show m + 4 * (q + 1) = (m + 4 * q) + 4 by ring, hp, ih]
  have hm : ∀ n j, v (n + j) = v (n % 4 + j) := by
    intro n j
    rw [← hq (n % 4 + j) (n / 4)]
    congr 1
    omega
  refine q4_conv_of_pos hp fun n => ?_
  have e0 : v n = v (n % 4) := by simpa using hm n 0
  rw [e0, hm n 1, hm n 2]
  have : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases h : n % 4
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- **Moving the vertex `v 1`.** For a strictly convex `v ∈ QG` with `|v 1 - v 3| > dl` and a continuous curve `u`
through `v 1` with `|u s| = |v 1|`: near `s = 0` (in a filter `F ≤ 𝓝 0`), as long as the edges at `u s` satisfy
their bounds, the configuration with `v 1` replaced by `u s` is a strictly convex configuration of `QG`, and `τ`
changes by the change of `τ_tri` of the triangle `v 1, v 0, v 2`. -/
theorem qg_move {lo hi : ℕ → ℝ} {dl : ℝ} (hlo : ∀ n, lo (n + 4) = lo n) (hhi : ∀ n, hi (n + 4) = hi n)
    {v : ℕ → R3} (hv : v ∈ QG lo hi dl) (hc : ConvPoly v 4) (h13 : dl < dist (v 1) (v 3))
    {u : ℝ → R3} (hu : Continuous u) (hu0 : u 0 = v 1) (hun : ∀ s, ‖u s‖ = ‖v 1‖) {F : Filter ℝ}
    (hF : F ≤ 𝓝 0)
    (hev : ∀ᶠ s in F, (lo 0 ≤ dist (v 0) (u s) ∧ dist (v 0) (u s) ≤ hi 0) ∧
      (lo 1 ≤ dist (u s) (v 2) ∧ dist (u s) (v 2) ≤ hi 1)) :
    ∀ᶠ s in F, q4rep v (u s) ∈ QG lo hi dl ∧ ConvPoly (q4rep v (u s)) 4 ∧ 0 < det3 (v 0) (u s) (v 2) ∧
      tauP (q4rep v (u s)) 4 = tauP v 4 + (tauTri (sx (u s) (v 0) (v 2)) - tauTri (sx (v 1) (v 0) (v 2))) := by
  obtain ⟨hp, hn, he, hd, hdet⟩ := hv
  have v4 : v 4 = v 0 := hp 0
  have v5 : v 5 = v 1 := hp 1
  have d0 : 0 < det3 (v 0) (v 1) (v 2) := hc.convex 0 2 le_rfl (by norm_num)
  have d1 : 0 < det3 (v 1) (v 2) (v 3) := hc.convex 1 2 le_rfl (by norm_num)
  have d2 : 0 < det3 (v 2) (v 3) (v 0) := by
    have h : 0 < det3 (v 2) (v 3) (v 4) := hc.convex 2 2 le_rfl (by norm_num)
    rwa [v4] at h
  have d3 : 0 < det3 (v 3) (v 0) (v 1) := by
    have h : 0 < det3 (v 3) (v 4) (v 5) := hc.convex 3 2 le_rfl (by norm_num)
    rwa [v4, v5] at h
  have ev : ∀ {f : ℝ → ℝ} {c : ℝ}, Continuous f → c < f 0 → ∀ᶠ s in F, c < f s :=
    fun hf h => (hf.continuousAt.eventually (lt_mem_nhds h)).filter_mono hF
  have e0 := ev (f := fun s => det3 (v 0) (u s) (v 2)) ((continuous_det3_2 (v 0) (v 2)).comp hu)
    (by simp only [hu0]; exact d0)
  have e1 := ev (f := fun s => det3 (u s) (v 2) (v 3)) ((continuous_det3_1 (v 2) (v 3)).comp hu)
    (by simp only [hu0]; exact d1)
  have e3 := ev (f := fun s => det3 (v 3) (v 0) (u s)) ((continuous_det3_3 (v 3) (v 0)).comp hu)
    (by simp only [hu0]; exact d3)
  have e13 := ev (f := fun s => dist (u s) (v 3)) (hu.dist continuous_const) (by simp only [hu0]; exact h13)
  filter_upwards [e0, e1, e3, e13, hev] with s hs0 hs1 hs3 hs13 hse
  have hs0' : 0 < det3 (v 0) (u s) (v 2) := hs0
  have hs1' : 0 < det3 (u s) (v 2) (v 3) := hs1
  have hs3' : 0 < det3 (v 3) (v 0) (u s) := hs3
  have hs13' : dl < dist (u s) (v 3) := hs13
  have w0 : q4rep v (u s) 0 = v 0 := by simp [q4rep]
  have w1 : q4rep v (u s) 1 = u s := by simp [q4rep]
  have w2 : q4rep v (u s) 2 = v 2 := by simp [q4rep]
  have w3 : q4rep v (u s) 3 = v 3 := by simp [q4rep]
  have w4 : q4rep v (u s) 4 = v 0 := by simp [q4rep, v4]
  have w5 : q4rep v (u s) 5 = u s := by simp [q4rep]
  have hwp : ∀ n, q4rep v (u s) (n + 4) = q4rep v (u s) n := by
    intro n
    simp only [q4rep, Nat.add_mod_right, hp]
  have e2 : lo 2 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤ hi 2 := he 2
  have e3' : lo 3 ≤ dist (v 3) (v 0) ∧ dist (v 3) (v 0) ≤ hi 3 := by
    have h : lo 3 ≤ dist (v 3) (v 4) ∧ dist (v 3) (v 4) ≤ hi 3 := he 3
    rwa [v4] at h
  have d02 : dl ≤ dist (v 0) (v 2) := hd 0
  have d20 : dl ≤ dist (v 2) (v 0) := by rw [dist_comm]; exact d02
  have hwQ : q4rep v (u s) ∈ QG lo hi dl := by
    refine qg_mem_of hlo hhi hwp fun n hn4 => ?_
    interval_cases n
    · show (2 ≤ ‖q4rep v (u s) 0‖ ∧ _) ∧ (lo 0 ≤ dist (q4rep v (u s) 0) (q4rep v (u s) 1) ∧ _) ∧
        dl ≤ dist (q4rep v (u s) 0) (q4rep v (u s) 2) ∧ 0 ≤ det3 (q4rep v (u s) 0) (q4rep v (u s) 1) (q4rep v (u s) 2)
      rw [w0, w1, w2]
      exact ⟨hn 0, hse.1, d02, hs0'.le⟩
    · show (2 ≤ ‖q4rep v (u s) 1‖ ∧ _) ∧ (lo 1 ≤ dist (q4rep v (u s) 1) (q4rep v (u s) 2) ∧ _) ∧
        dl ≤ dist (q4rep v (u s) 1) (q4rep v (u s) 3) ∧ 0 ≤ det3 (q4rep v (u s) 1) (q4rep v (u s) 2) (q4rep v (u s) 3)
      rw [w1, w2, w3, hun s]
      exact ⟨hn 1, hse.2, hs13'.le, hs1'.le⟩
    · show (2 ≤ ‖q4rep v (u s) 2‖ ∧ _) ∧ (lo 2 ≤ dist (q4rep v (u s) 2) (q4rep v (u s) 3) ∧ _) ∧
        dl ≤ dist (q4rep v (u s) 2) (q4rep v (u s) 4) ∧ 0 ≤ det3 (q4rep v (u s) 2) (q4rep v (u s) 3) (q4rep v (u s) 4)
      rw [w2, w3, w4]
      exact ⟨hn 2, e2, d20, d2.le⟩
    · show (2 ≤ ‖q4rep v (u s) 3‖ ∧ _) ∧ (lo 3 ≤ dist (q4rep v (u s) 3) (q4rep v (u s) 4) ∧ _) ∧
        dl ≤ dist (q4rep v (u s) 3) (q4rep v (u s) 5) ∧ 0 ≤ det3 (q4rep v (u s) 3) (q4rep v (u s) 4) (q4rep v (u s) 5)
      rw [w3, w4, w5, dist_comm (v 3) (u s)]
      exact ⟨hn 3, e3', hs13'.le, hs3'.le⟩
  have hwc : ConvPoly (q4rep v (u s)) 4 :=
    q4_conv_of_pos4 hwp (by rw [w0, w1, w2]; exact hs0') (by rw [w1, w2, w3]; exact hs1')
      (by rw [w2, w3, w4]; exact d2) (by rw [w3, w4, w5]; exact hs3')
  refine ⟨hwQ, hwc, hs0', ?_⟩
  rw [q4_split hwc, q4_split hc, w0, w1, w2, w3]
  ring

end Kepler

#print axioms Kepler.qg_exists_min
#print axioms Kepler.qg_move
