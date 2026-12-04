import Kepler.Analytic.Local.QuadM6

/-!
# Polygon systems with `k` vertices (Section 7: the sets `𝔹_s` for pentagons and hexagons)

`PG k lo hi dl`: the `k`-periodic configurations with norms in `[2, 2h₀]`, the edges
`lo n ≤ |v n - v (n+1)| ≤ hi n`, the diagonals `|v n - v (n+l)| ≥ dl` (`2 ≤ l ≤ k - 2`) and
`det(v n, v (n+1), v (n+l)) ≥ 0` (`2 ≤ l ≤ k - 1`; the closed conditions of the limits of strictly convex polygons).
`QG lo hi dl` (`Local/QuadGen.lean`) is the case `k = 4`.

* `pg_isCompact`, `pg_exists_min`: compactness and the existence of a minimizer of `τ` (`tauD`), if the edges are in
  `[2, 4)`.
* `pg_shift`, `pg_unshift`: the cyclic shifts; `pg_mem_of`, `pg_conv_of_pos`: the conditions at `n < k` suffice.
* **`pg_move`**: moving the vertex `v 1` of a strictly convex configuration (whose diagonals at `v 1` exceed `dl`)
  along a curve `u` with `|u s| = |v 1|`: for `s` near `0`, as long as the two edges at `v 1` satisfy their bounds, the
  new configuration (`prep k v (u s)`) is a strictly convex configuration of `PG`, and `τ` changes by the change of
  `τ_tri` of the triangle `v 1, v 0, v 2`.
-/

namespace Kepler

open Set Filter Topology
open scoped Real RealInnerProductSpace

/-- **The configurations of a polygon system** with `k` vertices, the edge bounds `lo n`, `hi n` and the diagonals
`≥ dl`. -/
def PG (k : ℕ) (lo hi : ℕ → ℝ) (dl : ℝ) : Set (ℕ → R3) :=
  {v | (∀ n, v (n + k) = v n) ∧ (∀ n, 2 ≤ ‖v n‖ ∧ ‖v n‖ ≤ 2 * h0) ∧
    (∀ n, lo n ≤ dist (v n) (v (n + 1)) ∧ dist (v n) (v (n + 1)) ≤ hi n) ∧
    (∀ n l, 2 ≤ l → l + 2 ≤ k → dl ≤ dist (v n) (v (n + l))) ∧
    (∀ n l, 2 ≤ l → l + 1 ≤ k → 0 ≤ det3 (v n) (v (n + 1)) (v (n + l)))}

section PG

variable {k : ℕ} {lo hi : ℕ → ℝ} {dl : ℝ}

theorem pg_isClosed : IsClosed (PG k lo hi dl) := by
  have e : PG k lo hi dl = ((((⋂ n, {v : ℕ → R3 | v (n + k) = v n}) ∩
      (⋂ n, {v : ℕ → R3 | 2 ≤ ‖v n‖ ∧ ‖v n‖ ≤ 2 * h0})) ∩
      (⋂ n, {v : ℕ → R3 | lo n ≤ dist (v n) (v (n + 1)) ∧ dist (v n) (v (n + 1)) ≤ hi n})) ∩
      (⋂ n, ⋂ l, ⋂ (_ : 2 ≤ l), ⋂ (_ : l + 2 ≤ k), {v : ℕ → R3 | dl ≤ dist (v n) (v (n + l))})) ∩
      (⋂ n, ⋂ l, ⋂ (_ : 2 ≤ l), ⋂ (_ : l + 1 ≤ k),
        {v : ℕ → R3 | 0 ≤ det3 (v n) (v (n + 1)) (v (n + l))}) := by
    ext v
    simp only [PG, mem_ofPred_eq, mem_inter_iff, mem_iInter]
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
  · exact isClosed_iInter fun n => isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((continuous_apply n).dist (continuous_apply (n + l)))
  · refine isClosed_iInter fun n => isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const ?_
    exact hdc.comp (f := fun w : ℕ → R3 => (w n, w (n + 1), w (n + l)))
      ((continuous_apply n).prodMk ((continuous_apply (n + 1)).prodMk (continuous_apply (n + l))))

theorem pg_isCompact : IsCompact (PG k lo hi dl) := by
  have hK : IsCompact (Set.pi univ fun _ : ℕ => Metric.closedBall (0 : R3) (2 * h0)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  apply hK.of_isClosed_subset pg_isClosed
  intro v hv i _
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact (hv.2.1 i).2

/-- **`τ` (`tauD`) attains its minimum on `PG`** if the edges lie in `[2, 4)`. -/
theorem pg_exists_min (hlo : ∀ n, 2 ≤ lo n) (hhi : ∀ n, hi n < 4) (hne : (PG k lo hi dl).Nonempty) :
    ∃ v ∈ PG k lo hi dl, ∀ w ∈ PG k lo hi dl, tauD v k ≤ tauD w k := by
  have hind : ∀ v ∈ PG k lo hi dl, ∀ j, Indep2 (v j) (v (j + 1)) := by
    intro v hv j
    obtain ⟨n1, n2⟩ := hv.2.1 j
    obtain ⟨m1, m2⟩ := hv.2.1 (j + 1)
    obtain ⟨d1, d2⟩ := hv.2.2.1 j
    exact SCS.indep_of_dist n1 n2 m1 m2 (le_trans (hlo j) d1) (lt_of_le_of_lt d2 (hhi j))
  have hcont : ContinuousOn (fun w => tauD w k) (PG k lo hi dl) := by
    intro v hv
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_tauD fun i _ => ⟨hind v hv (i + 1), (hind v hv i).symm⟩
  obtain ⟨v, hv, hmin⟩ := pg_isCompact.exists_isMinOn hne hcont
  exact ⟨v, hv, fun w hw => hmin hw⟩

/-- The cyclic shifts. -/
theorem pg_shift {v : ℕ → R3} (hv : v ∈ PG k lo hi dl) (m : ℕ) :
    (fun n => v (n + m)) ∈ PG k (fun n => lo (n + m)) (fun n => hi (n + m)) dl := by
  obtain ⟨hp, hn, he, hd, hdet⟩ := hv
  refine ⟨fun n => ?_, fun n => hn _, fun n => ?_, fun n l h1 h2 => ?_, fun n l h1 h2 => ?_⟩
  · show v (n + k + m) = v (n + m)
    rw [show n + k + m = n + m + k by ring, hp]
  · show lo (n + m) ≤ dist (v (n + m)) (v (n + 1 + m)) ∧ dist (v (n + m)) (v (n + 1 + m)) ≤ hi (n + m)
    rw [show n + 1 + m = n + m + 1 by ring]
    exact he _
  · show dl ≤ dist (v (n + m)) (v (n + l + m))
    rw [show n + l + m = n + m + l by ring]
    exact hd _ l h1 h2
  · show 0 ≤ det3 (v (n + m)) (v (n + 1 + m)) (v (n + l + m))
    rw [show n + 1 + m = n + m + 1 by ring, show n + l + m = n + m + l by ring]
    exact hdet _ l h1 h2

/-- Undoing the shift by `m ≤ k` (for periodic bounds). -/
theorem pg_unshift (hlo : ∀ n, lo (n + k) = lo n) (hhi : ∀ n, hi (n + k) = hi n) {m : ℕ} (hm : m ≤ k)
    {w : ℕ → R3} (hw : w ∈ PG k (fun n => lo (n + m)) (fun n => hi (n + m)) dl) :
    (fun n => w (n + (k - m))) ∈ PG k lo hi dl := by
  have h := pg_shift hw (k - m)
  have el : (fun n => lo (n + (k - m) + m)) = lo :=
    funext fun n => by rw [show n + (k - m) + m = n + k by omega, hlo]
  have eh : (fun n => hi (n + (k - m) + m)) = hi :=
    funext fun n => by rw [show n + (k - m) + m = n + k by omega, hhi]
  rwa [el, eh] at h

theorem pg_rep_mod {f : ℕ → R3} (hf : ∀ n, f (n + k) = f n) (n j : ℕ) : f (n + j) = f (n % k + j) := by
  have hq : ∀ m q, f (m + k * q) = f m := by
    intro m q
    induction q with
    | zero => simp
    | succ q ih => rw [show m + k * (q + 1) = (m + k * q) + k by ring, hf, ih]
  rw [← hq (n % k + j) (n / k)]
  congr 1
  have e := Nat.mod_add_div n k
  calc n + j = (n % k + k * (n / k)) + j := by rw [e]
    _ = n % k + j + k * (n / k) := by ring

theorem pg_rep_mod_r {f : ℕ → ℝ} (hf : ∀ n, f (n + k) = f n) (n : ℕ) : f n = f (n % k) := by
  have hq : ∀ m q, f (m + k * q) = f m := by
    intro m q
    induction q with
    | zero => simp
    | succ q ih => rw [show m + k * (q + 1) = (m + k * q) + k by ring, hf, ih]
  rw [← hq (n % k) (n / k), Nat.mod_add_div]

/-- A periodic sequence is in `PG` (with periodic bounds) if the conditions hold at `n < k`. -/
theorem pg_mem_of (hk : 0 < k) (hlo : ∀ n, lo (n + k) = lo n) (hhi : ∀ n, hi (n + k) = hi n) {w : ℕ → R3}
    (hp : ∀ n, w (n + k) = w n)
    (c : ∀ n < k, (2 ≤ ‖w n‖ ∧ ‖w n‖ ≤ 2 * h0) ∧
      (lo n ≤ dist (w n) (w (n + 1)) ∧ dist (w n) (w (n + 1)) ≤ hi n) ∧
      (∀ l, 2 ≤ l → l + 2 ≤ k → dl ≤ dist (w n) (w (n + l))) ∧
      (∀ l, 2 ≤ l → l + 1 ≤ k → 0 ≤ det3 (w n) (w (n + 1)) (w (n + l)))) : w ∈ PG k lo hi dl := by
  have hm := pg_rep_mod hp
  have hm0 : ∀ n, w n = w (n % k) := fun n => by simpa using hm n 0
  have hkn : ∀ n, n % k < k := fun n => Nat.mod_lt _ hk
  refine ⟨hp, fun n => ?_, fun n => ?_, fun n l h1 h2 => ?_, fun n l h1 h2 => ?_⟩
  · rw [hm0 n]
    exact (c _ (hkn n)).1
  · rw [hm0 n, hm n 1, pg_rep_mod_r hlo n, pg_rep_mod_r hhi n]
    exact (c _ (hkn n)).2.1
  · rw [hm0 n, hm n l]
    exact (c _ (hkn n)).2.2.1 l h1 h2
  · rw [hm0 n, hm n 1, hm n l]
    exact (c _ (hkn n)).2.2.2 l h1 h2

/-- A periodic sequence with positive determinants at `n < k` is a convex polygon. -/
theorem pg_conv_of_pos (hk : 3 ≤ k) {w : ℕ → R3} (hp : ∀ n, w (n + k) = w n)
    (pos : ∀ n < k, ∀ l, 2 ≤ l → l + 1 ≤ k → 0 < det3 (w n) (w (n + 1)) (w (n + l))) : ConvPoly w k := by
  have hm := pg_rep_mod hp
  have hm0 : ∀ n, w n = w (n % k) := fun n => by simpa using hm n 0
  refine ⟨hk, hp, fun j l hl1 hl2 => ?_⟩
  rw [hm0 j, hm j 1, hm j l]
  exact pos _ (Nat.mod_lt _ (by omega)) l hl1 hl2

end PG

/-! ## Moving the vertex `v 1` -/

/-- `v` with the vertex `v 1` (and its periodic copies) replaced by `y`. -/
def prep (k : ℕ) (v : ℕ → R3) (y : R3) : ℕ → R3 := fun n => if n % k = 1 then y else v n

theorem prep_ne {k : ℕ} {v : ℕ → R3} {y : R3} {n : ℕ} (h : n % k ≠ 1) : prep k v y n = v n := if_neg h

theorem prep_eq {k : ℕ} {v : ℕ → R3} {y : R3} {n : ℕ} (h : n % k = 1) : prep k v y n = y := if_pos h

theorem prep_one {k : ℕ} (hk : 1 < k) (v : ℕ → R3) (y : R3) : prep k v y 1 = y :=
  if_pos (Nat.mod_eq_of_lt hk)

theorem prep_per {k : ℕ} {v : ℕ → R3} (hp : ∀ n, v (n + k) = v n) (y : R3) (n : ℕ) :
    prep k v y (n + k) = prep k v y n := by
  simp only [prep, Nat.add_mod_right, hp]

theorem prep_self {k : ℕ} {v : ℕ → R3} (hc : ConvPoly v k) : prep k v (v 1) = v := by
  funext n
  unfold prep
  split_ifs with h
  · rw [hc.mod n, h]
  · rfl

theorem prep_cont {k : ℕ} (v : ℕ → R3) {u : ℝ → R3} (hu : Continuous u) (n : ℕ) :
    Continuous fun s => prep k v (u s) n := by
  by_cases h : n % k = 1
  · rw [show (fun s => prep k v (u s) n) = fun s => u s from funext fun s => if_pos h]
    exact hu
  · rw [show (fun s => prep k v (u s) n) = fun s => v n from funext fun s => if_neg h]
    exact continuous_const

theorem pg_mod2 {a k : ℕ} (h : a < 2 * k) : a % k = if a < k then a else a - k := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The piece `x 2, …, x k` of the slicing along `x 0 x 2` does not contain the vertex `x 1`. -/
theorem prep_sub2 {k : ℕ} (hk : 4 ≤ k) (v : ℕ → R3) (y : R3) : subP (prep k v y) 2 k = subP v 2 k := by
  funext n
  unfold subP
  apply prep_ne
  have hr : n % (k - 2 + 1) < k - 1 := lt_of_lt_of_le (Nat.mod_lt n (by omega)) (by omega)
  generalize n % (k - 2 + 1) = r at hr ⊢
  rw [pg_mod2 (by omega)]
  split_ifs <;> omega

/-- `τ` of a convex polygon sliced along `x 0 x 2`. -/
theorem pg_split2 {k : ℕ} (hk : 4 ≤ k) {x : ℕ → R3} (hx : ConvPoly x k) :
    tauP x k = tauTri (sx (x 1) (x 0) (x 2)) + tauP (subP x 2 k) (k - 2 + 1) := by
  have hA := hx.sub (a := 0) (b := 2) (by norm_num) (by omega)
  have tA : tauP (subP x 0 2) 3 = tauTri (sx (x 1) (x 0) (x 2)) := by
    have t := ConvPoly.tri_tau_eq hA 0
    have a0 : subP x 0 2 0 = x 0 := by rw [subP_of_le (by norm_num)]
    have a1 : subP x 0 2 (0 + 1) = x 1 := by rw [subP_of_le (by norm_num)]
    have a2 : subP x 0 2 (0 + 2) = x 2 := by rw [subP_of_le (by norm_num)]
    rw [a0, a1, a2, tauTri_swap] at t
    exact t
  rw [tauP_split hx (m := 2) le_rfl (by omega)]
  congr 1

/-- **Moving the vertex `v 1`.** For a strictly convex `v ∈ PG` whose diagonals at `v 1` exceed `dl`, and a continuous
curve `u` through `v 1` with `|u s| = |v 1|`: near `s = 0` (in a filter `F ≤ 𝓝 0`), as long as the edges at `u s`
satisfy their bounds, the configuration with `v 1` replaced by `u s` is a strictly convex configuration of `PG`, and
`τ` changes by the change of `τ_tri` of the triangle `v 1, v 0, v 2`. -/
theorem pg_move {k : ℕ} (hk : 4 ≤ k) {lo hi : ℕ → ℝ} {dl : ℝ} (hlo : ∀ n, lo (n + k) = lo n)
    (hhi : ∀ n, hi (n + k) = hi n) {v : ℕ → R3} (hv : v ∈ PG k lo hi dl) (hc : ConvPoly v k)
    (hd1 : ∀ j, 3 ≤ j → j + 1 ≤ k → dl < dist (v 1) (v j))
    {u : ℝ → R3} (hu : Continuous u) (hu0 : u 0 = v 1) (hun : ∀ s, ‖u s‖ = ‖v 1‖) {F : Filter ℝ}
    (hF : F ≤ 𝓝 0)
    (hev : ∀ᶠ s in F, (lo 0 ≤ dist (v 0) (u s) ∧ dist (v 0) (u s) ≤ hi 0) ∧
      (lo 1 ≤ dist (u s) (v 2) ∧ dist (u s) (v 2) ≤ hi 1)) :
    ∀ᶠ s in F, prep k v (u s) ∈ PG k lo hi dl ∧ ConvPoly (prep k v (u s)) k ∧ 0 < det3 (v 0) (u s) (v 2) ∧
      tauP (prep k v (u s)) k = tauP v k + (tauTri (sx (u s) (v 0) (v 2)) - tauTri (sx (v 1) (v 0) (v 2))) := by
  obtain ⟨hp, hnm, he, hd, hdet⟩ := hv
  have hk1 : 1 < k := by omega
  have ev : ∀ {f : ℝ → ℝ} {c : ℝ}, Continuous f → c < f 0 → ∀ᶠ s in F, c < f s :=
    fun hf h => (hf.continuousAt.eventually (lt_mem_nhds h)).filter_mono hF
  have hdc : Continuous (fun p : R3 × R3 × R3 => det3 p.1 p.2.1 p.2.2) := by
    unfold det3
    fun_prop
  -- the determinants stay positive
  have Edet : ∀ᶠ s in F, ∀ n ∈ Finset.range k, ∀ l ∈ Finset.range k, 2 ≤ l →
      0 < det3 (prep k v (u s) n) (prep k v (u s) (n + 1)) (prep k v (u s) (n + l)) := by
    rw [Filter.eventually_all_finset]
    intro n _
    rw [Filter.eventually_all_finset]
    intro l hl
    have hl' := Finset.mem_range.mp hl
    by_cases h2 : 2 ≤ l
    · have hf : Continuous fun s =>
          det3 (prep k v (u s) n) (prep k v (u s) (n + 1)) (prep k v (u s) (n + l)) :=
        hdc.comp ((prep_cont v hu n).prodMk ((prep_cont v hu (n + 1)).prodMk (prep_cont v hu (n + l))))
      have h0 : (0 : ℝ) <
          (fun s => det3 (prep k v (u s) n) (prep k v (u s) (n + 1)) (prep k v (u s) (n + l))) 0 := by
        simp only [hu0, prep_self hc]
        exact hc.convex n l h2 (by omega)
      filter_upwards [ev hf h0] with s hs _
      exact hs
    · exact Filter.Eventually.of_forall fun s h => absurd h h2
  -- the diagonals at `v 1` stay above `dl`
  have Ediag : ∀ᶠ s in F, ∀ j ∈ Finset.range k, 3 ≤ j → dl < dist (u s) (v j) := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hj' := Finset.mem_range.mp hj
    by_cases h3 : 3 ≤ j
    · have hf : Continuous fun s => dist (u s) (v j) := hu.dist continuous_const
      have h0 : dl < (fun s => dist (u s) (v j)) 0 := by
        simp only [hu0]
        exact hd1 j h3 (by omega)
      filter_upwards [ev hf h0] with s hs _
      exact hs
    · exact Filter.Eventually.of_forall fun s h => absurd h h3
  filter_upwards [Edet, Ediag, hev] with s hsd hsg hse
  set w := prep k v (u s) with hw
  have hwp : ∀ n, w (n + k) = w n := prep_per hp (u s)
  have wlt : ∀ n, n < k → n ≠ 1 → w n = v n := fun n hn h1 => prep_ne (by rw [Nat.mod_eq_of_lt hn]; exact h1)
  have w1 : w 1 = u s := prep_one hk1 v (u s)
  have w0 : w 0 = v 0 := wlt 0 (by omega) (by norm_num)
  have w2 : w 2 = v 2 := wlt 2 (by omega) (by norm_num)
  have hpos : ∀ n < k, ∀ l, 2 ≤ l → l + 1 ≤ k → 0 < det3 (w n) (w (n + 1)) (w (n + l)) :=
    fun n hn l h1 h2 => hsd n (Finset.mem_range.mpr hn) l (Finset.mem_range.mpr (by omega)) h1
  have hwc : ConvPoly w k := pg_conv_of_pos (by omega) hwp hpos
  have hwQ : w ∈ PG k lo hi dl := by
    refine pg_mem_of (by omega) hlo hhi hwp fun n hn =>
      ⟨?_, ?_, fun l hl1 hl2 => ?_, fun l hl1 hl2 => (hpos n hn l hl1 hl2).le⟩
    · by_cases h1 : n = 1
      · rw [h1, w1, hun s]
        exact hnm 1
      · rw [wlt n hn h1]
        exact hnm n
    · by_cases h0 : n = 0
      · rw [h0, zero_add, w0, w1]
        exact hse.1
      by_cases h1 : n = 1
      · rw [h1, w1, show (1 : ℕ) + 1 = 2 from rfl, w2]
        exact hse.2
      · have e1 : w (n + 1) = v (n + 1) := by
          apply prep_ne
          rw [pg_mod2 (by omega)]
          split_ifs <;> omega
        rw [wlt n hn h1, e1]
        exact he n
    · by_cases h1 : n = 1
      · have e2 : w (1 + l) = v (1 + l) := wlt (1 + l) (by omega) (by omega)
        rw [h1, w1, e2]
        exact (hsg (1 + l) (Finset.mem_range.mpr (by omega)) (by omega)).le
      by_cases h2' : n + l = k + 1
      · have e2 : w (n + l) = u s := prep_eq (by rw [pg_mod2 (by omega)]; split_ifs <;> omega)
        rw [wlt n hn h1, e2, dist_comm]
        exact (hsg n (Finset.mem_range.mpr hn) (by omega)).le
      · have e2 : w (n + l) = v (n + l) := by
          apply prep_ne
          rw [pg_mod2 (by omega)]
          split_ifs <;> omega
        rw [wlt n hn h1, e2]
        exact hd n l hl1 hl2
  refine ⟨hwQ, hwc, ?_, ?_⟩
  · have h := hpos 0 (by omega) 2 le_rfl (by omega)
    rwa [zero_add, w0, w1, show (0 : ℕ) + 2 = 2 from rfl, w2] at h
  · have e : subP w 2 k = subP v 2 k := prep_sub2 hk v (u s)
    rw [pg_split2 hk hwc, pg_split2 hk hc, e, w0, w1, w2]
    ring

end Kepler

#print axioms Kepler.pg_exists_min
#print axioms Kepler.pg_move
