import Kepler.Analytic.Cells.Claims

/-!
# The data of a cluster (Section 5.4, Lemma `wedges`; "Cells of a cluster", Section 5.7)

Around a critical edge `e = u₀u₁` (spine length `y₁`) the leaves `v_j` (`j ∈ ℤ`, periodic with period `n`) are
ordered by azimuth; the wedge `i` lies between the leaves `i` and `i + 1` and has azimuth `α i`
(`Σ_{i<n} α i = 2π`). It holds a 4-cell (`is4 i`) or a 23-cell. The real data: `a j = |v_j - u₀|`,
`b j = |v_j - u₁|`, `c i = |v_i - v_{i+1}|`. The contribution of the wedge is `g i`: `g₄(y)` for the 4-cell with
edge lengths `y = (y₁, a i, a (i+1), c i, b (i+1), b i)`, and `g23` (equation `g23`) for a 23-cell.

`Valid` collects the conditions that the geometry gives (Lemma `wedges`, Lemma `23cell`, the paragraph "Cells of a
cluster"). Here: the facts (Q1)-(Q12) for single wedges, `sum_window` (sums of periodic functions over a window
of length `n`), the estimate `lower_sum` (from (Q4), (Q7), (Q8)), and the cancellation lemma `cancel` (Step 1 of
Section 5.6: if every quarter with `g < 0` is next to a 23-cell, then `Σ g ≥ 0`).
-/

namespace Kepler

open scoped Real

namespace Cells

/-- The real data of the cells around a critical edge. -/
structure ClusterData where
  n : ℕ
  y1 : ℝ
  a : ℤ → ℝ
  b : ℤ → ℝ
  c : ℤ → ℝ
  α : ℤ → ℝ
  is4 : ℤ → Bool

namespace ClusterData

variable (D : ClusterData)

/-- The contribution `gᵢ` of the wedge `i`. -/
noncomputable def g (i : ℤ) : ℝ :=
  if D.is4 i then g4 D.y1 (D.a i) (D.a (i + 1)) (D.c i) (D.b (i + 1)) (D.b i)
  else g23 D.y1 (D.a i) (D.b i) (D.a (i + 1)) (D.b (i + 1)) (D.α i)

/-- The conditions of Lemma `wedges`, Lemma `23cell` and Section 5.7 on the data of a cluster. -/
structure Valid : Prop where
  n_pos : 0 < D.n
  per_a : ∀ i : ℤ, D.a (i + D.n) = D.a i
  per_b : ∀ i : ℤ, D.b (i + D.n) = D.b i
  per_c : ∀ i : ℤ, D.c (i + D.n) = D.c i
  per_α : ∀ i : ℤ, D.α (i + D.n) = D.α i
  per_is4 : ∀ i : ℤ, D.is4 (i + D.n) = D.is4 i
  /-- the leaves -/
  leaf : ∀ j : ℤ, Leaf D.y1 (D.a j) (D.b j)
  /-- the azimuths add up to `2π` -/
  sum_α : ∑ i ∈ Finset.range D.n, D.α i = 2 * π
  /-- a 4-cell of the cluster, its azimuth is its dihedral angle along the spine -/
  cell4 : ∀ i : ℤ, D.is4 i = true →
    Cell4 D.y1 (D.a i) (D.a (i + 1)) (D.c i) (D.b (i + 1)) (D.b i) ∧
      D.α i = dih1 D.y1 (D.a i) (D.a (i + 1)) (D.c i) (D.b (i + 1)) (D.b i)
  /-- a 23-cell -/
  w23 : ∀ i : ℤ, D.is4 i = false → Wedge23 D.y1 (D.a i) (D.b i) (D.a (i + 1)) (D.b (i + 1)) (D.c i) (D.α i)

/-- The wedge `i` holds a quarter. -/
def Qd (i : ℤ) : Prop := Quarter (D.a i) (D.a (i + 1)) (D.c i) (D.b (i + 1)) (D.b i)

/-- The leaf `j` is small. -/
def sm (j : ℤ) : Prop := Small (D.a j) (D.b j)

/-- The leaf `j` has type `η⁺`. -/
def ep (j : ℤ) : Prop := EtaP D.y1 (D.a j) (D.b j)

/-- The contribution of the 3-cell at the leaf `j`. -/
noncomputable def T (j : ℤ) : ℝ := g3 D.y1 (D.a j) (D.b j)

/-- The edge opposite to the spine is supercritical. -/
def bigc (i : ℤ) : Prop := 2 * hp < D.c i

/-- The leaf `j` is the leaf `i + 1` (the same data). -/
def LE1 (i j : ℤ) : Prop := D.a j = D.a (i + 1) ∧ D.b j = D.b (i + 1)

theorem LE1_of_eq {i j : ℤ} (h : j = i + 1) : D.LE1 i j := by
  subst h
  exact ⟨rfl, rfl⟩

theorem LE1_wrap {D : ClusterData} (hD : D.Valid) {i j : ℤ} (h : i + 1 = j + D.n) : D.LE1 i j :=
  ⟨by rw [h, hD.per_a], by rw [h, hD.per_b]⟩

theorem sm_LE1 {i j : ℤ} (h : D.LE1 i j) : D.sm j ↔ D.sm (i + 1) := by
  unfold sm
  rw [h.1, h.2]

theorem ep_LE1 {i j : ℤ} (h : D.LE1 i j) : D.ep j ↔ D.ep (i + 1) := by
  unfold ep
  rw [h.1, h.2]

theorem T_LE1 {i j : ℤ} (h : D.LE1 i j) : D.T j = D.T (i + 1) := by
  unfold T
  rw [h.1, h.2]

theorem g_of4 {i : ℤ} (h : D.is4 i = true) :
    D.g i = g4 D.y1 (D.a i) (D.a (i + 1)) (D.c i) (D.b (i + 1)) (D.b i) := by
  simp [g, h]

theorem g_of23 {i : ℤ} (h : D.is4 i = false) :
    D.g i = g23 D.y1 (D.a i) (D.b i) (D.a (i + 1)) (D.b (i + 1)) (D.α i) := by
  simp [g, h]

section Facts

variable {D} (hD : D.Valid) (hQ : ClusterClaims)
include hD hQ

/-- (Q7) -/
theorem f_q7 {i : ℤ} (h4 : D.is4 i = true) : a5 + b5 * D.α i < D.g i := by
  obtain ⟨hc, hα⟩ := hD.cell4 i h4
  rw [D.g_of4 h4, hα]
  exact hQ.q7 _ _ _ _ _ _ hc

/-- (Q4) for 4-cells -/
theorem f_alpha4 {i : ℤ} (h4 : D.is4 i = true) : D.α i < 2.8 := by
  obtain ⟨hc, hα⟩ := hD.cell4 i h4
  rw [hα]
  exact hQ.q4a _ _ _ _ _ _ hc

/-- (Q1) -/
theorem f_q1 {i : ℤ} (h4 : D.is4 i = true) (hq : D.Qd i) : -0.00569 < D.g i := by
  obtain ⟨hc, -⟩ := hD.cell4 i h4
  rw [D.g_of4 h4]
  exact hQ.q1 _ _ _ _ _ _ hc hq

/-- (Q2) -/
theorem f_q2 {i : ℤ} (h4 : D.is4 i = true) (hq : D.Qd i) :
    0.042 * D.α i - 0.0659 < D.g i ∧ 0.00609451 * D.α i - 0.0142852 < D.g i ∧
      0.161517 - 0.119482 * D.α i < D.g i := by
  obtain ⟨hc, hα⟩ := hD.cell4 i h4
  rw [D.g_of4 h4, hα]
  exact hQ.q2 _ _ _ _ _ _ hc hq

/-- (Q3) -/
theorem f_q3 {i j : ℤ} (hj : D.LE1 i j) (h4 : D.is4 i = true) (hq : D.Qd i) (he : D.ep i ∨ D.ep j) :
    eps < D.g i := by
  obtain ⟨hc, -⟩ := hD.cell4 i h4
  rw [D.g_of4 h4]
  rw [D.ep_LE1 hj] at he
  exact hQ.q3 _ _ _ _ _ _ hc hq he

/-- (Q5) -/
theorem f_q5 {i j : ℤ} (hj : D.LE1 i j) (h4 : D.is4 i = true) (hq : ¬ D.Qd i) :
    0 ≤ D.g i ∧ (2.3 ≤ D.α i → eps < D.g i) ∧ (¬ (D.sm i ↔ D.sm j) → eps < D.g i) := by
  obtain ⟨hc, hα⟩ := hD.cell4 i h4
  rw [D.g_of4 h4, hα, D.sm_LE1 hj]
  exact hQ.q5 _ _ _ _ _ _ hc hq

/-- (Q6) -/
theorem f_q6 {i j : ℤ} (hj : D.LE1 i j) (h4 : D.is4 i = true) (hq : ¬ D.Qd i) (hs1 : D.sm i)
    (hs2 : D.sm j) :
    0.213849 - 0.119482 * D.α i < D.g i ∧ (D.bigc i → 0.00457511 + 0.00609451 * D.α i < D.g i) := by
  obtain ⟨hc, hα⟩ := hD.cell4 i h4
  rw [D.g_of4 h4, hα]
  rw [D.sm_LE1 hj] at hs2
  exact hQ.q6 _ _ _ _ _ _ hc hq hs1 hs2

/-- (Q9) -/
theorem f_q9 {i j : ℤ} (hj : D.LE1 i j) (h4 : D.is4 i = true) :
    (D.Qd i → 0 < D.g i + D.T i ∧ 0 < D.g i + D.T j) ∧
      (¬ D.Qd i → D.sm i → D.sm j → eps < D.g i + D.T i ∧ eps < D.g i + D.T j) := by
  obtain ⟨hc, -⟩ := hD.cell4 i h4
  rw [D.g_of4 h4, D.T_LE1 hj, D.sm_LE1 hj]
  exact hQ.q9 _ _ _ _ _ _ hc

/-- (Q4) for 23-cells -/
theorem f_q4b {i : ℤ} (h23 : D.is4 i = false) : 0.606 < D.α i :=
  hQ.q4b _ _ _ _ _ _ _ (hD.w23 i h23)

/-- (Q8) with Lemma `2cell`: a 23-cell has `g ≥ 0.008 α` and `g ≥ g₃(ℓ) + g₃(ℓ')`, `g₃ ≥ 0`. -/
theorem f_q8 {i j : ℤ} (hj : D.LE1 i j) (h23 : D.is4 i = false) :
    0.008 * D.α i ≤ D.g i ∧ D.T i + D.T j ≤ D.g i ∧ 0 ≤ D.T i ∧ 0 ≤ D.T j := by
  obtain ⟨hl1, hl2, hd, -⟩ := hD.w23 i h23
  rw [D.g_of23 h23, D.T_LE1 hj]
  have h1 := hQ.q8 _ _ _ hl1
  have h2 := hQ.q8 _ _ _ hl2
  have hd1 := dl_nonneg D.y1 (D.a i) (D.b i)
  have hd2 := dl_nonneg D.y1 (D.a (i + 1)) (D.b (i + 1))
  have hy1 : 2 ≤ D.y1 := by
    have h1 := hl1.1.1
    have h2 : (1 : ℝ) ≤ hm := by rw [hm_eq]; norm_num
    linarith
  have ht := tfun_gt hy1 hl1.1.2
  unfold g23
  unfold T
  refine ⟨?_, ?_, by linarith, by linarith⟩
  · have : 0.008 * (D.α i - dl D.y1 (D.a i) (D.b i) - dl D.y1 (D.a (i + 1)) (D.b (i + 1))) ≤
        (D.α i - dl D.y1 (D.a i) (D.b i) - dl D.y1 (D.a (i + 1)) (D.b (i + 1))) * tfun D.y1 := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left ht.le (by linarith)
    linarith
  · have : 0 ≤ (D.α i - dl D.y1 (D.a i) (D.b i) - dl D.y1 (D.a (i + 1)) (D.b (i + 1))) * tfun D.y1 :=
      mul_nonneg (by linarith) (by linarith)
    linarith

/-- (Q10) -/
theorem f_q10 {i j : ℤ} (hj : D.LE1 i j) (h23 : D.is4 i = false) (hα : D.α i ≤ 1.074)
    (h : (D.sm i ∧ ¬ D.ep i) ∨ (D.sm j ∧ ¬ D.ep j)) : a5 + b5 * D.α i < D.g i := by
  rw [D.g_of23 h23]
  rw [D.sm_LE1 hj, D.ep_LE1 hj] at h
  exact hQ.q10 _ _ _ _ _ _ _ (hD.w23 i h23) hα h

/-- (Q11) -/
theorem f_q11 {i j : ℤ} (hj : D.LE1 i j) (h23 : D.is4 i = false) (hs1 : D.sm i) (he1 : ¬ D.ep i)
    (hs2 : D.sm j) (he2 : ¬ D.ep j) (hα1 : 1.946 ≤ D.α i) (hα2 : D.α i ≤ 2.089) : 3 * eps < D.g i := by
  rw [D.g_of23 h23]
  rw [D.sm_LE1 hj] at hs2
  rw [D.ep_LE1 hj] at he2
  exact hQ.q11 _ _ _ _ _ _ _ (hD.w23 i h23) hs1 he1 hs2 he2 hα1 hα2

/-- (Q12) -/
theorem f_q12 (j : ℤ) (h : ¬ D.sm j) : D.ep j := hQ.q12 _ _ _ (hD.leaf j) h

end Facts

/-- The leaves of a quarter are small. -/
theorem qd_sm {i j : ℤ} (hj : D.LE1 i j) (hq : D.Qd i) : D.sm i ∧ D.sm j := by
  rw [D.sm_LE1 hj]
  obtain ⟨h1, h2, -, h4, h5⟩ := hq
  exact ⟨⟨h1, h5⟩, ⟨h2, h4⟩⟩

/-- A non-quarter with two small leaves has `y₄ ≥ 2h₋`. -/
theorem c_ge_of_not_qd {i j : ℤ} (hj : D.LE1 i j) (hq : ¬ D.Qd i) (hs1 : D.sm i) (hs2 : D.sm j) :
    2 * hm ≤ D.c i := by
  rw [D.sm_LE1 hj] at hs2
  by_contra h
  push Not at h
  exact hq ⟨hs1.1, hs2.1, h, hs2.2, hs1.2⟩

/-! ## Periodic sums -/

theorem sum_shift_one {n : ℕ} (f : ℤ → ℝ) (hf : ∀ i : ℤ, f (i + n) = f i) :
    ∑ i ∈ Finset.range n, f ((i : ℤ) + 1) = ∑ i ∈ Finset.range n, f i := by
  have h1 := Finset.sum_range_succ' (fun i : ℕ => f i) n
  have h2 := Finset.sum_range_succ (fun i : ℕ => f i) n
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h1
  have h3 : f (n : ℤ) = f 0 := by simpa using hf 0
  rw [h3] at h2
  linarith

/-- **Sums over a window**: for a function of period `n`, the sum over `s, s + 1, …, s + n - 1` is the sum over
`0, …, n - 1`. -/
theorem sum_window {n : ℕ} (f : ℤ → ℝ) (hf : ∀ i : ℤ, f (i + n) = f i) (s : ℤ) :
    ∑ i ∈ Finset.range n, f ((i : ℤ) + s) = ∑ i ∈ Finset.range n, f i := by
  induction s using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have := sum_shift_one (fun i => f (i + k)) (fun i => by rw [add_right_comm, hf])
    rw [← ih, ← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ring
  | pred k ih =>
    have := sum_shift_one (fun i => f (i + (-(k : ℤ) - 1))) (fun i => by rw [add_right_comm, hf])
    rw [← ih, ← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ring

theorem sum_range3 (f : ℤ → ℝ) (t : ℤ) :
    ∑ i ∈ Finset.range 3, f ((i : ℤ) + t) = f t + f (t + 1) + f (t + 2) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring_nf

theorem sum_range4 (f : ℤ → ℝ) (t : ℤ) :
    ∑ i ∈ Finset.range 4, f ((i : ℤ) + t) = f t + f (t + 1) + f (t + 2) + f (t + 3) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring_nf

theorem sum_range5 (f : ℤ → ℝ) (t : ℤ) :
    ∑ i ∈ Finset.range 5, f ((i : ℤ) + t) = f t + f (t + 1) + f (t + 2) + f (t + 3) + f (t + 4) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring_nf

theorem sum_range6 (f : ℤ → ℝ) (t : ℤ) :
    ∑ i ∈ Finset.range 6, f ((i : ℤ) + t) =
      f t + f (t + 1) + f (t + 2) + f (t + 3) + f (t + 4) + f (t + 5) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring_nf

section Periodic

variable {D} (hD : D.Valid)
include hD

theorem g_per (i : ℤ) : D.g (i + D.n) = D.g i := by
  unfold g
  rw [hD.per_is4, hD.per_a, hD.per_b, hD.per_c, hD.per_α, show i + D.n + 1 = (i + 1) + D.n by ring,
    hD.per_a, hD.per_b]

theorem Qd_per (i : ℤ) : D.Qd (i + D.n) ↔ D.Qd i := by
  unfold Qd
  rw [hD.per_a, hD.per_b, hD.per_c, show i + D.n + 1 = (i + 1) + D.n by ring, hD.per_a, hD.per_b]

theorem T_per (j : ℤ) : D.T (j + D.n) = D.T j := by
  unfold T
  rw [hD.per_a, hD.per_b]

/-- The sum of `g` over any window of length `n`. -/
theorem sum_g_window (t : ℤ) : ∑ i ∈ Finset.range D.n, D.g ((i : ℤ) + t) = ∑ i ∈ Finset.range D.n, D.g i :=
  sum_window D.g (g_per hD) t

theorem sum_α_window (t : ℤ) : ∑ i ∈ Finset.range D.n, D.α ((i : ℤ) + t) = 2 * π := by
  rw [sum_window D.α hD.per_α t, hD.sum_α]

/-- The number of 4-cells, as a sum over any window. -/
theorem sum_is4_window (t : ℤ) :
    ∑ i ∈ Finset.range D.n, (if D.is4 ((i : ℤ) + t) then (1 : ℝ) else 0) =
      ∑ i ∈ Finset.range D.n, (if D.is4 (i : ℤ) then (1 : ℝ) else 0) :=
  sum_window (fun i => if D.is4 i then (1 : ℝ) else 0) (fun i => by simp only [hD.per_is4]) t

end Periodic

/-! ## The estimate from (Q4), (Q7), (Q8) -/

/-- `Σ g ≥ a₅ k + 2π b₅ + (0.008 - b₅) · 0.606 · d`, with `k` the number of 4-cells and `d` the number of
23-cells. -/
theorem lower_sum {D : ClusterData} (hD : D.Valid) (hQ : ClusterClaims) :
    a5 * (∑ i ∈ Finset.range D.n, (if D.is4 (i : ℤ) then (1 : ℝ) else 0)) + 2 * π * b5 +
      (0.008 - b5) * 0.606 * (∑ i ∈ Finset.range D.n, (if D.is4 (i : ℤ) then (0 : ℝ) else 1)) ≤
      ∑ i ∈ Finset.range D.n, D.g i := by
  have hpt : ∀ i : ℤ, a5 * (if D.is4 i then (1 : ℝ) else 0) + b5 * D.α i +
      (0.008 - b5) * 0.606 * (if D.is4 i then (0 : ℝ) else 1) ≤ D.g i := by
    intro i
    cases h : D.is4 i
    · simp only [Bool.false_eq_true, if_false, mul_zero, zero_add, mul_one]
      have h1 := (f_q8 hD hQ (D.LE1_of_eq rfl) h).1
      have h2 := f_q4b hD hQ h
      unfold b5 at *
      nlinarith
    · simp only [if_true, mul_one, mul_zero, add_zero]
      exact (f_q7 hD hQ h).le
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range D.n) => hpt i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    hD.sum_α] at hsum
  linarith

/-! ## Cancellation (Step 1 of Section 5.6) -/

/-- **Step 1**: if every quarter with `g < 0` has a 23-cell as a neighbour, then `Σ g ≥ 0`: the quarter is
cancelled by the 3-cell at the common leaf (Q9), different quarters use different 3-cells, and the other cells
contribute `≥ 0` (Q5, Q8). -/
theorem cancel {D : ClusterData} (hD : D.Valid) (hQ : ClusterClaims)
    (h : ∀ i : ℤ, D.is4 i = true → D.Qd i → D.g i < 0 → D.is4 (i - 1) = false ∨ D.is4 (i + 1) = false) :
    0 ≤ ∑ i ∈ Finset.range D.n, D.g i := by
  classical
  set negQ : ℤ → Prop := fun i => D.is4 i = true ∧ D.Qd i ∧ D.g i < 0 with hnegQ
  have negQ_per : ∀ i : ℤ, negQ (i + D.n) ↔ negQ i := by
    intro i
    simp only [hnegQ, hD.per_is4, Qd_per hD, g_per hD]
  set bonus : ℤ → ℝ := fun i => if negQ i then (if D.is4 (i - 1) = false then D.T i else D.T (i + 1)) else 0
    with hbonus
  set chR : ℤ → ℝ := fun i => if D.is4 i = false ∧ negQ (i + 1) then D.T (i + 1) else 0 with hchR
  set chL : ℤ → ℝ := fun i => if D.is4 i = false ∧ negQ (i - 1) ∧ D.is4 (i - 2) = true then D.T i else 0
    with hchL
  -- the bonuses are paid by the 23-cells
  set F : ℤ → ℝ := fun i => if negQ i ∧ D.is4 (i - 1) = false then D.T i else 0 with hF
  set G : ℤ → ℝ := fun i => if negQ i ∧ D.is4 (i - 1) = true then D.T (i + 1) else 0 with hG
  have hFper : ∀ i : ℤ, F (i + D.n) = F i := by
    intro i
    simp only [hF, negQ_per, show i + D.n - 1 = (i - 1) + D.n by ring, hD.per_is4, T_per hD]
  have hGper : ∀ i : ℤ, G (i + D.n) = G i := by
    intro i
    simp only [hG, negQ_per, show i + D.n - 1 = (i - 1) + D.n by ring, show i + D.n + 1 = (i + 1) + D.n by ring,
      hD.per_is4, T_per hD]
  have hbonus_eq : ∀ i, bonus i = F i + G i := by
    intro i
    simp only [hbonus, hF, hG]
    by_cases h1 : negQ i
    · by_cases h2 : D.is4 (i - 1) = false
      · simp [h1, h2]
      · have h3 : D.is4 (i - 1) = true := by simpa using h2
        simp [h1, h3]
    · simp [h1]
  have hchR_eq : ∀ i, chR i = F (i + 1) := by
    intro i
    simp only [hchR, hF, show i + 1 - 1 = i by ring]
    by_cases h1 : D.is4 i = false ∧ negQ (i + 1)
    · rw [if_pos h1, if_pos ⟨h1.2, h1.1⟩]
    · rw [if_neg h1, if_neg (fun h' => h1 ⟨h'.2, h'.1⟩)]
  have hchL_eq : ∀ i, chL i = G (i - 1) := by
    intro i
    simp only [hchL, hG, show i - 1 - 1 = i - 2 by ring, show i - 1 + 1 = i by ring]
    by_cases h1 : negQ (i - 1) ∧ D.is4 (i - 2) = true
    · have h2 : D.is4 i = false := by
        rcases h (i - 1) h1.1.1 h1.1.2.1 h1.1.2.2 with h3 | h3
        · rw [show i - 1 - 1 = i - 2 by ring] at h3
          rw [h3] at h1
          exact absurd h1.2 (by simp)
        · rwa [show i - 1 + 1 = i by ring] at h3
      rw [if_pos ⟨h2, h1.1, h1.2⟩, if_pos h1]
    · rw [if_neg (fun h' => h1 ⟨h'.2.1, h'.2.2⟩), if_neg h1]
  have hsumR : ∑ i ∈ Finset.range D.n, chR i = ∑ i ∈ Finset.range D.n, F i := by
    simp only [hchR_eq]
    exact sum_window F hFper 1
  have hsumL : ∑ i ∈ Finset.range D.n, chL i = ∑ i ∈ Finset.range D.n, G i := by
    simp only [hchL_eq]
    have := sum_window G hGper (-1)
    simpa [sub_eq_add_neg] using this
  have hsumB : ∑ i ∈ Finset.range D.n, bonus i = ∑ i ∈ Finset.range D.n, F i + ∑ i ∈ Finset.range D.n, G i := by
    simp only [hbonus_eq, Finset.sum_add_distrib]
  -- every modified contribution is nonnegative
  have hpt : ∀ i : ℤ, 0 ≤ D.g i + bonus i - chR i - chL i := by
    intro i
    cases h4 : D.is4 i
    · -- a 23-cell pays at most its two 3-cells
      have hb : bonus i = 0 := by
        simp only [hbonus, hnegQ, h4]
        simp
      obtain ⟨-, h8, hT1, hT2⟩ := f_q8 hD hQ (D.LE1_of_eq rfl) h4
      have hR : chR i ≤ D.T (i + 1) := by
        simp only [hchR]
        split_ifs <;> linarith
      have hL : chL i ≤ D.T i := by
        simp only [hchL]
        split_ifs <;> linarith
      linarith
    · have hR : chR i = 0 := by simp [hchR, h4]
      have hL : chL i = 0 := by simp [hchL, h4]
      rw [hR, hL]
      by_cases hq : D.Qd i
      · by_cases hg : D.g i < 0
        · have hn : negQ i := ⟨h4, hq, hg⟩
          have h9 := (f_q9 hD hQ (D.LE1_of_eq rfl) h4).1 hq
          simp only [hbonus, if_pos hn]
          split_ifs with h1
          · linarith [h9.1]
          · linarith [h9.2]
        · have hb : bonus i = 0 := by
            simp only [hbonus]
            rw [if_neg (fun hn => hg hn.2.2)]
          push Not at hg
          linarith
      · have hb : bonus i = 0 := by
          simp only [hbonus]
          rw [if_neg (fun hn => hq hn.2.1)]
        have := (f_q5 hD hQ (D.LE1_of_eq rfl) h4 hq).1
        linarith
  have htot := Finset.sum_nonneg fun i (_ : i ∈ Finset.range D.n) => hpt i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsumB, hsumR, hsumL] at htot
  linarith

end ClusterData

end Cells

end Kepler
