import Mathlib.Data.Real.Basic
import Kepler.Tame.Reach

/-!
# (C2) Tame plane graphs: weights of faces

A weight of the faces of a graph is a list of real numbers along the list of the faces. `Adm`: every weight is at
least the weight `d` of its face. `wsum P`: the sum of the weights of the faces with the property `P`. The lemmas
are the steps of the bound: sums over the faces at a vertex, over a list of vertices no two of which lie on a
common face, and over the faces at none of them.
-/

set_option linter.unusedSimpArgs false

namespace Kepler.Tame

open Kepler.LP (frc sel band bor nb nth len BT frc_eq sel_true sel_false)

/-- The sum of the weights of the faces with the property `P`. -/
def wsum (P : Face → Bool) : List Face → List ℝ → ℝ
  | f :: fs, t :: ts => (if P f = true then t else 0) + wsum P fs ts
  | _, _ => 0

/-- Every weight is at least the weight `d` of its face. -/
def Adm : List Face → List ℝ → Prop
  | [], [] => True
  | f :: fs, t :: ts => (dW f.vs.length : ℝ) ≤ t ∧ Adm fs ts
  | _, _ => False

/-- The faces at the vertex `v`; its triangles; its other faces. -/
def atV (v : ℕ) : Face → Bool := fun f => decide (v ∈ f.vs)
def triV (v : ℕ) : Face → Bool := fun f => decide (v ∈ f.vs ∧ f.vs.length ≤ 3)
def bigV (v : ℕ) : Face → Bool := fun f => decide (v ∈ f.vs ∧ ¬ f.vs.length ≤ 3)

theorem wsum_cons (P : Face → Bool) (f : Face) (fs : List Face) (t : ℝ) (ts : List ℝ) :
    wsum P (f :: fs) (t :: ts) = (if P f = true then t else 0) + wsum P fs ts := rfl

theorem adm_cons {f : Face} {fs : List Face} {ts : List ℝ} (h : Adm (f :: fs) ts) :
    ∃ t ts', ts = t :: ts' ∧ (dW f.vs.length : ℝ) ≤ t ∧ Adm fs ts' := by
  cases ts with
  | nil => exact absurd h (by simp [Adm])
  | cons t ts' => exact ⟨t, ts', rfl, h.1, h.2⟩

theorem adm_nil {ts : List ℝ} (h : Adm [] ts) : ts = [] := by
  cases ts with
  | nil => rfl
  | cons t ts' => exact absurd h (by simp [Adm])

theorem wsum_nonneg (P : Face → Bool) : ∀ (fs : List Face) (ts : List ℝ), Adm fs ts → 0 ≤ wsum P fs ts := by
  intro fs
  induction fs with
  | nil => intro ts _; simp [wsum]
  | cons f fs ih =>
    intro ts h
    obtain ⟨t, ts', rfl, h1, h2⟩ := adm_cons h
    rw [wsum_cons]
    have h3 : (0 : ℝ) ≤ t := le_trans (Nat.cast_nonneg _) h1
    have h4 := ih ts' h2
    split_ifs <;> linarith

theorem wsum_mono {P Q : Face → Bool} (hPQ : ∀ f, P f = true → Q f = true) :
    ∀ (fs : List Face) (ts : List ℝ), Adm fs ts → wsum P fs ts ≤ wsum Q fs ts := by
  intro fs
  induction fs with
  | nil => intro ts _; simp [wsum]
  | cons f fs ih =>
    intro ts h
    obtain ⟨t, ts', rfl, h1, h2⟩ := adm_cons h
    rw [wsum_cons, wsum_cons]
    have h3 : (0 : ℝ) ≤ t := le_trans (Nat.cast_nonneg _) h1
    have h4 := ih ts' h2
    by_cases hP : P f = true
    · rw [if_pos hP, if_pos (hPQ f hP)]
      linarith
    · rw [if_neg hP]
      split_ifs <;> linarith

theorem adm_split : ∀ (N S : List Face) (ts : List ℝ), Adm (N ++ S) ts →
    ∃ tN tS, ts = tN ++ tS ∧ Adm N tN ∧ Adm S tS := by
  intro N
  induction N with
  | nil => intro S ts h; exact ⟨[], ts, rfl, trivial, h⟩
  | cons f N ih =>
    intro S ts h
    obtain ⟨t, ts', rfl, h1, h2⟩ := adm_cons h
    obtain ⟨tN, tS, e, h3, h4⟩ := ih S ts' h2
    exact ⟨t :: tN, tS, by rw [e]; rfl, ⟨h1, h3⟩, h4⟩

theorem wsum_append (P : Face → Bool) : ∀ (N : List Face) (tN : List ℝ) (S : List Face) (tS : List ℝ),
    Adm N tN → wsum P (N ++ S) (tN ++ tS) = wsum P N tN + wsum P S tS := by
  intro N
  induction N with
  | nil =>
    intro tN S tS h
    rw [adm_nil h]
    simp [wsum]
  | cons f N ih =>
    intro tN S tS h
    obtain ⟨t, ts', rfl, _, h2⟩ := adm_cons h
    show wsum P (f :: (N ++ S)) (t :: (ts' ++ tS)) = _
    rw [wsum_cons, wsum_cons, ih ts' S tS h2]
    ring

theorem wsum_at_split (v : ℕ) : ∀ (fs : List Face) (ts : List ℝ),
    wsum (atV v) fs ts = wsum (triV v) fs ts + wsum (bigV v) fs ts := by
  intro fs
  induction fs with
  | nil => intro ts; simp [wsum]
  | cons f fs ih =>
    intro ts
    cases ts with
    | nil => simp [wsum]
    | cons t ts' =>
      rw [wsum_cons, wsum_cons, wsum_cons, ih ts']
      by_cases hm : v ∈ f.vs
      · by_cases h3 : f.vs.length ≤ 3
        · simp [atV, triV, bigV, hm, h3]
          ring
        · simp [atV, triV, bigV, hm, h3]
          ring
      · simp [atV, triV, bigV, hm]

/-- The sum of the weights `d` of the faces of the list at the vertex `v`. -/
noncomputable def dAt (v : ℕ) (fs : List Face) : ℕ :=
  ((fs.filter (atV v)).map fun f => dW f.vs.length).sum

theorem dAt_cons (v : ℕ) (f : Face) (fs : List Face) :
    dAt v (f :: fs) = (if v ∈ f.vs then dW f.vs.length else 0) + dAt v fs := by
  unfold dAt
  by_cases hm : v ∈ f.vs
  · simp [List.filter_cons, atV, hm]
  · simp [List.filter_cons, atV, hm]

theorem dAt_le_big (v : ℕ) : ∀ (fs : List Face) (ts : List ℝ), Adm fs ts →
    (dAt v fs : ℝ) ≤ wsum (bigV v) fs ts := by
  intro fs
  induction fs with
  | nil => intro ts _; simp [dAt, wsum]
  | cons f fs ih =>
    intro ts h
    obtain ⟨t, ts', rfl, h1, h2⟩ := adm_cons h
    rw [wsum_cons, dAt_cons]
    have h4 := ih ts' h2
    push_cast
    by_cases hm : v ∈ f.vs
    · rw [if_pos hm]
      by_cases h3 : f.vs.length ≤ 3
      · have e : bigV v f = false := by simp [bigV, hm, h3]
        rw [e, dW_three _ h3]
        simp
        linarith
      · have e : bigV v f = true := by simp [bigV, hm, h3]
        rw [e]
        simp
        linarith
    · have e : bigV v f = false := by simp [bigV, hm]
      rw [if_neg hm, e]
      simp
      linarith

theorem big_ge (v : ℕ) : ∀ (fs : List Face) (ts : List ℝ), Adm fs ts →
    (2058 * tQ v fs + 4819 * tR v fs : ℝ) ≤ wsum (bigV v) fs ts := by
  intro fs
  induction fs with
  | nil => intro ts _; simp [tQ, tR, wsum]
  | cons f fs ih =>
    intro ts h
    obtain ⟨t, ts', rfl, h1, h2⟩ := adm_cons h
    rw [wsum_cons]
    have h4 := ih ts' h2
    by_cases hm : v ∈ f.vs
    · by_cases h3 : f.vs.length ≤ 3
      · have e : bigV v f = false := by simp [bigV, hm, h3]
        have e1 : tQ v (f :: fs) = tQ v fs := by
          have : ¬ f.vs.length = 4 := by omega
          simp [tQ, List.countP_cons, this]
        have e2 : tR v (f :: fs) = tR v fs := by
          have : ¬ 5 ≤ f.vs.length := by omega
          simp [tR, List.countP_cons, this]
        rw [e, e1, e2]
        simp
        linarith
      · have e : bigV v f = true := by simp [bigV, hm, h3]
        rw [e]
        simp only [if_true]
        by_cases h44 : f.vs.length = 4
        · have e1 : tQ v (f :: fs) = tQ v fs + 1 := by simp [tQ, List.countP_cons, hm, h44]
          have e2 : tR v (f :: fs) = tR v fs := by
            have : ¬ 5 ≤ f.vs.length := by omega
            simp [tR, List.countP_cons, this]
          rw [e1, e2]
          rw [h44, dW_four] at h1
          push_cast at h1 ⊢
          linarith
        · have h5 : 5 ≤ f.vs.length := by omega
          have e1 : tQ v (f :: fs) = tQ v fs := by simp [tQ, List.countP_cons, h44]
          have e2 : tR v (f :: fs) = tR v fs + 1 := by simp [tR, List.countP_cons, hm, h5]
          rw [e1, e2]
          have h6 : (4819 : ℝ) ≤ (dW f.vs.length : ℝ) := by exact_mod_cast (dW_big _ h5).1
          push_cast
          linarith
    · have e : bigV v f = false := by simp [bigV, hm]
      have e1 : tQ v (f :: fs) = tQ v fs := by simp [tQ, List.countP_cons, hm]
      have e2 : tR v (f :: fs) = tR v fs := by simp [tR, List.countP_cons, hm]
      rw [e, e1, e2]
      simp
      linarith

theorem dAt_of_tR_zero (v : ℕ) : ∀ fs : List Face, tR v fs = 0 → dAt v fs = 2058 * tQ v fs := by
  intro fs
  induction fs with
  | nil => intro _; simp [dAt, tQ]
  | cons f fs ih =>
    intro h
    rw [dAt_cons]
    by_cases hm : v ∈ f.vs
    · by_cases h5 : 5 ≤ f.vs.length
      · have : tR v (f :: fs) = tR v fs + 1 := by simp [tR, List.countP_cons, hm, h5]
        omega
      · have hR : tR v fs = 0 := by
          have : tR v (f :: fs) = tR v fs := by simp [tR, List.countP_cons, h5]
          omega
        rw [ih hR, if_pos hm]
        by_cases h44 : f.vs.length = 4
        · have e1 : tQ v (f :: fs) = tQ v fs + 1 := by simp [tQ, List.countP_cons, hm, h44]
          rw [e1, h44, dW_four]
          omega
        · have e1 : tQ v (f :: fs) = tQ v fs := by simp [tQ, List.countP_cons, h44]
          rw [e1, dW_three _ (by omega)]
          omega
    · have hR : tR v fs = 0 := by
        have : tR v (f :: fs) = tR v fs := by simp [tR, List.countP_cons, hm]
        omega
      have e1 : tQ v (f :: fs) = tQ v fs := by simp [tQ, List.countP_cons, hm]
      rw [ih hR, if_neg hm, e1]
      omega

/-! ## A list of vertices no two of which lie on a common face -/

/-- The number of the vertices of the list `L` on the face `f`. -/
def mL (L : List ℕ) (f : Face) : ℕ := L.countP fun v => decide (v ∈ f.vs)

theorem mL_le_one {L : List ℕ} {f : Face} (hn : L.Nodup)
    (hd : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ¬ (u ∈ f.vs ∧ v ∈ f.vs)) : mL L f ≤ 1 := by
  induction L with
  | nil => simp [mL]
  | cons u L ih =>
    have hn' := List.nodup_cons.mp hn
    have ih' := ih hn'.2 fun a ha b hb hab => hd a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hab
    unfold mL at ih' ⊢
    rw [List.countP_cons]
    by_cases hu : u ∈ f.vs
    · have hz : List.countP (fun v => decide (v ∈ f.vs)) L = 0 := by
        rw [List.countP_eq_zero]
        intro v hv
        have hne : u ≠ v := fun e => hn'.1 (e ▸ hv)
        have := hd u List.mem_cons_self v (List.mem_cons_of_mem _ hv) hne
        simpa using fun h => this ⟨hu, h⟩
      rw [hz]
      simp [hu]
    · simp [hu]
      exact ih'

theorem sum_ite_count (L : List ℕ) (f : Face) (t : ℝ) :
    (L.map fun v => if v ∈ f.vs then t else 0).sum = (mL L f : ℝ) * t := by
  induction L with
  | nil => simp [mL]
  | cons u L ih =>
    rw [List.map_cons, List.sum_cons, ih]
    unfold mL
    rw [List.countP_cons]
    by_cases hu : u ∈ f.vs
    · simp [hu]
      ring
    · simp [hu]

theorem sum_ite_count_nat (L : List ℕ) (f : Face) (d : ℕ) :
    (L.map fun v => if v ∈ f.vs then d else 0).sum = mL L f * d := by
  induction L with
  | nil => simp [mL]
  | cons u L ih =>
    rw [List.map_cons, List.sum_cons, ih]
    unfold mL
    rw [List.countP_cons]
    by_cases hu : u ∈ f.vs
    · simp [hu]
      ring
    · simp [hu]

/-- The sum of the weights `d` of the faces of the list at no vertex of `L`. -/
noncomputable def dOff (L : List ℕ) (fs : List Face) : ℕ :=
  ((fs.filter fun f => decide (mL L f = 0)).map fun f => dW f.vs.length).sum

theorem dOff_cons (L : List ℕ) (f : Face) (fs : List Face) :
    dOff L (f :: fs) = (if mL L f = 0 then dW f.vs.length else 0) + dOff L fs := by
  unfold dOff
  by_cases hm : mL L f = 0
  · simp [List.filter_cons, hm]
  · simp [List.filter_cons, hm]

theorem dOff_append (L : List ℕ) (a b : List Face) : dOff L (a ++ b) = dOff L a + dOff L b := by
  simp [dOff, List.filter_append]

/-- The weights at the vertices of `L`, and the weights `d` of the faces at none of them, are at most the sum
of all weights. -/
theorem sum_at_le (L : List ℕ) : ∀ (fs : List Face) (ts : List ℝ), Adm fs ts → (∀ f ∈ fs, mL L f ≤ 1) →
    (L.map fun v => wsum (atV v) fs ts).sum + (dOff L fs : ℝ) ≤ wsum (fun _ => true) fs ts := by
  intro fs
  induction fs with
  | nil => intro ts _ _; simp [wsum, dOff]
  | cons f fs ih =>
    intro ts h hm
    obtain ⟨t, ts', rfl, h1, h2⟩ := adm_cons h
    have h4 := ih ts' h2 fun g hg => hm g (List.mem_cons_of_mem _ hg)
    have e : (L.map fun v => wsum (atV v) (f :: fs) (t :: ts')).sum =
        (L.map fun v => if v ∈ f.vs then t else 0).sum + (L.map fun v => wsum (atV v) fs ts').sum := by
      rw [← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro v _
      rw [wsum_cons]
      simp [atV]
    rw [e, sum_ite_count, wsum_cons, dOff_cons]
    have h3 : (0 : ℝ) ≤ t := le_trans (Nat.cast_nonneg _) h1
    have hmf := hm f List.mem_cons_self
    push_cast
    rcases Nat.eq_zero_or_pos (mL L f) with h0 | h0
    · rw [h0, if_pos rfl]
      simp
      linarith
    · have e1 : mL L f = 1 := by omega
      rw [e1, if_neg (by omega)]
      simp
      linarith

/-- The weights `d` of the faces at the vertices of `L` and at none of them add up to all weights `d`. -/
theorem sum_dAt (L : List ℕ) : ∀ fs : List Face, (∀ f ∈ fs, mL L f ≤ 1) →
    (L.map fun v => dAt v fs).sum + dOff L fs = (fs.map fun f => dW f.vs.length).sum := by
  intro fs
  induction fs with
  | nil => intro _; simp [dAt, dOff]
  | cons f fs ih =>
    intro hm
    have h4 := ih fun g hg => hm g (List.mem_cons_of_mem _ hg)
    have e : (L.map fun v => dAt v (f :: fs)).sum =
        (L.map fun v => if v ∈ f.vs then dW f.vs.length else 0).sum + (L.map fun v => dAt v fs).sum := by
      rw [← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro v _
      rw [dAt_cons]
    rw [e, sum_ite_count_nat, dOff_cons, List.map_cons, List.sum_cons]
    have hmf := hm f List.mem_cons_self
    rcases Nat.eq_zero_or_pos (mL L f) with h0 | h0
    · rw [h0, if_pos rfl]
      omega
    · have e1 : mL L f = 1 := by omega
      rw [e1, if_neg (by omega)]
      omega

end Kepler.Tame
