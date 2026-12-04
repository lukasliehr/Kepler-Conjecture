import Kepler.Tame.GainTable

/-!
# (C2) Tame plane graphs: the graphs below a graph

* `PG.WF M s`: the faces of the graph `s` have correct codes and vertices below `s.nv ≤ 15`; the final faces
  have 3 to `M` vertices; `s.base` is the sum of their weights `d`.
* `Reach M s g`: the graph `g` arises from `s` by steps of the generation of the series `M`.
* `child_facts`: a step adds one final face and replaces the face that is filled by the faces cut off.
* `reach_facts`: below a graph, its final faces persist; a vertex without nonfinal faces keeps exactly its
  faces; the number of faces at a vertex does not decrease.
-/

set_option linter.unusedSimpArgs false

namespace Kepler.Tame

open Kepler.LP (frc sel band bor nb nth len BT frc_eq sel_true sel_false)

/-- A well formed graph of the series `M`. -/
structure PG.WF (M : ℕ) (s : PG) : Prop where
  nv15 : s.nv ≤ 15
  fin : ∀ f ∈ s.fin, f.WF ∧ (∀ v ∈ f.vs, v < s.nv) ∧ 3 ≤ f.vs.length ∧ f.vs.length ≤ M
  non : ∀ f ∈ s.non, f.WF ∧ (∀ v ∈ f.vs, v < s.nv) ∧ f.vs ≠ []
  base : s.base = (s.fin.map fun f => dW f.vs.length).sum

/-- The graph `g` arises from `s` by steps of the generation: the candidates of the sizes `3, ..., M` for the
chosen face and vertex. -/
inductive Reach (M : ℕ) : PG → PG → Prop where
  | refl (s : PG) : Reach M s s
  | step {s c g : PG} {ch : Chosen} (hc : chosen s = some ch) (hk : c ∈ kidsRange s ch (M - 2) 3)
      (hr : Reach M c g) : Reach M s g

/-! ## The candidates of a graph -/

theorem mem_kidsOf {s : PG} {ch : Chosen} {n : ℕ} {c : PG} :
    ∀ ds : List ℕ, c ∈ kidsOf s ch n ds → ∃ desc ∈ ds, cand s ch.ys ch.L ch.rest n desc = some c := by
  intro ds
  induction ds with
  | nil => intro h; exact absurd h List.not_mem_nil
  | cons d ds ih =>
    intro h
    have e : kidsOf s ch n (d :: ds) =
        (match cand s ch.ys ch.L ch.rest n d with
          | none => kidsOf s ch n ds
          | some x => x :: kidsOf s ch n ds) := rfl
    rw [e] at h
    cases hc : cand s ch.ys ch.L ch.rest n d with
    | none =>
      rw [hc] at h
      obtain ⟨desc, hd, hx⟩ := ih h
      exact ⟨desc, List.mem_cons_of_mem _ hd, hx⟩
    | some x =>
      rw [hc] at h
      rcases List.mem_cons.mp h with h0 | h0
      · exact ⟨d, List.mem_cons_self, by rw [hc, h0]⟩
      · obtain ⟨desc, hd, hx⟩ := ih h0
        exact ⟨desc, List.mem_cons_of_mem _ hd, hx⟩

theorem mem_kidsRange {s : PG} {ch : Chosen} {c : PG} :
    ∀ (k n : ℕ), c ∈ kidsRange s ch k n →
      ∃ m desc, n ≤ m ∧ m < n + k ∧ desc ∈ cands ch.L m ∧ cand s ch.ys ch.L ch.rest m desc = some c := by
  intro k
  induction k with
  | zero => intro n h; exact absurd h List.not_mem_nil
  | succ k ih =>
    intro n h
    have e : kidsRange s ch (k + 1) n = kidsOf s ch n (cands ch.L n) ++ kidsRange s ch k (n + 1) := rfl
    rw [e, List.mem_append] at h
    rcases h with h0 | h0
    · obtain ⟨desc, hd, hx⟩ := mem_kidsOf _ h0
      exact ⟨n, desc, Nat.le_refl n, by omega, hd, hx⟩
    · obtain ⟨m, desc, h1, h2, hd, hx⟩ := ih (n + 1) h0
      exact ⟨m, desc, by omega, by omega, hd, hx⟩

theorem kidsRange_split (s : PG) (ch : Chosen) :
    ∀ (j k n : ℕ), kidsRange s ch (j + k) n = kidsRange s ch j n ++ kidsRange s ch k (n + j) := by
  intro j
  induction j with
  | zero =>
    intro k n
    simp [kidsRange]
  | succ j ih =>
    intro k n
    have e1 : j + 1 + k = (j + k) + 1 := by omega
    have e2 : n + (j + 1) = n + 1 + j := by omega
    rw [e1, e2]
    show kidsOf s ch n (cands ch.L n) ++ kidsRange s ch (j + k) (n + 1) =
      (kidsOf s ch n (cands ch.L n) ++ kidsRange s ch j (n + 1)) ++ kidsRange s ch k (n + 1 + j)
    rw [ih k (n + 1), List.append_assoc]

/-! ## A step -/

/-- What a step does to the faces. -/
structure StepFacts (s c : PG) (ch : Chosen) (m : ℕ) (F : Face) (vs : List ℕ) (cuts : List Face) : Prop where
  perm : s.non.Perm (F :: ch.rest)
  ys : ∀ v, v ∈ ch.ys ↔ v ∈ F.vs
  fin : c.fin = mkF vs :: s.fin
  non : c.non = ch.rest ++ cuts
  len : vs.length = m
  nv_le : s.nv ≤ c.nv
  nv15 : c.nv ≤ 15
  base : c.base = s.base + dW m
  new : ∀ v ∈ vs, v ∈ F.vs ∨ (s.nv ≤ v ∧ v < c.nv)
  cutsOK : ∀ f ∈ cuts, f.WF ∧ f.vs ≠ [] ∧ ∀ v ∈ f.vs, v ∈ F.vs ∨ (s.nv ≤ v ∧ v < c.nv)
  cover : ∀ v ∈ F.vs, v ∈ vs ∨ ∃ f ∈ cuts, v ∈ f.vs
  fmask : ch.fmask = maskOf F.vs

theorem child_facts {M : ℕ} {s c : PG} (hw : s.WF M) {ch : Chosen} (hc : chosen s = some ch) {m desc : ℕ}
    (hm : 3 ≤ m) (hd : desc ∈ cands ch.L m) (hcand : cand s ch.ys ch.L ch.rest m desc = some c) :
    ∃ F vs cuts, StepFacts s c ch m F vs cuts := by
  obtain ⟨F, p, hperm, hys, hL, hfm⟩ := chosen_spec hc
  have hF : F ∈ s.non := hperm.mem_iff.mpr List.mem_cons_self
  obtain ⟨hFw, hFv, hFne⟩ := hw.non F hF
  have hlen : ch.L = ch.ys.length := by
    rw [hL, Face.len_eq hFw, hys, length_rot]
  have hmem : ∀ v, v ∈ ch.ys ↔ v ∈ F.vs := fun v => by rw [hys]; exact mem_rot F.vs p v
  have hys16 : ∀ v ∈ ch.ys, v < 16 := fun v hv => by
    have := hFv v ((hmem v).mp hv)
    have := hw.nv15
    omega
  have hne : ch.ys ≠ [] := by
    intro h0
    have h1 : ch.ys.length = F.vs.length := by rw [hys, length_rot]
    rw [h0] at h1
    exact hFne (List.eq_nil_of_length_eq_zero h1.symm)
  have hdesc := cands_ok ch.L m desc hd
  rw [hlen] at hcand hdesc
  obtain ⟨vs, cuts, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    cand_spec hcand hys16 hne hw.nv15 hdesc (by omega)
  refine ⟨F, vs, cuts, ⟨hperm, hmem, h1, h2, h3, h4, h5, h6, ?_, ?_, ?_, ?_⟩⟩
  · intro v hv
    rcases h7 v hv with h0 | h0
    · exact Or.inl ((hmem v).mp h0)
    · exact Or.inr h0
  · intro f hf
    obtain ⟨g1, g2, g3⟩ := h8 f hf
    refine ⟨g1, g2, fun v hv => ?_⟩
    rcases g3 v hv with h0 | h0
    · exact Or.inl ((hmem v).mp h0)
    · exact Or.inr h0
  · intro v hv
    exact h9 v ((hmem v).mpr hv)
  · rw [hfm]
    exact Face.mask_eq hFw

theorem dW_three (n : ℕ) (h : n ≤ 3) : dW n = 0 := by
  show sel (Nat.ble n 3) 0 _ = 0
  rw [ble_true h, sel_true]

theorem dW_four : dW 4 = 2058 := rfl

theorem dW_big (n : ℕ) (h : 5 ≤ n) : 4819 ≤ dW n ∧ dW n ≤ 7120 := by
  have e : dW n = sel (Nat.ble n 3) 0 (sel (Nat.beq n 4) 2058 (sel (Nat.beq n 5) 4819 7120)) := rfl
  rw [e, ble_false (by omega), sel_false, beq_false (by omega), sel_false]
  by_cases h5 : n = 5
  · rw [beq_true h5, sel_true]
    omega
  · rw [beq_false h5, sel_false]
    omega

theorem dW_mono {n m : ℕ} (h : n ≤ m) : dW n ≤ dW m := by
  rcases Nat.lt_or_ge n 4 with h1 | h1
  · rw [dW_three n (by omega)]
    exact Nat.zero_le _
  · rcases Nat.lt_or_ge m 5 with h2 | h2
    · have e1 : n = 4 := by omega
      have e2 : m = 4 := by omega
      rw [e1, e2]
    · rcases Nat.lt_or_ge n 5 with h3 | h3
      · have e1 : n = 4 := by omega
        rw [e1, dW_four]
        have := (dW_big m h2).1
        omega
      · have e : ∀ k, 5 ≤ k → dW k = if k = 5 then 4819 else 7120 := by
          intro k hk
          have e0 : dW k = sel (Nat.ble k 3) 0 (sel (Nat.beq k 4) 2058 (sel (Nat.beq k 5) 4819 7120)) := rfl
          rw [e0, ble_false (by omega), sel_false, beq_false (by omega), sel_false]
          by_cases h5 : k = 5
          · rw [beq_true h5, sel_true, if_pos h5]
          · rw [beq_false h5, sel_false, if_neg h5]
        rw [e n h3, e m h2]
        split_ifs <;> omega

/-- A step keeps a graph well formed. -/
theorem child_WF {M : ℕ} {s c : PG} (hw : s.WF M) {ch : Chosen} {m : ℕ} {F : Face} {vs : List ℕ}
    {cuts : List Face} (hs : StepFacts s c ch m F vs cuts) (hm : 3 ≤ m ∧ m ≤ M) : c.WF M := by
  have hF : F ∈ s.non := hs.perm.mem_iff.mpr List.mem_cons_self
  obtain ⟨hFw, hFv, _⟩ := hw.non F hF
  have hvs : ∀ v ∈ vs, v < c.nv := by
    intro v hv
    rcases hs.new v hv with h0 | h0
    · have := hFv v h0
      have := hs.nv_le
      omega
    · exact h0.2
  refine ⟨hs.nv15, ?_, ?_, ?_⟩
  · intro f hf
    rw [hs.fin] at hf
    rcases List.mem_cons.mp hf with h0 | h0
    · rw [h0]
      refine ⟨mkF_WF vs fun v hv => ?_, hvs, ?_, ?_⟩
      · have := hvs v hv
        have := hs.nv15
        omega
      · show 3 ≤ vs.length
        rw [hs.len]; exact hm.1
      · show vs.length ≤ M
        rw [hs.len]; exact hm.2
    · obtain ⟨g1, g2, g3, g4⟩ := hw.fin f h0
      exact ⟨g1, fun v hv => Nat.lt_of_lt_of_le (g2 v hv) hs.nv_le, g3, g4⟩
  · intro f hf
    rw [hs.non] at hf
    rcases List.mem_append.mp hf with h0 | h0
    · have hfs : f ∈ s.non := hs.perm.mem_iff.mpr (List.mem_cons_of_mem _ h0)
      obtain ⟨g1, g2, g3⟩ := hw.non f hfs
      exact ⟨g1, fun v hv => Nat.lt_of_lt_of_le (g2 v hv) hs.nv_le, g3⟩
    · obtain ⟨g1, g2, g3⟩ := hs.cutsOK f h0
      refine ⟨g1, fun v hv => ?_, g2⟩
      rcases g3 v hv with h1 | h1
      · have := hFv v h1
        have := hs.nv_le
        omega
      · exact h1.2
  · rw [hs.base, hs.fin, List.map_cons, List.sum_cons, hw.base]
    show _ = dW vs.length + _
    rw [hs.len]
    omega

/-- The faces at a vertex after a step. -/
theorem step_vertex {M : ℕ} {s c : PG} (hw : s.WF M) {ch : Chosen} {m : ℕ} {F : Face} {vs : List ℕ}
    {cuts : List Face} (hs : StepFacts s c ch m F vs cuts) {v : ℕ} (hv : v < s.nv) :
    (v ∉ F.vs → v ∉ vs ∧ cntV v c.non = cntV v s.non) ∧
      cntV v s.fin + cntV v s.non ≤ cntV v c.fin + cntV v c.non := by
  have hnon : cntV v s.non = cntV v ch.rest + if v ∈ F.vs then 1 else 0 := by
    rw [cntV_perm v hs.perm, cntV_cons]
  have hcnon : cntV v c.non = cntV v ch.rest + cntV v cuts := by
    rw [hs.non, cntV_append]
  have hcfin : cntV v c.fin = cntV v s.fin + if v ∈ vs then 1 else 0 := by
    rw [hs.fin, cntV_cons]
    rfl
  constructor
  · intro hvF
    have h1 : v ∉ vs := by
      intro h0
      rcases hs.new v h0 with h2 | h2
      · exact hvF h2
      · omega
    have h2 : cntV v cuts = 0 := by
      apply cntV_zero_of
      intro f hf h0
      rcases (hs.cutsOK f hf).2.2 v h0 with h3 | h3
      · exact hvF h3
      · omega
    refine ⟨h1, ?_⟩
    rw [hcnon, hnon, h2, if_neg hvF]
  · rw [hcnon, hnon, hcfin]
    by_cases hvF : v ∈ F.vs
    · rw [if_pos hvF]
      rcases hs.cover v hvF with h0 | ⟨f, hf, h0⟩
      · rw [if_pos h0]
        omega
      · have : 0 < cntV v cuts := List.countP_pos_iff.mpr ⟨f, hf, by simpa using h0⟩
        split_ifs <;> omega
    · rw [if_neg hvF]
      split_ifs <;> omega

/-! ## The graphs below a graph -/

/-- A candidate of a graph, with the data of its step. -/
theorem child_step {M : ℕ} {s c : PG} (hw : s.WF M) {ch : Chosen} (hc : chosen s = some ch) {k : ℕ}
    (hk : c ∈ kidsRange s ch k 3) (hkM : k ≤ M - 2) :
    ∃ m F vs cuts, 3 ≤ m ∧ m < 3 + k ∧ m ≤ M ∧ StepFacts s c ch m F vs cuts := by
  obtain ⟨m, desc, h1, h2, hd, hx⟩ := mem_kidsRange k 3 hk
  obtain ⟨F, vs, cuts, hs⟩ := child_facts hw hc h1 hd hx
  exact ⟨m, F, vs, cuts, h1, h2, by omega, hs⟩

theorem reach_facts {M : ℕ} {s g : PG} (hr : Reach M s g) (hw : s.WF M) :
    g.WF M ∧ s.nv ≤ g.nv ∧ ∃ N, g.fin = N ++ s.fin ∧
      ∀ v, v < s.nv → (cntV v s.non = 0 → cntV v N = 0 ∧ cntV v g.non = 0) ∧
        cntV v s.fin + cntV v s.non ≤ cntV v g.fin + cntV v g.non := by
  induction hr with
  | refl s =>
    refine ⟨hw, Nat.le_refl _, [], rfl, fun v _ => ⟨fun h => ⟨rfl, h⟩, Nat.le_refl _⟩⟩
  | @step s c g ch hc hk _ ih =>
    obtain ⟨m, F, vs, cuts, hm1, hm2, hm3, hs⟩ := child_step hw hc hk (Nat.le_refl _)
    have hwc := child_WF hw hs ⟨hm1, hm3⟩
    obtain ⟨hwg, hnv, N, hN, hv⟩ := ih hwc
    refine ⟨hwg, Nat.le_trans hs.nv_le hnv, N ++ [mkF vs], ?_, ?_⟩
    · rw [hN, hs.fin, List.append_assoc]
      rfl
    · intro v hvs
      have hvc : v < c.nv := Nat.lt_of_lt_of_le hvs hs.nv_le
      obtain ⟨h1, h2⟩ := hv v hvc
      obtain ⟨h3, h4⟩ := step_vertex hw hs hvs
      refine ⟨fun h0 => ?_, Nat.le_trans h4 h2⟩
      have hF : F ∈ s.non := hs.perm.mem_iff.mpr List.mem_cons_self
      have hvF : v ∉ F.vs := cntV_eq_zero h0 F hF
      obtain ⟨h5, h6⟩ := h3 hvF
      obtain ⟨h7, h8⟩ := h1 (by rw [h6]; exact h0)
      refine ⟨?_, h8⟩
      rw [cntV_append, h7, cntV_cons]
      show 0 + (0 + if v ∈ vs then 1 else 0) = 0
      rw [if_neg h5]

end Kepler.Tame
