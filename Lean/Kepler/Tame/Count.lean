import Kepler.Tame.Step

/-!
# (C2) Tame plane graphs: the data of a vertex and the sets of the bound

* `cntV`, `tP`, `tQ`, `tR`: the numbers of faces of a list at a vertex, and of its triangles, quadrilaterals and
  larger faces. `fmOf`: the set of the positions of the faces at a vertex.
* `countAt_eq`, `finData_eq`, `vdata_eq`: the kernel code computes these numbers for faces with correct codes.
* `SetFacts`: what the loop `setGain` establishes for the vertices of the set `S`: they are vertices with a gain,
  no two of them lie on a common final face, at most one of them lies on a nonfinal face (`setGain_spec`).
-/

set_option linter.unusedSimpArgs false

namespace Kepler.Tame

open Kepler.LP (frc sel band bor nb nth len BT frc_eq sel_true sel_false)

/-! ## Comparisons of the kernel code -/

theorem ble_true {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq_true_of_le h

theorem ble_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hb : Nat.ble a b with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true hb) h

theorem blt_true {a b : ℕ} (h : a < b) : Nat.blt a b = true := Nat.blt_eq.mpr h

theorem blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hb : Nat.blt a b with
  | false => rfl
  | true => exact absurd (Nat.blt_eq.mp hb) h

theorem beq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := (nbeq_iff a b).mpr h

theorem beq_false {a b : ℕ} (h : ¬ a = b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd ((nbeq_iff a b).mp hb) h

/-! ## The faces at a vertex -/

/-- The number of the faces of the list at the vertex `v`. -/
def cntV (v : ℕ) (fs : List Face) : ℕ := fs.countP fun f => decide (v ∈ f.vs)

/-- The number of the triangles at `v`. -/
def tP (v : ℕ) (fs : List Face) : ℕ := fs.countP fun f => decide (v ∈ f.vs ∧ f.vs.length ≤ 3)

/-- The number of the quadrilaterals at `v`. -/
def tQ (v : ℕ) (fs : List Face) : ℕ := fs.countP fun f => decide (v ∈ f.vs ∧ f.vs.length = 4)

/-- The number of the faces with at least five vertices at `v`. -/
def tR (v : ℕ) (fs : List Face) : ℕ := fs.countP fun f => decide (v ∈ f.vs ∧ 5 ≤ f.vs.length)

/-- The set of the positions, from `j` on, of the faces at `v`. -/
def fmOf (v : ℕ) : List Face → ℕ → ℕ
  | [], _ => 0
  | f :: fs, j => (if v ∈ f.vs then 1 <<< j else 0) ||| fmOf v fs (j + 1)

theorem cntV_eq (v : ℕ) (fs : List Face) : cntV v fs = tP v fs + tQ v fs + tR v fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [cntV, tP, tQ, tR, List.countP_cons] at ih ⊢
    rw [ih]
    by_cases hm : v ∈ f.vs
    · rcases Nat.lt_or_ge f.vs.length 4 with h | h
      · have h1 : f.vs.length ≤ 3 := by omega
        have h2 : ¬ f.vs.length = 4 := by omega
        have h3 : ¬ 5 ≤ f.vs.length := by omega
        simp [hm, h1, h2, h3]
        omega
      · rcases Nat.eq_or_lt_of_le h with h4 | h4
        · have h1 : ¬ f.vs.length ≤ 3 := by omega
          have h2 : f.vs.length = 4 := h4.symm
          have h3 : ¬ 5 ≤ f.vs.length := by omega
          simp [hm, h1, h2, h3]
          omega
        · have h1 : ¬ f.vs.length ≤ 3 := by omega
          have h2 : ¬ f.vs.length = 4 := by omega
          have h3 : 5 ≤ f.vs.length := by omega
          simp [hm, h1, h2, h3]
          omega
    · simp [hm]

theorem cntV_append (v : ℕ) (a b : List Face) : cntV v (a ++ b) = cntV v a + cntV v b := by
  simp [cntV, List.countP_append]

theorem tP_append (v : ℕ) (a b : List Face) : tP v (a ++ b) = tP v a + tP v b := by
  simp [tP, List.countP_append]

theorem tQ_append (v : ℕ) (a b : List Face) : tQ v (a ++ b) = tQ v a + tQ v b := by
  simp [tQ, List.countP_append]

theorem tR_append (v : ℕ) (a b : List Face) : tR v (a ++ b) = tR v a + tR v b := by
  simp [tR, List.countP_append]

theorem cntV_cons (v : ℕ) (f : Face) (fs : List Face) :
    cntV v (f :: fs) = cntV v fs + if v ∈ f.vs then 1 else 0 := by
  simp [cntV, List.countP_cons]

theorem cntV_perm (v : ℕ) {a b : List Face} (h : a.Perm b) : cntV v a = cntV v b :=
  h.countP_eq _

theorem cntV_eq_zero {v : ℕ} {fs : List Face} (h : cntV v fs = 0) : ∀ f ∈ fs, v ∉ f.vs := by
  intro f hf hv
  have : 0 < cntV v fs := List.countP_pos_iff.mpr ⟨f, hf, by simpa using hv⟩
  omega

theorem cntV_zero_of {v : ℕ} {fs : List Face} (h : ∀ f ∈ fs, v ∉ f.vs) : cntV v fs = 0 := by
  rw [cntV, List.countP_eq_zero]
  intro f hf
  simpa using h f hf

theorem countAt_eq (v : ℕ) (hv : v < 16) (fs : List Face) (hfs : ∀ f ∈ fs, f.WF) :
    countAt v fs = cntV v fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have e : countAt v (f :: fs) = sel (f.has v) (Nat.add (countAt v fs) 1) (countAt v fs) := rfl
    rw [e, ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg)), Face.has_eq (hfs f List.mem_cons_self) hv,
      cntV_cons]
    by_cases hm : v ∈ f.vs
    · rw [decide_eq_true hm, sel_true, if_pos hm]
    · rw [decide_eq_false hm, sel_false, if_neg hm]
      rfl

theorem finData_eq {α : Type} (v : ℕ) (hv : v < 16) (fs : List Face) (hfs : ∀ f ∈ fs, f.WF) :
    ∀ (j p q r fm : ℕ) (K : ℕ → ℕ → ℕ → ℕ → α),
      finData v fs j p q r fm K = K (p + tP v fs) (q + tQ v fs) (r + tR v fs) (fm ||| fmOf v fs j) := by
  induction fs with
  | nil =>
    intro j p q r fm K
    show K p q r fm = _
    simp [tP, tQ, tR, fmOf]
  | cons f fs ih =>
    intro j p q r fm K
    have hf := hfs f List.mem_cons_self
    have ih' := ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
    have e : finData v (f :: fs) j p q r fm K =
        sel (f.has v)
          (sel (Nat.ble f.len 3)
            (finData v fs (Nat.add j 1) (Nat.add p 1) q r (Nat.lor fm (Nat.shiftLeft 1 j)) K)
            (sel (Nat.beq f.len 4)
              (finData v fs (Nat.add j 1) p (Nat.add q 1) r (Nat.lor fm (Nat.shiftLeft 1 j)) K)
              (finData v fs (Nat.add j 1) p q (Nat.add r 1) (Nat.lor fm (Nat.shiftLeft 1 j)) K)))
          (finData v fs (Nat.add j 1) p q r fm K) := rfl
    rw [e, Face.has_eq hf hv, Face.len_eq hf]
    have efm : fmOf v (f :: fs) j = (if v ∈ f.vs then 1 <<< j else 0) ||| fmOf v fs (j + 1) := rfl
    by_cases hm : v ∈ f.vs
    · rw [decide_eq_true hm, sel_true, efm, if_pos hm]
      have eor : Nat.lor fm (Nat.shiftLeft 1 j) ||| fmOf v fs (Nat.add j 1) =
          fm ||| (1 <<< j ||| fmOf v fs (j + 1)) := by
        show (fm ||| 1 <<< j) ||| fmOf v fs (j + 1) = _
        rw [Nat.or_assoc]
      by_cases h3 : f.vs.length ≤ 3
      · rw [ble_true h3, sel_true, ih', eor]
        have e1 : tP v (f :: fs) = tP v fs + 1 := by simp [tP, List.countP_cons, hm, h3]
        have e2 : tQ v (f :: fs) = tQ v fs := by
          have : ¬ f.vs.length = 4 := by omega
          simp [tQ, List.countP_cons, this]
        have e3 : tR v (f :: fs) = tR v fs := by
          have : ¬ 5 ≤ f.vs.length := by omega
          simp [tR, List.countP_cons, this]
        rw [e1, e2, e3]
        have e4 : Nat.add p 1 + tP v fs = p + (tP v fs + 1) := by rw [nadd]; omega
        rw [e4]
      · rw [ble_false h3, sel_false]
        by_cases h4 : f.vs.length = 4
        · rw [beq_true h4, sel_true, ih', eor]
          have e1 : tP v (f :: fs) = tP v fs := by simp [tP, List.countP_cons, h3]
          have e2 : tQ v (f :: fs) = tQ v fs + 1 := by simp [tQ, List.countP_cons, hm, h4]
          have e3 : tR v (f :: fs) = tR v fs := by
            have : ¬ 5 ≤ f.vs.length := by omega
            simp [tR, List.countP_cons, this]
          rw [e1, e2, e3]
          have e4 : Nat.add q 1 + tQ v fs = q + (tQ v fs + 1) := by rw [nadd]; omega
          rw [e4]
        · rw [beq_false h4, sel_false, ih', eor]
          have h5 : 5 ≤ f.vs.length := by omega
          have e1 : tP v (f :: fs) = tP v fs := by simp [tP, List.countP_cons, h3]
          have e2 : tQ v (f :: fs) = tQ v fs := by simp [tQ, List.countP_cons, h4]
          have e3 : tR v (f :: fs) = tR v fs + 1 := by simp [tR, List.countP_cons, hm, h5]
          rw [e1, e2, e3]
          have e4 : Nat.add r 1 + tR v fs = r + (tR v fs + 1) := by rw [nadd]; omega
          rw [e4]
    · rw [decide_eq_false hm, sel_false, ih', efm, if_neg hm, Nat.zero_or]
      have e1 : tP v (f :: fs) = tP v fs := by simp [tP, List.countP_cons, hm]
      have e2 : tQ v (f :: fs) = tQ v fs := by simp [tQ, List.countP_cons, hm]
      have e3 : tR v (f :: fs) = tR v fs := by simp [tR, List.countP_cons, hm]
      rw [e1, e2, e3]

/-- The data of a vertex, as the kernel computes them. -/
theorem vdata_eq {α : Type} (s : PG) (v : ℕ) (hv : v < 16) (hfin : ∀ f ∈ s.fin, f.WF)
    (hnon : ∀ f ∈ s.non, f.WF) (K : ℕ → ℕ → ℕ → ℕ → ℕ → α) :
    vdata s v K = K (tP v s.fin) (tQ v s.fin) (tR v s.fin) (cntV v s.non) (fmOf v s.fin 0) := by
  unfold vdata
  rw [finData_eq v hv s.fin hfin, countAt_eq v hv s.non hnon]
  simp

/-! ## Sets of positions -/

theorem testBit_fmOf (v : ℕ) (fs : List Face) : ∀ (j b : ℕ),
    (fmOf v fs j).testBit b = true ↔ ∃ i, ∃ h : i < fs.length, b = j + i ∧ v ∈ (fs[i]).vs := by
  induction fs with
  | nil =>
    intro j b
    simp [fmOf]
  | cons f fs ih =>
    intro j b
    have efm : fmOf v (f :: fs) j = (if v ∈ f.vs then 1 <<< j else 0) ||| fmOf v fs (j + 1) := rfl
    rw [efm, Nat.testBit_or, Bool.or_eq_true, ih (j + 1) b]
    constructor
    · rintro (h | ⟨i, hi, hb, hv⟩)
      · by_cases hm : v ∈ f.vs
        · rw [if_pos hm, Nat.one_shiftLeft, Nat.testBit_two_pow] at h
          have hjb : j = b := of_decide_eq_true h
          exact ⟨0, by simp, by omega, hm⟩
        · rw [if_neg hm] at h
          simp at h
      · exact ⟨i + 1, by simp; omega, by omega, by simpa using hv⟩
    · rintro ⟨i, hi, hb, hv⟩
      cases i with
      | zero =>
        left
        have hm : v ∈ f.vs := by simpa using hv
        rw [if_pos hm, Nat.one_shiftLeft, Nat.testBit_two_pow]
        exact decide_eq_true (by omega)
      | succ i =>
        right
        exact ⟨i, by simpa using hi, by omega, by simpa using hv⟩

/-- Two vertices whose sets of final faces do not meet lie on no common face of the list. -/
theorem no_common_of_fm {u v : ℕ} {fs : List Face} {j : ℕ} (h : fmOf u fs j &&& fmOf v fs j = 0) :
    ∀ f ∈ fs, ¬ (u ∈ f.vs ∧ v ∈ f.vs) := by
  intro f hf ⟨hu, hv⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  have h1 : (fmOf u fs j).testBit (j + i) = true := (testBit_fmOf u fs j (j + i)).mpr ⟨i, hi, rfl, hu⟩
  have h2 : (fmOf v fs j).testBit (j + i) = true := (testBit_fmOf v fs j (j + i)).mpr ⟨i, hi, rfl, hv⟩
  have h3 : (fmOf u fs j &&& fmOf v fs j).testBit (j + i) = true := by
    rw [Nat.testBit_and, h1, h2]
    rfl
  rw [h] at h3
  simp at h3

theorem and_or_zero {x y z : ℕ} (h : x &&& (y ||| z) = 0) : x &&& y = 0 ∧ x &&& z = 0 := by
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    have h1 := congrArg (fun n => n.testBit i) h
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at h1 ⊢
    cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all
  · apply Nat.eq_of_testBit_eq
    intro i
    have h1 := congrArg (fun n => n.testBit i) h
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at h1 ⊢
    cases hx : x.testBit i <;> cases hz : z.testBit i <;> simp_all

/-! ## The sets of the bound -/

/-- The gain of the vertex `v` in the graph `s`. -/
noncomputable def gainAt (M : ℕ) (s : PG) (v : ℕ) : ℕ :=
  gainOf M (tP v s.fin) (tQ v s.fin) (tR v s.fin) (cntV v s.non)

/-- The vertices of a set of the bound: they are vertices with a gain; no two of them lie on a common final
face; at most one of them lies on a nonfinal face; `tot` is the sum of their gains. -/
structure SetFacts (M : ℕ) (s : PG) (L : List ℕ) (tot : ℕ) : Prop where
  nodup : L.Nodup
  lt : ∀ v ∈ L, v < s.nv ∧ v < 16
  gain : ∀ v ∈ L, gainAt M s v < BAD
  disj : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∀ f ∈ s.fin, ¬ (u ∈ f.vs ∧ v ∈ f.vs)
  inc : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → cntV u s.non = 0 ∨ cntV v s.non = 0
  tot : tot = (L.map (gainAt M s)).sum

theorem setGain_succ (M : ℕ) (s : PG) (S n acc used : ℕ) (inc : Bool) (K : ℕ → Bool) :
    setGain M s S (n + 1) acc used inc K =
      sel (nb S n)
        (sel (Nat.blt n s.nv)
          (vdata s n fun p q r nf fm =>
            frc (gainOf M p q r nf) fun g =>
            sel (band (Nat.blt g BAD) (Nat.beq (Nat.land fm used) 0))
              (sel (Nat.beq nf 0) (setGain M s S n (Nat.add acc g) (Nat.lor used fm) inc K)
                (sel inc false (setGain M s S n (Nat.add acc g) (Nat.lor used fm) true K)))
              false)
          false)
        (setGain M s S n acc used inc K) := rfl

/-- **The loop of the bound.** -/
theorem setGain_spec (M : ℕ) (s : PG) (S : ℕ) (hfin : ∀ f ∈ s.fin, f.WF) (hnon : ∀ f ∈ s.non, f.WF) :
    ∀ (n : ℕ), n ≤ 16 → ∀ (acc used : ℕ) (inc : Bool) (K : ℕ → Bool),
      setGain M s S n acc used inc K = true →
      ∃ L tot, K (acc + tot) = true ∧ SetFacts M s L tot ∧ (∀ v ∈ L, v < n) ∧
        (∀ v ∈ L, fmOf v s.fin 0 &&& used = 0) ∧ (inc = true → ∀ v ∈ L, cntV v s.non = 0) ∧
        (∀ v ∈ L, nb S v = true) := by
  intro n
  induction n with
  | zero =>
    intro _ acc used inc K h
    refine ⟨[], 0, h, ⟨List.nodup_nil, ?_, ?_, ?_, ?_, rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro v hv; exact absurd hv List.not_mem_nil
    · intro v hv; exact absurd hv List.not_mem_nil
    · intro u hu; exact absurd hu List.not_mem_nil
    · intro u hu; exact absurd hu List.not_mem_nil
    · intro v hv; exact absurd hv List.not_mem_nil
    · intro v hv; exact absurd hv List.not_mem_nil
    · intro _ v hv; exact absurd hv List.not_mem_nil
    · intro v hv; exact absurd hv List.not_mem_nil
  | succ n ih =>
    intro hn acc used inc K h
    rw [setGain_succ] at h
    cases hS : nb S n with
    | false =>
      rw [hS, sel_false] at h
      obtain ⟨L, tot, h1, h2, h3, h4, h5, h6⟩ := ih (by omega) acc used inc K h
      exact ⟨L, tot, h1, h2, fun v hv => Nat.lt_succ_of_lt (h3 v hv), h4, h5, h6⟩
    | true =>
      rw [hS, sel_true] at h
      cases hlt : Nat.blt n s.nv with
      | false =>
        rw [hlt, sel_false] at h
        exact absurd h (by simp)
      | true =>
        rw [hlt, sel_true, vdata_eq s n (by omega) hfin hnon, frc_eq] at h
        have hnv : n < s.nv := Nat.blt_eq.mp hlt
        cases hc : band (Nat.blt (gainOf M (tP n s.fin) (tQ n s.fin) (tR n s.fin) (cntV n s.non)) BAD)
            (Nat.beq (Nat.land (fmOf n s.fin 0) used) 0) with
        | false =>
          rw [hc, sel_false] at h
          exact absurd h (by simp)
        | true =>
          rw [hc, sel_true] at h
          rw [band_eq, Bool.and_eq_true] at hc
          have hg : gainAt M s n < BAD := Nat.blt_eq.mp hc.1
          have hfm : fmOf n s.fin 0 &&& used = 0 := (nbeq_iff _ _).mp hc.2
          -- the rest of the loop, with the faces of `n` in use
          have key : ∀ (inc' : Bool),
              setGain M s S n (Nat.add acc (gainAt M s n)) (Nat.lor used (fmOf n s.fin 0)) inc' K = true →
              (inc = true → cntV n s.non = 0) → (cntV n s.non ≠ 0 → inc' = true) → (inc = true → inc' = true) →
              ∃ L tot, K (acc + tot) = true ∧ SetFacts M s L tot ∧ (∀ v ∈ L, v < n + 1) ∧
                (∀ v ∈ L, fmOf v s.fin 0 &&& used = 0) ∧ (inc = true → ∀ v ∈ L, cntV v s.non = 0) ∧
                (∀ v ∈ L, nb S v = true) := by
            intro inc' h' hA hB hC
            obtain ⟨L, tot, h1, h2, h3, h4, h5, h6⟩ := ih (by omega) _ _ inc' K h'
            have h4' : ∀ v ∈ L, fmOf v s.fin 0 &&& used = 0 ∧ fmOf v s.fin 0 &&& fmOf n s.fin 0 = 0 :=
              fun v hv => and_or_zero (h4 v hv)
            refine ⟨n :: L, gainAt M s n + tot, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
            · have e : acc + (gainAt M s n + tot) = Nat.add acc (gainAt M s n) + tot := by rw [nadd]; omega
              rw [e]
              exact h1
            · exact List.nodup_cons.mpr ⟨fun hmem => absurd (h3 n hmem) (Nat.lt_irrefl n), h2.nodup⟩
            · intro v hv
              rcases List.mem_cons.mp hv with h0 | h0
              · rw [h0]; exact ⟨hnv, by omega⟩
              · exact h2.lt v h0
            · intro v hv
              rcases List.mem_cons.mp hv with h0 | h0
              · rw [h0]; exact hg
              · exact h2.gain v h0
            · intro u hu v hv huv
              rcases List.mem_cons.mp hu with hu0 | hu0 <;> rcases List.mem_cons.mp hv with hv0 | hv0
              · exact absurd (hu0.trans hv0.symm) huv
              · rw [hu0]
                have := (h4' v hv0).2
                rw [Nat.and_comm] at this
                exact no_common_of_fm this
              · rw [hv0]
                exact no_common_of_fm (h4' u hu0).2
              · exact h2.disj u hu0 v hv0 huv
            · intro u hu v hv huv
              rcases List.mem_cons.mp hu with hu0 | hu0 <;> rcases List.mem_cons.mp hv with hv0 | hv0
              · exact absurd (hu0.trans hv0.symm) huv
              · by_cases hz : cntV n s.non = 0
                · exact Or.inl (hu0 ▸ hz)
                · exact Or.inr (h5 (hB hz) v hv0)
              · by_cases hz : cntV n s.non = 0
                · exact Or.inr (hv0 ▸ hz)
                · exact Or.inl (h5 (hB hz) u hu0)
              · exact h2.inc u hu0 v hv0 huv
            · rw [List.map_cons, List.sum_cons, h2.tot]
            · intro v hv
              rcases List.mem_cons.mp hv with h0 | h0
              · omega
              · exact Nat.lt_succ_of_lt (h3 v h0)
            · intro v hv
              rcases List.mem_cons.mp hv with h0 | h0
              · rw [h0]; exact hfm
              · exact (h4' v h0).1
            · intro hi v hv
              rcases List.mem_cons.mp hv with h0 | h0
              · rw [h0]; exact hA hi
              · exact h5 (hC hi) v h0
            · intro v hv
              rcases List.mem_cons.mp hv with h0 | h0
              · rw [h0]; exact hS
              · exact h6 v h0
          have hgg : gainOf M (tP n s.fin) (tQ n s.fin) (tR n s.fin) (cntV n s.non) = gainAt M s n := rfl
          rw [hgg] at h
          cases hz : Nat.beq (cntV n s.non) 0 with
          | true =>
            rw [hz, sel_true] at h
            have hz' : cntV n s.non = 0 := (nbeq_iff _ _).mp hz
            exact key inc h (fun _ => hz') (fun hne => absurd hz' hne) (fun hi => hi)
          | false =>
            rw [hz, sel_false] at h
            cases hi : inc with
            | true =>
              rw [hi, sel_true] at h
              exact absurd h (by simp)
            | false =>
              rw [hi, sel_false] at h
              rw [hi] at key
              exact key true h (fun hh => Bool.noConfusion hh) (fun _ => rfl) (fun _ => rfl)

end Kepler.Tame
