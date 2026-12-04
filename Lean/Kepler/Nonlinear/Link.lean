import Kepler.Nonlinear.Validate

/-!
# (C1) Nonlinear inequalities: from the theorem of the checker to the statement of an entry

The theorem `sound` of an entry (module `S<index>`) states an inequality for the value of a program at the
points of a box in units `2^-44`, for every assignment of the named number within its ball. This file turns it
into the statement of the entry: on the box of the list, one of the bodies of the list is negative.

* `hminus_ball`, `CExpr.atomsOK_hm`: the only named number is `hminus`, and it lies in its ball.
* `geOK`, `leOK`, `domOK`: the box of the checker contains the box of the list. The ends of the box of the list
  are closed expressions; a rational end is compared exactly, another end by its model at the scale `2^-64`.
* `xvalAll`: every program computes its body (`validate`), with the same kind of inequality.
* `disjProp`: the statement, a disjunction over the bodies.
* `xentry_statement`, `entry_statement`: the statement of an entry.
-/

namespace Kepler.Nonlinear

open CAP.TaylorModel

/-! ## The named number -/

theorem hminus_ball : |hminus - ((22721858585959856124 : ℕ) : ℝ) / 2 ^ 64| ≤ ((6 : ℕ) : ℝ) / 2 ^ 64 := by
  unfold hminus
  rw [abs_le]
  constructor <;> norm_num

/-- Every named number of the closed expression is `hminus` with its ball. -/
def CExpr.atomsHm : CExpr → Bool
  | .rat _ _ _ => true
  | .pi => true
  | .atom ng mag dq id => (!ng) && (mag == 22721858585959856124) && (dq == 6) && (id == 0)
  | .add a b => a.atomsHm && b.atomsHm
  | .sub a b => a.atomsHm && b.atomsHm
  | .mul a b => a.atomsHm && b.atomsHm
  | .div a b => a.atomsHm && b.atomsHm
  | .neg a => a.atomsHm
  | .sqrt a => a.atomsHm
  | .atan a => a.atomsHm

/-- The assignment of the named numbers: all of them are `hminus`. -/
noncomputable def etaHm : ℕ → ℝ := fun _ => hminus

theorem CExpr.atomsOK_hm : ∀ e : CExpr, e.atomsHm = true → e.atomsOK 64 etaHm
  | .rat _ _ _, _ => trivial
  | .pi, _ => trivial
  | .atom ng mag dq id, h => by
    simp only [CExpr.atomsHm, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, _⟩ := h
    subst h1 h2 h3
    show |etaHm id - (if false = true then -((22721858585959856124 : ℕ) : ℝ)
      else ((22721858585959856124 : ℕ) : ℝ)) / 2 ^ 64| ≤ ((6 : ℕ) : ℝ) / 2 ^ 64
    simpa [etaHm] using hminus_ball
  | .add a b, h => by
    simp only [CExpr.atomsHm, Bool.and_eq_true] at h
    exact ⟨CExpr.atomsOK_hm a h.1, CExpr.atomsOK_hm b h.2⟩
  | .sub a b, h => by
    simp only [CExpr.atomsHm, Bool.and_eq_true] at h
    exact ⟨CExpr.atomsOK_hm a h.1, CExpr.atomsOK_hm b h.2⟩
  | .mul a b, h => by
    simp only [CExpr.atomsHm, Bool.and_eq_true] at h
    exact ⟨CExpr.atomsOK_hm a h.1, CExpr.atomsOK_hm b h.2⟩
  | .div a b, h => by
    simp only [CExpr.atomsHm, Bool.and_eq_true] at h
    exact ⟨CExpr.atomsOK_hm a h.1, CExpr.atomsOK_hm b h.2⟩
  | .neg a, h => CExpr.atomsOK_hm a h
  | .sqrt a, h => CExpr.atomsOK_hm a h
  | .atan a, h => CExpr.atomsOK_hm a h

/-! ## The ends of the box -/

/-- No constants, no registers: the context for closed expressions. -/
def V0 : VCtx := ⟨[], .nil⟩

theorem V0_sound (η κ ρ : ℕ → ℝ) : V0.Sound η κ ρ :=
  ⟨fun d r h => absurd h (by simp [V0, DT.Mem]), fun e k h => by simp [V0, cidx] at h⟩

/-- `l 2^-44 ≤ e` for a closed expression `e`. -/
def geOK (lib : List RExpr) (e : RExpr) (l : Nat) : Bool :=
  match svF V0 lib 8 e [] with
  | some (.c q) => decide ((l : ℚ) / (2 : ℚ) ^ 44 ≤ q)
  | some (.k ce) => ce.atomsHm &&
      leafOK cK false (neg cK (addC cK true (Nat.shiftLeft l 20) 0 (ce.tm cK parK)))
  | _ => false

/-- `e ≤ h 2^-44` for a closed expression `e`. -/
def leOK (lib : List RExpr) (e : RExpr) (h : Nat) : Bool :=
  match svF V0 lib 8 e [] with
  | some (.c q) => decide (q ≤ (h : ℚ) / (2 : ℚ) ^ 44)
  | some (.k ce) => ce.atomsHm && leafOK cK false (addC cK true (Nat.shiftLeft h 20) 0 (ce.tm cK parK))
  | _ => false

theorem shift20 (l : ℕ) : ((Nat.shiftLeft l 20 : ℕ) : ℝ) / 2 ^ 64 = (l : ℝ) / 2 ^ 44 := by
  have e : Nat.shiftLeft l 20 = l * 2 ^ 20 := Nat.shiftLeft_eq l 20
  rw [e, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have e64 : (2 : ℝ) ^ 64 = 2 ^ 44 * 2 ^ 20 := by norm_num
  rw [e64]
  exact mul_div_mul_right (l : ℝ) ((2 : ℝ) ^ 44) (by positivity : (2 : ℝ) ^ 20 ≠ 0)

theorem geK_sound {ce : CExpr} {l : ℕ} (ha : ce.atomsHm = true)
    (h : leafOK cK false (neg cK (addC cK true (Nat.shiftLeft l 20) 0 (ce.tm cK parK))) = true) :
    (l : ℝ) / 2 ^ 44 ≤ ce.val etaHm := by
  rw [← MK_c] at h
  have ha' : ce.atomsOK MK.c.S etaHm := by
    rw [MK_S]
    exact CExpr.atomsOK_hm ce ha
  have hT := CExpr.tm_sound MK pi_parK etaHm ce ha'
  have hV : Valid MK (neg MK.c (addC MK.c true (Nat.shiftLeft l 20) 0 (ce.tm MK.c parK)))
      (fun _ => -(ce.val etaHm + (-((Nat.shiftLeft l 20 : ℕ) : ℝ)) / 2 ^ MK.c.S)) := by
    intro hok
    have hUok : (addC MK.c true (Nat.shiftLeft l 20) 0 (ce.tm MK.c parK)).ok = true := hok
    exact MK.neg (MK.addC (hT (addC_ok hUok)) true (Nat.shiftLeft l 20) 0 _ (exact_neg MK _) hUok)
  have hle := leafOK_sound MK hV h () (Set.mem_univ _)
  simp only [Bool.false_eq_true, if_false] at hle
  have e : (-((Nat.shiftLeft l 20 : ℕ) : ℝ)) / 2 ^ MK.c.S = -((l : ℝ) / 2 ^ 44) := by
    rw [neg_div, MK_S, shift20]
  rw [e] at hle
  linarith

theorem leK_sound {ce : CExpr} {l : ℕ} (ha : ce.atomsHm = true)
    (h : leafOK cK false (addC cK true (Nat.shiftLeft l 20) 0 (ce.tm cK parK)) = true) :
    ce.val etaHm ≤ (l : ℝ) / 2 ^ 44 := by
  rw [← MK_c] at h
  have ha' : ce.atomsOK MK.c.S etaHm := by
    rw [MK_S]
    exact CExpr.atomsOK_hm ce ha
  have hT := CExpr.tm_sound MK pi_parK etaHm ce ha'
  have hV : Valid MK (addC MK.c true (Nat.shiftLeft l 20) 0 (ce.tm MK.c parK))
      (fun _ => ce.val etaHm + (-((Nat.shiftLeft l 20 : ℕ) : ℝ)) / 2 ^ MK.c.S) := by
    intro hok
    exact MK.addC (hT (addC_ok hok)) true (Nat.shiftLeft l 20) 0 _ (exact_neg MK _) hok
  have hle := leafOK_sound MK hV h () (Set.mem_univ _)
  simp only [Bool.false_eq_true, if_false] at hle
  have e : (-((Nat.shiftLeft l 20 : ℕ) : ℝ)) / 2 ^ MK.c.S = -((l : ℝ) / 2 ^ 44) := by
    rw [neg_div, MK_S, shift20]
  rw [e] at hle
  linarith

theorem geOK_sound {lib : List RExpr} {L : ℕ → List ℝ → ℝ} (hlib : LibOK lib L) {e : RExpr} {l : ℕ}
    (h : geOK lib e l = true) : (l : ℝ) / 2 ^ 44 ≤ e.eval L [] := by
  unfold geOK at h
  cases hs : svF V0 lib 8 e [] with
  | none => rw [hs] at h; simp at h
  | some s =>
    rw [hs] at h
    have hden := svF_sound (V0_sound etaHm (fun _ => 0) (fun _ => 0)) rfl hlib 8 e [] [] s List.Forall₂.nil hs
    cases s with
    | c q =>
      have hq : (l : ℚ) / (2 : ℚ) ^ 44 ≤ q := of_decide_eq_true h
      rw [← hden]
      show (l : ℝ) / 2 ^ 44 ≤ (q : ℝ)
      have h3 : (((l : ℚ) / (2 : ℚ) ^ 44 : ℚ) : ℝ) ≤ (q : ℝ) := Rat.cast_le.mpr hq
      push_cast at h3
      exact h3
    | k ce =>
      have h' : (ce.atomsHm &&
          leafOK cK false (neg cK (addC cK true (Nat.shiftLeft l 20) 0 (ce.tm cK parK)))) = true := h
      rw [Bool.and_eq_true] at h'
      rw [← hden]
      exact geK_sound h'.1 h'.2
    | r i => simp at h

theorem leOK_sound {lib : List RExpr} {L : ℕ → List ℝ → ℝ} (hlib : LibOK lib L) {e : RExpr} {l : ℕ}
    (h : leOK lib e l = true) : e.eval L [] ≤ (l : ℝ) / 2 ^ 44 := by
  unfold leOK at h
  cases hs : svF V0 lib 8 e [] with
  | none => rw [hs] at h; simp at h
  | some s =>
    rw [hs] at h
    have hden := svF_sound (V0_sound etaHm (fun _ => 0) (fun _ => 0)) rfl hlib 8 e [] [] s List.Forall₂.nil hs
    cases s with
    | c q =>
      have hq : q ≤ (l : ℚ) / (2 : ℚ) ^ 44 := of_decide_eq_true h
      rw [← hden]
      show (q : ℝ) ≤ (l : ℝ) / 2 ^ 44
      have h3 : (q : ℝ) ≤ (((l : ℚ) / (2 : ℚ) ^ 44 : ℚ) : ℝ) := Rat.cast_le.mpr hq
      push_cast at h3
      exact h3
    | k ce =>
      have h' : (ce.atomsHm &&
          leafOK cK false (addC cK true (Nat.shiftLeft l 20) 0 (ce.tm cK parK))) = true := h
      rw [Bool.and_eq_true] at h'
      rw [← hden]
      exact leK_sound h'.1 h'.2
    | r i => simp at h

/-- The box `b` of the checker contains the box with the ends `d₀, …, d₅` (lower end, upper end). -/
def domOK (lib : List RExpr) (b : Box) (d0 d1 d2 d3 d4 d5 : RExpr × RExpr) : Bool :=
  (geOK lib d0.1 b.l0 && leOK lib d0.2 b.h0) && ((geOK lib d1.1 b.l1 && leOK lib d1.2 b.h1) &&
    ((geOK lib d2.1 b.l2 && leOK lib d2.2 b.h2) && ((geOK lib d3.1 b.l3 && leOK lib d3.2 b.h3) &&
      ((geOK lib d4.1 b.l4 && leOK lib d4.2 b.h4) && (geOK lib d5.1 b.l5 && leOK lib d5.2 b.h5)))))

theorem domOK_mem {lib : List RExpr} {L : ℕ → List ℝ → ℝ} (hlib : LibOK lib L) {b : Box}
    {d0 d1 d2 d3 d4 d5 : RExpr × RExpr} (h : domOK lib b d0 d1 d2 d3 d4 d5 = true) {x : ℕ → ℝ}
    (h0 : d0.1.eval L [] ≤ x 0 ∧ x 0 ≤ d0.2.eval L []) (h1 : d1.1.eval L [] ≤ x 1 ∧ x 1 ≤ d1.2.eval L [])
    (h2 : d2.1.eval L [] ≤ x 2 ∧ x 2 ≤ d2.2.eval L []) (h3 : d3.1.eval L [] ≤ x 3 ∧ x 3 ≤ d3.2.eval L [])
    (h4 : d4.1.eval L [] ≤ x 4 ∧ x 4 ≤ d4.2.eval L []) (h5 : d5.1.eval L [] ≤ x 5 ∧ x 5 ≤ d5.2.eval L []) :
    b.mem x := by
  unfold domOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := h
  exact ⟨⟨(geOK_sound hlib a0).trans h0.1, h0.2.trans (leOK_sound hlib b0)⟩,
    ⟨(geOK_sound hlib a1).trans h1.1, h1.2.trans (leOK_sound hlib b1)⟩,
    ⟨(geOK_sound hlib a2).trans h2.1, h2.2.trans (leOK_sound hlib b2)⟩,
    ⟨(geOK_sound hlib a3).trans h3.1, h3.2.trans (leOK_sound hlib b3)⟩,
    ⟨(geOK_sound hlib a4).trans h4.1, h4.2.trans (leOK_sound hlib b4)⟩,
    ⟨(geOK_sound hlib a5).trans h5.1, h5.2.trans (leOK_sound hlib b5)⟩⟩

/-! ## The bodies -/

/-- Every program computes its body, and the inequality is of the same kind. -/
def xvalAll (lib : List RExpr) (consts : List (CExpr × Bool × Nat × Nat)) :
    List (Bool × List XInstr) → List (Bool × RExpr) → Bool
  | [], [] => true
  | sp :: ps, sb :: bs => (sp.1 == sb.1) && validate lib consts sp.2 sb.2 && xvalAll lib consts ps bs
  | _, _ => false

/-- The statement of a list of bodies at a point: one of them is negative (not positive, if it is not
strict). -/
def disjProp (L : ℕ → List ℝ → ℝ) (xs : List ℝ) : List (Bool × RExpr) → Prop
  | [] => False
  | [sb] => if sb.1 = true then sb.2.eval L xs < 0 else sb.2.eval L xs ≤ 0
  | sb :: sb' :: rest =>
    (if sb.1 = true then sb.2.eval L xs < 0 else sb.2.eval L xs ≤ 0) ∨ disjProp L xs (sb' :: rest)

theorem disjProp_cons {L : ℕ → List ℝ → ℝ} {xs : List ℝ} (sb : Bool × RExpr) :
    ∀ rest : List (Bool × RExpr),
      ((if sb.1 = true then sb.2.eval L xs < 0 else sb.2.eval L xs ≤ 0) ∨ disjProp L xs rest) →
      disjProp L xs (sb :: rest)
  | [], h => by
    rcases h with h | h
    · exact h
    · exact absurd h (by simp [disjProp])
  | _ :: _, h => h

theorem xvalAll_sound {lib : List RExpr} {L : ℕ → List ℝ → ℝ} (hlib : LibOK lib L)
    {consts : List (CExpr × Bool × Nat × Nat)} {η : ℕ → ℝ} (hη : η 0 = hminus) (x : ℕ → ℝ) :
    ∀ {progs : List (Bool × List XInstr)} {bodies : List (Bool × RExpr)},
      xvalAll lib consts progs bodies = true →
      ∀ (d : ℕ) (sp : Bool × List XInstr), progs[d]? = some sp →
        (if sp.1 = true then xprogVal (constVal consts η) sp.2 [x 5, x 4, x 3, x 2, x 1, x 0] < 0
          else xprogVal (constVal consts η) sp.2 [x 5, x 4, x 3, x 2, x 1, x 0] ≤ 0) →
        disjProp L [x 0, x 1, x 2, x 3, x 4, x 5] bodies
  | [], [], _, d, sp, hd, _ => by simp at hd
  | [], _ :: _, h, _, _, _, _ => by simp [xvalAll] at h
  | _ :: _, [], h, _, _, _, _ => by simp [xvalAll] at h
  | sp0 :: ps, sb :: bs, h, 0, sp, hd, hp => by
    simp only [xvalAll, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, _⟩ := h
    have e : sp0 = sp := by simpa using hd
    subst e
    apply disjProp_cons
    left
    rw [← h1, ← validate_sound hlib h2 η hη x]
    exact hp
  | sp0 :: ps, sb :: bs, h, d + 1, sp, hd, hp => by
    simp only [xvalAll, Bool.and_eq_true, beq_iff_eq] at h
    apply disjProp_cons
    right
    exact xvalAll_sound hlib hη x h.2 d sp (by simpa using hd) hp

/-! ## The statement of an entry -/

/-- **The statement of an entry with extended programs**: on the box of the list one of the bodies is
negative. -/
theorem xentry_statement {lib : List RExpr} {L : ℕ → List ℝ → ℝ} (hlib : LibOK lib L)
    {consts : List (CExpr × Bool × Nat × Nat)} {progs : List (Bool × List XInstr)} {box : Box}
    (hsound : ∀ η : ℕ → ℝ, (∀ c ∈ consts, c.1.atomsOK 64 η) → ∀ x : ℕ → ℝ, box.mem x →
      ∃ (d : ℕ) (sp : Bool × List XInstr), progs[d]? = some sp ∧
        (if sp.1 = true then xprogVal (constVal consts η) sp.2 [x 5, x 4, x 3, x 2, x 1, x 0] < 0
          else xprogVal (constVal consts η) sp.2 [x 5, x 4, x 3, x 2, x 1, x 0] ≤ 0))
    (hatoms : (consts.all fun c => c.1.atomsHm) = true)
    {bodies : List (Bool × RExpr)} (hval : xvalAll lib consts progs bodies = true)
    {d0 d1 d2 d3 d4 d5 : RExpr × RExpr} (hdom : domOK lib box d0 d1 d2 d3 d4 d5 = true)
    (x1 x2 x3 x4 x5 x6 : ℝ)
    (h1 : d0.1.eval L [] ≤ x1 ∧ x1 ≤ d0.2.eval L []) (h2 : d1.1.eval L [] ≤ x2 ∧ x2 ≤ d1.2.eval L [])
    (h3 : d2.1.eval L [] ≤ x3 ∧ x3 ≤ d2.2.eval L []) (h4 : d3.1.eval L [] ≤ x4 ∧ x4 ≤ d3.2.eval L [])
    (h5 : d4.1.eval L [] ≤ x5 ∧ x5 ≤ d4.2.eval L []) (h6 : d5.1.eval L [] ≤ x6 ∧ x6 ≤ d5.2.eval L []) :
    disjProp L [x1, x2, x3, x4, x5, x6] bodies := by
  let x : ℕ → ℝ := fun i => match i with
    | 0 => x1 | 1 => x2 | 2 => x3 | 3 => x4 | 4 => x5 | _ => x6
  have hbox : box.mem x := domOK_mem hlib hdom h1 h2 h3 h4 h5 h6
  have hη : ∀ c ∈ consts, c.1.atomsOK 64 etaHm := by
    intro c hc
    rw [List.all_eq_true] at hatoms
    exact CExpr.atomsOK_hm c.1 (hatoms c hc)
  obtain ⟨d, sp, hd, hp⟩ := hsound etaHm hη x hbox
  have key := xvalAll_sound hlib (η := etaHm) rfl x hval d sp hd hp
  exact key

/-- **The statement of an entry.** -/
theorem entry_statement {lib : List RExpr} {L : ℕ → List ℝ → ℝ} (hlib : LibOK lib L)
    {consts : List (CExpr × Bool × Nat × Nat)} {progs : List (Bool × List Instr)} {box : Box}
    (hsound : ∀ η : ℕ → ℝ, (∀ c ∈ consts, c.1.atomsOK 64 η) → ∀ x : ℕ → ℝ, box.mem x →
      ∃ (d : ℕ) (sp : Bool × List Instr), progs[d]? = some sp ∧
        (if sp.1 = true then progVal (constVal consts η) sp.2 [x 5, x 4, x 3, x 2, x 1, x 0] < 0
          else progVal (constVal consts η) sp.2 [x 5, x 4, x 3, x 2, x 1, x 0] ≤ 0))
    (hatoms : (consts.all fun c => c.1.atomsHm) = true)
    {bodies : List (Bool × RExpr)}
    (hval : xvalAll lib consts (progs.map fun sp => (sp.1, sp.2.map XInstr.base)) bodies = true)
    {d0 d1 d2 d3 d4 d5 : RExpr × RExpr} (hdom : domOK lib box d0 d1 d2 d3 d4 d5 = true)
    (x1 x2 x3 x4 x5 x6 : ℝ)
    (h1 : d0.1.eval L [] ≤ x1 ∧ x1 ≤ d0.2.eval L []) (h2 : d1.1.eval L [] ≤ x2 ∧ x2 ≤ d1.2.eval L [])
    (h3 : d2.1.eval L [] ≤ x3 ∧ x3 ≤ d2.2.eval L []) (h4 : d3.1.eval L [] ≤ x4 ∧ x4 ≤ d3.2.eval L [])
    (h5 : d4.1.eval L [] ≤ x5 ∧ x5 ≤ d4.2.eval L []) (h6 : d5.1.eval L [] ≤ x6 ∧ x6 ≤ d5.2.eval L []) :
    disjProp L [x1, x2, x3, x4, x5, x6] bodies := by
  refine xentry_statement hlib (progs := progs.map fun sp => (sp.1, sp.2.map XInstr.base)) ?_ hatoms hval hdom
    x1 x2 x3 x4 x5 x6 h1 h2 h3 h4 h5 h6
  intro η hη x hx
  obtain ⟨d, sp, hd, hp⟩ := hsound η hη x hx
  refine ⟨d, (sp.1, sp.2.map XInstr.base), ?_, ?_⟩
  · rw [List.getElem?_map, hd]
    rfl
  · show (if sp.1 = true then xprogVal (constVal consts η) (sp.2.map XInstr.base) [x 5, x 4, x 3, x 2, x 1, x 0] < 0
      else xprogVal (constVal consts η) (sp.2.map XInstr.base) [x 5, x 4, x 3, x 2, x 1, x 0] ≤ 0)
    rw [xprogVal_base]
    exact hp

/-- The expressions of a library compute the real functions of a list `fns`. -/
theorem libOK_of_forall {lib : List RExpr} {fns : List (List ℝ → ℝ)} {L : ℕ → List ℝ → ℝ}
    (hL : ∀ f args, L f args = (fns.getD f (fun _ => 0)) args)
    (h : List.Forall₂ (fun b g => ∀ args : List ℝ, b.eval L args = g args) lib fns) : LibOK lib L := by
  intro f b hb args
  rw [hL]
  have key : ∀ (lib : List RExpr) (fns : List (List ℝ → ℝ)),
      List.Forall₂ (fun b g => ∀ args : List ℝ, b.eval L args = g args) lib fns →
      ∀ (f : ℕ) (b : RExpr), lib[f]? = some b → b.eval L args = (fns.getD f (fun _ => 0)) args := by
    intro lib fns h
    induction h with
    | nil => intro f b hb; simp at hb
    | cons h1 _ ih =>
      intro f b hb
      cases f with
      | zero =>
        have e := Option.some.inj hb
        rw [← e]
        exact h1 args
      | succ n => exact ih n b (by simpa using hb)
  exact key lib fns h f b hb

end Kepler.Nonlinear
