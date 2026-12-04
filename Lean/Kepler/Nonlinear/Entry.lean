import Kepler.Nonlinear.ProgSound

/-!
# (C1) Nonlinear inequalities: the theorem of an entry

`entry_sound`: let the balls of a list of constants pass `constsOK`, let the programs of the disjuncts use these
balls, and let a tree pass `check` on a box for the tests `leafK` of the programs. Then at every point of the
box the value of some disjunct is negative (not positive, if the disjunct is not strict). The value of a
program at a point is `progVal`, with the values `constVal` of the constants.

* `Box.mem`: the points of a box; `box_split`: a box lies in the union of its two halves.
* `constOK_sound`: a ball that `constOK` accepts contains the value of the closed expression.
* `leafK_sound`: the test of a disjunct on a box, through the models of the six variables (`varT_sound`), the
  soundness of `run` for the semantics `M6`, and `leafOK_sound`.
* `check_sound`: the test of a tree.
-/

namespace Kepler.Nonlinear

open CAP.TaylorModel

/-! ## Boxes -/

/-- The points of a box: the variable `a` lies between the two ends, in units `2^-44`. -/
def Box.mem (b : Box) (x : ℕ → ℝ) : Prop :=
  ((b.l0 : ℝ) / 2 ^ 44 ≤ x 0 ∧ x 0 ≤ (b.h0 : ℝ) / 2 ^ 44) ∧
  ((b.l1 : ℝ) / 2 ^ 44 ≤ x 1 ∧ x 1 ≤ (b.h1 : ℝ) / 2 ^ 44) ∧
  ((b.l2 : ℝ) / 2 ^ 44 ≤ x 2 ∧ x 2 ≤ (b.h2 : ℝ) / 2 ^ 44) ∧
  ((b.l3 : ℝ) / 2 ^ 44 ≤ x 3 ∧ x 3 ≤ (b.h3 : ℝ) / 2 ^ 44) ∧
  ((b.l4 : ℝ) / 2 ^ 44 ≤ x 4 ∧ x 4 ≤ (b.h4 : ℝ) / 2 ^ 44) ∧
  ((b.l5 : ℝ) / 2 ^ 44 ≤ x 5 ∧ x 5 ≤ (b.h5 : ℝ) / 2 ^ 44)

/-- **A box lies in the union of its two halves.** -/
theorem box_split (b : Box) : ∀ (i : ℕ) (x : ℕ → ℝ), b.mem x → (boxL b i).mem x ∨ (boxR b i).mem x
  | 0, x, h => by
    have e1 : boxL b 0 = (⟨b.l0, mid b.l0 b.h0, b.l1, b.h1, b.l2, b.h2, b.l3, b.h3, b.l4, b.h4, b.l5, b.h5⟩ : Box) := rfl
    have e2 : boxR b 0 = (⟨mid b.l0 b.h0, b.h0, b.l1, b.h1, b.l2, b.h2, b.l3, b.h3, b.l4, b.h4, b.l5, b.h5⟩ : Box) := rfl
    rw [e1, e2]
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    rcases le_total (x 0) (((mid b.l0 b.h0 : ℕ) : ℝ) / 2 ^ 44) with hm | hm
    · exact Or.inl ⟨⟨h0.1, hm⟩, h1, h2, h3, h4, h5⟩
    · exact Or.inr ⟨⟨hm, h0.2⟩, h1, h2, h3, h4, h5⟩
  | 1, x, h => by
    have e1 : boxL b 1 = (⟨b.l0, b.h0, b.l1, mid b.l1 b.h1, b.l2, b.h2, b.l3, b.h3, b.l4, b.h4, b.l5, b.h5⟩ : Box) := rfl
    have e2 : boxR b 1 = (⟨b.l0, b.h0, mid b.l1 b.h1, b.h1, b.l2, b.h2, b.l3, b.h3, b.l4, b.h4, b.l5, b.h5⟩ : Box) := rfl
    rw [e1, e2]
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    rcases le_total (x 1) (((mid b.l1 b.h1 : ℕ) : ℝ) / 2 ^ 44) with hm | hm
    · exact Or.inl ⟨h0, ⟨h1.1, hm⟩, h2, h3, h4, h5⟩
    · exact Or.inr ⟨h0, ⟨hm, h1.2⟩, h2, h3, h4, h5⟩
  | 2, x, h => by
    have e1 : boxL b 2 = (⟨b.l0, b.h0, b.l1, b.h1, b.l2, mid b.l2 b.h2, b.l3, b.h3, b.l4, b.h4, b.l5, b.h5⟩ : Box) := rfl
    have e2 : boxR b 2 = (⟨b.l0, b.h0, b.l1, b.h1, mid b.l2 b.h2, b.h2, b.l3, b.h3, b.l4, b.h4, b.l5, b.h5⟩ : Box) := rfl
    rw [e1, e2]
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    rcases le_total (x 2) (((mid b.l2 b.h2 : ℕ) : ℝ) / 2 ^ 44) with hm | hm
    · exact Or.inl ⟨h0, h1, ⟨h2.1, hm⟩, h3, h4, h5⟩
    · exact Or.inr ⟨h0, h1, ⟨hm, h2.2⟩, h3, h4, h5⟩
  | 3, x, h => by
    have e1 : boxL b 3 = (⟨b.l0, b.h0, b.l1, b.h1, b.l2, b.h2, b.l3, mid b.l3 b.h3, b.l4, b.h4, b.l5, b.h5⟩ : Box) := rfl
    have e2 : boxR b 3 = (⟨b.l0, b.h0, b.l1, b.h1, b.l2, b.h2, mid b.l3 b.h3, b.h3, b.l4, b.h4, b.l5, b.h5⟩ : Box) := rfl
    rw [e1, e2]
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    rcases le_total (x 3) (((mid b.l3 b.h3 : ℕ) : ℝ) / 2 ^ 44) with hm | hm
    · exact Or.inl ⟨h0, h1, h2, ⟨h3.1, hm⟩, h4, h5⟩
    · exact Or.inr ⟨h0, h1, h2, ⟨hm, h3.2⟩, h4, h5⟩
  | 4, x, h => by
    have e1 : boxL b 4 = (⟨b.l0, b.h0, b.l1, b.h1, b.l2, b.h2, b.l3, b.h3, b.l4, mid b.l4 b.h4, b.l5, b.h5⟩ : Box) := rfl
    have e2 : boxR b 4 = (⟨b.l0, b.h0, b.l1, b.h1, b.l2, b.h2, b.l3, b.h3, mid b.l4 b.h4, b.h4, b.l5, b.h5⟩ : Box) := rfl
    rw [e1, e2]
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    rcases le_total (x 4) (((mid b.l4 b.h4 : ℕ) : ℝ) / 2 ^ 44) with hm | hm
    · exact Or.inl ⟨h0, h1, h2, h3, ⟨h4.1, hm⟩, h5⟩
    · exact Or.inr ⟨h0, h1, h2, h3, ⟨hm, h4.2⟩, h5⟩
  | n + 5, x, h => by
    have e1 : boxL b (n + 5) = (⟨b.l0, b.h0, b.l1, b.h1, b.l2, b.h2, b.l3, b.h3, b.l4, b.h4, b.l5, mid b.l5 b.h5⟩ : Box) := rfl
    have e2 : boxR b (n + 5) = (⟨b.l0, b.h0, b.l1, b.h1, b.l2, b.h2, b.l3, b.h3, b.l4, b.h4, mid b.l5 b.h5, b.h5⟩ : Box) := rfl
    rw [e1, e2]
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    rcases le_total (x 5) (((mid b.l5 b.h5 : ℕ) : ℝ) / 2 ^ 44) with hm | hm
    · exact Or.inl ⟨h0, h1, h2, h3, h4, ⟨h5.1, hm⟩⟩
    · exact Or.inr ⟨h0, h1, h2, h3, h4, ⟨hm, h5.2⟩⟩

/-! ## The test of a tree -/

theorem nthF_nil (d : ℕ) (b : Box) : nthF [] d b = false := rfl
theorem nthF_zero (f : Box → Bool) (fs : List (Box → Bool)) (b : Box) : nthF (f :: fs) 0 b = f b := rfl
theorem nthF_succ (f : Box → Bool) (fs : List (Box → Bool)) (d : ℕ) (b : Box) :
    nthF (f :: fs) (d + 1) b = nthF fs d b := rfl

theorem nthF_true : ∀ {fs : List (Box → Bool)} {d : ℕ} {b : Box}, nthF fs d b = true →
    ∃ f, fs[d]? = some f ∧ f b = true
  | [], d, b, h => by rw [nthF_nil] at h; exact absurd h (by decide)
  | f :: fs, 0, b, h => ⟨f, rfl, by rw [nthF_zero] at h; exact h⟩
  | f :: fs, d + 1, b, h => by
    rw [nthF_succ] at h
    obtain ⟨g, hg, hgb⟩ := nthF_true h
    exact ⟨g, by simpa using hg, hgb⟩

/-- **The test of a tree**: if every test of the list proves its statement on a box, a tree that passes on a box
proves one of the statements at every point of the box. -/
theorem check_sound {fs : List (Box → Bool)} {Q : ℕ → (ℕ → ℝ) → Prop}
    (hfs : ∀ d f, fs[d]? = some f → ∀ b, f b = true → ∀ x, b.mem x → Q d x) :
    ∀ (tree : Tree) (b : Box), check fs tree b = true → ∀ x, b.mem x → ∃ d, Q d x
  | .leaf d, b, h, x, hx => by
    rw [check_leaf] at h
    obtain ⟨f, hf, hfb⟩ := nthF_true h
    exact ⟨d, hfs d f hf b hfb x hx⟩
  | .split i l r, b, h, x, hx => by
    rw [check_split_eq, Bool.and_eq_true] at h
    rcases box_split b i x hx with h1 | h1
    · exact check_sound hfs l _ h.1 x h1
    · exact check_sound hfs r _ h.2 x h1

/-! ## Constants -/

/-- A constant model at the scale `2^-64` whose distance from `± mag 2^20` units has a range of at most
`dq 2^20` units: its value lies in the ball `± mag ± dq` at the scale `2^-44`. -/
theorem const_ball {X : Type*} (M : Sem X) (hS : M.c.S = 64) {x0 : X} (hx0 : x0 ∈ M.D) {T : TM} {v : ℝ}
    (hv : M.Encl T (fun _ => v)) {ng : Bool} {mag dq : ℕ}
    (hUok : (addC M.c (!ng) (Nat.shiftLeft mag 20) 0 T).ok = true)
    (hle : rangeX M.c (addC M.c (!ng) (Nat.shiftLeft mag 20) 0 T) ≤ Nat.shiftLeft dq 20) :
    |v - (if ng = true then -(mag : ℝ) else (mag : ℝ)) / 2 ^ 44| ≤ (dq : ℝ) / 2 ^ 44 := by
  have hsh : ∀ n : ℕ, Nat.shiftLeft n 20 = n * 2 ^ 20 := fun n => Nat.shiftLeft_eq n 20
  have e64 : (2 : ℝ) ^ 64 = 2 ^ 44 * 2 ^ 20 := by norm_num
  have key : -((if ng = true then -(mag : ℝ) else (mag : ℝ)) / 2 ^ 44) =
      (if (!ng) = true then -((mag * 2 ^ 20 : ℕ) : ℝ) else ((mag * 2 ^ 20 : ℕ) : ℝ)) / 2 ^ 64 := by
    cases ng
    · simp only [Bool.false_eq_true, if_false, Bool.not_false, if_true]
      push_cast
      rw [e64]
      field_simp
      norm_num
    · simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false]
      push_cast
      rw [e64]
      field_simp
      norm_num
  rw [hsh] at hUok hle
  have hκ : |(-((if ng = true then -(mag : ℝ) else (mag : ℝ)) / 2 ^ 44)) -
      (if (!ng) = true then -((mag * 2 ^ 20 : ℕ) : ℝ) else ((mag * 2 ^ 20 : ℕ) : ℝ)) / 2 ^ M.c.S| ≤
      ((0 : ℕ) : ℝ) / 2 ^ M.c.S := by
    rw [hS]
    have h0 := sub_eq_zero.mpr key
    rw [h0, abs_zero]
    exact div_nonneg (Nat.cast_nonneg 0) (by positivity)
  have eU := M.addC hv (!ng) (mag * 2 ^ 20) 0 _ hκ hUok
  have hr := M.rangeX eU x0 hx0
  rw [hsh] at hle
  have hle' : ((rangeX M.c (addC M.c (!ng) (mag * 2 ^ 20) 0 T) : ℕ) : ℝ) ≤ ((dq * 2 ^ 20 : ℕ) : ℝ) := by
    exact_mod_cast hle
  rw [hS] at hr
  have hD : (0 : ℝ) < 2 ^ 64 := by positivity
  have h2 := hr.trans (div_le_div_of_nonneg_right hle' hD.le)
  have e3 : ((dq * 2 ^ 20 : ℕ) : ℝ) / 2 ^ 64 = (dq : ℝ) / 2 ^ 44 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, e64]
    exact mul_div_mul_right (dq : ℝ) ((2 : ℝ) ^ 44) (by positivity : (2 : ℝ) ^ 20 ≠ 0)
  rw [e3] at h2
  have e4 : v + -((if ng = true then -(mag : ℝ) else (mag : ℝ)) / 2 ^ 44) =
      v - (if ng = true then -(mag : ℝ) else (mag : ℝ)) / 2 ^ 44 := by ring
  rw [e4] at h2
  exact h2

theorem MK_S : MK.c.S = 64 := rfl

/-- **A ball that `constOK` accepts** contains the value of the closed expression (units `2^-44`). -/
theorem constOK_sound {η : ℕ → ℝ} {e : CExpr} {ng : Bool} {mag dq : ℕ} (ha : e.atomsOK 64 η)
    (h : constOK e ng mag dq = true) :
    |e.val η - (if ng = true then -(mag : ℝ) else (mag : ℝ)) / 2 ^ 44| ≤ (dq : ℝ) / 2 ^ 44 := by
  have e0 : constOK e ng mag dq =
      ((addC cK (!ng) (Nat.shiftLeft mag 20) 0 (e.tm cK parK)).ok &&
        Nat.ble (rangeX cK (addC cK (!ng) (Nat.shiftLeft mag 20) 0 (e.tm cK parK))) (Nat.shiftLeft dq 20)) := by
    simp only [constOK, withT_eq]
  rw [e0, ← MK_c, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hUok, hle⟩ := h
  have hTok : (e.tm MK.c parK).ok = true := addC_ok hUok
  have ha' : e.atomsOK MK.c.S η := by rw [MK_S]; exact ha
  have hv := CExpr.tm_sound MK pi_parK η e ha' hTok
  exact const_ball MK MK_S (x0 := ()) (Set.mem_univ _) hv hUok hle

/-- The value of the constant number `k` of a list of constants. -/
noncomputable def constVal (consts : List (CExpr × Bool × ℕ × ℕ)) (η : ℕ → ℝ) (k : ℕ) : ℝ :=
  match consts[k]? with
  | some c => c.1.val η
  | none => 0

theorem constsOK_get : ∀ {consts : List (CExpr × Bool × ℕ × ℕ)}, constsOK consts = true →
    ∀ (k : ℕ) (c : CExpr × Bool × ℕ × ℕ), consts[k]? = some c → constOK c.1 c.2.1 c.2.2.1 c.2.2.2 = true
  | [], _, k, c, hk => by simp at hk
  | x :: l, h, 0, c, hk => by
    have e : constsOK (x :: l) = (constOK x.1 x.2.1 x.2.2.1 x.2.2.2 && constsOK l) := rfl
    rw [e, Bool.and_eq_true] at h
    have : x = c := by simpa using hk
    rw [← this]
    exact h.1
  | x :: l, h, k + 1, c, hk => by
    have e : constsOK (x :: l) = (constOK x.1 x.2.1 x.2.2.1 x.2.2.2 && constsOK l) := rfl
    rw [e, Bool.and_eq_true] at h
    exact constsOK_get h.2 k c (by simpa using hk)

/-- The constant of an instruction is a constant of the list, with the ball of the list. -/
def instrConstOK (consts : List (CExpr × Bool × ℕ × ℕ)) : Instr → Bool
  | .cst ng mag dq k => match consts[k]? with
    | some c => (c.2.1 == ng) && (c.2.2.1 == mag) && (c.2.2.2 == dq)
    | none => false
  | .addK ng mag dq k _ => match consts[k]? with
    | some c => (c.2.1 == ng) && (c.2.2.1 == mag) && (c.2.2.2 == dq)
    | none => false
  | .mulK ng mag dq k _ => match consts[k]? with
    | some c => (c.2.1 == ng) && (c.2.2.1 == mag) && (c.2.2.2 == dq)
    | none => false
  | _ => true

/-- The instructions of a program use the balls of the list of constants. -/
def progConstOK (consts : List (CExpr × Bool × ℕ × ℕ)) (prog : List Instr) : Bool :=
  prog.all (instrConstOK consts)

theorem ball_of_const {consts : List (CExpr × Bool × ℕ × ℕ)} (hc : constsOK consts = true) {η : ℕ → ℝ}
    (hη : ∀ c ∈ consts, c.1.atomsOK 64 η) {ng : Bool} {mag dq k : ℕ}
    (h : (match consts[k]? with
      | some c => (c.2.1 == ng) && (c.2.2.1 == mag) && (c.2.2.2 == dq)
      | none => false) = true) :
    |constVal consts η k - (if ng = true then -(mag : ℝ) else (mag : ℝ)) / 2 ^ 44| ≤ (dq : ℝ) / 2 ^ 44 := by
  unfold constVal
  cases hk : consts[k]? with
  | none => rw [hk] at h; simp at h
  | some c =>
    rw [hk] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hmem : c ∈ consts := List.mem_of_getElem? hk
    have := constOK_sound (hη c hmem) (constsOK_get hc k c hk)
    rw [h1, h2, h3] at this
    exact this

theorem ballOK_of_const {consts : List (CExpr × Bool × ℕ × ℕ)} (hc : constsOK consts = true) {η : ℕ → ℝ}
    (hη : ∀ c ∈ consts, c.1.atomsOK 64 η) : ∀ i : Instr, instrConstOK consts i = true →
    i.ballOK 44 (constVal consts η)
  | .cst _ _ _ _, h => ball_of_const hc hη h
  | .addK _ _ _ _ _, h => ball_of_const hc hη h
  | .mulK _ _ _ _ _, h => ball_of_const hc hη h
  | .add _ _, _ => trivial
  | .sub _ _, _ => trivial
  | .mul _ _, _ => trivial
  | .div _ _, _ => trivial
  | .neg _, _ => trivial
  | .sq _, _ => trivial
  | .inv _, _ => trivial
  | .sqrt _, _ => trivial
  | .atan _, _ => trivial

/-! ## The test of a disjunct on a box -/

/-- A point of an interval is the value of the affine function of the model of the variable at a point of
`[-1, 1]`. -/
theorem affine_point {lo hi : ℕ} {x : ℝ} (h1 : (lo : ℝ) / 2 ^ 44 ≤ x) (h2 : x ≤ (hi : ℝ) / 2 ^ 44) :
    ∃ τ : ℝ, |τ| ≤ 1 ∧
      ((lo + hi : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 + ((hi - lo : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 * τ = x := by
  have hD : (0 : ℝ) < 2 ^ 44 := by positivity
  have hle : lo ≤ hi := by
    have : (lo : ℝ) / 2 ^ 44 ≤ (hi : ℝ) / 2 ^ 44 := h1.trans h2
    rw [div_le_div_iff_of_pos_right hD] at this
    exact_mod_cast this
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · refine ⟨0, by simp, ?_⟩
    subst heq
    have hx : x = (lo : ℝ) / 2 ^ 44 := le_antisymm h2 h1
    rw [hx]
    push_cast
    simp
  · have hr : (0 : ℝ) < ((hi - lo : ℕ) : ℝ) / 2 / 2 ^ 44 := by
      have : (0 : ℝ) < ((hi - lo : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
      positivity
    refine ⟨(x - ((lo + hi : ℕ) : ℝ) / 2 / 2 ^ 44) / (((hi - lo : ℕ) : ℝ) / 2 / 2 ^ 44), ?_, ?_⟩
    · rw [abs_div, abs_of_pos hr, div_le_one hr, abs_le]
      rw [Nat.cast_sub hle]
      push_cast
      constructor
      · have : (lo : ℝ) / 2 ^ 44 ≤ x := h1
        have e : -(((hi : ℝ) - lo) / 2 / 2 ^ 44) = (lo : ℝ) / 2 ^ 44 - ((lo : ℝ) + hi) / 2 / 2 ^ 44 := by ring
        rw [e]
        linarith
      · have e : ((hi : ℝ) - lo) / 2 / 2 ^ 44 = (hi : ℝ) / 2 ^ 44 - ((lo : ℝ) + hi) / 2 / 2 ^ 44 := by ring
        rw [e]
        linarith
    · have hne : ((hi - lo : ℕ) : ℝ) ≠ 0 := by
        have : (0 : ℝ) < ((hi - lo : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
        exact this.ne'
      field_simp
      ring

/-- The model of a variable on its interval, for the semantics `M6`. -/
theorem var_valid {a sl lo hi : ℕ} (ha : a < 6) (hsl : sl = 35 + sid6.getD a 0) :
    Valid M6 (varT M6.c sl lo hi)
      (fun t => ((lo + hi : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 + ((hi - lo : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 * t a) := by
  intro hok
  have hkp : P6.kp sl = true := by
    subst hsl
    have : ∀ a < 6, kp6 (35 + sid6.getD a 0) = true := by decide
    exact this a ha
  have hsl0 : sl ≠ 0 := by subst hsl; omega
  have hsln : sl < P6.n := by
    have h := kp6_lt hkp
    show sl < 209
    omega
  have h := varT_sound P6 hkp hsl0 hsln lo hi hok
  refine P6.sem.congr h (fun t _ => ?_)
  show ((lo + hi : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 + ((hi - lo : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 * mon6 t sl = _
  rw [hsl, mon6_var t a ha]

theorem leafK_eq (c : Ctx) (p : NPar) (strict : Bool) (ev : Ev) (b : Box) : leafK c p strict ev b =
    leafOK c strict (ev c p (varT c 35 b.l0 b.h0) (varT c 36 b.l1 b.h1) (varT c 39 b.l2 b.h2)
      (varT c 45 b.l3 b.h3) (varT c 47 b.l4 b.h4) (varT c 52 b.l5 b.h5)) := by
  simp only [leafK, withT_eq]

/-- **The test of a disjunct on a box.** -/
theorem leafK_sound {prog : List Instr} {κ : ℕ → ℝ} (hb : ∀ i ∈ prog, i.ballOK 44 κ) {strict : Bool} {b : Box}
    (h : leafK c6 par6 strict (runEv prog) b = true) : ∀ x : ℕ → ℝ, b.mem x →
      if strict = true then progVal κ prog [x 5, x 4, x 3, x 2, x 1, x 0] < 0
      else progVal κ prog [x 5, x 4, x 3, x 2, x 1, x 0] ≤ 0 := by
  rw [leafK_eq, ← M6_c] at h
  have henv : EnvValid M6
      [varT M6.c 52 b.l5 b.h5, varT M6.c 47 b.l4 b.h4, varT M6.c 45 b.l3 b.h3, varT M6.c 39 b.l2 b.h2,
        varT M6.c 36 b.l1 b.h1, varT M6.c 35 b.l0 b.h0]
      [fun t => ((b.l5 + b.h5 : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 + ((b.h5 - b.l5 : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 * t 5,
        fun t => ((b.l4 + b.h4 : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 + ((b.h4 - b.l4 : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 * t 4,
        fun t => ((b.l3 + b.h3 : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 + ((b.h3 - b.l3 : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 * t 3,
        fun t => ((b.l2 + b.h2 : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 + ((b.h2 - b.l2 : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 * t 2,
        fun t => ((b.l1 + b.h1 : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 + ((b.h1 - b.l1 : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 * t 1,
        fun t => ((b.l0 + b.h0 : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 + ((b.h0 - b.l0 : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 * t 0] :=
    List.Forall₂.cons (var_valid (a := 5) (by norm_num) (by decide))
      (List.Forall₂.cons (var_valid (a := 4) (by norm_num) (by decide))
        (List.Forall₂.cons (var_valid (a := 3) (by norm_num) (by decide))
          (List.Forall₂.cons (var_valid (a := 2) (by norm_num) (by decide))
            (List.Forall₂.cons (var_valid (a := 1) (by norm_num) (by decide))
              (List.Forall₂.cons (var_valid (a := 0) (by norm_num) (by decide)) List.Forall₂.nil)))))
  have hrun := run_sound M6 pi_par6 (κ := κ) prog henv hb
  have hleaf := leafOK_sound M6 hrun h
  intro x hx
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hx
  obtain ⟨τ0, hτ0, e0⟩ := affine_point h0.1 h0.2
  obtain ⟨τ1, hτ1, e1⟩ := affine_point h1.1 h1.2
  obtain ⟨τ2, hτ2, e2⟩ := affine_point h2.1 h2.2
  obtain ⟨τ3, hτ3, e3⟩ := affine_point h3.1 h3.2
  obtain ⟨τ4, hτ4, e4⟩ := affine_point h4.1 h4.2
  obtain ⟨τ5, hτ5, e5⟩ := affine_point h5.1 h5.2
  set t : ℕ → ℝ := fun a => match a with
    | 0 => τ0 | 1 => τ1 | 2 => τ2 | 3 => τ3 | 4 => τ4 | 5 => τ5 | _ => 0 with ht
  have htD : t ∈ M6.D := by
    intro i
    show |t i| ≤ 1
    rw [ht]
    match i with
    | 0 => exact hτ0
    | 1 => exact hτ1
    | 2 => exact hτ2
    | 3 => exact hτ3
    | 4 => exact hτ4
    | 5 => exact hτ5
    | n + 6 => simp
  have hfin := hleaf t htD
  simp only [List.map] at hfin
  have t0 : t 0 = τ0 := rfl
  have t1 : t 1 = τ1 := rfl
  have t2 : t 2 = τ2 := rfl
  have t3 : t 3 = τ3 := rfl
  have t4 : t 4 = τ4 := rfl
  have t5 : t 5 = τ5 := rfl
  rw [t0, t1, t2, t3, t4, t5, e0, e1, e2, e3, e4, e5] at hfin
  exact hfin

/-! ## The theorem of an entry -/

/-- **The theorem of an entry.** The balls of the constants pass `constsOK`, the programs of the disjuncts use
these balls, and the tree passes `check` on the box for the tests of the disjuncts: then at every point of the
box the value of some disjunct is negative (not positive, if the disjunct is not strict). -/
theorem entry_sound {consts : List (CExpr × Bool × ℕ × ℕ)} (hc : constsOK consts = true) {η : ℕ → ℝ}
    (hη : ∀ c ∈ consts, c.1.atomsOK 64 η) {progs : List (Bool × List Instr)}
    (hp : (progs.all fun sp => progConstOK consts sp.2) = true) {tree : Tree} {b : Box}
    (h : check (progs.map fun sp => leafK c6 par6 sp.1 (runEv sp.2)) tree b = true) :
    ∀ x : ℕ → ℝ, b.mem x → ∃ (d : ℕ) (sp : Bool × List Instr), progs[d]? = some sp ∧
      (if sp.1 = true then progVal (constVal consts η) sp.2 [x 5, x 4, x 3, x 2, x 1, x 0] < 0
        else progVal (constVal consts η) sp.2 [x 5, x 4, x 3, x 2, x 1, x 0] ≤ 0) := by
  intro x hx
  refine check_sound (Q := fun d x => ∃ sp : Bool × List Instr, progs[d]? = some sp ∧
    (if sp.1 = true then progVal (constVal consts η) sp.2 [x 5, x 4, x 3, x 2, x 1, x 0] < 0
      else progVal (constVal consts η) sp.2 [x 5, x 4, x 3, x 2, x 1, x 0] ≤ 0)) ?_ tree b h x hx
  intro d f hf b' hfb x' hx'
  rw [List.getElem?_map] at hf
  cases hsp : progs[d]? with
  | none => rw [hsp] at hf; simp at hf
  | some sp =>
    rw [hsp] at hf
    have hf' : leafK c6 par6 sp.1 (runEv sp.2) = f := by simpa using hf
    rw [← hf'] at hfb
    have hmem : sp ∈ progs := List.mem_of_getElem? hsp
    rw [List.all_eq_true] at hp
    have hpc := hp sp hmem
    unfold progConstOK at hpc
    rw [List.all_eq_true] at hpc
    exact ⟨sp, rfl, leafK_sound (fun i hi => ballOK_of_const hc hη i (hpc i hi)) hfb x' hx'⟩

end Kepler.Nonlinear
