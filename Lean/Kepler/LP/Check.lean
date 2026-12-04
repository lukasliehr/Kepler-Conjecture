import Kepler.LP.Branch

/-!
# (C3) Linear programs: the checker (`Init` only)

**The test of a leaf** (`farkas`). A certificate of a leaf is a list of row names with natural multipliers
`y_i`. The rows `Σ a_i z ≥ b_i` of the branch with these names are added up with the multipliers. A linear form
with natural coefficients is one natural number: the coefficient of the variable with the slot `s` is the digit
`s` in the base `2^w` (`packT`), so that a product with a multiplier and a sum of linear forms are one product
and one sum of natural numbers. The positive and the negative coefficients are kept in two numbers `P`, `N`.
The test passes if no digit can overflow (`W < 2^w` for the sum `W` of all coefficients) and

  `max over the box of Σ_s (P_s - N_s) z_s  <  Σ y_i b_i`,

where the maximum is the sum over the slots of `(P_s - N_s) · hi_s` or `(P_s - N_s) · lo_s` (`peel`). Then no
point of the box satisfies all rows.

**The test of a tree** (`checkT`). A certificate of a graph is the list of the nodes of its tree in preorder:
`X` (the deductions give a contradiction), `L` (a leaf with its multipliers), `S` (a split rule, followed by the
subtrees of its branches), `H` (a branch that another theorem checks: the parts of a large tree).

**What a successful test means** (`RefutableBy`). `Checked g`: the graph `g` has a tree of branches from the
branch without data, every leaf of which is contradictory or passes the test of a leaf. The step from the test
of a leaf to the real numbers is `Sound.lean`.
-/

namespace Kepler.LP

/-! ## Normal forms: a branch all of whose numbers are numerals -/

noncomputable def forceNats {α : Type} : List Nat → (List Nat → α) → α :=
  List.rec (motive := fun _ => (List Nat → α) → α) (fun K => K [])
    (fun a _ ih K => frc a fun a' => ih fun l' => K (a' :: l'))

noncomputable def forceBool {α : Type} (b : Bool) (K : Bool → α) : α :=
  Bool.rec (motive := fun _ => α) (K false) (K true) b

noncomputable def forceKind {α : Type} (k : FKind) (K : FKind → α) : α :=
  FKind.rec (motive := fun _ => α) (K .std) (K .flatFree) (K .diag3) (K .ff) (K .sf) (K .af) (K .apex4)
    (K .apex5) k

noncomputable def forceFace {α : Type} (f : Face) (K : Face → α) : α :=
  forceNats f.nodes fun ns => forceKind f.kind fun k => forceBool f.big fun b => forceBool f.small fun s =>
    K ⟨ns, k, b, s⟩

noncomputable def forceFaces {α : Type} : List Face → (List Face → α) → α :=
  List.rec (motive := fun _ => (List Face → α) → α) (fun K => K [])
    (fun f _ ih K => forceFace f fun f' => ih fun l' => K (f' :: l'))

/-- `K b`, with all numbers of the branch `b` as numerals. -/
noncomputable def Branch.force {α : Type} (b : Branch) (K : Branch → α) : α :=
  forceFaces b.faces fun fs => frc b.lo fun lo => frc b.hi fun hi => frc b.mid fun mid => frc b.top fun top =>
    frc b.short fun sh => frc b.long fun lg => K ⟨fs, lo, hi, mid, top, sh, lg⟩

theorem forceNats_eq {α : Type} (l : List Nat) (K : List Nat → α) : forceNats l K = K l := by
  induction l generalizing K with
  | nil => rfl
  | cons a l ih =>
    show frc a (fun a' => forceNats l fun l' => K (a' :: l')) = K (a :: l)
    rw [frc_eq, ih]

theorem forceBool_eq {α : Type} (b : Bool) (K : Bool → α) : forceBool b K = K b := by
  cases b <;> rfl

theorem forceKind_eq {α : Type} (k : FKind) (K : FKind → α) : forceKind k K = K k := by
  cases k <;> rfl

theorem forceFace_eq {α : Type} (f : Face) (K : Face → α) : forceFace f K = K f := by
  unfold forceFace
  rw [forceNats_eq, forceKind_eq, forceBool_eq, forceBool_eq]

theorem forceFaces_eq {α : Type} (l : List Face) (K : List Face → α) : forceFaces l K = K l := by
  induction l generalizing K with
  | nil => rfl
  | cons f l ih =>
    show forceFace f (fun f' => forceFaces l fun l' => K (f' :: l')) = K (f :: l)
    rw [forceFace_eq, ih]

theorem Branch.force_eq {α : Type} (b : Branch) (K : Branch → α) : b.force K = K b := by
  unfold Branch.force
  rw [forceFaces_eq]
  simp only [frc_eq]

/-! ## The test of a leaf -/

/-- The packed number of a linear form in the base `2^w`: the coefficient of a variable is added to the digit
of its slot. A variable out of range has the slot `NS`, beyond the digits that `peel` reads. -/
noncomputable def packN (w : Nat) : List (Var × Nat) → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun vc _ ih => Nat.add (Nat.shiftLeft vc.2 (Nat.mul w vc.1.slot)) ih)

/-- The sum of the coefficients of a linear form. -/
noncomputable def wtN : List (Var × Nat) → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun vc _ ih => Nat.add vc.2 ih)

/-- The state of the sum with the row `r` times `y` added. -/
noncomputable def leafAdd {α : Type} (w y : Nat) (r : Row) (P N RP RN W : Nat)
    (K : Nat → Nat → Nat → Nat → Nat → α) : α :=
  K (Nat.add P (Nat.mul y (packN w r.pos))) (Nat.add N (Nat.mul y (packN w r.neg)))
    (Nat.add RP (Nat.mul y r.rp)) (Nat.add RN (Nat.mul y r.rn))
    (Nat.add W (Nat.mul y (Nat.add (wtN r.pos) (wtN r.neg))))

/-- The row of an item of a certificate: the number of a row name (8 bits) and its two numbers (6 bits
each). -/
noncomputable def itemRow (rowOf : Nat → Nat → Nat → Option Row) (it : Nat) : Option Row :=
  rowOf (Nat.land it 255) (Nat.land (Nat.shiftRight it 8) 63) (Nat.land (Nat.shiftRight it 14) 63)

/-- The sum of the rows of a certificate with their multipliers. The certificate is the number `data`: `n`
items of 52 bits, each a row (20 bits, `itemRow`) and its multiplier. The state: the packed positive and
negative coefficients `P`, `N`, the positive and negative parts `RP`, `RN` of the right side, and the sum `W`
of all coefficients. The result is `K` of the final state, or `false` if a row does not exist. -/
noncomputable def leafLoop (rowOf : Nat → Nat → Nat → Option Row) (w : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Nat → Bool) → Bool)
    (fun _ P N RP RN W K => K P N RP RN W)
    (fun _ ih data P N RP RN W K =>
      Option.rec (motive := fun _ => Bool) false
        (fun r => leafAdd w (Nat.shiftRight (Nat.land data 4503599627370495) 20) r P N RP RN W
          (ih (Nat.shiftRight data 52)) K)
        (itemRow rowOf (Nat.land data 4503599627370495)))

/-- The upper bound of the variable with the slot `s`, in units of `10⁻¹⁵`. -/
noncomputable def hiS (s : Nat) : Nat :=
  sel (Nat.blt s 16) bYnHi (sel (Nat.blt s 136) bYeHi
    (frc (Nat.mod (Nat.sub s 136) 14) fun r =>
      sel (Nat.blt r 6) bAz (sel (Nat.blt r 12) bRh (sel (Nat.beq r 12) bSol bTau))))

/-- The lower bound of the variable with the slot `s`, in units of `10⁻¹⁵`. -/
noncomputable def loS (s : Nat) : Nat := sel (Nat.blt s 136) bYnLo 0

/-- One slot of `peel`: the digits `p`, `q` of the slot `s` add `(p - q) · hi` to `U` or `(q - p) · lo` to
`L`. -/
noncomputable def peelStep (w : Nat) (ih : Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Bool) → Bool)
    (s P N U L : Nat) (K : Nat → Nat → Bool) (p q : Nat) : Bool :=
  sel (Nat.ble q p)
    (ih (Nat.add s 1) (Nat.shiftRight P w) (Nat.shiftRight N w) (Nat.add U (Nat.mul (Nat.sub p q) (hiS s))) L K)
    (ih (Nat.add s 1) (Nat.shiftRight P w) (Nat.shiftRight N w) U (Nat.add L (Nat.mul (Nat.sub q p) (loS s))) K)

/-- The maximum over the box of the linear form with the packed coefficients `P - N`, slot by slot from the
slot `s`: `K U L` for the maximum `U - L` (in units of `10⁻¹⁵`), or `false` if digits remain after the last
slot. `mask = 2^w - 1`. -/
noncomputable def peel (w mask : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Bool) → Bool)
    (fun _ P N U L K => sel (band (Nat.beq P 0) (Nat.beq N 0)) (K U L) false)
    (fun _ ih s P N U L K =>
      sel (band (Nat.beq P 0) (Nat.beq N 0)) (K U L)
        (peelStep w ih s P N U L K (Nat.land P mask) (Nat.land N mask)))

/-- The last comparison of the test of a leaf. -/
noncomputable def finalOK (RP RN U L : Nat) : Bool :=
  Nat.blt (Nat.add U (Nat.mul S15 RN)) (Nat.add L (Nat.mul S15 RP))

/-- The test of a leaf for the rows `rowOf`: the certificate `data` of `n` items, with digits of `w` bits. -/
noncomputable def farkasWith (rowOf : Nat → Nat → Nat → Option Row) (w n data : Nat) : Bool :=
  leafLoop rowOf w n data 0 0 0 0 0 fun P N RP RN W =>
    sel (Nat.blt W (Nat.pow 2 w)) (peel w (Nat.sub (Nat.pow 2 w) 1) NS 0 P N 0 0 (finalOK RP RN)) false

/-- **The test of a leaf**: the certificate proves that the linear program of the branch `br` is infeasible. -/
noncomputable def farkas (br : Branch) (w n data : Nat) : Bool :=
  br.force fun b => farkasWith (fun k x y => rowAt b (decodeId k x y)) w n data

/-! ## The test of a tree -/

/-- A node of a certificate of a graph. -/
inductive Node where
  /-- the deductions give a contradiction -/
  | X
  /-- a leaf: digits of `w` bits, `n` rows, the rows and multipliers -/
  | L (w n data : Nat)
  /-- a split; the certificates of its branches follow -/
  | S (r : Rule)
  /-- a branch that is checked by another theorem -/
  | H
  deriving DecidableEq

/-- The result of a test: the rest of the certificate and the branches that are left to other theorems. -/
abbrev Res := Option (List Node × List Branch)

/-- The tests of the branches `ks` one after the other. -/
def checkKids (g : Branch → List Node → List Branch → Res) : List Branch → List Node → List Branch → Res
  | [], c, obl => some (c, obl)
  | k :: ks, c, obl =>
    match g k c obl with
    | none => none
    | some p => checkKids g ks p.1 p.2

/-- The test of the branch `br` with the first node of the certificate; `rec` tests the branches of a split. -/
noncomputable def stepT (rec : Branch → List Node → List Branch → Res) (br : Branch) :
    List Node → List Branch → Res
  | [], _ => none
  | .H :: rest, obl => some (rest, br :: obl)
  | .X :: rest, obl =>
    match propagate br with
    | none => some (rest, obl)
    | some _ => none
  | .L w n data :: rest, obl =>
    match propagate br with
    | none => none
    | some b => sel (farkas b w n data) (some (rest, obl)) none
  | .S r :: rest, obl =>
    match propagate br with
    | none => none
    | some b =>
      b.force fun b =>
        match applySplit b r with
        | none => none
        | some kids => checkKids rec kids rest obl

/-- The test of a tree of height at most `f` for the branch `br`. -/
noncomputable def checkT : Nat → Branch → List Node → List Branch → Res
  | 0, _, _, _ => none
  | f + 1, br, c, obl => br.force fun br => stepT (checkT f) br c obl

/-- The certificate `c` is a tree for the branch `b` that leaves the branches `obls` to other theorems. -/
noncomputable def checkP (f : Nat) (b : Branch) (c : List Node) (obls : List Branch) : Bool :=
  match checkT f b c [] with
  | some ([], o) => decide (o = obls)
  | _ => false

/-! ## The meaning of a successful test -/

/-- The branch `br` has a tree of branches whose leaves are contradictory or have the property `P`: the
deductions are added to a branch; then it is contradictory, or it is a leaf with `P`, or a rule replaces it by
branches that have such trees. -/
inductive RefutableBy (P : Branch → Prop) : Branch → Prop where
  | empty {br : Branch} (h : propagate br = none) : RefutableBy P br
  | leaf {br b : Branch} (h : propagate br = some b) (hp : P b) : RefutableBy P br
  | split {br b : Branch} (r : Rule) {kids : List Branch} (h : propagate br = some b)
      (hs : applySplit b r = some kids) (hk : ∀ k, k ∈ kids → RefutableBy P k) : RefutableBy P br

theorem RefutableBy.mono {P Q : Branch → Prop} (hPQ : ∀ b, P b → Q b) {br : Branch} (h : RefutableBy P br) :
    RefutableBy Q br := by
  induction h with
  | empty h => exact .empty h
  | leaf h hp => exact .leaf h (hPQ _ hp)
  | split r h hs _ ih => exact .split r h hs ih

/-- The branch passes the test of a leaf with some certificate. -/
def LeafOK (b : Branch) : Prop := ∃ w n data, farkas b w n data = true

/-- The branch has a tree all of whose leaves are contradictory or pass the test of a leaf. -/
def PartOK (b : Branch) : Prop := RefutableBy LeafOK b

/-- **The graph `g` is checked**: its branch without data has a tree all of whose leaves are contradictory or
pass the test of a leaf. -/
def Checked (g : List (List Nat)) : Prop := RefutableBy LeafOK (init g)

theorem all_nil {α : Type} {P : α → Prop} : ∀ x, x ∈ ([] : List α) → P x :=
  fun _ h => absurd h List.not_mem_nil

theorem all_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (h : P a) (hl : ∀ x, x ∈ l → P x) :
    ∀ x, x ∈ a :: l → P x := by
  intro x hx
  rcases List.mem_cons.mp hx with h0 | h0
  · rw [h0]
    exact h
  · exact hl x h0

theorem checkKids_sound {R : Branch → Prop} {g : Branch → List Node → List Branch → Res}
    (hg : ∀ k c obl c' obl', g k c obl = some (c', obl') →
      ∃ new, obl' = new ++ obl ∧ ((∀ b, b ∈ new → R b) → R k)) :
    ∀ ks c obl c' obl', checkKids g ks c obl = some (c', obl') →
      ∃ new, obl' = new ++ obl ∧ ((∀ b, b ∈ new → R b) → ∀ k, k ∈ ks → R k) := by
  intro ks
  induction ks with
  | nil =>
    intro c obl c' obl' h
    have h2 : (c, obl) = (c', obl') := Option.some.inj h
    have h3 : obl = obl' := congrArg Prod.snd h2
    exact ⟨[], h3 ▸ rfl, fun _ => all_nil⟩
  | cons k ks ih =>
    intro c obl c' obl' h
    cases hgk : g k c obl with
    | none =>
      have h1 : checkKids g (k :: ks) c obl = none := by
        show (match g k c obl with | none => none | some p => checkKids g ks p.1 p.2) = none
        rw [hgk]
      rw [h1] at h
      exact absurd h (by simp)
    | some p =>
      have h1 : checkKids g (k :: ks) c obl = checkKids g ks p.1 p.2 := by
        show (match g k c obl with | none => none | some p => checkKids g ks p.1 p.2) = _
        rw [hgk]
      rw [h1] at h
      obtain ⟨new1, e1, k1⟩ := hg k c obl p.1 p.2 hgk
      obtain ⟨new2, e2, k2⟩ := ih p.1 p.2 c' obl' h
      refine ⟨new2 ++ new1, by rw [e2, e1, List.append_assoc], fun hall => ?_⟩
      exact all_cons (k1 fun b hb => hall b (List.mem_append.mpr (Or.inr hb)))
        (k2 fun b hb => hall b (List.mem_append.mpr (Or.inl hb)))

theorem stepT_sound {rec : Branch → List Node → List Branch → Res}
    (hrec : ∀ k c obl c' obl', rec k c obl = some (c', obl') →
      ∃ new, obl' = new ++ obl ∧ ((∀ b, b ∈ new → PartOK b) → PartOK k))
    (br : Branch) (c : List Node) (obl : List Branch) (c' : List Node) (obl' : List Branch)
    (h : stepT rec br c obl = some (c', obl')) :
    ∃ new, obl' = new ++ obl ∧ ((∀ b, b ∈ new → PartOK b) → PartOK br) := by
  cases c with
  | nil => exact absurd h (by simp [stepT])
  | cons nd rest =>
    cases nd with
    | H =>
      have h2 : (rest, br :: obl) = (c', obl') := Option.some.inj h
      have h3 : br :: obl = obl' := congrArg Prod.snd h2
      exact ⟨[br], h3 ▸ rfl, fun hall => hall br (List.mem_cons_self)⟩
    | X =>
      cases hp : propagate br with
      | none =>
        have h1 : stepT rec br (Node.X :: rest) obl = some (rest, obl) := by
          show (match propagate br with | none => some (rest, obl) | some _ => none) = _
          rw [hp]
        rw [h1] at h
        have h3 : obl = obl' := congrArg Prod.snd (Option.some.inj h)
        exact ⟨[], h3 ▸ rfl, fun _ => RefutableBy.empty hp⟩
      | some b =>
        have h1 : stepT rec br (Node.X :: rest) obl = none := by
          show (match propagate br with | none => some (rest, obl) | some _ => none) = _
          rw [hp]
        rw [h1] at h
        exact absurd h (by simp)
    | L w n data =>
      cases hp : propagate br with
      | none =>
        have h1 : stepT rec br (Node.L w n data :: rest) obl = none := by
          show (match propagate br with
            | none => none | some b => sel (farkas b w n data) (some (rest, obl)) none) = _
          rw [hp]
        rw [h1] at h
        exact absurd h (by simp)
      | some b =>
        have h1 : stepT rec br (Node.L w n data :: rest) obl = sel (farkas b w n data) (some (rest, obl)) none := by
          show (match propagate br with
            | none => none | some b => sel (farkas b w n data) (some (rest, obl)) none) = _
          rw [hp]
        rw [h1] at h
        cases hf : farkas b w n data with
        | false =>
          rw [hf, sel_false] at h
          exact absurd h (by simp)
        | true =>
          rw [hf, sel_true] at h
          have h3 : obl = obl' := congrArg Prod.snd (Option.some.inj h)
          exact ⟨[], h3 ▸ rfl, fun _ => RefutableBy.leaf hp ⟨w, n, data, hf⟩⟩
    | S r =>
      cases hp : propagate br with
      | none =>
        have h1 : stepT rec br (Node.S r :: rest) obl = none := by
          show (match propagate br with
            | none => none
            | some b => b.force fun b =>
              match applySplit b r with
              | none => none
              | some kids => checkKids rec kids rest obl) = _
          rw [hp]
        rw [h1] at h
        exact absurd h (by simp)
      | some b =>
        have h1 : stepT rec br (Node.S r :: rest) obl =
            (match applySplit b r with
              | none => none
              | some kids => checkKids rec kids rest obl) := by
          show (match propagate br with
            | none => none
            | some b => b.force fun b =>
              match applySplit b r with
              | none => none
              | some kids => checkKids rec kids rest obl) = _
          rw [hp]
          exact Branch.force_eq b _
        rw [h1] at h
        cases hs : applySplit b r with
        | none =>
          rw [hs] at h
          exact absurd h (by simp)
        | some kids =>
          rw [hs] at h
          obtain ⟨new, e, hk⟩ := checkKids_sound (R := PartOK) hrec kids rest obl c' obl' h
          exact ⟨new, e, fun hall => RefutableBy.split r hp hs (hk hall)⟩

theorem checkT_sound : ∀ (f : Nat) (br : Branch) (c : List Node) (obl : List Branch) (c' : List Node)
    (obl' : List Branch), checkT f br c obl = some (c', obl') →
    ∃ new, obl' = new ++ obl ∧ ((∀ b, b ∈ new → PartOK b) → PartOK br) := by
  intro f
  induction f with
  | zero =>
    intro br c obl c' obl' h
    exact absurd (show (none : Res) = some (c', obl') from h) (by simp)
  | succ f ih =>
    intro br c obl c' obl' h
    have h1 : checkT (f + 1) br c obl = stepT (checkT f) br c obl := Branch.force_eq br _
    rw [h1] at h
    exact stepT_sound ih br c obl c' obl' h

/-- **A branch with a tree whose open branches have trees has a tree.** -/
theorem partOK_of_checkP {f : Nat} {b : Branch} {c : List Node} {obls : List Branch}
    (h : checkP f b c obls = true) (hp : ∀ x, x ∈ obls → PartOK x) : PartOK b := by
  unfold checkP at h
  split at h
  · next o heq =>
    have ho : o = obls := of_decide_eq_true h
    obtain ⟨new, e, hk⟩ := checkT_sound f b c [] [] o heq
    have hn : new = obls := by
      rw [← ho, e, List.append_nil]
    exact hk (hn ▸ hp)
  · exact absurd h (by simp)

/-- **A graph with a tree whose open branches have trees is checked.** -/
theorem checked_of_checkP {f : Nat} {g : List (List Nat)} {c : List Node} {obls : List Branch}
    (h : checkP f (init g) c obls = true) (hp : ∀ x, x ∈ obls → PartOK x) : Checked g :=
  partOK_of_checkP h hp

end Kepler.LP
