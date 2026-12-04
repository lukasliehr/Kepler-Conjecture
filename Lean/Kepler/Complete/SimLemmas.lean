import Kepler.Complete.Sim

/-!
# Completeness of the generation: lemmas for the step of the simulation

* `pwMap`, `pwRun_map`: the walk commutes with a map of the vertices.
* `pwRun_face`, `pwRun_k`, `nfinal_k`: the face and the number of new vertices of a walk.
* `NV`, `nvalid_of_NV`: the validity of a walk of `cand` from conditions on its items.
* `mem_kidsRange`: a valid candidate of a size `3 ≤ m ≤ M` is a child in `Reach`.
-/

set_option linter.unusedSectionVars false

namespace Kepler.Complete

open Kepler.Tame PMap
open Kepler.LP (frc sel band bor nb nth len BT frc_eq sel_true sel_false)

/-! ## Maps of walks -/

/-- The image of a walk under a map of the vertices. -/
def pwMap {α β : Type} (f : α → β) (p : PW α) : PW β :=
  ⟨p.o, p.run.map f, p.k, p.face.map f, p.cuts.map (List.map f)⟩

theorem pwStep_map {α β : Type} (f : α → β) (ys : List α) (p : PW α) (it : ℕ) (z : α) :
    pwMap f (pwStep ys p it z) = pwStep (ys.map f) (pwMap f p) it (f z) := by
  unfold pwStep pwMap
  by_cases h0 : it = 0
  · simp [h0]
  · by_cases h1 : p.run = [] ∧ it = p.o + 1
    · have h1' : p.run.map f = [] ∧ it = p.o + 1 := ⟨by rw [h1.1]; rfl, h1.2⟩
      simp only [h0, h1, h1', if_false, if_true, and_self]
      simp
    · have h1' : ¬ (p.run.map f = [] ∧ it = p.o + 1) := by
        rintro ⟨h2, h3⟩
        exact h1 ⟨List.map_eq_nil_iff.mp h2, h3⟩
      rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1']
      simp [List.map_drop, List.map_take]

theorem pwRun_map {α β : Type} (f : α → β) (ys : List α) :
    ∀ (S : List (ℕ × α)) (p : PW α),
      pwMap f (pwRun ys p S) = pwRun (ys.map f) (pwMap f p) (S.map fun q => (q.1, f q.2)) := by
  intro S
  induction S with
  | nil => intro p; rfl
  | cons q S ih =>
    intro p
    simp only [pwRun_cons, List.map_cons]
    rw [ih, pwStep_map]

theorem pwRun_face {α : Type} (ys : List α) :
    ∀ (S : List (ℕ × α)) (p : PW α), (pwRun ys p S).face = (S.map Prod.snd).reverse ++ p.face := by
  intro S
  induction S with
  | nil => intro p; simp
  | cons q S ih =>
    intro p
    simp only [pwRun_cons, List.map_cons, List.reverse_cons]
    rw [ih, pwStep_face]
    simp

theorem pwStep_k {α : Type} (ys : List α) (p : PW α) (it : ℕ) (z : α) :
    (pwStep ys p it z).k = if it = 0 then p.k + 1 else p.k := by
  unfold pwStep
  split_ifs <;> rfl

theorem nfinal_k (s : PG) (ys : List ℕ) (hL : 1 < ys.length) :
    ∀ (its : List ℕ) (p : PW ℕ), (nfinal s ys p its).k = p.k + its.count 0 := by
  intro its
  induction its with
  | nil =>
    intro p
    show (nstep s ys p (ys.length - 1)).k = _
    unfold nstep
    rw [pwStep_k, if_neg (by omega)]
    simp
  | cons it its ih =>
    intro p
    show (nfinal s ys (nstep s ys p it) its).k = _
    rw [ih]
    unfold nstep
    rw [pwStep_k, List.count_cons]
    by_cases h : it = 0
    · subst h; simp; ring
    · simp [h]

/-! ## Validity of the walk of a candidate -/

/-- Conditions on the items of a candidate under which its walk does not fail: `o` is the offset of the last old
vertex, `prevOld` says whether the last vertex is old, `k` is the number of new vertices so far. -/
def NV (s : PG) (ys : List ℕ) : ℕ → Bool → ℕ → List ℕ → Prop
  | o, prevOld, _, [] => o + 1 < ys.length ∧
      (prevOld = true → ys.length - 1 ≠ o + 1 → nb s.adj (16 * ys.getD o 0 + ys.getD (ys.length - 1) 0) = false)
  | o, prevOld, k, it :: its =>
      if it = 0 then s.nv + k < 15 ∧ NV s ys o false (k + 1) its
      else o < it ∧ it + 1 < ys.length ∧
        (prevOld = true → it ≠ o + 1 → nb s.adj (16 * ys.getD o 0 + ys.getD it 0) = false) ∧
        NV s ys it true k its

theorem nvalid_of_NV (s : PG) (ys : List ℕ) : ∀ (its : List ℕ) (p : PW ℕ),
    NV s ys p.o (decide (p.run = [])) p.k its → (p.run = [] → hd p.face = ys.getD p.o 0) → NValid s ys p its := by
  intro its
  induction its with
  | nil =>
    intro p h hface
    refine ⟨h.1, ?_⟩
    intro ⟨hr, hne⟩
    rw [hface hr]
    exact h.2 (by simp [hr]) hne
  | cons it its ih =>
    intro p h hface
    unfold NV at h
    by_cases h0 : it = 0
    · rw [if_pos h0] at h
      subst h0
      refine ⟨by rw [if_pos rfl]; exact h.1, ?_⟩
      apply ih
      · have e : nstep s ys p 0 = ⟨p.o, (s.nv + p.k) :: p.run, p.k + 1, (s.nv + p.k) :: p.face, p.cuts⟩ := by
          unfold nstep pwStep
          simp
        rw [e]
        simpa using h.2
      · intro hr
        unfold nstep pwStep at hr
        simp at hr
    · rw [if_neg h0] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨?_, ?_⟩
      · rw [if_neg h0]
        refine ⟨h1, h2, ?_⟩
        intro ⟨hr, hne⟩
        rw [hface hr]
        exact h3 (by simp [hr]) hne
      · have ho : (nstep s ys p it).o = it := by
          unfold nstep
          rw [pwStep_o, if_neg h0]
        have hrun : (nstep s ys p it).run = [] := by
          unfold nstep pwStep
          rw [if_neg h0]
          split_ifs <;> rfl
        have hk : (nstep s ys p it).k = p.k := by
          unfold nstep
          rw [pwStep_k, if_neg h0]
        have hf : (nstep s ys p it).face = ys.getD it 0 :: p.face := by
          unfold nstep
          rw [pwStep_face, if_neg h0]
        apply ih
        · rw [ho, hrun, hk]
          simpa using h4
        · intro _
          rw [hf, ho]
          rfl

/-! ## Children in `Reach` -/

theorem mem_kidsOf_of {s c : PG} {ch : Chosen} {n desc : ℕ}
    (hc : cand s ch.ys ch.L ch.rest n desc = some c) : ∀ ds : List ℕ, desc ∈ ds → c ∈ kidsOf s ch n ds := by
  intro ds
  induction ds with
  | nil => intro h; exact absurd h List.not_mem_nil
  | cons d ds ih =>
    intro h
    have e : kidsOf s ch n (d :: ds) =
        (match cand s ch.ys ch.L ch.rest n d with
          | none => kidsOf s ch n ds
          | some x => x :: kidsOf s ch n ds) := rfl
    rw [e]
    rcases List.mem_cons.mp h with rfl | h'
    · rw [hc]
      exact List.mem_cons_self
    · cases cand s ch.ys ch.L ch.rest n d with
      | none => exact ih h'
      | some x => exact List.mem_cons_of_mem _ (ih h')

theorem mem_kidsRange_of {s c : PG} {ch : Chosen} {m desc : ℕ}
    (hd : desc ∈ cands ch.L m) (hc : cand s ch.ys ch.L ch.rest m desc = some c) :
    ∀ k n, n ≤ m → m < n + k → c ∈ kidsRange s ch k n := by
  intro k
  induction k with
  | zero => intro n h1 h2; omega
  | succ k ih =>
    intro n h1 h2
    have e : kidsRange s ch (k + 1) n = kidsOf s ch n (cands ch.L n) ++ kidsRange s ch k (n + 1) := rfl
    rw [e, List.mem_append]
    by_cases hn : n = m
    · subst hn
      exact Or.inl (mem_kidsOf_of hc _ hd)
    · exact Or.inr (ih (n + 1) (by omega) (by omega))

/-! ## Lists of pairs -/

theorem pathPairs_map {α β : Type} (f : α → β) : ∀ l : List α,
    pathPairs (l.map f) = (pathPairs l).map (Prod.map f f) := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [List.map_cons, pathPairs_cons_cons] at ih ⊢
      rw [ih]
      rfl

theorem pathPairs_prefix {α : Type} : ∀ (A B : List α), pathPairs A <+: pathPairs (A ++ B) := by
  intro A
  induction A with
  | nil => intro B; exact List.nil_prefix
  | cons a A ih =>
    intro B
    cases A with
    | nil => exact List.nil_prefix
    | cons b A =>
      simp only [List.cons_append, pathPairs_cons_cons]
      exact List.prefix_cons_inj (a, b) |>.mpr (ih B)

theorem pathPairs_sub_cycPairs {α : Type} {l : List α} {e : α × α} (h : e ∈ pathPairs l) : e ∈ cycPairs l := by
  cases l with
  | nil => simp at h
  | cons x t =>
    rw [cycPairs_cons, show x :: (t ++ [x]) = (x :: t) ++ [x] by simp]
    exact (pathPairs_prefix _ _).subset h

theorem pathPairs_sub_cons {α : Type} {a : α} {l : List α} {e : α × α} (h : e ∈ pathPairs l) :
    e ∈ pathPairs (a :: l) := by
  cases l with
  | nil => simp at h
  | cons b l =>
    rw [pathPairs_cons_cons]
    exact List.mem_cons_of_mem _ h

/-! ## Closure of the walk -/

/-- All the vertices of a walk satisfy `P`. -/
def PWAll {α : Type} (P : α → Prop) (w : PW α) : Prop :=
  (∀ x ∈ w.run, P x) ∧ (∀ x ∈ w.face, P x) ∧ (∀ c ∈ w.cuts, ∀ x ∈ c, P x)

theorem pwRun_all {α : Type} (P : α → Prop) (ys : List α) (hys : ∀ y ∈ ys, P y) :
    ∀ (S : List (ℕ × α)) (w : PW α), PWAll P w → (∀ q ∈ S, P q.2) → PWAll P (pwRun ys w S) := by
  intro S
  induction S with
  | nil => intro w hw _; exact hw
  | cons q S ih =>
    intro w hw hS
    rw [pwRun_cons]
    apply ih _ _ (fun q' hq' => hS q' (List.mem_cons_of_mem _ hq'))
    have hq := hS q List.mem_cons_self
    obtain ⟨h1, h2, h3⟩ := hw
    unfold pwStep
    split_ifs
    · refine ⟨?_, ?_, h3⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact hq; exact h1 x hx
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact hq; exact h2 x hx
    · refine ⟨fun x hx => absurd hx List.not_mem_nil, ?_, h3⟩
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact hq; exact h2 x hx
    · refine ⟨fun x hx => absurd hx List.not_mem_nil, ?_, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact hq; exact h2 x hx
      · intro c hc x hx
        rcases List.mem_cons.mp hc with rfl | hc
        · rcases List.mem_append.mp hx with hx | hx
          · exact h1 x hx
          · exact hys x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
        · exact h3 c hc x hx

/-! ## The walk on numbers is the image of the walk on the plane map -/

variable {V : Type} [DecidableEq V]

theorem drop_eq_cons_getElem {l : List V} {k : ℕ} {z : V} {t : List V} (h : l.drop k = z :: t) :
    ∃ hk : k < l.length, l[k] = z := by
  have hk : k < l.length := by
    by_contra hc
    rw [List.drop_eq_nil_of_le (by omega)] at h
    exact absurd h.symm (List.cons_ne_nil z t)
  refine ⟨hk, ?_⟩
  rw [List.drop_eq_getElem_cons hk] at h
  exact (List.cons.inj h).1

theorem nfinal_stream (s : PG) (ys : List ℕ) (Y nvs : List V) (ψ : V → ℕ) (hnd : nvs.Nodup)
    (hψY : ∀ z ∈ Y, ψ z = ys.getD (itm Y z) 0) (hψN : ∀ z, z ∉ Y → ψ z = s.nv + nvs.idxOf z)
    (hL1 : 1 < ys.length) (zl : V) (hzl : zl ∈ Y) (hzl' : itm Y zl = ys.length - 1) :
    ∀ (zs : List V) (q : PW ℕ), (∀ z ∈ zs, z ∈ Y → itm Y z ≠ 0) →
      nvs.drop q.k = zs.filter (fun z => z ∉ Y) →
      nfinal s ys q (zs.map (itm Y)) = pwRun ys q ((zs ++ [zl]).map fun z => (itm Y z, ψ z)) := by
  intro zs
  induction zs with
  | nil =>
    intro q _ _
    show nstep s ys q (ys.length - 1) = pwStep ys q (itm Y zl) (ψ zl)
    unfold nstep
    rw [if_neg (by omega), hzl', hψY zl hzl, hzl']
  | cons z zs ih =>
    intro q hz hdrop
    show nfinal s ys (nstep s ys q (itm Y z)) (zs.map (itm Y)) =
      pwRun ys (pwStep ys q (itm Y z) (ψ z)) ((zs ++ [zl]).map fun z => (itm Y z, ψ z))
    have hstep : nstep s ys q (itm Y z) = pwStep ys q (itm Y z) (ψ z) := by
      unfold nstep
      by_cases hzY : z ∈ Y
      · rw [if_neg (hz z List.mem_cons_self hzY), hψY z hzY]
      · have h0 : itm Y z = 0 := if_neg hzY
        rw [if_pos h0, hψN z hzY]
        rw [List.filter_cons_of_pos (by simpa using hzY)] at hdrop
        obtain ⟨hk, hkz⟩ := drop_eq_cons_getElem hdrop
        rw [← hkz, hnd.idxOf_getElem]
    rw [hstep]
    apply ih _ (fun z' hz' => hz z' (List.mem_cons_of_mem _ hz'))
    rw [pwStep_k]
    by_cases hzY : z ∈ Y
    · rw [if_neg (hz z List.mem_cons_self hzY)]
      rw [List.filter_cons_of_neg (by simpa using hzY)] at hdrop
      exact hdrop
    · have h0 : itm Y z = 0 := if_neg hzY
      rw [if_pos h0, ← List.drop_drop, hdrop, List.filter_cons_of_pos (by simpa using hzY)]
      rfl

theorem nv_stream (s : PG) (ys : List ℕ) (Y : List V) (K : ℕ) (hK : s.nv + K ≤ 15) (zl : V) (hzl : zl ∈ Y)
    (hzl' : itm Y zl = ys.length - 1) :
    ∀ (zs : List V) (zprev : V) (o k : ℕ),
      (∀ z ∈ zs, z ∈ Y → itm Y z ≠ 0) →
      ItemsOK ys.length o (zs.map (itm Y)) →
      (zprev ∈ Y → itm Y zprev = o) →
      k + (zs.filter (fun z => z ∉ Y)).length ≤ K →
      (∀ a b, (a, b) ∈ pathPairs (zprev :: (zs ++ [zl])) → a ∈ Y → b ∈ Y → itm Y b ≠ itm Y a + 1 →
        nb s.adj (16 * ys.getD (itm Y a) 0 + ys.getD (itm Y b) 0) = false) →
      NV s ys o (decide (zprev ∈ Y)) k (zs.map (itm Y)) := by
  intro zs
  induction zs with
  | nil =>
    intro zprev o k _ hok hprev _ hch
    refine ⟨hok, ?_⟩
    intro hp hne
    have hzp : zprev ∈ Y := of_decide_eq_true hp
    have := hch zprev zl (by simp) hzp hzl (by rw [hzl', hprev hzp]; exact hne)
    rw [hprev hzp, hzl'] at this
    exact this
  | cons z zs ih =>
    intro zprev o k hz hok0 hprev hcnt hch
    have hok : if itm Y z = 0 then ItemsOK ys.length o (zs.map (itm Y))
        else o < itm Y z ∧ itm Y z + 1 < ys.length ∧ ItemsOK ys.length (itm Y z) (zs.map (itm Y)) := by
      rw [List.map_cons] at hok0
      exact hok0
    show NV s ys o (decide (zprev ∈ Y)) k (itm Y z :: zs.map (itm Y))
    unfold NV
    have hch' : ∀ a b, (a, b) ∈ pathPairs (z :: (zs ++ [zl])) → a ∈ Y → b ∈ Y → itm Y b ≠ itm Y a + 1 →
        nb s.adj (16 * ys.getD (itm Y a) 0 + ys.getD (itm Y b) 0) = false :=
      fun a b hab => hch a b (pathPairs_sub_cons hab)
    by_cases h0 : itm Y z = 0
    · rw [if_pos h0] at hok ⊢
      have hzY : z ∉ Y := fun h => hz z List.mem_cons_self h h0
      rw [List.filter_cons_of_pos (by simpa using hzY), List.length_cons] at hcnt
      refine ⟨by omega, ?_⟩
      have := ih z o (k + 1) (fun z' hz' => hz z' (List.mem_cons_of_mem _ hz')) hok (fun h => absurd h hzY)
        (by omega) hch'
      simpa [hzY] using this
    · rw [if_neg h0] at hok ⊢
      have hzY : z ∈ Y := by
        by_contra hzY
        exact h0 (if_neg hzY)
      rw [List.filter_cons_of_neg (by simpa using hzY)] at hcnt
      obtain ⟨h1, h2, h3⟩ := hok
      refine ⟨h1, h2, ?_, ?_⟩
      · intro hp hne
        have hzp : zprev ∈ Y := of_decide_eq_true hp
        have := hch zprev z (by simp) hzp hzY (by rw [hprev hzp]; exact hne)
        rw [hprev hzp] at this
        exact this
      · have := ih z (itm Y z) k (fun z' hz' => hz z' (List.mem_cons_of_mem _ hz')) h3 (fun _ => rfl) hcnt hch'
        simpa [hzY] using this

end Kepler.Complete
