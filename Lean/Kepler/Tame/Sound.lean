import Kepler.Tame.Dual

/-!
# (C2) Tame plane graphs: what a successful walk means

`explored_sound`: if the kernel has walked the tree below a well formed graph `s` of the series `M`
(`Explored M s`), then every tame final graph below `s` is isomorphic to a graph of the list.

The steps: a vertex without an admissible completion has no admissible type in any final graph below
(`kill_sound`); a set of vertices of the bound gives a lower bound of every admissible weight of every final
graph below (`bound_core`: the weight at each vertex of the set is at least its gain above the weights `d` of
its present final faces, no face lies at two vertices of the set, and all other final faces keep their weights
`d`); the bound for a size passes to the candidates of that size (`setFacts_child`); a final graph with a dual
solution is not tame (`dual_sound`, in `Dual.lean`).
-/

set_option linter.unusedSimpArgs false

namespace Kepler.Tame

open Kepler.LP (frc sel band bor nb nth len BT frc_eq sel_true sel_false)

/-! ## Final graphs -/

theorem non_nil_of_final {s : PG} (h : isFinal s = true) : s.non = [] := by
  unfold isFinal at h
  cases hn : s.non with
  | nil => rfl
  | cons a l =>
    rw [hn] at h
    exact Bool.noConfusion (show false = true from h)

theorem chosen_final {s : PG} (h : isFinal s = true) : chosen s = none := by
  have hn := non_nil_of_final h
  unfold chosen choose
  rw [hn, frc_eq]
  rfl

theorem reach_final {M : ℕ} {s g : PG} (hr : Reach M s g) (hf : isFinal s = true) : g = s := by
  cases hr with
  | refl => rfl
  | step hc _ _ =>
    rw [chosen_final hf] at hc
    exact absurd hc (by simp)

/-! ## The type of a vertex in a final graph below -/

theorem laterB_intro {M p q r nf P Q R : ℕ} (h1 : p ≤ P) (h2 : q ≤ Q) (h3 : r ≤ R)
    (h4 : p + q + r + nf ≤ P + Q + R) (h5 : nf = 0 → P = p ∧ Q = q ∧ R = r) (h6 : Q = 0 ∨ 4 ≤ M)
    (h7 : R = 0 ∨ 5 ≤ M) (h8 : 3 ≤ P + Q + R) (h9 : P + Q + R ≤ 7) : laterB M p q r nf P Q R = true := by
  unfold laterB
  have e5 : (!(Nat.beq nf 0) || (Nat.beq P p && (Nat.beq Q q && Nat.beq R r))) = true := by
    by_cases hn : nf = 0
    · obtain ⟨a, b, c⟩ := h5 hn
      rw [beq_true hn, beq_true a, beq_true b, beq_true c]
      rfl
    · rw [beq_false hn]
      rfl
  have e6 : (Nat.beq Q 0 || Nat.ble 4 M) = true := by
    rcases h6 with h | h
    · rw [beq_true h]
      rfl
    · rw [ble_true h]
      simp
  have e7 : (Nat.beq R 0 || Nat.ble 5 M) = true := by
    rcases h7 with h | h
    · rw [beq_true h]
      rfl
    · rw [ble_true h]
      simp
  rw [ble_true h1, ble_true h2, ble_true h3, ble_true h4, ble_true h8, ble_true h9, e5, e6, e7]
  rfl

theorem tQ_pos_len {v : ℕ} {fs : List Face} (h : 0 < tQ v fs) : ∃ f ∈ fs, f.vs.length = 4 := by
  obtain ⟨f, hf, hp⟩ := List.countP_pos_iff.mp h
  exact ⟨f, hf, (of_decide_eq_true hp).2⟩

theorem tR_pos_len {v : ℕ} {fs : List Face} (h : 0 < tR v fs) : ∃ f ∈ fs, 5 ≤ f.vs.length := by
  obtain ⟨f, hf, hp⟩ := List.countP_pos_iff.mp h
  exact ⟨f, hf, (of_decide_eq_true hp).2⟩

/-- The data of a vertex of `s` in a final graph `g` below `s`. -/
theorem later_of_reach {M : ℕ} {s g : PG} {v : ℕ} (hw : s.WF M) (hr : Reach M s g)
    (hf : isFinal g = true) (hv : v < s.nv) (hd : 3 ≤ cntV v g.fin ∧ cntV v g.fin ≤ 7) :
    ∃ N, g.fin = N ++ s.fin ∧ (cntV v s.non = 0 → cntV v N = 0) ∧
      laterB M (tP v s.fin) (tQ v s.fin) (tR v s.fin) (cntV v s.non) (tP v g.fin) (tQ v g.fin)
        (tR v g.fin) = true := by
  obtain ⟨hwg, _, N, hN, hvx⟩ := reach_facts hr hw
  obtain ⟨h1, h2⟩ := hvx v hv
  have hgn : cntV v g.non = 0 := by
    rw [non_nil_of_final hf]
    rfl
  rw [hgn, Nat.add_zero] at h2
  refine ⟨N, hN, fun h0 => (h1 h0).1, ?_⟩
  have eP : tP v g.fin = tP v N + tP v s.fin := by rw [hN, tP_append]
  have eQ : tQ v g.fin = tQ v N + tQ v s.fin := by rw [hN, tQ_append]
  have eR : tR v g.fin = tR v N + tR v s.fin := by rw [hN, tR_append]
  have ec := cntV_eq v g.fin
  have ecs := cntV_eq v s.fin
  apply laterB_intro
  · omega
  · omega
  · omega
  · omega
  · intro h0
    have hz := (h1 h0).1
    rw [cntV_eq] at hz
    omega
  · rcases Nat.eq_zero_or_pos (tQ v g.fin) with h0 | h0
    · exact Or.inl h0
    · obtain ⟨f, hf4, hl⟩ := tQ_pos_len h0
      have := (hwg.fin f hf4).2.2.2
      exact Or.inr (by omega)
  · rcases Nat.eq_zero_or_pos (tR v g.fin) with h0 | h0
    · exact Or.inl h0
    · obtain ⟨f, hf5, hl⟩ := tR_pos_len h0
      have := (hwg.fin f hf5).2.2.2
      exact Or.inr (by omega)
  · omega
  · omega

/-! ## A vertex without an admissible completion -/

theorem total_ge_at {g : PG} {ts : List ℝ} (ha : Adm g.fin ts) (v : ℕ) :
    wsum (atV v) g.fin ts ≤ wsum (fun _ => true) g.fin ts :=
  wsum_mono (fun _ _ => rfl) g.fin ts ha

theorem kill_sound {M : ℕ} {s g : PG} {v : ℕ} (hM1 : 3 ≤ M) (hM2 : M ≤ 6) (hw : s.WF M)
    (hk : killOK M s v = true) (hr : Reach M s g) (hf : isFinal g = true) (ht : Tame g) : False := by
  unfold killOK at hk
  obtain ⟨hv1, hk2⟩ := band_true hk
  obtain ⟨hv2, hk3⟩ := band_true hk2
  have hvs : v < s.nv := Nat.blt_eq.mp hv1
  have hv16 : v < 16 := Nat.blt_eq.mp hv2
  rw [vdata_eq s v hv16 (fun f hf => (hw.fin f hf).1) (fun f hf => (hw.non f hf).1)] at hk3
  have hbad : gainOf M (tP v s.fin) (tQ v s.fin) (tR v s.fin) (cntV v s.non) = BAD := (nbeq_iff _ _).mp hk3
  have hvg : v < g.nv := Nat.lt_of_lt_of_le hvs (reach_facts hr hw).2.1
  obtain ⟨N, hN, _, hl⟩ := later_of_reach hw hr hf hvs (ht.deg v hvg)
  have he := tab_sound hM1 hM2 hl
  rw [hbad] at he
  obtain ⟨ts, ha, hb, _, htot⟩ := ht.wt
  unfold entryB at he
  have hnb : Nat.blt BAD BAD = false := blt_false (Nat.lt_irrefl _)
  rw [hnb] at he
  by_cases hR : tR v g.fin = 0
  · rw [if_pos hR] at he
    simp only [Bool.false_and, Bool.or_false] at he
    have h1 : TGT ≤ bOf (tP v g.fin) (tQ v g.fin) := Nat.le_of_ble_eq_true he
    have h2 := hb v hvg hR
    have h3 := total_ge_at ha v
    have h4 : (TGT : ℝ) ≤ (bOf (tP v g.fin) (tQ v g.fin) : ℝ) := by exact_mod_cast h1
    linarith
  · rw [if_neg hR] at he
    by_cases h6 : 6 ≤ tP v g.fin + tQ v g.fin + tR v g.fin
    · rw [if_pos h6] at he
      obtain ⟨c1, c2, c3⟩ := ht.typ v hvg (by rw [cntV_eq]; omega) (by omega)
      rw [beq_true c1, beq_true c2, beq_true c3] at he
      simp at he
    · rw [if_neg h6] at he
      simp at he

/-! ## The weight at a vertex with a gain -/

theorem vertex_bound {M : ℕ} {s g : PG} {v : ℕ} (hM1 : 3 ≤ M) (hM2 : M ≤ 6) (hw : s.WF M)
    (hr : Reach M s g) (hf : isFinal g = true) (hv : v < s.nv) (hg : gainAt M s v < BAD) (ht : Tame g)
    {N : List Face} (hN : g.fin = N ++ s.fin) {ts tN tS : List ℝ} (hts : ts = tN ++ tS) (haN : Adm N tN)
    (haS : Adm s.fin tS) (ha : Adm g.fin ts)
    (hb : ∀ v, v < g.nv → tR v g.fin = 0 → (bOf (tP v g.fin) (tQ v g.fin) : ℝ) ≤ wsum (atV v) g.fin ts)
    (h5 : ∀ v, v < g.nv → tP v g.fin = 5 → tQ v g.fin = 0 → tR v g.fin = 1 →
      (A501 : ℝ) ≤ wsum (triV v) g.fin ts)
    (htot : wsum (fun _ => true) g.fin ts < (TGT : ℝ)) :
    (gainAt M s v : ℝ) + (dAt v s.fin : ℝ) ≤ wsum (atV v) g.fin ts := by
  have hvg : v < g.nv := Nat.lt_of_lt_of_le hv (reach_facts hr hw).2.1
  obtain ⟨N', hN', _, hl⟩ := later_of_reach hw hr hf hv (ht.deg v hvg)
  have he := tab_sound hM1 hM2 hl
  have hgb : Nat.blt (gainAt M s v) BAD = true := blt_true hg
  have hgg : gainOf M (tP v s.fin) (tQ v s.fin) (tR v s.fin) (cntV v s.non) = gainAt M s v := rfl
  rw [hgg] at he
  -- the parts of the weight at `v`
  have hsplit := wsum_at_split v g.fin ts
  have htri : 0 ≤ wsum (triV v) g.fin ts := wsum_nonneg _ _ _ ha
  have hbigN : 0 ≤ wsum (bigV v) N tN := wsum_nonneg _ _ _ haN
  have hbig : wsum (bigV v) g.fin ts = wsum (bigV v) N tN + wsum (bigV v) s.fin tS := by
    rw [hN, hts, wsum_append _ _ _ _ _ haN]
  have eQ : tQ v g.fin = tQ v N + tQ v s.fin := by rw [hN, tQ_append]
  have eR : tR v g.fin = tR v N + tR v s.fin := by rw [hN, tR_append]
  unfold entryB at he
  rw [hgb] at he
  by_cases hR : tR v g.fin = 0
  · -- no larger face at `v`
    rw [if_pos hR] at he
    simp only [Bool.true_and, Bool.or_eq_true] at he
    have h2 := hb v hvg hR
    rcases he with he | he
    · have h1 : TGT ≤ bOf (tP v g.fin) (tQ v g.fin) := Nat.le_of_ble_eq_true he
      have h3 := total_ge_at ha v
      have h4 : (TGT : ℝ) ≤ (bOf (tP v g.fin) (tQ v g.fin) : ℝ) := by exact_mod_cast h1
      linarith
    · have h1 : gainAt M s v + 2058 * tQ v s.fin ≤ bOf (tP v g.fin) (tQ v g.fin) := Nat.le_of_ble_eq_true he
      have hd : dAt v s.fin = 2058 * tQ v s.fin := dAt_of_tR_zero v s.fin (by omega)
      have h4 : ((gainAt M s v + 2058 * tQ v s.fin : ℕ) : ℝ) ≤ (bOf (tP v g.fin) (tQ v g.fin) : ℝ) := by
        exact_mod_cast h1
      rw [hd]
      push_cast at h4 ⊢
      linarith
  · rw [if_neg hR] at he
    by_cases h6 : 6 ≤ tP v g.fin + tQ v g.fin + tR v g.fin
    · -- the type `(5, 0, 1)`
      rw [if_pos h6] at he
      obtain ⟨c1, c2, c3⟩ := ht.typ v hvg (by rw [cntV_eq]; omega) (by omega)
      rw [beq_true c1, beq_true c2, beq_true c3] at he
      simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.true_and] at he
      have h1 := Nat.le_of_ble_eq_true he
      have h7 := h5 v hvg c1 c2 c3
      have hq : tQ v s.fin = 0 := by omega
      by_cases hr0 : tR v s.fin = 0
      · rw [if_pos hr0] at h1
        have hd : dAt v s.fin = 2058 * tQ v s.fin := dAt_of_tR_zero v s.fin hr0
        have h8 := big_ge v g.fin ts ha
        rw [c2, c3] at h8
        have h9 : ((gainAt M s v : ℕ) : ℝ) ≤ ((A501 + 4819 : ℕ) : ℝ) := by exact_mod_cast h1
        rw [hd, hq]
        push_cast at h9 h8 ⊢
        linarith
      · rw [if_neg hr0] at h1
        have h8 := dAt_le_big v s.fin tS haS
        have h9 : ((gainAt M s v : ℕ) : ℝ) ≤ ((A501 + 0 : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h9
        linarith
    · -- a larger face at `v` and at most five faces
      rw [if_neg h6] at he
      simp only [Bool.true_and] at he
      have h1 := Nat.le_of_ble_eq_true he
      have h8 := big_ge v N tN haN
      have h9 := dAt_le_big v s.fin tS haS
      have e1 : tQ v g.fin - tQ v s.fin = tQ v N := by omega
      have e2 : tR v g.fin - tR v s.fin = tR v N := by omega
      rw [e1, e2] at h1
      have h10 : ((gainAt M s v : ℕ) : ℝ) ≤ ((tQ v N * 2058 + tR v N * 4819 : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h10
      linarith

/-! ## The bound -/

theorem sum_cast_add (L : List ℕ) (f g : ℕ → ℕ) :
    (L.map fun v => ((f v : ℕ) : ℝ) + ((g v : ℕ) : ℝ)).sum =
      (((L.map f).sum : ℕ) : ℝ) + (((L.map g).sum : ℕ) : ℝ) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    push_cast
    ring

theorem bound_core {M : ℕ} {s g : PG} {L : List ℕ} {tot : ℕ} (hM1 : 3 ≤ M) (hM2 : M ≤ 6) (hw : s.WF M)
    (hS : SetFacts M s L tot) (hb : TGT ≤ s.base + tot) (hr : Reach M s g) (hf : isFinal g = true)
    (ht : Tame g) : False := by
  obtain ⟨_, _, N, hN, hvx⟩ := reach_facts hr hw
  obtain ⟨ts, ha, hbv, h5, htot⟩ := ht.wt
  have ha' := ha
  rw [hN] at ha'
  obtain ⟨tN, tS, hts, haN, haS⟩ := adm_split N s.fin ts ha'
  -- no face of `g` lies at two vertices of the set
  have hm : ∀ f ∈ g.fin, mL L f ≤ 1 := by
    intro f hfg
    apply mL_le_one hS.nodup
    intro u hu v hv huv ⟨h1, h2⟩
    rw [hN] at hfg
    rcases List.mem_append.mp hfg with h0 | h0
    · rcases hS.inc u hu v hv huv with hz | hz
      · exact cntV_eq_zero ((hvx u (hS.lt u hu).1).1 hz).1 f h0 h1
      · exact cntV_eq_zero ((hvx v (hS.lt v hv).1).1 hz).1 f h0 h2
    · exact hS.disj u hu v hv huv f h0 ⟨h1, h2⟩
  have h1 := sum_at_le L g.fin ts ha hm
  have h2 : (L.map fun v => ((gainAt M s v : ℕ) : ℝ) + ((dAt v s.fin : ℕ) : ℝ)).sum ≤
      (L.map fun v => wsum (atV v) g.fin ts).sum := by
    apply List.sum_le_sum
    intro v hv
    exact vertex_bound hM1 hM2 hw hr hf (hS.lt v hv).1 (hS.gain v hv) ht hN hts haN haS ha hbv h5 htot
  rw [sum_cast_add] at h2
  have h3 := sum_dAt L s.fin fun f hfs => hm f (by rw [hN]; exact List.mem_append.mpr (Or.inr hfs))
  have h4 : dOff L s.fin ≤ dOff L g.fin := by
    rw [hN, dOff_append]
    omega
  have h5' : ((dOff L s.fin : ℕ) : ℝ) ≤ ((dOff L g.fin : ℕ) : ℝ) := by exact_mod_cast h4
  have h6 : (((L.map fun v => dAt v s.fin).sum + dOff L s.fin : ℕ) : ℝ) = ((s.base : ℕ) : ℝ) := by
    rw [h3, hw.base]
  have h7 : ((TGT : ℕ) : ℝ) ≤ ((s.base + tot : ℕ) : ℝ) := by exact_mod_cast hb
  rw [hS.tot] at h7
  rw [Nat.cast_add] at h6 h7
  linarith

theorem bound_sound {M : ℕ} {s g : PG} {S : ℕ} (hM1 : 3 ≤ M) (hM2 : M ≤ 6) (hw : s.WF M)
    (hk : boundOK M s S = true) (hr : Reach M s g) (hf : isFinal g = true) (ht : Tame g) : False := by
  unfold boundOK at hk
  obtain ⟨L, tot, h1, h2, _, _, _, _⟩ := setGain_spec M s S (fun f hf => (hw.fin f hf).1)
    (fun f hf => (hw.non f hf).1) 16 (Nat.le_refl _) 0 0 false _ hk
  have h3 : TGT ≤ s.base + (0 + tot) := Nat.le_of_ble_eq_true h1
  exact bound_core hM1 hM2 hw h2 (by omega) hr hf ht

/-! ## The bound for a size -/

/-- A set of the bound without vertices of the face that is filled is a set of the bound of every candidate. -/
theorem setFacts_child {M : ℕ} {s c : PG} {L : List ℕ} {tot : ℕ} (hw : s.WF M) (hS : SetFacts M s L tot)
    {ch : Chosen} {m : ℕ} {F : Face} {vs : List ℕ} {cuts : List Face} (hs : StepFacts s c ch m F vs cuts)
    (hL : ∀ v ∈ L, v ∉ F.vs) : SetFacts M c L tot := by
  have key : ∀ v ∈ L, v ∉ vs ∧ cntV v c.non = cntV v s.non :=
    fun v hv => (step_vertex hw hs (hS.lt v hv).1).1 (hL v hv)
  have hfin : ∀ v ∈ L, tP v c.fin = tP v s.fin ∧ tQ v c.fin = tQ v s.fin ∧ tR v c.fin = tR v s.fin := by
    intro v hv
    have hnv := (key v hv).1
    rw [hs.fin]
    have e : (mkF vs).vs = vs := rfl
    refine ⟨?_, ?_, ?_⟩
    · simp [tP, List.countP_cons, e, hnv]
    · simp [tQ, List.countP_cons, e, hnv]
    · simp [tR, List.countP_cons, e, hnv]
  have hgain : ∀ v ∈ L, gainAt M c v = gainAt M s v := by
    intro v hv
    obtain ⟨e1, e2, e3⟩ := hfin v hv
    unfold gainAt
    rw [e1, e2, e3, (key v hv).2]
  refine ⟨hS.nodup, fun v hv => ⟨Nat.lt_of_lt_of_le (hS.lt v hv).1 hs.nv_le, (hS.lt v hv).2⟩, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [hgain v hv]
    exact hS.gain v hv
  · intro u hu v hv huv f hfc ⟨h1, h2⟩
    rw [hs.fin] at hfc
    rcases List.mem_cons.mp hfc with h0 | h0
    · rw [h0] at h1
      exact (key u hu).1 h1
    · exact hS.disj u hu v hv huv f h0 ⟨h1, h2⟩
  · intro u hu v hv huv
    rw [(key u hu).2, (key v hv).2]
    exact hS.inc u hu v hv huv
  · rw [hS.tot]
    apply congrArg
    apply List.map_congr_left
    intro v hv
    exact (hgain v hv).symm

theorem skip_sound {M : ℕ} {s c g : PG} {n S : ℕ} (hM1 : 3 ≤ M) (hM2 : M ≤ 6) (hw : s.WF M)
    {ch : Chosen} {m : ℕ} {F : Face} {vs : List ℕ} {cuts : List Face} (hs : StepFacts s c ch m F vs cuts)
    (hm : 3 ≤ m ∧ m ≤ M) (hnm : n ≤ m) (hk : skipOK M s n S ch.fmask = true) (hr : Reach M c g)
    (hf : isFinal g = true) (ht : Tame g) : False := by
  unfold skipOK at hk
  obtain ⟨hk1, hk2⟩ := band_true hk
  have hSF : S &&& ch.fmask = 0 := (nbeq_iff _ _).mp hk1
  obtain ⟨L, tot, h1, h2, _, _, _, h6⟩ := setGain_spec M s S (fun f hf => (hw.fin f hf).1)
    (fun f hf => (hw.non f hf).1) 16 (Nat.le_refl _) 0 0 false _ hk2
  have h3 : TGT ≤ s.base + dW n + (0 + tot) := Nat.le_of_ble_eq_true h1
  have hL : ∀ v ∈ L, v ∉ F.vs := by
    intro v hv hvF
    have hb1 : S.testBit v = true := by rw [← nb_eq]; exact h6 v hv
    have hb2 : ch.fmask.testBit v = true := by
      rw [hs.fmask, testBit_maskOf]
      exact decide_eq_true hvF
    have hb3 : (S &&& ch.fmask).testBit v = true := by
      rw [Nat.testBit_and, hb1, hb2]
      rfl
    rw [hSF] at hb3
    simp at hb3
  have hSc := setFacts_child hw h2 hs hL
  have hwc := child_WF hw hs hm
  have hmono := dW_mono hnm
  exact bound_core hM1 hM2 hwc hSc (by rw [hs.base]; omega) hr hf ht

/-! ## The theorem -/

/-- **A successful walk**: every tame final graph below a well formed graph with `Explored` is isomorphic to a
graph of the list. -/
theorem explored_sound {M : ℕ} (hM1 : 3 ≤ M) (hM2 : M ≤ 6) {s : PG} (he : Explored M s) :
    s.WF M → ∀ g, Reach M s g → isFinal g = true → Tame g → ∃ k ph, isoOK g k ph = true := by
  induction he with
  | kill v h =>
    intro hw g hr hf ht
    exact (kill_sound hM1 hM2 hw h hr hf ht).elim
  | bound S h =>
    intro hw g hr hf ht
    exact (bound_sound hM1 hM2 hw h hr hf ht).elim
  | few hf h =>
    intro hw g hr _ ht
    have e := reach_final hr hf
    subst e
    have h1 : g.nv < 13 := Nat.blt_eq.mp h
    have h2 := ht.nv13
    omega
  | dual Y ys hf h =>
    intro hw g hr _ ht
    have e := reach_final hr hf
    subst e
    exact (dual_sound hw h ht).elim
  | iso k ph hf h =>
    intro hw g hr _ _
    have e := reach_final hr hf
    subst e
    exact ⟨k, ph, h⟩
  | @node s ch j S hc hj hs hk ih =>
    intro hw g hr hf ht
    cases hr with
    | refl =>
      rw [chosen_final hf] at hc
      exact absurd hc (by simp)
    | @step _ c _ ch' hc' hk' hr' =>
      have e : ch' = ch := Option.some.inj (hc'.symm.trans hc)
      subst e
      have esplit : M - 2 = j + (M - 2 - j) := by omega
      rw [esplit, kidsRange_split] at hk'
      rcases List.mem_append.mp hk' with h1 | h1
      · obtain ⟨m, F, vs, cuts, hm1, _, hm3, hsf⟩ := child_step hw hc' h1 hj
        exact ih c h1 (child_WF hw hsf ⟨hm1, hm3⟩) g hr' hf ht
      · obtain ⟨m, desc, h2, h3, hd, hx⟩ := mem_kidsRange _ _ h1
        obtain ⟨F, vs, cuts, hsf⟩ := child_facts hw hc' (by omega) hd hx
        have hjlt : j < M - 2 := by omega
        exact (skip_sound hM1 hM2 hw hsf ⟨by omega, by omega⟩ h2 (hs hjlt) hr' hf ht).elim

end Kepler.Tame
