import Kepler.Analytic.Final.GlueFace

/-!
# Glue of (C2) and Section 9: a realization from the faces

`realize_generic`: let `φ` be an isomorphism (`Corr`) of a final graph `g` onto the plane map of `G(W)`, and let
`a` be a list of faces with keys `key f` and the final faces of `g` with keys `imk fg`, such that the keys of `a`
are distinct and every key of one side is a key of the other. If every face `f` of `a` and every final face `fg`
with the same key give a facial walk `t ↦ σ f[t]` of `G(W')` whose darts are mapped by an injective `θ` onto the
darts of the face of `fg`, then `W'` realizes `a` through `σ`: every dart of `G(W')` is mapped by `θ` to a dart of
`G(W)`, which lies on exactly one face of the plane map (`Corr.uniq`), which has exactly one final face of `g`,
which has exactly one face of `a`, on which the dart has exactly one position.
-/

namespace Kepler.Glue

open GGraph Classical Function
open Kepler.Complete Kepler.Complete.Geom Kepler.Complete.PMap Kepler.Tame

/-! ## Lists with indicator sums at most one -/

theorem eq_of_rep {α β : Type*} (P : α → β → Prop) {F : β} : ∀ L : List α,
    (L.map fun x => ind (P x F)).sum ≤ 1 → ∀ x ∈ L, ∀ y ∈ L, P x F → P y F → x = y
  | [], _, x, hx, _, _, _, _ => absurd hx List.not_mem_nil
  | z :: L, hs, x, hx, y, hy, hxF, hyF => by
    simp only [List.map_cons, List.sum_cons] at hs
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · rw [ind_pos hxF] at hs
      have := sum_ind_mem L (fun w => P w F) hy' hyF
      linarith
    · rw [ind_pos hyF] at hs
      have := sum_ind_mem L (fun w => P w F) hx' hxF
      linarith
    · have := ind_nonneg (P z F)
      exact eq_of_rep P L (by linarith) x hx' y hy' hxF hyF

theorem nodup_keys {α β : Type*} (P : α → β → Prop) (key : α → ℕ) : ∀ L : List α,
    (∀ F, (L.map fun x => ind (P x F)).sum ≤ 1) →
    (∀ x ∈ L, ∀ y ∈ L, key x = key y → ∃ F, P x F ∧ P y F) → (L.map key).Nodup
  | [], _, _ => List.nodup_nil
  | x :: L, hs, hk => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, nodup_keys P key L (fun F => ?_)
      (fun u hu v hv h => hk u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv) h)⟩
    · obtain ⟨y, hy, hyk⟩ := List.mem_map.mp hmem
      obtain ⟨F, hxF, hyF⟩ := hk x List.mem_cons_self y (List.mem_cons_of_mem _ hy) hyk.symm
      have h1 := hs F
      simp only [List.map_cons, List.sum_cons] at h1
      rw [ind_pos hxF] at h1
      have h2 := sum_ind_mem L (fun z => P z F) hy hyF
      linarith
    · have h1 := hs F
      simp only [List.map_cons, List.sum_cons] at h1
      have := ind_nonneg (P x F)
      linarith

theorem exists_mod_eq {k : ℕ} (hk : 0 < k) {pos : ℕ → ℕ}
    (hinj : ∀ i j, i < k → j < k → pos i % k = pos j % k → i = j) (m : ℕ) :
    ∃ t < k, pos t % k = m % k := by
  have hs := Finset.surjOn_of_injOn_of_card_le (s := Finset.range k) (t := Finset.range k)
    (fun t => pos t % k)
    (fun t _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hk)))
    (fun i hi j hj h => hinj i j (Finset.mem_range.mp (Finset.mem_coe.mp hi))
      (Finset.mem_range.mp (Finset.mem_coe.mp hj)) h) le_rfl
  obtain ⟨t, ht, e⟩ := hs (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt m hk)))
  exact ⟨t, Finset.mem_range.mp (Finset.mem_coe.mp ht), e⟩

/-! ## The realization -/

variable {W W' : Finset R3}

/-- **A realization from the faces.** -/
theorem realize_generic (hA : (pgraph W).Adm) (hN : (pgraph W).N.Nonempty) {g : PG}
    {φ : ℕ → Nd (pgraph W)} (hcorr : (pmapOf hA hN).Corr g φ)
    (θ : R3 × R3 → R3 × R3) (hθ : Injective θ)
    (hθE : ∀ e : R3 × R3, (pgraph W').E e.1 e.2 → (pgraph W).E (θ e).1 (θ e).2)
    {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}
    (hmem : ∀ i < n, σ i ∈ W') (hinj : ∀ i < n, ∀ j < n, σ i = σ j → i = j)
    (hsurj : ∀ w ∈ W', ∃ i < n, σ i = w) (hnodes : ∀ f ∈ a, ∀ v ∈ f, v < n)
    (key : List ℕ → ℕ) (imk : Face → ℕ) (hnd : (a.map key).Nodup)
    (hk1 : ∀ f ∈ a, ∃ fg ∈ g.fin, imk fg = key f) (hk2 : ∀ fg ∈ g.fin, ∃ f ∈ a, key f = imk fg)
    (hface : ∀ f ∈ a, ∀ fg ∈ g.fin, imk fg = key f → ∀ d0, (pmapOf hA hN).fcyc d0 = fg.vs.map φ →
      ∃ pos : ℕ → ℕ, Walk (pgraph W') (fun t => σ (fnode f t)) f.length ∧
        f.length = (pmapOf hA hN).flen d0 ∧
        (∀ t, θ (σ (fnode f t), σ (fnode f (t + 1))) = toR (((pmapOf hA hN).φ ^ pos t) d0)) ∧
        ∀ i j, i < f.length → j < f.length → pos i % f.length = pos j % f.length → i = j) :
    Realizes W' a n σ := by
  set H := pmapOf hA hN with hH
  have huniq : ∀ F, (g.fin.map fun f => ind (H.FinRep (f.vs.map φ) F)).sum ≤ 1 :=
    fun F => (hcorr.uniq F).le
  refine ⟨hmem, hinj, hsurj, hnodes, fun f hf => ?_, fun e he => ?_⟩
  · obtain ⟨fg, hfg, hk⟩ := hk1 f hf
    obtain ⟨d0, hd0⟩ := hcorr.face fg hfg
    obtain ⟨pos, hw, -⟩ := hface f hf fg hfg hk d0 hd0
    exact hw
  -- the dart of `G(W)` behind `e`
  have he' := hθE e he
  obtain ⟨ê, hê⟩ : ∃ ê : (sg (pgraph W) hA.pre).Dart, toR ê = θ e :=
    ⟨⟨(⟨(θ e).1, (hA.pre.edge_mem _ _ he').1⟩, ⟨(θ e).2, (hA.pre.edge_mem _ _ he').2.1⟩), he'⟩, rfl⟩
  -- a face of `a` through `e` has the key of a final face that represents the face of `ê`
  have hon : ∀ jt : ℕ × ℕ, jt.1 < a.length →
      e = (σ (fnode (a.getD jt.1 []) jt.2), σ (fnode (a.getD jt.1 []) (jt.2 + 1))) →
      ∃ fg ∈ g.fin, imk fg = key (a.getD jt.1 []) ∧ H.FinRep (fg.vs.map φ) (H.face ê) := by
    intro jt h1 h3
    have hf : a.getD jt.1 [] ∈ a := by
      rw [List.getD_eq_getElem _ _ h1]
      exact List.getElem_mem h1
    obtain ⟨fg, hfg, hk⟩ := hk1 _ hf
    obtain ⟨d0, hd0⟩ := hcorr.face fg hfg
    obtain ⟨pos, -, -, hpos, -⟩ := hface _ hf fg hfg hk d0 hd0
    have e1 : (H.φ ^ pos jt.2) d0 = ê := by
      apply toR_inj
      rw [hê, ← hpos jt.2, ← h3]
    refine ⟨fg, hfg, hk, d0, ?_, hd0⟩
    rw [← e1, H.face_φ_pow]
  -- uniqueness
  have hu : ∀ jt jt' : ℕ × ℕ, (jt.1 < a.length ∧ jt.2 < (a.getD jt.1 []).length ∧
      e = (σ (fnode (a.getD jt.1 []) jt.2), σ (fnode (a.getD jt.1 []) (jt.2 + 1)))) →
      (jt'.1 < a.length ∧ jt'.2 < (a.getD jt'.1 []).length ∧
      e = (σ (fnode (a.getD jt'.1 []) jt'.2), σ (fnode (a.getD jt'.1 []) (jt'.2 + 1)))) → jt' = jt := by
    rintro ⟨i, t⟩ ⟨i', t'⟩ ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    obtain ⟨fg, hfg, hk, hr⟩ := hon (i, t) h1 h3
    obtain ⟨fg', hfg', hk', hr'⟩ := hon (i', t') h1' h3'
    have hfe : fg' = fg :=
      eq_of_rep (fun f F => H.FinRep (f.vs.map φ) F) g.fin (huniq _) fg' hfg' fg hfg hr' hr
    have hkk : key (a.getD i' []) = key (a.getD i []) := by
      have e1 : imk fg' = imk fg := by rw [hfe]
      rw [← hk, ← hk']
      exact e1
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h1'] at hkk
    have hii : i' = i := (hnd.getElem_inj_iff (i := i') (j := i) (hi := by simpa using h1')
      (hj := by simpa using h1)).mp (by simpa using hkk)
    subst hii
    have hf : a.getD i' [] ∈ a := by
      rw [List.getD_eq_getElem _ _ h1]
      exact List.getElem_mem h1
    obtain ⟨fg0, hfg0, hk0⟩ := hk1 _ hf
    obtain ⟨d0, hd0⟩ := hcorr.face fg0 hfg0
    obtain ⟨pos, hw, -⟩ := hface _ hf fg0 hfg0 hk0 d0 hd0
    have ht : t' = t := hw.dart t' t h2' h2 (congrArg Prod.fst (h3'.symm.trans h3))
      (congrArg Prod.snd (h3'.symm.trans h3))
    rw [ht]
  -- existence
  obtain ⟨fg, hfg, hrep⟩ : ∃ fg ∈ g.fin, H.FinRep (fg.vs.map φ) (H.face ê) := by
    by_contra hno
    push Not at hno
    have h0 : (g.fin.map fun f => ind (H.FinRep (f.vs.map φ) (H.face ê))).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
      exact ind_neg (hno f hf)
    have := hcorr.uniq (H.face ê)
    omega
  obtain ⟨d0, hd0F, hd0c⟩ := hrep
  obtain ⟨m, hm⟩ := H.face_eq_iff.mp hd0F
  obtain ⟨f, hf, hkf⟩ := hk2 fg hfg
  obtain ⟨i, hi, hfi⟩ := List.mem_iff_getElem.mp hf
  obtain ⟨pos, hw, hlen, hpos, hpinj⟩ := hface f hf fg hfg hkf.symm d0 hd0c
  have hk0 : 0 < f.length := by have := hw.three; omega
  obtain ⟨t, ht, htm⟩ := exists_mod_eq hk0 hpinj m
  have hdart : (σ (fnode f t), σ (fnode f (t + 1))) = e := by
    apply hθ
    rw [hpos t, ← hê, ← hm, ← H.pow_mod_flen d0 (pos t), ← H.pow_mod_flen d0 m, ← hlen, htm]
  have hgi : a.getD i [] = f := by rw [List.getD_eq_getElem _ _ hi, hfi]
  have hP : (i, t).1 < a.length ∧ (i, t).2 < (a.getD (i, t).1 []).length ∧
      e = (σ (fnode (a.getD (i, t).1 []) (i, t).2), σ (fnode (a.getD (i, t).1 []) ((i, t).2 + 1))) := by
    refine ⟨hi, ?_, ?_⟩
    · show t < (a.getD i []).length
      rw [hgi]
      exact ht
    · show e = (σ (fnode (a.getD i []) t), σ (fnode (a.getD i []) (t + 1)))
      rw [hgi]
      exact hdart.symm
  exact ⟨(i, t), hP, fun jt' hjt' => hu (i, t) jt' hP hjt'⟩

end Kepler.Glue

#print axioms Kepler.Glue.realize_generic
