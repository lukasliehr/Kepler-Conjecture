import Kepler.Complete.Main

/-!
# Completeness of the generation: tameness of the plane map and of the final graph

`TameH`: conditions (2) to (4) of Definition `tame` for a plane map, stated with its faces (the constants are those
of `Kepler.Tame.Tame`, which are at most those of the text). `tame_of_corr`: a final graph isomorphic to a tame plane
map (`Corr`) is tame in the sense of `Kepler.Tame.Tame`. With `completeness`, `tame_final` gives the hypotheses of
`Kepler.Tame.classification` for every tame plane map.
-/

set_option linter.unusedSectionVars false

namespace Kepler.Complete

open Kepler.Tame PMap

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace PMap

variable (H : PMap G)

/-- The vertex `v` lies on the face `F`. -/
def onF (v : V) (F : H.Fc) : Prop := ∃ d, H.face d = F ∧ d.fst = v

/-- The length of a face. -/
noncomputable def fl (F : H.Fc) : ℕ := H.flen (Classical.choose (H.face_surj F))

open Classical in
/-- The faces at a vertex. -/
noncomputable def facesAt (v : V) : Finset H.Fc := Finset.univ.filter fun F => H.onF v F

open Classical in
/-- The triangles at a vertex. -/
noncomputable def trisAt (v : V) : Finset H.Fc := Finset.univ.filter fun F => H.onF v F ∧ H.fl F ≤ 3

open Classical in
/-- The numbers of faces, triangles, quadrilaterals and larger faces at a vertex. -/
noncomputable def nAt (v : V) : ℕ := (H.facesAt v).card

open Classical in
noncomputable def pAt (v : V) : ℕ := (H.trisAt v).card

open Classical in
noncomputable def qAt (v : V) : ℕ := (Finset.univ.filter fun F => H.onF v F ∧ H.fl F = 4).card

open Classical in
noncomputable def rAt (v : V) : ℕ := (Finset.univ.filter fun F => H.onF v F ∧ 5 ≤ H.fl F).card

/-- **A tame plane map**: conditions (2) to (4) of Definition `tame` (condition (1) is the hypothesis of
`completeness`), with the constants of `Kepler.Tame.Tame`. -/
structure TameH : Prop where
  nv13 : 13 ≤ Fintype.card V
  deg : ∀ v, 3 ≤ H.nAt v ∧ H.nAt v ≤ 7
  typ : ∀ v, 6 ≤ H.nAt v → 1 ≤ H.rAt v → H.pAt v = 5 ∧ H.qAt v = 0 ∧ H.rAt v = 1
  wt : ∃ t : H.Fc → ℝ, (∀ F, (dW (H.fl F) : ℝ) ≤ t F) ∧
    (∀ v, H.rAt v = 0 → (bOf (H.pAt v) (H.qAt v) : ℝ) ≤ ∑ F ∈ H.facesAt v, t F) ∧
    (∀ v, H.pAt v = 5 → H.qAt v = 0 → H.rAt v = 1 → (A501 : ℝ) ≤ ∑ F ∈ H.trisAt v, t F) ∧
    ∑ F, t F < (TGT : ℝ)

theorem flen_eq_of_face {d d' : G.Dart} (h : H.face d = H.face d') : H.flen d = H.flen d' := by
  obtain ⟨k, rfl⟩ := (H.face_eq_iff).mp h.symm
  clear h
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, H.flen_φ, ih]

theorem fl_face (d : G.Dart) : H.fl (H.face d) = H.flen d :=
  H.flen_eq_of_face (Classical.choose_spec (H.face_surj (H.face d)))

/-- **The number of faces at a vertex is its degree** (the faces are simple). -/
theorem nAt_eq_degree (hsimp : ∀ d, H.FaceSimple d) (v : V) : H.nAt v = G.degree v := by
  classical
  have himg : H.facesAt v = (Finset.univ.filter fun d : G.Dart => d.fst = v).image H.face := by
    ext F
    rw [Finset.mem_image]
    unfold facesAt
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_, d, hdF, hdv⟩
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdv⟩, hdF⟩
    · rintro ⟨d, hd, hdF⟩
      exact ⟨Finset.mem_univ _, d, hdF, (Finset.mem_filter.mp hd).2⟩
  have hinj : Set.InjOn H.face (Finset.univ.filter fun d : G.Dart => d.fst = v : Finset G.Dart) := by
    intro d hd d' hd' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hd hd'
    obtain ⟨k, rfl⟩ := (H.face_eq_iff).mp h
    have hpos := H.flen_pos d
    have hlen := H.length_fcyc d
    have e1 : (H.fcyc d)[k % H.flen d]'(by rw [hlen]; exact Nat.mod_lt _ hpos) =
        (H.fcyc d)[0]'(by rw [hlen]; exact hpos) := by
      rw [H.getElem_fcyc, H.getElem_fcyc, H.pow_mod_flen, pow_zero, Equiv.Perm.one_apply]
      exact hd'.trans hd.symm
    have e2 := ((hsimp d).2.getElem_inj_iff).mp e1
    rw [← H.pow_mod_flen, e2, pow_zero, Equiv.Perm.one_apply]
  unfold nAt
  rw [himg, Finset.card_image_of_injOn hinj]
  exact G.dart_fst_fiber_card_eq_degree v

/-! ## The face of a final face -/

/-- The face of `H` of a final face of `g`. -/
noncomputable def Ff (φ : ℕ → V) (f : Face) : H.Fc :=
  if h : ∃ d, H.fcyc d = f.vs.map φ then H.face (Classical.choose h)
  else H.face (Classical.choice H.nonempty_dart)

theorem Ff_spec {φ : ℕ → V} {f : Face} (h : ∃ d, H.fcyc d = f.vs.map φ) :
    ∃ d, H.face d = H.Ff φ f ∧ H.fcyc d = f.vs.map φ := by
  refine ⟨Classical.choose h, ?_, Classical.choose_spec h⟩
  unfold Ff
  rw [dif_pos h]

variable {H}

theorem Corr.finRep_iff {g : PG} {φ : ℕ → V} (hC : H.Corr g φ) {f : Face} (hf : f ∈ g.fin) (F : H.Fc) :
    H.FinRep (f.vs.map φ) F ↔ H.Ff φ f = F := by
  obtain ⟨d, hdF, hd⟩ := H.Ff_spec (hC.face f hf)
  constructor
  · intro h
    exact (H.finRep_unique ⟨d, hdF, hd⟩ h)
  · rintro rfl
    exact ⟨d, hdF, hd⟩

theorem Corr.mem_iff {g : PG} {φ : ℕ → V} (hC : H.Corr g φ) {f : Face} (hf : f ∈ g.fin) {v : ℕ}
    (hv : v < g.nv) : v ∈ f.vs ↔ H.onF (φ v) (H.Ff φ f) := by
  obtain ⟨d, hdF, hd⟩ := H.Ff_spec (hC.face f hf)
  constructor
  · intro h
    have : φ v ∈ H.fcyc d := by rw [hd]; exact List.mem_map_of_mem h
    obtain ⟨i, _, hi⟩ := (mem_fcyc_iff H d (φ v)).mp this
    exact ⟨(H.φ ^ i) d, by rw [H.face_φ_pow, hdF], hi⟩
  · rintro ⟨d', hd'F, hd'v⟩
    have h1 := (H.mem_cycPairs_fcyc d d').mpr (by rw [hd'F, hdF])
    have h2 := fst_mem_of_cycPairs h1
    rw [hd, List.mem_map] at h2
    obtain ⟨a, ha, hav⟩ := h2
    have : a = v := hC.inj a v (hC.vs f hf a ha) hv (by rw [hav]; exact hd'v)
    rw [← this]
    exact ha

theorem Corr.length_eq {g : PG} {φ : ℕ → V} (hC : H.Corr g φ) {f : Face} (hf : f ∈ g.fin) :
    f.vs.length = H.fl (H.Ff φ f) := by
  obtain ⟨d, hdF, hd⟩ := H.Ff_spec (hC.face f hf)
  rw [← hdF, H.fl_face, ← H.length_fcyc, hd, List.length_map]

/-- **Sums over the final faces are sums over the faces of `H`.** -/
theorem Corr.sum_eq {g : PG} {φ : ℕ → V} (hC : H.Corr g φ) (Q : H.Fc → Prop) [DecidablePred Q]
    (h : H.Fc → ℝ) :
    (g.fin.map fun f => if Q (H.Ff φ f) then h (H.Ff φ f) else 0).sum = ∑ F, if Q F then h F else 0 := by
  classical
  have huniq : ∀ F, (g.fin.map fun f => if H.Ff φ f = F then (1 : ℝ) else 0).sum = 1 := by
    intro F
    have e := hC.uniq F
    have e2 : ∀ l : List Face, (∀ f ∈ l, f ∈ g.fin) →
        ((l.map fun f => ind (H.FinRep (f.vs.map φ) F)).sum : ℝ) =
          (l.map fun f => if H.Ff φ f = F then (1 : ℝ) else 0).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons f l ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add]
        rw [ih (fun f' hf' => hl f' (List.mem_cons_of_mem _ hf'))]
        congr 1
        by_cases hF : H.Ff φ f = F
        · rw [if_pos hF, ind_pos ((hC.finRep_iff (hl f List.mem_cons_self) F).mpr hF)]
          simp
        · rw [if_neg hF, ind_neg (fun h' => hF ((hC.finRep_iff (hl f List.mem_cons_self) F).mp h'))]
          simp
    rw [← e2 g.fin (fun f hf => hf), e]
    simp
  have hswap : ∀ (l : List Face) (k : Face → H.Fc → ℝ),
      (∑ F, (l.map fun f => k f F).sum) = (l.map fun f => ∑ F, k f F).sum := by
    intro l k
    induction l with
    | nil => simp
    | cons f l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  calc (g.fin.map fun f => if Q (H.Ff φ f) then h (H.Ff φ f) else 0).sum
      = (g.fin.map fun f => ∑ F, (if Q F then h F else 0) * (if H.Ff φ f = F then 1 else 0)).sum := by
        congr 1
        apply List.map_congr_left
        intro f _
        rw [Finset.sum_eq_single (H.Ff φ f)]
        · simp
        · intro F _ hF
          rw [if_neg (Ne.symm hF), mul_zero]
        · intro h'
          exact absurd (Finset.mem_univ _) h'
    _ = ∑ F, (g.fin.map fun f => (if Q F then h F else 0) * (if H.Ff φ f = F then 1 else 0)).sum :=
        (hswap _ _).symm
    _ = ∑ F, (if Q F then h F else 0) * (g.fin.map fun f => if H.Ff φ f = F then (1 : ℝ) else 0).sum := by
        congr 1
        ext F
        rw [List.sum_map_mul_left]
    _ = ∑ F, if Q F then h F else 0 := by
        congr 1
        ext F
        rw [huniq F, mul_one]

theorem countP_eq_sum (l : List Face) (P : Face → Prop) [DecidablePred P] :
    ((l.countP fun f => decide (P f)) : ℝ) = (l.map fun f => if P f then (1 : ℝ) else 0).sum := by
  induction l with
  | nil => simp
  | cons f l ih =>
    rw [List.countP_cons, List.map_cons, List.sum_cons, Nat.cast_add, ih]
    by_cases h : P f <;> simp [h, add_comm]

/-- **Counts over the final faces are counts over the faces of `H`.** -/
theorem Corr.count_eq {g : PG} {φ : ℕ → V} (hC : H.Corr g φ) (P : Face → Prop) [DecidablePred P]
    (Q : H.Fc → Prop) [DecidablePred Q] (hPQ : ∀ f ∈ g.fin, P f ↔ Q (H.Ff φ f)) :
    g.fin.countP (fun f => decide (P f)) = (Finset.univ.filter Q).card := by
  have h1 := countP_eq_sum g.fin P
  have h2 : (g.fin.map fun f => if P f then (1 : ℝ) else 0) =
      g.fin.map fun f => if Q (H.Ff φ f) then (fun _ => (1 : ℝ)) (H.Ff φ f) else 0 :=
    List.map_congr_left fun f hf => by
      by_cases hP : P f
      · rw [if_pos hP, if_pos ((hPQ f hf).mp hP)]
      · rw [if_neg hP, if_neg (fun h => hP ((hPQ f hf).mpr h))]
  rw [h2, hC.sum_eq Q (fun _ => 1)] at h1
  rw [Finset.sum_boole] at h1
  exact_mod_cast h1

theorem wsum_eq (P : Face → Bool) (k : Face → ℝ) : ∀ l : List Face,
    wsum P l (l.map k) = (l.map fun f => if P f = true then k f else 0).sum := by
  intro l
  induction l with
  | nil => rfl
  | cons f l ih =>
    rw [List.map_cons, wsum_cons, ih, List.map_cons, List.sum_cons]

theorem adm_map (k : Face → ℝ) : ∀ l : List Face, (∀ f ∈ l, (dW f.vs.length : ℝ) ≤ k f) → Adm l (l.map k) := by
  intro l
  induction l with
  | nil => intro _; trivial
  | cons f l ih =>
    intro h
    exact ⟨h f List.mem_cons_self, ih fun f' hf' => h f' (List.mem_cons_of_mem _ hf')⟩

theorem Corr.nv_eq {g : PG} {φ : ℕ → V} (hC : H.Corr g φ) : g.nv = Fintype.card V := by
  classical
  have h1 : (Finset.range g.nv).image φ = Finset.univ := by
    ext v
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
    exact hC.surj v
  have h2 : ((Finset.range g.nv).image φ).card = g.nv := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact hC.inj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  rw [← h2, h1, Finset.card_univ]

/-- **A final graph isomorphic to a tame plane map is tame.** -/
theorem tame_of_corr {M : ℕ} {g : PG} {φ : ℕ → V} (hC : H.Corr g φ) (ht : H.TameH) : Tame g := by
  classical
  have hnv := hC.nv_eq
  have hcnt : ∀ v, v < g.nv → cntV v g.fin = H.nAt (φ v) := by
    intro v hv
    exact hC.count_eq (fun f => v ∈ f.vs) (fun F => H.onF (φ v) F) (fun f hf => hC.mem_iff hf hv)
  have htP : ∀ v, v < g.nv → tP v g.fin = H.pAt (φ v) := by
    intro v hv
    exact hC.count_eq (fun f => v ∈ f.vs ∧ f.vs.length ≤ 3) (fun F => H.onF (φ v) F ∧ H.fl F ≤ 3)
      (fun f hf => by rw [hC.mem_iff hf hv, hC.length_eq hf])
  have htQ : ∀ v, v < g.nv → tQ v g.fin = H.qAt (φ v) := by
    intro v hv
    exact hC.count_eq (fun f => v ∈ f.vs ∧ f.vs.length = 4) (fun F => H.onF (φ v) F ∧ H.fl F = 4)
      (fun f hf => by rw [hC.mem_iff hf hv, hC.length_eq hf])
  have htR : ∀ v, v < g.nv → tR v g.fin = H.rAt (φ v) := by
    intro v hv
    exact hC.count_eq (fun f => v ∈ f.vs ∧ 5 ≤ f.vs.length) (fun F => H.onF (φ v) F ∧ 5 ≤ H.fl F)
      (fun f hf => by rw [hC.mem_iff hf hv, hC.length_eq hf])
  refine ⟨by rw [hnv]; exact ht.nv13, ?_, ?_, ?_⟩
  · intro v hv
    rw [hcnt v hv]
    exact ht.deg (φ v)
  · intro v hv h6 h1
    rw [hcnt v hv] at h6
    rw [htR v hv] at h1 ⊢
    rw [htP v hv, htQ v hv]
    exact ht.typ (φ v) h6 h1
  · obtain ⟨t, h1, h2, h3, h4⟩ := ht.wt
    refine ⟨g.fin.map fun f => t (H.Ff φ f), ?_, ?_, ?_, ?_⟩
    · apply adm_map
      intro f hf
      rw [hC.length_eq hf]
      exact h1 _
    · intro v hv hr
      rw [htR v hv] at hr
      rw [htP v hv, htQ v hv, wsum_eq]
      have e : (g.fin.map fun f => if atV v f = true then t (H.Ff φ f) else 0) =
          g.fin.map fun f => if H.onF (φ v) (H.Ff φ f) then t (H.Ff φ f) else 0 :=
        List.map_congr_left fun f hf => by
          simp only [atV, decide_eq_true_eq, hC.mem_iff hf hv]
      rw [e, hC.sum_eq (fun F => H.onF (φ v) F) t, ← Finset.sum_filter]
      exact h2 (φ v) hr
    · intro v hv hp hq hr
      rw [htP v hv] at hp
      rw [htQ v hv] at hq
      rw [htR v hv] at hr
      rw [wsum_eq]
      have e : (g.fin.map fun f => if triV v f = true then t (H.Ff φ f) else 0) =
          g.fin.map fun f => if (H.onF (φ v) (H.Ff φ f) ∧ H.fl (H.Ff φ f) ≤ 3) then t (H.Ff φ f) else 0 :=
        List.map_congr_left fun f hf => by
          simp only [triV, decide_eq_true_eq, hC.mem_iff hf hv, hC.length_eq hf]
      rw [e, hC.sum_eq (fun F => H.onF (φ v) F ∧ H.fl F ≤ 3) t, ← Finset.sum_filter]
      exact h3 (φ v) hp hq hr
    · rw [wsum_eq]
      have e : (g.fin.map fun f => if (fun _ => true) f = true then t (H.Ff φ f) else 0) =
          g.fin.map fun f => if True then t (H.Ff φ f) else 0 :=
        List.map_congr_left fun f _ => by simp
      rw [e, hC.sum_eq (fun _ => True) t]
      simpa using h4

/-- **Every tame plane map with faces of at most `M` vertices, one with `M`, arises in the generation**, as a
tame final graph: the hypotheses of `Kepler.Tame.classification`. -/
theorem tame_final {M : ℕ} (hM1 : 3 ≤ M) (hM2 : M ≤ 6) (hV : Fintype.card V ≤ 15)
    (hsimp : ∀ d, H.FaceSimple d) (hle : ∀ d, H.flen d ≤ M) (hex : ∃ d, H.flen d = M) (ht : H.TameH) :
    ∃ g φ, Reach M (seed M) g ∧ isFinal g = true ∧ Tame g ∧ H.Corr g φ := by
  obtain ⟨g, φ, hr, hf, _, hC⟩ := H.completeness hM1 hM2 hV hsimp hle hex
  exact ⟨g, φ, hr, hf, tame_of_corr (M := M) hC ht, hC⟩

end PMap

end Kepler.Complete

#print axioms Kepler.Complete.PMap.tame_final
