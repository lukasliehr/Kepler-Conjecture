import Kepler.Complete.SimLemmas

/-!
# Completeness of the generation: the step of the simulation

`inv_step`: if a partial graph `s` of the generation with a nonfinal face is simulated in `H` (`Inv`), then the
generation has a child `c` of `s` (a candidate of the chosen face and vertex, of the size of the face of `H` that
it inserts), simulated in `H`, with one final face more.
-/

set_option linter.unusedSectionVars false

namespace Kepler.Complete

open Kepler.Tame PMap
open Kepler.LP (frc sel band bor nb nth len BT frc_eq sel_true sel_false)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem mem_fcyc_iff (H : PMap G) (d : G.Dart) (z : V) :
    z ∈ H.fcyc d ↔ ∃ i < H.flen d, ((H.φ ^ i) d).fst = z := by
  simp [fcyc, List.mem_map, List.mem_range]

theorem list_vs_bound {l : List ℕ} (hnd : l.Nodup) {m : ℕ} (h : ∀ v ∈ l, v < m) : l.length ≤ m := by
  have : l.toFinset ⊆ Finset.range m := fun v hv => Finset.mem_range.mpr (h v (List.mem_toFinset.mp hv))
  have h2 := Finset.card_le_card this
  rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at h2
  exact h2

namespace PMap

variable (H : PMap G)

/-- **The step of the simulation.** -/
theorem inv_step {M : ℕ} (hM1 : 3 ≤ M) (hM2 : M ≤ 6) (hV : Fintype.card V ≤ 15)
    (hsimp : ∀ d, H.FaceSimple d) (hle : ∀ d, H.flen d ≤ M)
    {s : PG} {φ : ℕ → V} (hI : H.Inv M s φ) (hne : s.non ≠ []) :
    ∃ ch c φ', chosen s = some ch ∧ c ∈ kidsRange s ch (M - 2) 3 ∧ H.Inv M c φ' ∧
      c.fin.length = s.fin.length + 1 := by
  have hnv15 := hI.wf.nv15
  -- the nonfinal faces are short
  have hshort : ∀ g ∈ s.non, g.vs.length ≤ 15 := by
    intro g hg
    obtain ⟨_, hgv, _⟩ := hI.wf.non g hg
    have hnd : g.vs.Nodup := List.Nodup.of_map φ (hI.non g hg).1
    exact list_vs_bound hnd (fun v hv => by have := hgv v hv; omega)
  obtain ⟨ch, hc⟩ := chosen_some s hne (fun g hg => by
    rw [Face.len_eq (hI.wf.non g hg).1]
    have := hshort g hg
    omega)
  obtain ⟨f, p, hperm, hys, hL, _⟩ := chosen_spec hc
  have hf : f ∈ s.non := hperm.mem_iff.mpr List.mem_cons_self
  obtain ⟨hfw, hfv, hfne⟩ := hI.wf.non f hf
  have hSf := hI.non f hf
  set ys := ch.ys with hysdef
  set r := min p f.vs.length with hr
  have hysr : ys = f.vs.rotate r := by rw [hys, rot_eq_rotate]
  set Y := ys.map φ with hYdef
  have hYr : Y = (f.vs.map φ).rotate r := by rw [hYdef, hysr, List.map_rotate]
  have hY : SCyc G Y := by rw [hYr]; exact hSf.rotate r
  have hLeq : ys.length = f.vs.length := by rw [hysr, List.length_rotate]
  have hYlen : Y.length = ys.length := List.length_map _
  have hchL : ch.L = ys.length := by rw [hL, Face.len_eq hfw, hLeq]
  have hL3 : 3 ≤ ys.length := by have := hY.2.1; omega
  have hL15 : ys.length ≤ 15 := hLeq ▸ hshort f hf
  have hysnv : ∀ v ∈ ys, v < s.nv := fun v hv => hfv v (by rw [hysr] at hv; exact List.mem_rotate.mp hv)
  have hys16 : ∀ v ∈ ys, v < 16 := fun v hv => by have := hysnv v hv; omega
  set R := H.reg (f.vs.map φ) with hRdef
  have hRY : R = H.reg Y := by
    apply H.regionOf_congr
    intro d
    unfold cycD
    rw [hYr, mem_cycPairs_rotate]
  have hR : ∀ d, H.bd R d ↔ cycD Y d := by rw [hRY]; exact H.bd_reg hY
  have hYget : ∀ o (ho : o < ys.length), Y[o]'(by omega) = φ (ys[o]'ho) := fun o ho => List.getElem_map _
  -- the face of the dart `(Y_{ys.length-1}, Y_0)`
  set dY := cdart hY (ys.length - 1) (by omega) with hdY
  set F := H.face dY with hFdef
  set d1 := H.φ dY with hd1
  set Z := H.fcyc d1 with hZdef
  have hZlen : Z.length = H.flen dY := by rw [hZdef, H.length_fcyc, hd1, H.flen_φ]
  have hn3 : 3 ≤ Z.length := by rw [hZlen]; exact (hsimp dY).1
  have hnM : Z.length ≤ M := by rw [hZlen]; exact hle dY
  have hdYfst : dY.fst = Y[ys.length - 1]'(by omega) := rfl
  have hdYsnd : dY.snd = Y[0]'(by omega) := by
    show Y[(ys.length - 1 + 1) % Y.length]'_ = _
    congr 1
    rw [hYlen, show ys.length - 1 + 1 = ys.length by omega, Nat.mod_self]
  have hs : H.HSet Y Z R F := by
    refine ⟨hY, hR, H.SCyc_fcyc (hsimp d1), ?_, ?_, ?_, ?_⟩
    · intro d
      rw [H.cycD_fcyc, hd1, H.face_φ]
    · exact ((hR dY).mpr (cycD_cdart hY (ys.length - 1) _)).1
    · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      congr 1
      rw [H.fcyc_head, hd1, H.fst_φ, hdYsnd]
    · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      congr 1
      calc Z[Z.length - 1]'(by omega) = Z[H.flen dY - 1]'(by rw [hZlen]; omega) := by
            congr 1; rw [hZlen]
        _ = dY.fst := H.fcyc_last dY
        _ = Y[ys.length - 1]'(by omega) := hdYfst
        _ = Y[Y.length - 1]'(by omega) := by congr 1; rw [hYlen]
  have hy0 : Y[0]? = some (Y[0]'(by omega)) := List.getElem?_eq_getElem _
  obtain ⟨hItems, hface, hcuts, hpartH⟩ := H.hwalk_all hs hy0
  -- the vertices of `Z`
  have hZnd : Z.Nodup := (hsimp d1).2
  have hZ0 : Z[0]'(by omega) = Y[0]'(by omega) := by
    have := hs.h0
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  have hZl : Z[Z.length - 1]'(by omega) = Y[ys.length - 1]'(by omega) := by
    have := hs.hl
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    rw [Option.some.inj this]
    congr 1
    omega
  set zs := Z.tail.dropLast with hzs
  set zl := Y[ys.length - 1]'(by omega) with hzl
  have htne : Z.tail ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  have hZsplit : Z = Y[0]'(by omega) :: (zs ++ [zl]) := by
    have e1 : Z = Z[0]'(by omega) :: Z.tail := by
      have e0 : Z.drop 0 = Z := List.drop_zero
      conv_lhs => rw [← e0, List.drop_eq_getElem_cons (show 0 < Z.length by omega), List.drop_one]
    have e2 : Z.tail.getLast htne = zl := by
      rw [List.getLast_eq_getElem, List.getElem_tail, ← hZl]
      congr 1
      simp only [List.length_tail]
      omega
    rw [hzs, ← e2, List.dropLast_append_getLast, ← hZ0]
    exact e1
  have hZtail : Z.tail = zs ++ [zl] := by
    conv_lhs => rw [hZsplit]
    rfl
  have hYnd := hY.1
  have hY0zs : Y[0]'(by omega) ∉ zs ++ [zl] := by
    have := hZnd
    rw [hZsplit, List.nodup_cons] at this
    exact this.1
  have hzlzs : zl ∉ zs := by
    have := hZnd
    rw [hZsplit, List.nodup_cons, List.nodup_append] at this
    intro h
    exact this.2.2.2 zl h zl (List.mem_singleton_self zl) rfl
  have hzsnd : zs.Nodup := by
    have := hZnd
    rw [hZsplit, List.nodup_cons, List.nodup_append] at this
    exact this.2.1
  have hitmY : ∀ o (ho : o < Y.length), itm Y (Y[o]) = o := by
    intro o ho
    unfold itm
    rw [if_pos (List.getElem_mem ho)]
    exact idxOf_eq_of_getElem hYnd ho
  have hzlY : zl ∈ Y := List.getElem_mem _
  have hzl' : itm Y zl = ys.length - 1 := by rw [hzl, hitmY]
  have hzsY : ∀ z ∈ zs, z ∈ Y → itm Y z ≠ 0 := by
    intro z hz hzY h0
    have hi : Y.idxOf z = 0 := by unfold itm at h0; rwa [if_pos hzY] at h0
    have hz0 : z = Y[0]'(by omega) := by
      have := getElem_idxOf_eq hzY
      rw [← this]
      congr 1
    apply hY0zs
    rw [← hz0]
    exact List.mem_append_left _ hz
  -- items
  set its := zs.map (itm Y) with hits
  have hitslen : its.length = Z.length - 2 := by
    rw [hits, List.length_map, hzs, List.length_dropLast, List.length_tail]
    omega
  have hItems' : ItemsOK ys.length 0 its := by
    rw [← hYlen]
    exact hItems
  -- new vertices
  set nvs := zs.filter (fun z => decide (z ∉ Y)) with hnvs
  set K := nvs.length with hK
  have hnvsnd : nvs.Nodup := hzsnd.filter _
  have hmem_nvs : ∀ z, z ∈ nvs ↔ z ∈ zs ∧ z ∉ Y := by
    intro z
    rw [hnvs, List.mem_filter]
    simp
  have hZcls : ∀ z ∈ Z, z ∈ Y ∨ z ∈ nvs := by
    intro z hz
    rw [hZsplit] at hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inl (List.getElem_mem _)
    · rcases List.mem_append.mp hz with hz | hz
      · by_cases hzY : z ∈ Y
        · exact Or.inl hzY
        · exact Or.inr ((hmem_nvs z).mpr ⟨hz, hzY⟩)
      · rw [List.mem_singleton] at hz
        rw [hz]
        exact Or.inl hzlY
  -- new vertices are not old
  have hnew_old : ∀ z ∈ nvs, ∀ a, a < s.nv → φ a ≠ z := by
    intro z hz a ha hφa
    obtain ⟨hzzs, hzY⟩ := (hmem_nvs z).mp hz
    have hzZ : z ∈ Z := by rw [hZsplit]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hzzs)
    obtain ⟨i, hi, hie⟩ := (mem_fcyc_iff H d1 z).mp hzZ
    set e := (H.φ ^ i) d1 with he
    have hefF : H.face e = F := by rw [he, H.face_φ_pow, hd1, H.face_φ]
    have hsnd : (H.φ.symm e).snd = z := by
      rw [← H.fst_φ, Equiv.apply_symm_apply]
      exact hie
    have hface0 : H.face (H.φ.symm e) ∈ R := by
      rw [← H.face_φ, Equiv.apply_symm_apply, hefF]
      exact hs.hFR
    obtain ⟨f', hf', haf'⟩ := hI.cov a ha
    obtain ⟨F', d', hd'F, hd'c⟩ := hI.fin f' hf'
    have hzc : z ∈ H.fcyc d' := by
      rw [hd'c, ← hφa]
      exact List.mem_map_of_mem haf'
    obtain ⟨j, hj, hje⟩ := (mem_fcyc_iff H d' z).mp hzc
    have h1 := H.interior_out hR hzY hsnd hface0 ((H.φ ^ j) d') hje
    rw [H.face_φ_pow, hd'F] at h1
    exact hI.fin_not_reg H hf' ⟨d', hd'F, hd'c⟩ f hf h1
  -- the numbers of the new vertices
  set φ' : ℕ → V := fun a => if a < s.nv then φ a else nvs.getD (a - s.nv) (Y[0]'(by omega)) with hφ'
  set ψ : V → ℕ := fun z => if z ∈ Y then ys.getD (itm Y z) 0 else s.nv + nvs.idxOf z with hψ
  have hφ'old : ∀ a, a < s.nv → φ' a = φ a := fun a ha => if_pos ha
  have hφ'new : ∀ i (hi : i < K), φ' (s.nv + i) = nvs[i] := by
    intro i hi
    show (if s.nv + i < s.nv then φ (s.nv + i) else nvs.getD (s.nv + i - s.nv) (Y[0]'(by omega))) = _
    rw [if_neg (by omega), show s.nv + i - s.nv = i by omega, List.getD_eq_getElem]
  have hφ'inj : ∀ a b, a < s.nv + K → b < s.nv + K → φ' a = φ' b → a = b := by
    intro a b ha hb h
    by_cases ha' : a < s.nv <;> by_cases hb' : b < s.nv
    · rw [hφ'old a ha', hφ'old b hb'] at h
      exact hI.inj a b ha' hb' h
    · obtain ⟨i, rfl⟩ : ∃ i, b = s.nv + i := ⟨b - s.nv, by omega⟩
      rw [hφ'old a ha', hφ'new i (by omega)] at h
      exact absurd h (hnew_old _ (List.getElem_mem _) a ha')
    · obtain ⟨i, rfl⟩ : ∃ i, a = s.nv + i := ⟨a - s.nv, by omega⟩
      rw [hφ'old b hb', hφ'new i (by omega)] at h
      exact absurd h.symm (hnew_old _ (List.getElem_mem _) b hb')
    · obtain ⟨i, rfl⟩ : ∃ i, a = s.nv + i := ⟨a - s.nv, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j, b = s.nv + j := ⟨b - s.nv, by omega⟩
      rw [hφ'new i (by omega), hφ'new j (by omega)] at h
      have := (hnvsnd.getElem_inj_iff).mp h
      omega
  have hK15 : s.nv + K ≤ 15 := by
    have := Fintype.card_le_of_injective (fun i : Fin (s.nv + K) => φ' i) (by
      intro i j h
      exact Fin.ext (hφ'inj i j i.2 j.2 h))
    rw [Fintype.card_fin] at this
    omega
  have hψY : ∀ z ∈ Y, ψ z = ys.getD (itm Y z) 0 := fun z hz => if_pos hz
  have hψN : ∀ z, z ∉ Y → ψ z = s.nv + nvs.idxOf z := fun z hz => if_neg hz
  have hφ'ψ : ∀ z, z ∈ Y ∨ z ∈ nvs → φ' (ψ z) = z := by
    intro z hz
    by_cases hzY : z ∈ Y
    · rw [hψY z hzY]
      have hi : itm Y z < ys.length := by
        unfold itm; rw [if_pos hzY, ← hYlen]; exact List.idxOf_lt_length_of_mem hzY
      rw [List.getD_eq_getElem _ _ hi, hφ'old _ (hysnv _ (List.getElem_mem hi)), ← hYget _ hi]
      unfold itm
      simp only [if_pos hzY]
      exact getElem_idxOf_eq hzY
    · have hzn : z ∈ nvs := hz.resolve_left hzY
      rw [hψN z hzY]
      have hi : nvs.idxOf z < K := List.idxOf_lt_length_of_mem hzn
      rw [hφ'new _ hi]
      exact List.getElem_idxOf _
  have hψlt : ∀ z, z ∈ Y ∨ z ∈ nvs → ψ z < s.nv + K := by
    intro z hz
    by_cases hzY : z ∈ Y
    · rw [hψY z hzY]
      have hi : itm Y z < ys.length := by
        unfold itm; rw [if_pos hzY, ← hYlen]; exact List.idxOf_lt_length_of_mem hzY
      rw [List.getD_eq_getElem _ _ hi]
      have := hysnv _ (List.getElem_mem hi)
      omega
    · rw [hψN z hzY]
      have := List.idxOf_lt_length_of_mem (hz.resolve_left hzY)
      omega
  -- the walk on numbers is the image of the walk on `H`
  set p0 : PW ℕ := ⟨0, [], 0, [hd ys], []⟩ with hp0
  set w0H : PW V := ⟨0, [], 0, [Y[0]'(by omega)], []⟩ with hw0H
  have hstreamN : nfinal s ys p0 its = pwRun ys p0 ((zs ++ [zl]).map fun z => (itm Y z, ψ z)) :=
    nfinal_stream s ys Y nvs ψ hnvsnd hψY hψN (by omega) zl hzlY hzl' zs p0 hzsY (by rw [List.drop_zero])
  have hYψ : Y.map ψ = ys := by
    apply List.ext_getElem
    · rw [List.length_map, hYlen]
    · intro o h1 h2
      rw [List.getElem_map, hψY _ (List.getElem_mem _), hitmY o (by simpa using h1),
        List.getD_eq_getElem _ _ h2]
  have hysne : ys ≠ [] := fun h => by
    have h3 := hL3
    rw [h] at h3
    simp at h3
  have hys0 : hd ys = ys.getD 0 0 := by
    obtain ⟨a, t, hat⟩ := List.exists_cons_of_ne_nil hysne
    rw [hat]
    rfl
  have hp0eq : pwMap ψ w0H = p0 := by
    show (⟨0, [], 0, [ψ (Y[0]'(by omega))], []⟩ : PW ℕ) = ⟨0, [], 0, [hd ys], []⟩
    rw [hψY _ (List.getElem_mem _), hitmY 0 (by omega), hys0]
  set hH := pwRun Y w0H ((zs ++ [zl]).map fun z => (itm Y z, z)) with hhH
  have hnat : nfinal s ys p0 its = pwMap ψ hH := by
    rw [hstreamN, hhH, pwRun_map, hYψ, hp0eq, List.map_map]
    rfl
  rw [hZtail] at hface hcuts hpartH
  -- the candidate is valid
  have hchain : ∀ a b, (a, b) ∈ pathPairs (Y[0]'(by omega) :: (zs ++ [zl])) → a ∈ Y → b ∈ Y →
      itm Y b ≠ itm Y a + 1 → nb s.adj (16 * ys.getD (itm Y a) 0 + ys.getD (itm Y b) 0) = false := by
    intro a b hab haY hbY hne1
    rw [← hZsplit] at hab
    have habZ : (a, b) ∈ cycPairs Z := pathPairs_sub_cycPairs hab
    have hadj : G.Adj a b := hs.hZ.2.2 _ habZ
    set da : G.Dart := ⟨(a, b), hadj⟩ with hda
    have hdaF : H.face da = F := (hs.hZF da).mp habZ
    have hnotY : ¬ cycD Y da := by
      intro hY'
      obtain ⟨i, hi, hie⟩ := mem_cycPairs.mp hY'
      have ha' : a = Y[i] := congrArg Prod.fst hie
      have hb' : b = Y[(i + 1) % Y.length]'(Nat.mod_lt _ (by omega)) := congrArg Prod.snd hie
      have hia : itm Y a = i := by rw [ha']; exact hitmY i hi
      have hib : itm Y b = (i + 1) % Y.length := by rw [hb']; exact hitmY _ _
      by_cases hi1 : i + 1 < Y.length
      · rw [Nat.mod_eq_of_lt hi1] at hib
        exact hne1 (by rw [hia, hib])
      · have hazl : a = zl := by rw [ha', hzl]; congr 1; omega
        have hfst := fst_mem_pathPairs hab
        rw [hZsplit] at hfst
        have e : (Y[0]'(by omega) :: (zs ++ [zl])).dropLast = Y[0]'(by omega) :: zs := by
          rw [← List.cons_append, List.dropLast_concat]
        rw [e] at hfst
        rcases List.mem_cons.mp hfst with h | h
        · have h' : zl = Y[0]'(by omega) := by rw [← hazl]; exact h
          rw [hzl] at h'
          have := (hYnd.getElem_inj_iff).mp h'
          omega
        · exact hzlzs (by rw [← hazl]; exact h)
    have hsym : H.face da.symm ∈ R := by
      by_contra hc
      exact hnotY ((hR da).mp ⟨by rw [hdaF]; exact hs.hFR, hc⟩)
    by_contra hbit
    rw [Bool.not_eq_false] at hbit
    have hia : itm Y a < ys.length := by
      unfold itm; rw [if_pos haY, ← hYlen]; exact List.idxOf_lt_length_of_mem haY
    have hib : itm Y b < ys.length := by
      unfold itm; rw [if_pos hbY, ← hYlen]; exact List.idxOf_lt_length_of_mem hbY
    have ha16 : ys.getD (itm Y a) 0 < 16 := by
      rw [List.getD_eq_getElem _ _ hia]; exact hys16 _ (List.getElem_mem _)
    have hb16 : ys.getD (itm Y b) 0 < 16 := by
      rw [List.getD_eq_getElem _ _ hib]; exact hys16 _ (List.getElem_mem _)
    obtain ⟨_, _, d, hde, f', hf', hrep⟩ := hI.adj _ _ ha16 hb16 hbit
    have hφa : φ (ys.getD (itm Y a) 0) = a := by
      rw [List.getD_eq_getElem _ _ hia, ← hYget _ hia]
      unfold itm
      simp only [if_pos haY]
      exact getElem_idxOf_eq haY
    have hφb : φ (ys.getD (itm Y b) 0) = b := by
      rw [List.getD_eq_getElem _ _ hib, ← hYget _ hib]
      unfold itm
      simp only [if_pos hbY]
      exact getElem_idxOf_eq hbY
    rw [hφa, hφb] at hde
    have hdd : d = da ∨ d = da.symm := (SimpleGraph.dart_edge_eq_iff d da).mp hde
    have hdR : H.face d ∈ R := by
      rcases hdd with rfl | rfl
      · rw [hdaF]; exact hs.hFR
      · exact hsym
    exact hI.fin_not_reg H hf' hrep f hf hdR
  have hNV := nv_stream s ys Y K hK15 zl hzlY hzl' zs (Y[0]'(by omega)) 0 0 hzsY hItems'
    (fun _ => hitmY 0 (by omega)) (by rw [hK]; rw [hnvs]; omega) hchain
  have hvalid : NValid s ys p0 its := by
    apply nvalid_of_NV
    · simpa [hp0] using hNV
    · intro _
      exact hys0
  have h16 : ∀ a ∈ its, a < 16 := by
    intro a ha
    rw [hits, List.mem_map] at ha
    obtain ⟨z, _, rfl⟩ := ha
    unfold itm
    split_ifs with hzY
    · have := List.idxOf_lt_length_of_mem hzY
      omega
    · omega
  obtain ⟨w, hw, hrel⟩ := cand_eq s ys ch.rest its hys16 hysne h16 hvalid
  rw [hitslen, show Z.length - 2 + 2 = Z.length by omega] at hw
  set c := finish s ys ch.rest Z.length w with hcdef
  have hcand : cand s ch.ys ch.L ch.rest Z.length (encode its) = some c := by
    rw [hchL]
    exact hw
  have hdesc : encode its ∈ cands ch.L Z.length := by
    rw [hchL]
    exact mem_cands hL3 hL15 hn3 (by omega) hitslen hItems'
  have hkid : c ∈ kidsRange s ch (M - 2) 3 := mem_kidsRange_of hdesc hcand (M - 2) 3 hn3 (by omega)
  refine ⟨ch, c, φ', hc, hkid, ?_, ?_⟩
  · obtain ⟨hcnv, hcfin, hcnon, hcadj⟩ := finish_fields s ys ch.rest Z.length w
    rw [← hcdef] at hcnv hcfin hcnon hcadj
    -- the number of new vertices
    have hcount : ∀ l : List V, (∀ z ∈ l, z ∈ Y → itm Y z ≠ 0) →
        (l.map (itm Y)).count 0 = (l.filter fun z => decide (z ∉ Y)).length := by
      intro l hl
      induction l with
      | nil => rfl
      | cons z l ih =>
        rw [List.map_cons, List.count_cons, ih (fun z' hz' => hl z' (List.mem_cons_of_mem _ hz'))]
        by_cases hzY : z ∈ Y
        · have h0 := hl z List.mem_cons_self hzY
          rw [List.filter_cons_of_neg (by simpa using hzY)]
          simp [h0]
        · have h0 : itm Y z = 0 := if_neg hzY
          rw [List.filter_cons_of_pos (by simpa using hzY), List.length_cons]
          simp [h0]
    have hwk : w.k = K := by
      rw [hrel.k, nfinal_k s ys (by omega) its p0]
      show 0 + its.count 0 = K
      rw [Nat.zero_add, hits, hcount zs hzsY]
    have hcnv' : c.nv = s.nv + K := by rw [hcnv, hwk]
    have hpN : nfinal s ys p0 its = pwMap ψ hH := hnat
    have hwface : w.face = (Z.reverse).map ψ := by
      rw [hrel.face, hpN]
      show hH.face.map ψ = _
      rw [show hH.face = Z.reverse from hface]
    have hnewvs : w.face.reverse = Z.map ψ := by rw [hwface, List.map_reverse, List.reverse_reverse]
    have hZφ : (Z.map ψ).map φ' = Z := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id Z]
      apply List.map_congr_left
      intro z hz
      exact hφ'ψ z (hZcls z hz)
    have hfin_old : ∀ g ∈ s.fin, g.vs.map φ' = g.vs.map φ := fun g hg =>
      List.map_congr_left fun v hv => hφ'old v ((hI.wf.fin g hg).2.1 v hv)
    have hnon_old : ∀ g ∈ s.non, g.vs.map φ' = g.vs.map φ := fun g hg =>
      List.map_congr_left fun v hv => hφ'old v ((hI.wf.non g hg).2.1 v hv)
    have hall : PWAll (fun x => x ∈ Y ∨ x ∈ nvs) hH := by
      apply pwRun_all _ Y (fun y hy => Or.inl hy)
      · refine ⟨fun x hx => absurd hx List.not_mem_nil, ?_, fun c hc => absurd hc List.not_mem_nil⟩
        intro x hx
        rw [List.mem_singleton] at hx
        rw [hx]
        exact Or.inl (List.getElem_mem _)
      · intro q hq
        rw [List.mem_map] at hq
        obtain ⟨z, hz, rfl⟩ := hq
        apply hZcls
        rw [hZsplit]
        exact List.mem_cons_of_mem _ hz
    have hcutφ : ∀ c' ∈ hH.cuts, (c'.map ψ).map φ' = c' := by
      intro c' hc'
      rw [List.map_map]
      conv_rhs => rw [← List.map_id c']
      apply List.map_congr_left
      intro z hz
      exact hφ'ψ z (hall.2.2 c' hc' z hz)
    have hwcuts : w.cuts = (hH.cuts.map (List.map ψ)).map mkF := by
      rw [hrel.cuts, hpN]
      rfl
    have hnewF : H.FinRep ((mkF w.face.reverse).vs.map φ') = fun F' => F' = F := by
      funext F'
      rw [show (mkF w.face.reverse).vs = w.face.reverse from rfl, hnewvs, hZφ, hZdef, H.finRep_fcyc, hd1,
        H.face_φ]
    have hrest : ∀ g ∈ ch.rest, g ∈ s.non := fun g hg => hperm.mem_iff.mpr (List.mem_cons_of_mem _ hg)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨F'', vs'', cuts'', hSF⟩ := child_facts hI.wf hc hn3 hdesc hcand
      exact child_WF hI.wf hSF ⟨hn3, hnM⟩
    · rw [hcnv']
      exact hφ'inj
    · intro g hg
      rw [hcfin] at hg
      rcases List.mem_cons.mp hg with rfl | hg
      · rw [hnewF]
        exact ⟨F, rfl⟩
      · rw [hfin_old g hg]
        exact hI.fin g hg
    · intro g hg
      rw [hcnon, List.mem_append] at hg
      rcases hg with hg | hg
      · rw [hnon_old g (hrest g hg)]
        exact hI.non g (hrest g hg)
      · rw [List.mem_reverse, hwcuts, List.map_map, List.mem_map] at hg
        obtain ⟨c', hc', rfl⟩ := hg
        show SCyc G ((c'.map ψ).map φ')
        rw [hcutφ c' hc']
        exact hcuts c' hc'
    · intro F'
      rw [hcfin, hcnon, List.map_cons, List.sum_cons, List.map_append, List.sum_append, hnewF]
      have e1 : (s.fin.map fun g => ind (H.FinRep (g.vs.map φ') F')) =
          s.fin.map fun g => ind (H.FinRep (g.vs.map φ) F') :=
        List.map_congr_left fun g hg => by rw [hfin_old g hg]
      have e2 : (ch.rest.map fun g => ind (F' ∈ H.reg (g.vs.map φ'))) =
          ch.rest.map fun g => ind (F' ∈ H.reg (g.vs.map φ)) :=
        List.map_congr_left fun g hg => by rw [hnon_old g (hrest g hg)]
      have e3 : (w.cuts.reverse.map fun g => ind (F' ∈ H.reg (g.vs.map φ'))).sum =
          (hH.cuts.map fun c' => ind (F' ∈ H.reg c')).sum := by
        rw [List.map_reverse, List.sum_reverse, hwcuts, List.map_map, List.map_map]
        congr 1
        apply List.map_congr_left
        intro c' hc'
        show ind (F' ∈ H.reg ((c'.map ψ).map φ')) = _
        rw [hcutφ c' hc']
      have e4 := hI.part F'
      have e5 : (s.non.map fun g => ind (F' ∈ H.reg (g.vs.map φ))).sum =
          ((f :: ch.rest).map fun g => ind (F' ∈ H.reg (g.vs.map φ))).sum := (hperm.map _).sum_eq
      rw [List.map_cons, List.sum_cons] at e5
      have e6 := hpartH F'
      rw [e1, e2, e3]
      have e7 : ind (F' ∈ H.reg (f.vs.map φ)) = ind (F' ∈ R) := rfl
      linarith
    · intro a b ha hb hbit
      rw [hcadj, nb_lor, Bool.or_eq_true] at hbit
      rcases hbit with hbit | hbit
      · obtain ⟨ha', hb', d, hde, f', hf', hrep⟩ := hI.adj a b ha hb hbit
        refine ⟨by rw [hcnv']; omega, by rw [hcnv']; omega, d, ?_, f', ?_, ?_⟩
        · rw [hφ'old a ha', hφ'old b hb']
          exact hde
        · rw [hcfin]; exact List.mem_cons_of_mem _ hf'
        · rw [hfin_old f' hf']; exact hrep
      · obtain ⟨e, he, hab⟩ := hrel.edges a b ha hb hbit
        change e ∈ pathPairs (nfinal s ys p0 its).face at he
        rw [hpN] at he
        change e ∈ pathPairs (hH.face.map ψ) at he
        rw [show hH.face = Z.reverse from hface, pathPairs_map, pathPairs_reverse, List.mem_map] at he
        obtain ⟨⟨y, x⟩, hxy, rfl⟩ := he
        rw [List.mem_map] at hxy
        obtain ⟨⟨x', y'⟩, hxy', hsw⟩ := hxy
        simp only [Prod.swap, Prod.mk.injEq] at hsw
        obtain ⟨rfl, rfl⟩ := hsw
        have hxyZ : (x', y') ∈ pathPairs Z := List.mem_reverse.mp hxy'
        have hcyc : (x', y') ∈ cycPairs Z := pathPairs_sub_cycPairs hxyZ
        have hxZ : x' ∈ Z := fst_mem_of_cycPairs hcyc
        have hyZ : y' ∈ Z := snd_mem_of_cycPairs hcyc
        have hadj : G.Adj x' y' := hs.hZ.2.2 _ hcyc
        set dd : G.Dart := ⟨(x', y'), hadj⟩
        have hddF : H.face dd = F := (hs.hZF dd).mp hcyc
        have hx' := hψlt x' (hZcls x' hxZ)
        have hy' := hψlt y' (hZcls y' hyZ)
        simp only [Prod.map, Prod.mk.injEq] at hab
        refine ⟨?_, ?_, dd, ?_, mkF w.face.reverse, by rw [hcfin]; exact List.mem_cons_self, ?_⟩
        · rw [hcnv']; rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        · rw [hcnv']; rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hφ'ψ y' (hZcls y' hyZ), hφ'ψ x' (hZcls x' hxZ)]
            show s(x', y') = s(y', x')
            exact Sym2.eq_swap
          · rw [hφ'ψ y' (hZcls y' hyZ), hφ'ψ x' (hZcls x' hxZ)]
            rfl
        · rw [hnewF, hddF]
    · intro a ha
      rw [hcnv'] at ha
      by_cases ha' : a < s.nv
      · obtain ⟨f', hf', haf'⟩ := hI.cov a ha'
        exact ⟨f', by rw [hcfin]; exact List.mem_cons_of_mem _ hf', haf'⟩
      · refine ⟨mkF w.face.reverse, by rw [hcfin]; exact List.mem_cons_self, ?_⟩
        show a ∈ w.face.reverse
        rw [hnewvs]
        obtain ⟨i, rfl⟩ : ∃ i, a = s.nv + i := ⟨a - s.nv, by omega⟩
        have hi : i < K := by omega
        have hz : nvs[i] ∈ Z := by
          have := (hmem_nvs _).mp (List.getElem_mem hi)
          rw [hZsplit]
          exact List.mem_cons_of_mem _ (List.mem_append_left _ this.1)
        have hψi : ψ nvs[i] = s.nv + i := by
          rw [hψN _ ((hmem_nvs _).mp (List.getElem_mem hi)).2, hnvsnd.idxOf_getElem]
        rw [← hψi]
        exact List.mem_map_of_mem hz
  · rw [hcdef, (finish_fields s ys ch.rest Z.length w).2.1, List.length_cons]

end PMap

end Kepler.Complete
