import Kepler.Analytic.Final.Realize

/-!
# Glue of (C2) and Section 9: the mirror image of a packing

If the isomorphism of the classification reverses the orientation, the packing is replaced by its mirror image
`negW W = -W`.

* `contravening_negW`: the mirror image of a contravening packing is contravening (norms, distances and `𝓛` are
  kept; a node is surrounded since `det(-a, -b, -c) = -det(a, b, c)`).
* `nxt_negW`: the rotation of `-W` is the reversed rotation of `W`: `nxt (-a) (-b) = -(prv a b)`, by the
  characterization of `nxt` through determinants (`nxt_of_det`).
* `walk_negW`: a facial walk of `W`, reversed and negated, is a facial walk of `-W`:
  `t ↦ -x (c + (k - 1) t)`.
-/

namespace Kepler.Glue

open GGraph Classical
open scoped Real

/-- The mirror image of a packing. -/
noncomputable def negW (W : Finset R3) : Finset R3 := W.image (fun x => -x)

variable {W : Finset R3}

theorem mem_negW {x : R3} : x ∈ negW W ↔ -x ∈ W := by
  unfold negW
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [neg_neg]
  · intro h
    exact ⟨-x, h, neg_neg x⟩

theorem card_negW (W : Finset R3) : (negW W).card = W.card :=
  Finset.card_image_of_injective _ neg_injective

theorem packB_negW (h : PackB W) : PackB (negW W) where
  norm_ge w hw := by
    have := h.norm_ge _ (mem_negW.mp hw)
    rwa [norm_neg] at this
  norm_le w hw := by
    have := h.norm_le _ (mem_negW.mp hw)
    rwa [norm_neg] at this
  sep v hv w hw hvw := by
    have := h.sep _ (mem_negW.mp hv) _ (mem_negW.mp hw) (fun e => hvw (neg_injective e))
    rwa [dist_neg_neg] at this

theorem calLW_negW (W : Finset R3) : calLW (negW W) = calLW W := by
  unfold calLW negW
  rw [Finset.sum_image (fun x _ y _ h => neg_injective h)]
  simp only [norm_neg]

theorem negW_E {a b : R3} : (pgraph (negW W)).E (-a) (-b) ↔ (pgraph W).E a b := by
  simp only [pgraph, mem_negW, neg_neg, dist_neg_neg, ne_eq, neg_inj]

theorem negW_E' {a b : R3} : (pgraph (negW W)).E a b ↔ (pgraph W).E (-a) (-b) := by
  have := @negW_E W (-a) (-b)
  rwa [neg_neg, neg_neg] at this

/-! ## Determinants -/

theorem det3_neg_all (a b c : R3) : det3 (-a) (-b) (-c) = -det3 a b c := by
  simp only [det3, PiLp.neg_apply]
  ring

/-- **`nxt` through determinants**: the neighbour `c` follows `b` if the angle from `b` to `c` is in `(0, π)` and
no edge at `a` lies strictly between them. -/
theorem nxt_of_det {G : GGraph} (hG : G.Adm) {a b c : R3} (hab : G.E a b) (hac : G.E a c)
    (hD : 0 < det3 a b c) (hno : ∀ y, G.E a y → ¬ (0 < det3 a b y ∧ 0 < det3 a y c)) : G.nxt a b = c := by
  obtain ⟨h1, h2, h3⟩ := nxt_spec hG hab
  have hi := hG.pre.edge_indep
  by_contra hne
  have hcb : c ≠ b := by
    rintro rfl
    rw [det3_self23] at hD
    exact lt_irrefl _ hD
  have hlt : azim a b (G.nxt a b) < azim a b c :=
    lt_of_le_of_ne (h3 c hac hcb) (fun h => hne (azim_inj hG.pre hab h1 hac h))
  have hpos : 0 < azim a b (G.nxt a b) :=
    lt_of_le_of_ne (azim_mem _ _ _).1 (Ne.symm (azim_ne_zero hG.pre hab h1 h2.symm))
  exact hno _ h1 ((sector_iff (hi a b hab) (hi a c hac) (hi a _ h1) hD).1 ⟨hpos, hlt⟩)

/-! ## The mirror image of a contravening packing -/

theorem adm_negW (hW : PackB W) (hA : (pgraph W).Adm) : (pgraph (negW W)).Adm where
  pre := pgraph_pre (packB_negW hW)
  surr a ha := by
    have ha' : -a ∈ W := mem_negW.mp ha
    obtain ⟨⟨b0, hb0⟩, -⟩ := hA.surr (-a) ha'
    refine ⟨⟨-b0, ?_⟩, ?_⟩
    · rw [negW_E', neg_neg]
      exact hb0
    · intro b hb
      have hb' : (pgraph W).E (-a) (-b) := negW_E'.mp hb
      have hc0 : (pgraph W).E (-a) ((pgraph W).prv (-a) (-b)) := prv_mem hA hb'
      have hc0b : (pgraph W).prv (-a) (-b) ≠ -b := (prv_spec hA hb').2.1
      have hn : (pgraph W).nxt (-a) ((pgraph W).prv (-a) (-b)) = -b := nxt_prv hA hb'
      have hdet : 0 < det3 (-a) ((pgraph W).prv (-a) (-b)) (-b) := by
        have := det_nxt_pos hA hc0
        rwa [hn] at this
      refine ⟨-(pgraph W).prv (-a) (-b), ?_, ?_, ?_⟩
      · rw [negW_E', neg_neg]
        exact hc0
      · intro h
        apply hc0b
        have := congrArg Neg.neg h
        rwa [neg_neg] at this
      · have hi := (pgraph_pre (packB_negW hW)).edge_indep a b hb
        have hd : 0 < det3 a b (-(pgraph W).prv (-a) (-b)) := by
          have e : det3 a b (-(pgraph W).prv (-a) (-b)) = det3 (-a) ((pgraph W).prv (-a) (-b)) (-b) := by
            simp only [det3, PiLp.neg_apply]
            ring
          rw [e]
          exact hdet
        exact ((azim_pos_lt_pi_iff hi _).2 hd).2

/-- **The mirror image of a contravening packing is contravening.** -/
theorem contravening_negW (hC : Contravening W) : Contravening (negW W) where
  pack := packB_negW hC.pack
  big := by rw [calLW_negW]; exact hC.big
  max W' hW' := by rw [calLW_negW]; exact hC.max W' hW'
  adm := adm_negW hC.pack hC.adm
  card13 := by rw [card_negW]; exact hC.card13
  card15 := by rw [card_negW]; exact hC.card15

/-- **The rotation of the mirror image is the reversed rotation.** -/
theorem nxt_negW (hC : Contravening W) {a b : R3} (hab : (pgraph W).E a b) :
    (pgraph (negW W)).nxt (-a) (-b) = -((pgraph W).prv a b) := by
  have hA := hC.adm
  have hA' := adm_negW hC.pack hA
  have hac : (pgraph W).E a ((pgraph W).prv a b) := prv_mem hA hab
  have hn : (pgraph W).nxt a ((pgraph W).prv a b) = b := nxt_prv hA hab
  apply nxt_of_det hA' (negW_E.mpr hab) (negW_E.mpr hac)
  · rw [det3_neg_all]
    have h1 := det_nxt_pos hA hac
    rw [hn] at h1
    have e : det3 a ((pgraph W).prv a b) b = -det3 a b ((pgraph W).prv a b) := by
      simp only [det3]
      ring
    linarith
  · intro y hy
    have hy' : (pgraph W).E a (-y) := by
      have := negW_E'.mp hy
      rwa [neg_neg] at this
    have hne := no_edge_between hA hac hy'
    rw [hn] at hne
    rintro ⟨h1, h2⟩
    apply hne
    have e1 : det3 a (-y) b = det3 (-a) (-b) y := by
      simp only [det3, PiLp.neg_apply]
      ring
    have e2 : det3 a ((pgraph W).prv a b) (-y) = det3 (-a) y (-(pgraph W).prv a b) := by
      simp only [det3, PiLp.neg_apply]
      ring
    rw [e1, e2]
    exact ⟨h2, h1⟩

/-! ## Reversed facial walks -/

theorem mod_cancel {m c i j : ℕ} (hi : i < m + 1) (hj : j < m + 1)
    (h : (c + m * i) % (m + 1) = (c + m * j) % (m + 1)) : i = j := by
  have h2 : (c + m * i + (i + j)) % (m + 1) = (c + m * j + (i + j)) % (m + 1) := by
    rw [Nat.add_mod, h, ← Nat.add_mod]
  have e1 : c + m * i + (i + j) = (c + j) + (m + 1) * i := by ring
  have e2 : c + m * j + (i + j) = (c + i) + (m + 1) * j := by ring
  rw [e1, e2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h2
  have h3 : j % (m + 1) = i % (m + 1) := Nat.ModEq.add_left_cancel' c h2
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h3
  exact h3.symm

/-- **A facial walk of `W`, reversed and negated, is a facial walk of `-W`.** -/
theorem walk_negW (hC : Contravening W) {x : ℕ → R3} {k : ℕ} (hw : Walk (pgraph W) x k) (c : ℕ) :
    Walk (pgraph (negW W)) (fun t => -x (c + (k - 1) * t)) k := by
  have hA := hC.adm
  have h3 := hw.three
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  refine ⟨?_, ?_, ?_, ?_, h3⟩
  · intro n
    show (pgraph (negW W)).E (-x (c + m * n)) (-x (c + m * (n + 1)))
    rw [show m * (n + 1) = m * n + m by ring]
    generalize m * n = p
    have h1 := hw.edge (c + (p + m))
    rw [show c + (p + m) + 1 = c + p + (m + 1) by omega, hw.per] at h1
    exact negW_E.mpr (hA.pre.symm _ _ h1)
  · intro n
    show (pgraph (negW W)).nxt (-x (c + m * (n + 1))) (-x (c + m * (n + 2))) = -x (c + m * n)
    rw [show m * (n + 1) = m * n + m by ring, show m * (n + 2) = m * n + m + m by ring]
    generalize m * n = p
    obtain ⟨w, hw1⟩ : ∃ w, c + (p + m) = w + 1 := ⟨c + p + m - 1, by omega⟩
    have hw2 : c + (p + m + m) = w + (m + 1) := by omega
    have hw3 : c + p + (m + 1) = w + 2 := by omega
    rw [hw1, hw2, hw.per, nxt_negW hC (hw.edge' hA w), hw.prv hA w, ← hw3, hw.per]
  · intro n
    show -x (c + m * (n + (m + 1))) = -x (c + m * n)
    rw [show c + m * (n + (m + 1)) = c + m * n + (m + 1) * m by ring, hw.per_mul]
  · intro i j hi hj h1 _
    have h1' : x (c + m * i) = x (c + m * j) := by simpa using h1
    rw [hw.mod (c + m * i), hw.mod (c + m * j)] at h1'
    exact mod_cancel hi hj ((Walk.fan hA hw).1 _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1')

end Kepler.Glue

#print axioms Kepler.Glue.contravening_negW
#print axioms Kepler.Glue.walk_negW
