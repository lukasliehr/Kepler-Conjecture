import Kepler.Tame.ArchNum
import Kepler.Tame.Lemmas

/-!
# Glue of (C2) and Section 9: the isomorphism test and the number of a list graph

`isoOK g k ph` (`Tame/Check.lean`) and `archNum a = arch k` (`Tame/ArchNum.lean`) are kernel code on numbers.
This file states what they say, for a list graph `a` whose faces have at most `6` nodes below `16` and which has
fewer than `256` faces (otherwise the fields of `archNum a` overlap and say nothing about `a`):

* `pm ph v`: the `4`-bit field of `ph` at the vertex `v`; `iso_arch`: it maps `{0, …, g.nv - 1}` onto itself.
* `faceKey l = |l| + 16 · packVs (l.rotate p)` for some `p` (`faceKey_spec`); two lists of digits below `16` and
  of lengths below `16` with the same key are rotations of each other (`rotated_of_faceKey`).
* **`iso_arch`**: the nodes of `a` are below `g.nv`, and the list of the keys of the faces of `a` and the list of
  the keys of the images of the final faces of `g` (reversed if the bit `60` of `ph` is set, `imL`) have the same
  length and the same entries.
-/

namespace Kepler.Glue

open Kepler.Tame
open Kepler.LP (frc sel band bor nb nth len BT frc_eq sel_true sel_false)

/-! ## The map of the vertices -/

/-- The image of the vertex `v` under the map `ph` (`4` bits for every vertex). -/
def pm (ph v : ℕ) : ℕ := (ph >>> (4 * v)) &&& 15

theorem pm_lt (ph v : ℕ) : pm ph v < 16 := Nat.lt_succ_of_le Nat.and_le_right

theorem mapVs_eq (ph : ℕ) (l : List ℕ) : mapVs ph l = l.map (pm ph) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    show Nat.land (Nat.shiftRight ph (Nat.mul 4 v)) 15 :: mapVs ph l = pm ph v :: l.map (pm ph)
    rw [ih]
    rfl

/-- The image of a list of vertices, reversed if `refl`. -/
def imL (ph : ℕ) (refl : Bool) (l : List ℕ) : List ℕ :=
  if refl = true then (l.map (pm ph)).reverse else l.map (pm ph)

theorem imL_lt (ph : ℕ) (refl : Bool) (l : List ℕ) : ∀ v ∈ imL ph refl l, v < 16 := by
  intro v hv
  unfold imL at hv
  split_ifs at hv
  · obtain ⟨w, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
    exact pm_lt ph w
  · obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
    exact pm_lt ph w

theorem length_imL (ph : ℕ) (refl : Bool) (l : List ℕ) : (imL ph refl l).length = l.length := by
  unfold imL
  split_ifs <;> simp

/-! ## The key of a face -/

theorem minPos_spec {α : Type} (K : ℕ → α) :
    ∀ (l : List ℕ) (i bv bp : ℕ), ∃ q, minPos l i bv bp K = K q := by
  intro l
  induction l with
  | nil => intro i bv bp; exact ⟨bp, rfl⟩
  | cons x t ih =>
    intro i bv bp
    show ∃ q, sel (Nat.blt x bv) (minPos t (Nat.add i 1) x i K) (minPos t (Nat.add i 1) bv bp K) = K q
    cases Nat.blt x bv
    · exact ih _ _ _
    · exact ih _ _ _

theorem rot_eq_rotate' (l : List ℕ) (p : ℕ) : rot l p = l.rotate (min p l.length) := by
  rw [rot_eq]
  rcases le_total p l.length with h | h
  · rw [min_eq_left h, List.rotate_eq_drop_append_take h]
  · rw [min_eq_right h, List.drop_eq_nil_of_le h, List.take_of_length_le h, List.nil_append,
      List.rotate_length]

theorem packVs_cons (v : ℕ) (l : List ℕ) : packVs (v :: l) = v + 16 * packVs l := rfl

theorem faceKey_spec (l : List ℕ) : ∃ p, faceKey l = l.length + 16 * packVs (l.rotate p) := by
  obtain ⟨q, hq⟩ := minPos_spec (fun p => Nat.add (len l) (Nat.mul 16 (packVs (rot l p)))) l 0 99 0
  refine ⟨min q l.length, ?_⟩
  have e : faceKey l = Nat.add (len l) (Nat.mul 16 (packVs (rot l q))) := hq
  rw [e, len_eq, rot_eq_rotate']
  rfl

theorem packVs_inj : ∀ (l1 l2 : List ℕ), l1.length = l2.length → (∀ v ∈ l1, v < 16) →
    (∀ v ∈ l2, v < 16) → packVs l1 = packVs l2 → l1 = l2
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | v1 :: t1, v2 :: t2, hl, h1, h2, h => by
    rw [packVs_cons, packVs_cons] at h
    have a1 := h1 v1 List.mem_cons_self
    have a2 := h2 v2 List.mem_cons_self
    have e1 : v1 = v2 := by omega
    have e2 : packVs t1 = packVs t2 := by omega
    rw [e1, packVs_inj t1 t2 (by simpa using hl) (fun v hv => h1 v (List.mem_cons_of_mem _ hv))
      (fun v hv => h2 v (List.mem_cons_of_mem _ hv)) e2]

theorem packVs_lt : ∀ l : List ℕ, (∀ v ∈ l, v < 16) → packVs l < 16 ^ l.length
  | [], _ => by show 0 < 1; norm_num
  | v :: l, h => by
    rw [packVs_cons, List.length_cons, pow_succ]
    have h1 := h v List.mem_cons_self
    have h2 := packVs_lt l (fun w hw => h w (List.mem_cons_of_mem _ hw))
    generalize 16 ^ l.length = X at h2 ⊢
    omega

theorem faceKey_lt (l : List ℕ) (h : ∀ v ∈ l, v < 16) (hl : l.length ≤ 6) : faceKey l < 2 ^ 28 := by
  obtain ⟨p, hp⟩ := faceKey_spec l
  rw [hp]
  have h1 := packVs_lt (l.rotate p) (fun v hv => h v (List.mem_rotate.mp hv))
  rw [List.length_rotate] at h1
  have h2 : 16 ^ l.length ≤ 16 ^ 6 := Nat.pow_le_pow_right (by norm_num) hl
  have e : (2 : ℕ) ^ 28 = 16 * 16 ^ 6 := by norm_num
  rw [e]
  generalize 16 ^ l.length = X at h1 h2
  norm_num at h2 ⊢
  omega

/-- **Equal keys**: two lists of digits below `16` and of lengths below `16` with the same key are rotations of
each other. -/
theorem rotated_of_faceKey {l1 l2 : List ℕ} (h1 : ∀ v ∈ l1, v < 16) (h2 : ∀ v ∈ l2, v < 16)
    (hl1 : l1.length < 16) (hl2 : l2.length < 16) (h : faceKey l1 = faceKey l2) : l2 ~r l1 := by
  obtain ⟨p1, e1⟩ := faceKey_spec l1
  obtain ⟨p2, e2⟩ := faceKey_spec l2
  rw [e1, e2] at h
  have hlen : l1.length = l2.length := by omega
  have hp : packVs (l1.rotate p1) = packVs (l2.rotate p2) := by omega
  have hr := packVs_inj _ _ (by rw [List.length_rotate, List.length_rotate, hlen])
    (fun v hv => h1 v (List.mem_rotate.mp hv)) (fun v hv => h2 v (List.mem_rotate.mp hv)) hp
  exact (List.IsRotated.forall l2 p2).symm.trans (by rw [← hr]; exact List.IsRotated.forall l1 p1)

/-! ## The number of a list graph -/

theorem lenL_eq : ∀ a : List (List ℕ), lenL a = a.length
  | [] => rfl
  | f :: a => by
    show Nat.add (lenL a) 1 = (f :: a).length
    rw [lenL_eq a]
    rfl

theorem keysNum_cons (f : List ℕ) (a : List (List ℕ)) :
    keysNum (f :: a) = faceKey f + keysNum a * 2 ^ 28 := by
  show Nat.add (faceKey f) (Nat.shiftLeft (keysNum a) 28) = _
  rw [nadd, nshl, Nat.shiftLeft_eq]

theorem archKeys_succ (n x : ℕ) : archKeys (n + 1) x = x % 2 ^ 28 :: archKeys n (x / 2 ^ 28) := by
  show Nat.land x 268435455 :: archKeys n (Nat.shiftRight x 28) = _
  rw [nland, nshr, Nat.shiftRight_eq_div_pow, show (268435455 : ℕ) = 2 ^ 28 - 1 by norm_num,
    Nat.and_two_pow_sub_one_eq_mod]

theorem archKeys_keysNum : ∀ a : List (List ℕ), (∀ f ∈ a, faceKey f < 2 ^ 28) →
    archKeys a.length (keysNum a) = a.map faceKey
  | [], _ => rfl
  | f :: a, h => by
    have hf := h f List.mem_cons_self
    rw [List.length_cons, archKeys_succ, keysNum_cons, List.map_cons, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hf, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hf, zero_add,
      archKeys_keysNum a (fun f' hf' => h f' (List.mem_cons_of_mem _ hf'))]

theorem sel_blt_max (m w : ℕ) : sel (Nat.blt m w) w m = max m w := by
  rcases Nat.lt_or_ge m w with h | h
  · have hb : Nat.blt m w = true := Nat.blt_eq.mpr h
    rw [hb, sel_true, max_eq_right h.le]
  · have hb : Nat.blt m w = false := by
      cases hc : Nat.blt m w
      · rfl
      · exact absurd (Nat.blt_eq.mp hc) (by omega)
    rw [hb, sel_false, max_eq_left h]

theorem maxL_cons (v : ℕ) (l : List ℕ) (m : ℕ) : maxL (v :: l) m = maxL l (max m (v + 1)) := by
  show maxL l (sel (Nat.blt m (Nat.add v 1)) (Nat.add v 1) m) = _
  rw [sel_blt_max]

theorem maxL_ge : ∀ (l : List ℕ) (m : ℕ), m ≤ maxL l m ∧ ∀ v ∈ l, v < maxL l m
  | [], m => ⟨le_rfl, fun v hv => absurd hv List.not_mem_nil⟩
  | v :: l, m => by
    rw [maxL_cons]
    obtain ⟨h1, h2⟩ := maxL_ge l (max m (v + 1))
    refine ⟨le_trans (le_max_left _ _) h1, fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) h1)
    · exact h2 w hw

theorem maxL_le (B : ℕ) : ∀ (l : List ℕ) (m : ℕ), m ≤ B → (∀ v ∈ l, v < B) → maxL l m ≤ B
  | [], _, hm, _ => hm
  | v :: l, m, hm, h => by
    rw [maxL_cons]
    exact maxL_le B l _ (max_le hm (h v List.mem_cons_self)) (fun w hw => h w (List.mem_cons_of_mem _ hw))

theorem nvOf_cons (f : List ℕ) (a : List (List ℕ)) : nvOf (f :: a) = maxL f (nvOf a) := rfl

theorem lt_nvOf : ∀ a : List (List ℕ), ∀ f ∈ a, ∀ v ∈ f, v < nvOf a
  | [], _, hf, _, _ => absurd hf List.not_mem_nil
  | f' :: a, f, hf, v, hv => by
    rw [nvOf_cons]
    rcases List.mem_cons.mp hf with rfl | hf
    · exact (maxL_ge f (nvOf a)).2 v hv
    · exact lt_of_lt_of_le (lt_nvOf a f hf v hv) (maxL_ge f' (nvOf a)).1

theorem nvOf_le (B : ℕ) : ∀ a : List (List ℕ), (∀ f ∈ a, ∀ v ∈ f, v < B) → nvOf a ≤ B
  | [], _ => Nat.zero_le _
  | f :: a, h => by
    rw [nvOf_cons]
    exact maxL_le B f _ (nvOf_le B a (fun f' hf' => h f' (List.mem_cons_of_mem _ hf'))) (h f List.mem_cons_self)

theorem archNum_eq (a : List (List ℕ)) : archNum a = nvOf a + (256 * lenL a + 65536 * keysNum a) := rfl

theorem decode3 {A n L K : ℕ} (h : A = n + (256 * L + 65536 * K)) (hn : n < 256) (hL : L < 256) :
    A &&& 255 = n ∧ (A >>> 8) &&& 255 = L ∧ A >>> 16 = K := by
  subst h
  have e1 : (255 : ℕ) = 2 ^ 8 - 1 := by norm_num
  rw [e1, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow]
  simp only [show (2 : ℕ) ^ 8 = 256 by norm_num, show (2 : ℕ) ^ 16 = 65536 by norm_num]
  refine ⟨by omega, by omega, by omega⟩

/-! ## The test of the isomorphism -/

theorem memN_iff (x : ℕ) : ∀ l : List ℕ, memN x l = true ↔ x ∈ l
  | [] => by
    show false = true ↔ x ∈ ([] : List ℕ)
    simp
  | b :: l => by
    show bor (Nat.beq b x) (memN x l) = true ↔ x ∈ b :: l
    rw [bor_eq, Bool.or_eq_true, nbeq_iff, memN_iff x l, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

theorem subN_iff (m : List ℕ) : ∀ l : List ℕ, subN l m = true ↔ ∀ x ∈ l, x ∈ m
  | [] => by
    show true = true ↔ ∀ x ∈ ([] : List ℕ), x ∈ m
    simp
  | b :: l => by
    show band (memN b m) (subN l m) = true ↔ _
    rw [band_eq, Bool.and_eq_true, memN_iff, subN_iff m l, List.forall_mem_cons]

theorem imgMask_succ (ph n : ℕ) : imgMask ph (n + 1) = 2 ^ pm ph n ||| imgMask ph n := by
  show Nat.lor (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight ph (Nat.mul 4 n)) 15)) (imgMask ph n) = _
  rw [nlor, nshl, Nat.one_shiftLeft]
  rfl

theorem testBit_imgMask (ph : ℕ) : ∀ n i, (imgMask ph n).testBit i = true ↔ ∃ v < n, pm ph v = i
  | 0, i => by
    show (0 : ℕ).testBit i = true ↔ _
    simp
  | n + 1, i => by
    rw [imgMask_succ, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      testBit_imgMask ph n i]
    constructor
    · rintro (h | ⟨v, hv, h⟩)
      · exact ⟨n, Nat.lt_succ_self n, h⟩
      · exact ⟨v, Nat.lt_succ_of_lt hv, h⟩
    · rintro ⟨v, hv, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
      · exact Or.inr ⟨v, hv, h⟩
      · exact Or.inl h

theorem mapKeys_eq (ph : ℕ) (refl : Bool) : ∀ fs : List Face,
    mapKeys ph refl fs = fs.map (fun f => faceKey (imL ph refl f.vs))
  | [] => rfl
  | f :: fs => by
    have e : mapKeys ph refl (f :: fs) =
        sel refl (faceKey (revApp (mapVs ph f.vs) [])) (faceKey (mapVs ph f.vs)) :: mapKeys ph refl fs := rfl
    rw [e, mapKeys_eq ph refl fs, List.map_cons]
    congr 1
    rw [sel_eq, revApp_eq, List.append_nil, mapVs_eq]
    unfold imL
    split_ifs <;> rfl

theorem isoOK_spec {s : PG} {k ph : ℕ} (h : isoOK s k ph = true) :
    arch k &&& 255 = s.nv ∧ imgMask ph s.nv = 2 ^ s.nv - 1 ∧
      (mapKeys ph (nb ph 60) s.fin).length = (archKeys ((arch k >>> 8) &&& 255) (arch k >>> 16)).length ∧
      (∀ x ∈ mapKeys ph (nb ph 60) s.fin, x ∈ archKeys ((arch k >>> 8) &&& 255) (arch k >>> 16)) ∧
      (∀ x ∈ archKeys ((arch k >>> 8) &&& 255) (arch k >>> 16), x ∈ mapKeys ph (nb ph 60) s.fin) := by
  unfold isoOK at h
  rw [frc_eq] at h
  simp only [band_eq, Bool.and_eq_true, nbeq_iff, len_eq, subN_iff] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, ?_, h3, h4, h5⟩
  rw [h2, nsub, nshl, Nat.one_shiftLeft]

/-- The map of the vertices is injective on `{0, …, n - 1}` if it maps this set onto itself. -/
theorem pm_inj {ph n : ℕ} (h : ∀ i, (∃ v < n, pm ph v = i) ↔ i < n) {v w : ℕ} (hv : v < n) (hw : w < n)
    (e : pm ph v = pm ph w) : v = w := by
  have hinj := Finset.injOn_of_surjOn_of_card_le (s := Finset.range n) (t := Finset.range n) (pm ph)
    (fun x hx => Finset.mem_coe.mpr (Finset.mem_range.mpr
      ((h _).mp ⟨x, Finset.mem_range.mp (Finset.mem_coe.mp hx), rfl⟩)))
    (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := (h y).mpr (Finset.mem_range.mp (Finset.mem_coe.mp hy))
      exact ⟨x, Finset.mem_coe.mpr (Finset.mem_range.mpr hx), rfl⟩)
    le_rfl
  exact hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr hv)) (Finset.mem_coe.mpr (Finset.mem_range.mpr hw)) e

/-- **What the isomorphism test and the number of a list graph say.** -/
theorem iso_arch {s : PG} {k ph : ℕ} {a : List (List ℕ)} (hiso : isoOK s k ph = true)
    (ha : archNum a = arch k) (ha6 : ∀ f ∈ a, f.length ≤ 6 ∧ ∀ v ∈ f, v < 16) (ha256 : a.length < 256) :
    (∀ i, (∃ v < s.nv, pm ph v = i) ↔ i < s.nv) ∧ (∀ f ∈ a, ∀ v ∈ f, v < s.nv) ∧
      (a.map faceKey).length = (s.fin.map fun f => faceKey (imL ph (nb ph 60) f.vs)).length ∧
      ∀ x, x ∈ a.map faceKey ↔ x ∈ s.fin.map fun f => faceKey (imL ph (nb ph 60) f.vs) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := isoOK_spec hiso
  have hnv16 : nvOf a ≤ 16 := nvOf_le 16 a (fun f hf => (ha6 f hf).2)
  obtain ⟨d1, d2, d3⟩ := decode3 (ha.symm.trans (archNum_eq a)) (by omega) (by rw [lenL_eq]; exact ha256)
  rw [lenL_eq] at d2
  have hks : archKeys ((arch k >>> 8) &&& 255) (arch k >>> 16) = a.map faceKey := by
    rw [d2, d3]
    exact archKeys_keysNum a (fun f hf => faceKey_lt f (ha6 f hf).2 (ha6 f hf).1)
  rw [hks, mapKeys_eq] at h3 h4 h5
  have hnv : nvOf a = s.nv := d1.symm.trans h1
  refine ⟨fun i => ?_, fun f hf v hv => ?_, h3.symm, fun x => ⟨h5 x, h4 x⟩⟩
  · rw [← testBit_imgMask, h2, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  · rw [← hnv]
    exact lt_nvOf a f hf v hv

/-- The faces of a list graph have at most `6` nodes, all below `16`, and there are fewer than `256` faces: the
hypotheses of `iso_arch` on the list graph, as a test for the kernel. -/
def listOK (a : List (List ℕ)) : Bool :=
  Nat.blt a.length 256 && a.all (fun f => Nat.ble f.length 6 && f.all (fun v => Nat.blt v 16))

theorem listOK_spec {a : List (List ℕ)} (h : listOK a = true) :
    (∀ f ∈ a, f.length ≤ 6 ∧ ∀ v ∈ f, v < 16) ∧ a.length < 256 := by
  simp only [listOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  exact ⟨fun f hf => ⟨(h.2 f hf).1, (h.2 f hf).2⟩, h.1⟩

/-- A list with the same length and the same entries as a list without repetitions has no repetitions. -/
theorem nodup_of_same {l m : List ℕ} (hlen : l.length = m.length) (hmem : ∀ x, x ∈ l ↔ x ∈ m)
    (hm : m.Nodup) : l.Nodup := by
  have e : l.toFinset = m.toFinset := by
    ext x
    simp only [List.mem_toFinset, hmem]
  have hc : l.toFinset.card = l.length := by rw [e, List.toFinset_card_of_nodup hm, hlen]
  exact Multiset.coe_nodup.mp (Multiset.toFinset_card_eq_card_iff_nodup.mp (by simpa using hc))

end Kepler.Glue

#print axioms Kepler.Glue.iso_arch
#print axioms Kepler.Glue.rotated_of_faceKey
