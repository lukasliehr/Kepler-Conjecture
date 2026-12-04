import Kepler.Analytic.Marchal.ClSort

/-!
# Lemma `wedges`: the cells between consecutive leaves

For a critical edge with sorted leaves `Λ` (angles `θ j`), the wedge `i` is the gap `[θ i, θ (i + 1)]`.

* `no_leaf_in`: no leaf has its angle inside the open arc of a cell (the cell on the positive side of that leaf would
  overlap the cell, so the leaf would be a vertex of it, at an end of its arc);
* `arc_le_next`, `arc_ge_prev`: an arc starting (ending) at a leaf ends (starts) inside the gap;
* `Is4 Λ i`: the gap is `< π` and its two leaves span a small tetrahedron with the edge (`arc4`: then this 4-cell
  fills the gap);
* `plus3`, `minus3`: otherwise the cells at the two ends of the gap facing it are 3-cells; they are different
  (`pm_ne`) and their angles along the edge add up to at most the gap (`pm_le`);
* `InW Λ X i`: the cell `X` lies in the gap `i`; it lies in one gap modulo `n` (`inW_unique`); every 3- or 4-cell
  through the edge lies in a gap (`inW_of_tet`); the cells in the gap `i` are the 4-cell (`inW_eq4`) or the two
  3-cells (`inW_eq23`);
* `cell_cases`: a cell through the edge is the 2-cell of the edge or a 3- or 4-cell `tetra u₀ u₁ w p`.
-/

namespace Kepler.Marchal

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

variable {V : Set R3}

theorem int_eq_zero_of {m : ℤ} (h1 : -2 * π < 2 * π * m) (h2 : 2 * π * m < 2 * π) : m = 0 := by
  have hpi := Real.pi_pos
  have a : (-1 : ℝ) < m := by nlinarith
  have b : (m : ℝ) < 1 := by nlinarith
  have a' : -1 < m := by exact_mod_cast a
  have b' : m < 1 := by exact_mod_cast b
  omega

/-- **A cell through the edge is the 2-cell of the edge or a 3- or 4-cell with the edge first.** -/
theorem cell_cases (hV : IsPacking V) {u0 u1 : R3} (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (h01 : u0 ≠ u1) {X : Set R3}
    (hX : X ∈ cells V) (h0 : u0 ∈ X) (h1 : u1 ∈ X) :
    X = C2 V u0 u1 ∨ ∃ w p, X = tetra u0 u1 w p ∧ (IsApex V u0 u1 w p ∨ IsSmall4 V u0 u1 w p) := by
  rcases hX with ⟨u, hu, rfl⟩ | ⟨u, hu, w, hw, huw, hd, rfl⟩ | ⟨a, b, c, ξ, h, rfl⟩ | ⟨a, b, c, d, h, rfl⟩
  · exfalso
    have m0 : u0 ∈ V ∩ C1 V u := ⟨hu0, h0⟩
    have m1 : u1 ∈ V ∩ C1 V u := ⟨hu1, h1⟩
    rw [verts_C1 hV hu, Set.mem_singleton_iff] at m0 m1
    exact h01 (m0.trans m1.symm)
  · left
    have m0 : u0 ∈ V ∩ C2 V u w := ⟨hu0, h0⟩
    have m1 : u1 ∈ V ∩ C2 V u w := ⟨hu1, h1⟩
    rw [verts_C2 hV hu hw huw] at m0 m1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m0 m1
    rcases m0 with rfl | rfl <;> rcases m1 with rfl | rfl
    · exact absurd rfl h01
    · rfl
    · exact C2_swap V u0 u1
    · exact absurd rfl h01
  · right
    have m0 : u0 ∈ V ∩ tetra a b c ξ := ⟨hu0, h0⟩
    have m1 : u1 ∈ V ∩ tetra a b c ξ := ⟨hu1, h1⟩
    rw [verts_tetra3 hV h] at m0 m1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m0 m1
    obtain ⟨w', hw', he⟩ := apex_first2 h m0 m1 h01
    exact ⟨w', ξ, he.symm, Or.inl hw'⟩
  · right
    have m0 : u0 ∈ V ∩ tetra a b c d := ⟨hu0, h0⟩
    have m1 : u1 ∈ V ∩ tetra a b c d := ⟨hu1, h1⟩
    rw [verts_tetra4 hV h] at m0 m1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m0 m1
    obtain ⟨c', d', hc', he⟩ := small4_first2 h m0 m1 h01
    exact ⟨c', d', he.symm, Or.inr hc'⟩

section

variable (hV : IsPacking V) {u0 u1 : R3} {F : Frame} {L : ℝ} (hL : 0 < L) (hwu : u1 - u0 = L • F.e)
  (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (Λ : LeafSeq V u0 u1 F)

include hV hL hwu hu0 hu1

/-- **No leaf lies inside the open arc of a cell.** -/
theorem no_leaf_in {p q : R3} {β d : ℝ} (hA : Arc V u0 u1 F p q β d) (j : ℤ) :
    ¬ (β < Λ.θ j ∧ Λ.θ j < β + d) := by
  rintro ⟨h1, h2⟩
  obtain ⟨r, z, hr, hw⟩ := Λ.rep j
  obtain ⟨p', d', -, hB⟩ := side_plus hV hL hwu hu0 hu1 (Λ.leaf j) hr hw
  have hμ := lt_min hB.d_pos (show 0 < β + d - Λ.θ j by linarith)
  have hμ1 := min_le_left d' (β + d - Λ.θ j)
  have hμ2 := min_le_right d' (β + d - Λ.θ j)
  have heq := Arc.eq_of_meet hV hL hwu hA hB (t := Λ.θ j + min d' (β + d - Λ.θ j) / 2) (k := 0)
    (by linarith) (by linarith) (by simp only [Int.cast_zero, mul_zero, add_zero]; linarith)
    (by simp only [Int.cast_zero, mul_zero, add_zero]; linarith)
  have hmem : Λ.v j ∈ tetra u0 u1 p q := by rw [heq]; exact mem_tetra_c _ _ _ _
  obtain ⟨h01, h0w, h1w⟩ := leafPt_ne (Λ.leaf j)
  have hdπ := hA.d_lt
  have hd0 := hA.d_pos
  rcases hA.mem_V hV (Λ.leaf j).1 hmem with h | h | h | h
  · exact h0w h.symm
  · exact h1w h.symm
  · obtain ⟨rp, zp, hrp, hp⟩ := hA.rp
    rw [← h, hw] at hp
    obtain ⟨-, -, m, hm⟩ := nu_unique F hr hrp hp
    have := int_eq_zero_of (m := m) (by linarith) (by linarith)
    subst this
    simp only [Int.cast_zero, mul_zero, add_zero] at hm
    linarith
  · obtain ⟨rq, zq, hrq, hq⟩ := hA.rq
    rw [← h, hw] at hq
    obtain ⟨-, -, m, hm⟩ := nu_unique F hr hrq hq
    have := int_eq_zero_of (m := m) (by linarith) (by linarith)
    subst this
    simp only [Int.cast_zero, mul_zero, add_zero] at hm
    linarith

theorem arc_le_next {p q : R3} {j : ℤ} {d : ℝ} (hA : Arc V u0 u1 F p q (Λ.θ j) d) :
    Λ.θ j + d ≤ Λ.θ (j + 1) := by
  by_contra h
  push Not at h
  exact no_leaf_in hV hL hwu hu0 hu1 Λ hA (j + 1) ⟨Λ.θ_lt_succ j, h⟩

theorem arc_ge_prev {p q : R3} {j : ℤ} {d : ℝ} (hA : Arc V u0 u1 F p q (Λ.θ j - d) d) :
    Λ.θ (j - 1) ≤ Λ.θ j - d := by
  by_contra h
  push Not at h
  have h2 : Λ.θ (j - 1) < Λ.θ j - d + d := by
    have := Λ.θ_lt_succ (j - 1)
    rw [sub_add_cancel] at this
    linarith
  exact no_leaf_in hV hL hwu hu0 hu1 Λ hA (j - 1) ⟨h, h2⟩

omit hV hL hwu hu0 hu1 in
/-- The gap `i` holds a 4-cell: it is `< π` and its leaves span a small tetrahedron with the edge. -/
def Is4 (i : ℤ) : Prop := Λ.θ (i + 1) - Λ.θ i < π ∧ IsSmall4 V u0 u1 (Λ.v i) (Λ.v (i + 1))

omit hV hL hwu hu0 hu1 in
theorem arc4 {i : ℤ} (h : Is4 Λ i) :
    Arc V u0 u1 F (Λ.v i) (Λ.v (i + 1)) (Λ.θ i) (Λ.θ (i + 1) - Λ.θ i) := by
  obtain ⟨r, z, hr, hp⟩ := Λ.rep i
  obtain ⟨r', z', hr', hq⟩ := Λ.rep (i + 1)
  refine ⟨Or.inr (Or.inr h.2), by linarith [Λ.θ_lt_succ i], h.1, ⟨r, z, hr, hp⟩, ⟨r', z', hr', ?_⟩⟩
  rw [show Λ.θ i + (Λ.θ (i + 1) - Λ.θ i) = Λ.θ (i + 1) by ring]
  exact hq

theorem plus4 {i : ℤ} {z : R3} {d : ℝ} (hz : IsSmall4 V u0 u1 (Λ.v i) z)
    (hA : Arc V u0 u1 F (Λ.v i) z (Λ.θ i) d) : z = Λ.v (i + 1) ∧ d = Λ.θ (i + 1) - Λ.θ i := by
  have hzl := leafPt_of_small4 hz.swap34
  obtain ⟨r, w, hr, hq⟩ := hA.rq
  obtain ⟨j, hj, hvj⟩ := Λ.all z r w _ hzl hr hq
  have h1 : Λ.θ i < Λ.θ j := by rw [hj]; linarith [hA.d_pos]
  have h2 : Λ.θ j ≤ Λ.θ (i + 1) := by rw [hj]; exact arc_le_next hV hL hwu hu0 hu1 Λ hA
  have a := Λ.mono.lt_iff_lt.mp h1
  have b := Λ.mono.le_iff_le.mp h2
  have hji : j = i + 1 := by omega
  subst hji
  exact ⟨hvj.symm, by linarith⟩

theorem minus4 {i : ℤ} {z : R3} {d : ℝ} (hz : IsSmall4 V u0 u1 (Λ.v i) z)
    (hA : Arc V u0 u1 F z (Λ.v i) (Λ.θ i - d) d) : z = Λ.v (i - 1) ∧ d = Λ.θ i - Λ.θ (i - 1) := by
  have hzl := leafPt_of_small4 hz.swap34
  obtain ⟨r, w, hr, hp⟩ := hA.rp
  obtain ⟨j, hj, hvj⟩ := Λ.all z r w _ hzl hr hp
  have h1 : Λ.θ j < Λ.θ i := by rw [hj]; linarith [hA.d_pos]
  have h2 : Λ.θ (i - 1) ≤ Λ.θ j := by rw [hj]; exact arc_ge_prev hV hL hwu hu0 hu1 Λ hA
  have a := Λ.mono.lt_iff_lt.mp h1
  have b := Λ.mono.le_iff_le.mp h2
  have hji : j = i - 1 := by omega
  subst hji
  exact ⟨hvj.symm, by linarith⟩

/-- **Without the 4-cell, the cell at the start of the gap facing it is a 3-cell.** -/
theorem plus3 {i : ℤ} (h : ¬ Is4 Λ i) :
    ∃ ξ d, IsApex V u0 u1 (Λ.v i) ξ ∧ Arc V u0 u1 F (Λ.v i) ξ (Λ.θ i) d := by
  obtain ⟨r, z, hr, hw⟩ := Λ.rep i
  obtain ⟨p, d, hc, hA⟩ := side_plus hV hL hwu hu0 hu1 (Λ.leaf i) hr hw
  rcases hc with hc | hc
  · exact ⟨p, d, hc, hA⟩
  · exfalso
    obtain ⟨rfl, rfl⟩ := plus4 hV hL hwu hu0 hu1 Λ hc hA
    exact h ⟨hA.d_lt, hc⟩

/-- **Without the 4-cell, the cell at the end of the gap facing it is a 3-cell.** -/
theorem minus3 {i : ℤ} (h : ¬ Is4 Λ i) :
    ∃ ξ d, IsApex V u0 u1 (Λ.v (i + 1)) ξ ∧ Arc V u0 u1 F ξ (Λ.v (i + 1)) (Λ.θ (i + 1) - d) d := by
  obtain ⟨r, z, hr, hw⟩ := Λ.rep (i + 1)
  obtain ⟨p, d, hc, hA⟩ := side_minus hV hL hwu hu0 hu1 (Λ.leaf (i + 1)) hr hw
  rcases hc with hc | hc
  · exact ⟨p, d, hc, hA⟩
  · exfalso
    obtain ⟨hp, hd⟩ := minus4 hV hL hwu hu0 hu1 Λ hc hA
    rw [show i + 1 - 1 = i by ring] at hp hd
    subst hp
    subst hd
    exact h ⟨hA.d_lt, hc.swap34⟩

/-- **The two 3-cells of a gap without 4-cell are different.** -/
theorem pm_ne {i : ℤ} {ξ ξ' : R3} {d d' : ℝ} (hξ : IsApex V u0 u1 (Λ.v i) ξ)
    (hP : Arc V u0 u1 F (Λ.v i) ξ (Λ.θ i) d) (hM : Arc V u0 u1 F ξ' (Λ.v (i + 1)) (Λ.θ (i + 1) - d') d') :
    tetra u0 u1 (Λ.v i) ξ ≠ tetra u0 u1 ξ' (Λ.v (i + 1)) := by
  intro heq
  have hmem : Λ.v (i + 1) ∈ V ∩ tetra u0 u1 (Λ.v i) ξ :=
    ⟨(Λ.leaf _).1, by rw [heq]; exact mem_tetra_d _ _ _ _⟩
  rw [verts_tetra3 hV hξ] at hmem
  obtain ⟨h01, h0w, h1w⟩ := leafPt_ne (Λ.leaf (i + 1))
  have hvv : Λ.v i = Λ.v (i + 1) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h
    · exact absurd h.symm h0w
    · exact absurd h.symm h1w
    · exact h.symm
  obtain ⟨m, hm⟩ := Λ.eq_of_v_eq hvv
  have hn1 : (Λ.n : ℤ) = 1 := by
    have : (Λ.n : ℤ) * m = 1 := by linarith
    exact Int.eq_one_of_mul_eq_one_right (by positivity) this
  have hθ : Λ.θ (i + 1) = Λ.θ i + 2 * π := by
    have := Λ.per_θ i
    rw [hn1] at this
    exact this
  have hd0 := hP.d_pos
  have hdπ := hP.d_lt
  have hd0' := hM.d_pos
  have hdπ' := hM.d_lt
  obtain ⟨k, hk1, hk2⟩ := Arc.angle_mem hL hwu hP hM heq (t := Λ.θ i + d / 2) (by linarith) (by linarith)
  rw [hθ] at hk1 hk2
  have hpi := Real.pi_pos
  rcases le_or_gt k 0 with hk | hk
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    nlinarith
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
    nlinarith

/-- **The angles of the two 3-cells of a gap add up to at most the gap.** -/
theorem pm_le {i : ℤ} {ξ ξ' : R3} {d d' : ℝ} (hP : Arc V u0 u1 F (Λ.v i) ξ (Λ.θ i) d)
    (hM : Arc V u0 u1 F ξ' (Λ.v (i + 1)) (Λ.θ (i + 1) - d') d')
    (hne : tetra u0 u1 (Λ.v i) ξ ≠ tetra u0 u1 ξ' (Λ.v (i + 1))) : d + d' ≤ Λ.θ (i + 1) - Λ.θ i := by
  by_contra h
  push Not at h
  have a1 := arc_le_next hV hL hwu hu0 hu1 Λ hP
  have a2 := arc_ge_prev hV hL hwu hu0 hu1 Λ hM
  rw [show i + 1 - 1 = i by ring] at a2
  have hd0 := hP.d_pos
  have hd0' := hM.d_pos
  apply hne
  exact Arc.eq_of_meet hV hL hwu hP hM (t := (Λ.θ (i + 1) - d' + (Λ.θ i + d)) / 2) (k := 0)
    (by linarith) (by linarith) (by simp only [Int.cast_zero, mul_zero, add_zero]; linarith)
    (by simp only [Int.cast_zero, mul_zero, add_zero]; linarith)

omit hV hL hwu hu0 hu1 in
/-- The cell `X` lies in the gap `i`. -/
def InW (X : Set R3) (i : ℤ) : Prop :=
  ∃ p q β d, X = tetra u0 u1 p q ∧ Arc V u0 u1 F p q β d ∧ Λ.θ i ≤ β ∧ β + d ≤ Λ.θ (i + 1)

omit hV hu0 hu1 in
/-- **A cell lies in only one gap (modulo `n`).** -/
theorem inW_unique {X : Set R3} {i i' : ℤ} (h : InW Λ X i) (h' : InW Λ X i') : ∃ m : ℤ, i' = i + Λ.n * m := by
  obtain ⟨p, q, β, d, rfl, hA, h1, h2⟩ := h
  obtain ⟨p', q', β', d', heq, hB, h1', h2'⟩ := h'
  have hd0 := hA.d_pos
  obtain ⟨k, hk1, hk2⟩ := Arc.angle_mem hL hwu hA hB heq (t := β + d / 2) (by linarith) (by linarith)
  have e1 : Λ.θ (i' + Λ.n * (-k)) = Λ.θ i' - 2 * π * k := by rw [Λ.θ_add_mul]; push_cast; ring
  have e2 : Λ.θ (i' + Λ.n * (-k) + 1) = Λ.θ (i' + 1) - 2 * π * k := by
    rw [show i' + Λ.n * (-k) + 1 = (i' + 1) + Λ.n * (-k) by ring, Λ.θ_add_mul]
    push_cast
    ring
  have c1 : Λ.θ (i' + Λ.n * (-k)) < Λ.θ (i + 1) := by rw [e1]; linarith
  have c2 : Λ.θ i < Λ.θ (i' + Λ.n * (-k) + 1) := by rw [e2]; linarith
  have a := Λ.mono.lt_iff_lt.mp c1
  have b := Λ.mono.lt_iff_lt.mp c2
  have key : ∀ N : ℤ, N < i + 1 → i < N + 1 → N = i := fun N h1 h2 => by omega
  have := key _ a b
  exact ⟨k, by linarith⟩

omit hV hL hwu hu0 hu1 in
theorem inW_shift {X : Set R3} {i : ℤ} (h : InW Λ X i) (m : ℤ) : InW Λ X (i + Λ.n * m) := by
  obtain ⟨p, q, β, d, rfl, hA, h1, h2⟩ := h
  refine ⟨p, q, β + 2 * π * m, d, rfl, hA.shift m, ?_, ?_⟩
  · rw [Λ.θ_add_mul]
    linarith
  · rw [show i + Λ.n * m + 1 = (i + 1) + Λ.n * m by ring, Λ.θ_add_mul]
    linarith

/-- **Every 3- or 4-cell through the edge lies in a gap.** -/
theorem inW_of_tet {w p : R3} (hc : IsApex V u0 u1 w p ∨ IsSmall4 V u0 u1 w p) :
    ∃ i, InW Λ (tetra u0 u1 w p) i := by
  have hw : IsLeafPt V u0 u1 w := by
    rcases hc with h | h
    · exact leafPt_of_apex h
    · exact leafPt_of_small4 h
  have hc' := hw.2.1
  rw [hwu] at hc'
  have hr := frame_r_pos F hc'
  obtain ⟨j, hj, -⟩ := Λ.all w _ _ _ hw hr (frame_rep F (w - u0))
  have hw' : w - u0 = F.r (w - u0) • F.nu (Λ.θ j) + F.z (w - u0) • F.e := by
    rw [hj]
    exact frame_rep F _
  rcases arc_of_tet hL hwu hr hw' hc with ⟨-, d, hA⟩ | ⟨-, d, hA⟩
  · exact ⟨j, w, p, Λ.θ j, d, rfl, hA, le_rfl, arc_le_next hV hL hwu hu0 hu1 Λ hA⟩
  · refine ⟨j - 1, p, w, Λ.θ j - d, d, tetra_swap34 _ _ _ _, hA, arc_ge_prev hV hL hwu hu0 hu1 Λ hA, ?_⟩
    simp only [sub_add_cancel, le_refl]

/-- **The cell in a gap with a 4-cell is that 4-cell.** -/
theorem inW_eq4 {X : Set R3} {i : ℤ} (h4 : Is4 Λ i) (h : InW Λ X i) :
    X = tetra u0 u1 (Λ.v i) (Λ.v (i + 1)) := by
  obtain ⟨p, q, β, d, rfl, hA, h1, h2⟩ := h
  have hd0 := hA.d_pos
  exact Arc.eq_of_meet hV hL hwu hA (arc4 Λ h4) (t := β + d / 2) (k := 0) (by linarith) (by linarith)
    (by simp only [Int.cast_zero, mul_zero, add_zero]; linarith)
    (by simp only [Int.cast_zero, mul_zero, add_zero]; linarith)

/-- **The cells in a gap without 4-cell are its two 3-cells.** -/
theorem inW_eq23 {X : Set R3} {i : ℤ} {ξ ξ' : R3} {d d' : ℝ} (hP : Arc V u0 u1 F (Λ.v i) ξ (Λ.θ i) d)
    (hM : Arc V u0 u1 F ξ' (Λ.v (i + 1)) (Λ.θ (i + 1) - d') d') (h : InW Λ X i) :
    X = tetra u0 u1 (Λ.v i) ξ ∨ X = tetra u0 u1 ξ' (Λ.v (i + 1)) := by
  obtain ⟨p, q, β, e, rfl, hA, h1, h2⟩ := h
  have he0 := hA.d_pos
  have hd0 := hP.d_pos
  have hd0' := hM.d_pos
  have hcase : IsLeafPt V u0 u1 p ∨ IsLeafPt V u0 u1 q := by
    rcases hA.cell with hc | hc | hc
    · exact Or.inl (leafPt_of_apex hc)
    · exact Or.inr (leafPt_of_apex hc)
    · exact Or.inl (leafPt_of_small4 hc)
  rcases hcase with hp | hq
  · left
    obtain ⟨r, z, hr, hpr⟩ := hA.rp
    obtain ⟨j, hj, -⟩ := Λ.all p r z β hp hr hpr
    have a : Λ.θ i ≤ Λ.θ j := by rw [hj]; exact h1
    have b : Λ.θ j < Λ.θ (i + 1) := by rw [hj]; linarith
    have a' := Λ.mono.le_iff_le.mp a
    have b' := Λ.mono.lt_iff_lt.mp b
    have hji : j = i := by omega
    subst hji
    have hm1 := min_le_left e d
    have hm2 := min_le_right e d
    have hm0 := lt_min he0 hd0
    exact Arc.eq_of_meet hV hL hwu hA hP (t := β + min e d / 2) (k := 0) (by linarith) (by linarith)
      (by simp only [Int.cast_zero, mul_zero, add_zero]; linarith)
      (by simp only [Int.cast_zero, mul_zero, add_zero]; linarith)
  · right
    obtain ⟨r, z, hr, hqr⟩ := hA.rq
    obtain ⟨j, hj, -⟩ := Λ.all q r z (β + e) hq hr hqr
    have a : Λ.θ i < Λ.θ j := by rw [hj]; linarith
    have b : Λ.θ j ≤ Λ.θ (i + 1) := by rw [hj]; exact h2
    have a' := Λ.mono.lt_iff_lt.mp a
    have b' := Λ.mono.le_iff_le.mp b
    have hji : j = i + 1 := by omega
    subst hji
    have hm1 := min_le_left e d'
    have hm2 := min_le_right e d'
    have hm0 := lt_min he0 hd0'
    exact Arc.eq_of_meet hV hL hwu hA hM (t := β + e - min e d' / 2) (k := 0) (by linarith) (by linarith)
      (by simp only [Int.cast_zero, mul_zero, add_zero]; linarith)
      (by simp only [Int.cast_zero, mul_zero, add_zero]; linarith)

end

end Kepler.Marchal
