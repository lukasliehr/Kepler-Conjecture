import Kepler.Analytic.Annulus.Basic

/-!
# Section 6 of the text: admissible graphs and their rotation systems

A geometric graph `G` has finitely many nodes (nonzero vectors; a node stands for its ray) and edges (pairs of
nodes; an edge stands for the cone `cone2 a b` spanned by its end points). It is *admissible* (`GGraph.Adm`) if

* distinct nodes span distinct rays, and the end points of an edge are independent;
* no node lies in the cone of an edge other than at its end points;
* the cones of two edges meet only in the cone of their common end points;
* every node is *surrounded*: it lies on an edge, and consecutive edges at it (counterclockwise about it) make an
  angle less than `π`.

`nxt G a b` is the neighbour of `a` that follows `b` counterclockwise about `a`, `prv G a c` the one that `c`
follows. `angle_sum`: the angles between consecutive edges at a node add up to `2π`. `exists_nbr_det_pos`: a
surrounded node has a neighbour strictly on each side of every plane through it.
-/

namespace Kepler

open Set Classical
open scoped Real RealInnerProductSpace

/-! ## Azimuths about a fixed axis -/

theorem inner_perpUnit_self {v u : R3} (h : Indep2 v u) : ⟪perpUnit v u, u⟫ = ‖perpTo v u‖ := by
  have hv := h.ne_zero
  have hnp : 0 < ‖perpTo v u‖ := norm_pos_iff.mpr (perpTo_ne_zero h)
  have e : perpTo v u = u - (⟪v, u⟫ / ‖v‖ ^ 2) • v := rfl
  have h0 : ⟪v, perpTo v u⟫ = 0 := inner_perpTo_self v u hv
  have h1 : ⟪perpTo v u, u⟫ = ‖perpTo v u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    calc ⟪perpTo v u, u⟫ = ⟪perpTo v u, perpTo v u + (⟪v, u⟫ / ‖v‖ ^ 2) • v⟫ := by rw [e, sub_add_cancel]
      _ = ⟪perpTo v u, perpTo v u⟫ := by
          rw [inner_add_right, inner_smul_right, real_inner_comm v (perpTo v u), h0, mul_zero, add_zero]
  rw [perpUnit, inner_smul_left, h1]
  simp only [conj_trivial]
  field_simp

theorem parg_pos_real {r : ℝ} (hr : 0 < r) : parg (r, 0) = 0 := by
  have := parg_polar hr (θ := 0) ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  simpa using this

theorem azim_self {v u : R3} (h : Indep2 v u) : azim v u u = 0 := by
  have hv := h.ne_zero
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnp : 0 < ‖perpTo v u‖ := norm_pos_iff.mpr (perpTo_ne_zero h)
  have hq : ⟪cross (‖v‖⁻¹ • v) (perpUnit v u), u⟫ = 0 := by
    have := det3_eq_frame v u u h
    rw [det3_self23] at this
    rcases mul_eq_zero.mp this.symm with h1 | h1
    · exact absurd h1 (mul_pos hnv hnp).ne'
    · exact h1
  rw [azim_of_indep h, azimFrame_coords, inner_perpUnit_self h, hq, parg_pos_real hnp, to2pi,
    if_pos le_rfl]

/-- The azimuths from `u` to `w` and from `w` to `u` add up to `2π` (unless `w` has the direction of `u`). -/
theorem azim_swap {v u w : R3} (hu : Indep2 v u) (hw : Indep2 v w) (h : azim v u w ≠ 0) :
    azim v u w + azim v w u = 2 * π := by
  have h1 := (azim_mem v u w).1
  have h2 := (azim_mem v w u).1
  rcases azim_add hu hw hu with h3 | h3
  · rw [azim_self hu] at h3
    exact absurd (by linarith : azim v u w = 0) h
  · rw [azim_self hu] at h3
    linarith

theorem solve_b {a b c : R3} {α β : ℝ} (hβ : β ≠ 0) (hc : c = α • a + β • b) :
    b = (-α / β) • a + (1 / β) • c := by
  rw [hc, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
  have h1 : -α / β + 1 / β * α = 0 := by ring
  rw [h1, one_div_mul_cancel hβ, zero_smul, zero_add, one_smul]

/-- Azimuth `0`: `w` lies in the open half-plane of `u` bounded by the line of `v`. -/
theorem eq_of_azim_zero {v u w : R3} (hu : Indep2 v u) (hw : Indep2 v w) (h0 : azim v u w = 0) :
    ∃ α β : ℝ, 0 < β ∧ w = α • v + β • u := by
  rw [azim_of_indep hu, azimFrame_coords] at h0
  set st : ℝ × ℝ := (⟪perpUnit v u, w⟫, ⟪cross (‖v‖⁻¹ • v) (perpUnit v u), w⟫) with hst
  have hθ0 : parg st = 0 := by
    unfold to2pi at h0
    split_ifs at h0 with h
    · exact h0
    · have := (parg_mem st).1
      linarith [Real.pi_pos]
  obtain ⟨h1, h2⟩ := polar_form st
  rw [hθ0, Real.cos_zero, mul_one] at h1
  rw [hθ0, Real.sin_zero, mul_zero] at h2
  have hc := perpTo_eq_frame v u w hu
  rw [show ⟪perpUnit v u, w⟫ = st.1 from rfl, show ⟪cross (‖v‖⁻¹ • v) (perpUnit v u), w⟫ = st.2 from rfl,
    h1, h2, zero_smul, add_zero] at hc
  have hpr : 0 < pr st := by
    rcases (Real.sqrt_nonneg (st.1 ^ 2 + st.2 ^ 2)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h' : pr st = 0 := h.symm
      rw [h', zero_smul] at hc
      exact perpTo_ne_zero hw hc
  have hnp : 0 < ‖perpTo v u‖ := norm_pos_iff.mpr (perpTo_ne_zero hu)
  refine ⟨⟪v, w⟫ / ‖v‖ ^ 2 - pr st / ‖perpTo v u‖ * (⟪v, u⟫ / ‖v‖ ^ 2), pr st / ‖perpTo v u‖,
    div_pos hpr hnp, ?_⟩
  calc w = perpTo v w + (⟪v, w⟫ / ‖v‖ ^ 2) • v := by rw [perpTo]; abel
    _ = pr st • (‖perpTo v u‖⁻¹ • (u - (⟪v, u⟫ / ‖v‖ ^ 2) • v)) + (⟪v, w⟫ / ‖v‖ ^ 2) • v := by
        rw [hc, perpUnit]; rfl
    _ = _ := by
        rw [div_eq_mul_inv (pr st)]
        module

/-- The sector at `v` from `u` to `w` (of angle `< π`) in terms of determinants. -/
theorem sector_iff {v u w x : R3} (hu : Indep2 v u) (hw : Indep2 v w) (hx : Indep2 v x)
    (hD : 0 < det3 v u w) :
    (0 < azim v u x ∧ azim v u x < azim v u w) ↔ (0 < det3 v u x ∧ 0 < det3 v x w) := by
  obtain ⟨hw1, hw2⟩ := (azim_pos_lt_pi_iff hu w).2 hD
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(azim_pos_lt_pi_iff hu x).1 ⟨h1, by linarith⟩, (azim_pos_lt_pi_iff hx w).1 ?_⟩
    rcases azim_add hu hx hw with h3 | h3
    · constructor <;> linarith
    · have := (azim_mem v x w).2
      linarith
  · rintro ⟨h1, h2⟩
    obtain ⟨k1, k1'⟩ := (azim_pos_lt_pi_iff hu x).2 h1
    obtain ⟨k2, k2'⟩ := (azim_pos_lt_pi_iff hx w).2 h2
    refine ⟨k1, ?_⟩
    rcases azim_add hu hx hw with h3 | h3
    · linarith
    · linarith

/-! ## Geometric graphs -/

/-- A geometric graph. -/
structure GGraph where
  N : Finset R3
  E : R3 → R3 → Prop

namespace GGraph

variable (G : GGraph)

/-- The neighbours of `a`. -/
noncomputable def nbrs (a : R3) : Finset R3 := G.N.filter (fun b => G.E a b)

theorem mem_nbrs {a b : R3} : b ∈ G.nbrs a ↔ b ∈ G.N ∧ G.E a b := by
  simp [nbrs]

/-- The open cone of two vectors. -/
def ocone2 (v w : R3) : Set R3 := {x | ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ x = s • v + t • w}

/-- The ray of a node. -/
def ray (a : R3) : Set R3 := {x | ∃ r : ℝ, 0 ≤ r ∧ x = r • a}

/-- **Admissible graphs**, without surroundedness. -/
structure Pre : Prop where
  ne_zero : ∀ a ∈ G.N, a ≠ 0
  ray_ne : ∀ a ∈ G.N, ∀ b ∈ G.N, a ≠ b → ∀ c : ℝ, 0 < c → b ≠ c • a
  symm : ∀ a b, G.E a b → G.E b a
  edge_mem : ∀ a b, G.E a b → a ∈ G.N ∧ b ∈ G.N ∧ a ≠ b
  edge_indep : ∀ a b, G.E a b → Indep2 a b
  node_off_edge : ∀ a b c, G.E a b → c ∈ G.N → c ≠ a → c ≠ b → c ∉ cone2 a b
  edges_disjoint : ∀ a b a' b', G.E a b → G.E a' b' → a ≠ a' → a ≠ b' → b ≠ a' → b ≠ b' →
    cone2 a b ∩ cone2 a' b' = {0}
  edges_common : ∀ a b b', G.E a b → G.E a b' → b ≠ b' → cone2 a b ∩ cone2 a b' ⊆ ray a

/-- **Admissible graphs**: every node is surrounded. -/
structure Adm : Prop where
  pre : G.Pre
  surr : ∀ a ∈ G.N, (∃ b, G.E a b) ∧ ∀ b, G.E a b → ∃ c, G.E a c ∧ c ≠ b ∧ azim a b c < π

variable {G}

/-! ## Directions of the edges at a node -/

/-- Two edges at `a` leave `a` in different directions. -/
theorem azim_ne_zero (hG : G.Pre) {a b c : R3} (hab : G.E a b) (hac : G.E a c) (hbc : b ≠ c) :
    azim a b c ≠ 0 := by
  intro h0
  obtain ⟨α, β, hβ, hc⟩ := eq_of_azim_zero (hG.edge_indep a b hab) (hG.edge_indep a c hac) h0
  have hcN := (hG.edge_mem a c hac).2.1
  have hca := (hG.edge_mem a c hac).2.2.symm
  have hbN := (hG.edge_mem a b hab).2.1
  have hba := (hG.edge_mem a b hab).2.2.symm
  by_cases hα : 0 ≤ α
  · exact hG.node_off_edge a b c hab hcN hca (Ne.symm hbc) ⟨α, β, hα, hβ.le, hc⟩
  · push Not at hα
    apply hG.node_off_edge a c b hac hbN hba hbc
    exact ⟨-α / β, 1 / β, div_nonneg (by linarith) hβ.le, (one_div_pos.mpr hβ).le, solve_b hβ.ne' hc⟩

/-- The azimuth from a fixed edge separates the edges at a node. -/
theorem azim_inj (hG : G.Pre) {a b c c' : R3} (hab : G.E a b) (hac : G.E a c) (hac' : G.E a c')
    (h : azim a b c = azim a b c') : c = c' := by
  by_contra hne
  have hi := hG.edge_indep
  rcases azim_add (hi a b hab) (hi a c hac) (hi a c' hac') with h1 | h1
  · exact azim_ne_zero hG hac hac' hne (by linarith)
  · have := (azim_mem a c c').2
    linarith

/-! ## The rotation system -/

variable (G)

/-- The neighbour of `a` that follows `b` counterclockwise about `a`. -/
noncomputable def nxt (a b : R3) : R3 :=
  if h : ((G.nbrs a).erase b).Nonempty then
    Classical.choose (Finset.exists_min_image ((G.nbrs a).erase b) (azim a b) h)
  else b

/-- The neighbour of `a` that `c` follows. -/
noncomputable def prv (a c : R3) : R3 :=
  if h : ((G.nbrs a).erase c).Nonempty then
    Classical.choose (Finset.exists_max_image ((G.nbrs a).erase c) (azim a c) h)
  else c

variable {G}

theorem erase_nonempty (hG : G.Adm) {a b : R3} (hab : G.E a b) : ((G.nbrs a).erase b).Nonempty := by
  obtain ⟨c, hc, hcb, _⟩ := (hG.surr a (hG.pre.edge_mem a b hab).1).2 b hab
  exact ⟨c, Finset.mem_erase.mpr ⟨hcb, G.mem_nbrs.mpr ⟨(hG.pre.edge_mem a c hc).2.1, hc⟩⟩⟩

theorem mem_erase_nbrs (hG : G.Pre) {a b x : R3} (hx : G.E a x) (hxb : x ≠ b) : x ∈ (G.nbrs a).erase b :=
  Finset.mem_erase.mpr ⟨hxb, G.mem_nbrs.mpr ⟨(hG.edge_mem a x hx).2.1, hx⟩⟩

theorem nxt_spec (hG : G.Adm) {a b : R3} (hab : G.E a b) :
    G.E a (G.nxt a b) ∧ G.nxt a b ≠ b ∧ ∀ x, G.E a x → x ≠ b → azim a b (G.nxt a b) ≤ azim a b x := by
  have hne := erase_nonempty hG hab
  obtain ⟨hm, hmin⟩ := Classical.choose_spec (Finset.exists_min_image ((G.nbrs a).erase b) (azim a b) hne)
  have hdef : G.nxt a b =
      Classical.choose (Finset.exists_min_image ((G.nbrs a).erase b) (azim a b) hne) := by
    rw [nxt, dif_pos hne]
  rw [hdef]
  rw [Finset.mem_erase, G.mem_nbrs] at hm
  exact ⟨hm.2.2, hm.1, fun x hx hxb => hmin x (mem_erase_nbrs hG.pre hx hxb)⟩

theorem prv_spec (hG : G.Adm) {a c : R3} (hac : G.E a c) :
    G.E a (G.prv a c) ∧ G.prv a c ≠ c ∧ ∀ x, G.E a x → x ≠ c → azim a c x ≤ azim a c (G.prv a c) := by
  have hne := erase_nonempty hG hac
  obtain ⟨hm, hmax⟩ := Classical.choose_spec (Finset.exists_max_image ((G.nbrs a).erase c) (azim a c) hne)
  have hdef : G.prv a c =
      Classical.choose (Finset.exists_max_image ((G.nbrs a).erase c) (azim a c) hne) := by
    rw [prv, dif_pos hne]
  rw [hdef]
  rw [Finset.mem_erase, G.mem_nbrs] at hm
  exact ⟨hm.2.2, hm.1, fun x hx hxc => hmax x (mem_erase_nbrs hG.pre hx hxc)⟩

theorem nxt_unique (hG : G.Adm) {a b c : R3} (hab : G.E a b) (hac : G.E a c) (hcb : c ≠ b)
    (hmin : ∀ x, G.E a x → x ≠ b → azim a b c ≤ azim a b x) : G.nxt a b = c := by
  obtain ⟨h1, h2, h3⟩ := nxt_spec hG hab
  exact azim_inj hG.pre hab h1 hac (le_antisymm (h3 c hac hcb) (hmin _ h1 h2))

theorem prv_unique (hG : G.Adm) {a b c : R3} (hac : G.E a c) (hab : G.E a b) (hbc : b ≠ c)
    (hmax : ∀ x, G.E a x → x ≠ c → azim a c x ≤ azim a c b) : G.prv a c = b := by
  obtain ⟨h1, h2, h3⟩ := prv_spec hG hac
  exact azim_inj hG.pre hac h1 hab (le_antisymm (hmax _ h1 h2) (h3 b hab hbc))

/-- The angle from an edge to the next one lies in `(0, π)`. -/
theorem azim_nxt (hG : G.Adm) {a b : R3} (hab : G.E a b) :
    0 < azim a b (G.nxt a b) ∧ azim a b (G.nxt a b) < π := by
  obtain ⟨h1, h2, h3⟩ := nxt_spec hG hab
  refine ⟨lt_of_le_of_ne (azim_mem _ _ _).1 (azim_ne_zero hG.pre hab h1 h2.symm).symm, ?_⟩
  obtain ⟨c, hc, hcb, hcπ⟩ := (hG.surr a (hG.pre.edge_mem a b hab).1).2 b hab
  exact lt_of_le_of_lt (h3 c hc hcb) hcπ

theorem det_nxt_pos (hG : G.Adm) {a b : R3} (hab : G.E a b) : 0 < det3 a b (G.nxt a b) :=
  (azim_pos_lt_pi_iff (hG.pre.edge_indep a b hab) _).1 (azim_nxt hG hab)

theorem nxt_prv (hG : G.Adm) {a c : R3} (hac : G.E a c) : G.nxt a (G.prv a c) = c := by
  obtain ⟨hb, hbc, hmax⟩ := prv_spec hG hac
  set b := G.prv a c
  have hi := hG.pre.edge_indep
  have hcb0 : azim a c b ≠ 0 := azim_ne_zero hG.pre hac hb hbc.symm
  have hsw := azim_swap (hi a c hac) (hi a b hb) hcb0
  refine nxt_unique hG hb hac hbc.symm fun x hx hxb => ?_
  by_cases hxc : x = c
  · rw [hxc]
  have hlt : azim a c x < azim a c b :=
    lt_of_le_of_ne (hmax x hx hxc) fun h => hxb (azim_inj hG.pre hac hx hb h)
  have h0 := (azim_mem a c x).1
  have h0' := (azim_mem a b x).1
  rcases azim_add (hi a c hac) (hi a b hb) (hi a x hx) with h1 | h1
  · linarith
  · linarith

theorem prv_nxt (hG : G.Adm) {a b : R3} (hab : G.E a b) : G.prv a (G.nxt a b) = b := by
  obtain ⟨hc, hcb, hmin⟩ := nxt_spec hG hab
  set c := G.nxt a b
  have hi := hG.pre.edge_indep
  have hbc0 : azim a b c ≠ 0 := azim_ne_zero hG.pre hab hc hcb.symm
  have hsw := azim_swap (hi a b hab) (hi a c hc) hbc0
  refine prv_unique hG hc hab hcb.symm fun x hx hxc => ?_
  by_cases hxb : x = b
  · rw [hxb]
  have hlt : azim a b c < azim a b x :=
    lt_of_le_of_ne (hmin x hx hxb) fun h => hxc (azim_inj hG.pre hab hc hx h).symm
  have h1' := (azim_mem a b x).2
  rcases azim_add (hi a b hab) (hi a c hc) (hi a x hx) with h1 | h1
  · linarith
  · have := (azim_mem a c x).2
    linarith

theorem prv_mem (hG : G.Adm) {a c : R3} (hac : G.E a c) : G.E a (G.prv a c) := (prv_spec hG hac).1

theorem nxt_mem (hG : G.Adm) {a b : R3} (hab : G.E a b) : G.E a (G.nxt a b) := (nxt_spec hG hab).1

/-- No edge at `a` lies strictly between `b` and the next edge. -/
theorem no_edge_between (hG : G.Adm) {a b x : R3} (hab : G.E a b) (hx : G.E a x) :
    ¬ (0 < det3 a b x ∧ 0 < det3 a x (G.nxt a b)) := by
  intro h
  have hi := hG.pre.edge_indep
  have hs := (sector_iff (hi a b hab) (hi a _ (nxt_mem hG hab)) (hi a x hx) (det_nxt_pos hG hab)).2 h
  have hxb : x ≠ b := by
    rintro rfl
    rw [azim_self (hi a x hab)] at hs
    exact lt_irrefl _ hs.1
  exact absurd ((nxt_spec hG hab).2.2 x hx hxb) (not_le.mpr hs.2)

/-! ## The angle sum at a node -/

/-- **The angles at a node add up to `2π`.** -/
theorem angle_sum (hG : G.Adm) {a : R3} (ha : a ∈ G.N) :
    ∑ b ∈ G.nbrs a, azim a b (G.nxt a b) = 2 * π := by
  obtain ⟨b0, hb0⟩ := (hG.surr a ha).1
  have hi := hG.pre.edge_indep
  have hE : ∀ b ∈ G.nbrs a, G.E a b := fun b hb => (G.mem_nbrs.mp hb).2
  -- each angle is a difference of azimuths from `b0`, plus `2π` at the wrap
  have step1 : ∀ b ∈ G.nbrs a, azim a b (G.nxt a b) =
      azim a b0 (G.nxt a b) - azim a b0 b +
        2 * π * (if azim a b0 (G.nxt a b) < azim a b0 b then 1 else 0) := by
    intro b hb
    have hab := hE b hb
    have hc := nxt_mem hG hab
    obtain ⟨k1, k2⟩ := azim_nxt hG hab
    have h0 := (azim_mem a b (G.nxt a b)).2
    rcases azim_add (hi a b0 hb0) (hi a b hab) (hi a _ hc) with h1 | h1
    · split_ifs with h
      · linarith
      · linarith
    · split_ifs with h
      · linarith
      · push Not at h
        linarith
  have step2 : ∑ b ∈ G.nbrs a, azim a b0 (G.nxt a b) = ∑ b ∈ G.nbrs a, azim a b0 b := by
    refine Finset.sum_nbij' (G.nxt a) (G.prv a) ?_ ?_ ?_ ?_ ?_
    · intro b hb
      exact G.mem_nbrs.mpr ⟨(hG.pre.edge_mem a _ (nxt_mem hG (hE b hb))).2.1, nxt_mem hG (hE b hb)⟩
    · intro b hb
      exact G.mem_nbrs.mpr ⟨(hG.pre.edge_mem a _ (prv_mem hG (hE b hb))).2.1, prv_mem hG (hE b hb)⟩
    · intro b hb
      exact prv_nxt hG (hE b hb)
    · intro b hb
      exact nxt_prv hG (hE b hb)
    · intro b _
      rfl
  -- exactly one wrap: at the neighbour of largest azimuth
  have hne : (G.nbrs a).Nonempty := ⟨b0, G.mem_nbrs.mpr ⟨(hG.pre.edge_mem a b0 hb0).2.1, hb0⟩⟩
  obtain ⟨bm, hbm, hmax⟩ := Finset.exists_max_image (G.nbrs a) (azim a b0) hne
  have hθinj : ∀ x ∈ G.nbrs a, ∀ y ∈ G.nbrs a, azim a b0 x = azim a b0 y → x = y := fun x hx y hy h =>
    azim_inj hG.pre hb0 (hE x hx) (hE y hy) h
  have step3 : (G.nbrs a).filter (fun b => azim a b0 (G.nxt a b) < azim a b0 b) = {bm} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    have hcm := nxt_mem hG (hE bm hbm)
    have hcmN : G.nxt a bm ∈ G.nbrs a := G.mem_nbrs.mpr ⟨(hG.pre.edge_mem a _ hcm).2.1, hcm⟩
    refine ⟨Finset.mem_filter.mpr ⟨hbm, lt_of_le_of_ne (hmax _ hcmN) fun h =>
      (nxt_spec hG (hE bm hbm)).2.1 (hθinj _ hcmN _ hbm h)⟩, ?_⟩
    intro b hb
    rw [Finset.mem_filter] at hb
    obtain ⟨hbN, hlt⟩ := hb
    by_contra hbne
    have hgt : azim a b0 b < azim a b0 bm :=
      lt_of_le_of_ne (hmax b hbN) fun h => hbne (hθinj _ hbN _ hbm h)
    have hab := hE b hbN
    have e1 := step1 b hbN
    rw [if_pos hlt] at e1
    have hmin := (nxt_spec hG hab).2.2 bm (hE bm hbm) (Ne.symm hbne)
    have h0 := (azim_mem a b bm).2
    have hθ0 := (azim_mem a b0 (G.nxt a b)).1
    have hθm := (azim_mem a b0 bm).2
    rcases azim_add (hi a b0 hb0) (hi a b hab) (hi a bm (hE bm hbm)) with h1 | h1
    · linarith
    · linarith
  rw [Finset.sum_congr rfl step1, Finset.sum_add_distrib, Finset.sum_sub_distrib, step2, sub_self,
    zero_add, ← Finset.mul_sum, Finset.sum_boole, step3, Finset.card_singleton]
  simp

/-! ## Neighbours on both sides of a plane -/

/-- A surrounded node has a neighbour strictly on the positive side of every plane through it. -/
theorem exists_nbr_det_pos (hG : G.Adm) {a d : R3} (ha : a ∈ G.N) (hd : Indep2 a d) :
    ∃ y, G.E a y ∧ 0 < det3 a d y := by
  obtain ⟨b0, hb0⟩ := (hG.surr a ha).1
  have hi := hG.pre.edge_indep
  have hne : (G.nbrs a).Nonempty := ⟨b0, G.mem_nbrs.mpr ⟨(hG.pre.edge_mem a b0 hb0).2.1, hb0⟩⟩
  obtain ⟨ym, hym, hmax⟩ := Finset.exists_max_image (G.nbrs a) (azim a d) hne
  have hymE := (G.mem_nbrs.mp hym).2
  have hy' := nxt_mem hG hymE
  have hy'N : G.nxt a ym ∈ G.nbrs a := G.mem_nbrs.mpr ⟨(hG.pre.edge_mem a _ hy').2.1, hy'⟩
  obtain ⟨kg1, kg2⟩ := azim_nxt hG hymE
  have hle := hmax _ hy'N
  have h0 := (azim_mem a d (G.nxt a ym)).1
  have hm2 := (azim_mem a d ym).2
  rcases azim_add hd (hi a ym hymE) (hi a _ hy') with h1 | h1
  · linarith
  · -- the azimuth of `nxt ym` from `d` is `< π`
    by_cases hz : azim a d (G.nxt a ym) = 0
    · set y' := G.nxt a ym
      obtain ⟨k1, k2⟩ := azim_nxt hG hy'
      have h3 := (azim_mem a d (G.nxt a y')).1
      rcases azim_add hd (hi a y' hy') (hi a _ (nxt_mem hG hy')) with h2 | h2
      · refine ⟨G.nxt a y', nxt_mem hG hy', (azim_pos_lt_pi_iff hd _).1 ⟨?_, ?_⟩⟩ <;> linarith
      · linarith
    · refine ⟨G.nxt a ym, hy', (azim_pos_lt_pi_iff hd _).1 ⟨lt_of_le_of_ne h0 (Ne.symm hz), ?_⟩⟩
      linarith

end GGraph

end Kepler
