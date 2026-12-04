import Kepler.Analytic.Graph.Empty

/-!
# Facial walks and their fans (proof of Lemma `faces`, part (F))

A *dart* is an ordered pair `(u, v)` with `[u, v]` an edge. `step (u, v) = (v, w)`, where `u` follows `w`
counterclockwise at `v`, is injective on darts, so every dart lies on a cycle of `step`: its *facial walk*
`vtx d 0, vtx d 1, …` of length `per d ≥ 3` (`walk_of_dart`). The abstract properties of a facial walk are
collected in `Walk`.

`Walk.fan` is statement (F) of the text for the walk `x 0, x 1, …, x (k-1)`: the nodes are distinct, the azimuths
`φ j = azim(x 0, x 1, x j)` increase from `0` to the corner angle at `x 0` additively along the triangles
`T j = cone(x 0, x j, x (j+1))`, and `G` misses the interiors of the `T j` and the open diagonals
`(x 0, x j)`. The proof is the induction of the text; instead of adding the diagonals `[x 0, x j]` to the graph it
uses the form `ETHyp` of Lemma `empty-triangle`, in which the side `[v, w]` need only behave like an edge.
-/

namespace Kepler

open Set Classical GGraph
open scoped Real RealInnerProductSpace

/-! ## Cones and sectors -/

/-- `p` lies in the interior of the cone of `a, b, c` (when `det(a, b, c) > 0`). -/
def InT (a b c p : R3) : Prop := 0 < det3 p b c ∧ 0 < det3 a p c ∧ 0 < det3 a b p

theorem InT_cyc {a b c p : R3} : InT a b c p ↔ InT b c a p := by
  unfold InT
  rw [det3_cyc a p c, det3_cyc a b p, det3_cyc p b c]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h3, h1⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h3, h1, h2⟩

theorem ocone2_comm {a b p : R3} (h : p ∈ ocone2 a b) : p ∈ ocone2 b a := by
  obtain ⟨s, t, hs, ht, rfl⟩ := h
  exact ⟨t, s, ht, hs, add_comm _ _⟩

theorem ocone2_sub {a b p : R3} (h : p ∈ ocone2 a b) : p ∈ cone2 a b := by
  obtain ⟨s, t, hs, ht, rfl⟩ := h
  exact ⟨s, t, hs.le, ht.le, rfl⟩

theorem not_indep_smul {a : R3} (c : ℝ) : ¬ Indep2 a (c • a) := by
  intro h
  apply cross_ne_zero_of_indep h
  ext i
  fin_cases i <;> simp <;> ring

theorem ocone2_not_ray {a b p : R3} (hab : Indep2 a b) (hp : p ∈ ocone2 a b) : p ∉ ray a := by
  rintro ⟨r, _, hr⟩
  obtain ⟨s, t, hs, ht, rfl⟩ := hp
  have e : t • b = (r - s) • a := by rw [sub_smul, ← hr]; abel
  have : b = ((r - s) / t) • a := by
    calc b = t⁻¹ • (t • b) := (inv_smul_smul₀ ht.ne' b).symm
      _ = t⁻¹ • ((r - s) • a) := by rw [e]
      _ = ((r - s) / t) • a := by rw [smul_smul, div_eq_inv_mul]
  rw [this] at hab
  exact not_indep_smul _ hab

theorem ocone2_ne_zero {a b p : R3} (hab : Indep2 a b) (hp : p ∈ ocone2 a b) : p ≠ 0 := by
  rintro rfl
  exact ocone2_not_ray hab hp ⟨0, le_rfl, by simp⟩

/-- Coordinates of a point of the open cone of `b, c` with respect to `a, b, c`. -/
theorem ocone2_coords {a b c p : R3} (hp : p ∈ ocone2 b c) (hD : 0 < det3 a b c) :
    det3 p b c = 0 ∧ 0 < det3 a p c ∧ 0 < det3 a b p := by
  obtain ⟨s, t, hs, ht, rfl⟩ := hp
  refine ⟨?_, ?_, ?_⟩
  · rw [det3_lin1, det3_self12, det3_self13]; ring
  · rw [det3_lin2, det3_self23, mul_zero, add_zero]; exact mul_pos hs hD
  · rw [det3_lin3, det3_self23, mul_zero, zero_add]; exact mul_pos ht hD

/-- An edge at `o` that leaves `o` strictly inside the angle of `cone(o, a, b)` at `o` meets its interior. -/
theorem exists_int_of_sector {o a b y : R3} (hD : 0 < det3 o a b) (h1 : 0 < det3 o a y)
    (h2 : 0 < det3 o y b) : ∃ p ∈ cone2 o y, InT o a b p := by
  have hc0 : 0 ≤ |det3 y a b| / det3 o a b + 1 := add_nonneg (div_nonneg (abs_nonneg _) hD.le) zero_le_one
  refine ⟨(|det3 y a b| / det3 o a b + 1) • o + (1 : ℝ) • y,
    ⟨_, 1, hc0, zero_le_one, rfl⟩, ?_, ?_, ?_⟩
  · rw [det3_lin1]
    have : (|det3 y a b| / det3 o a b + 1) * det3 o a b = |det3 y a b| + det3 o a b := by
      rw [add_mul, div_mul_cancel₀ _ hD.ne', one_mul]
    rw [this]
    linarith [neg_abs_le (det3 y a b)]
  · rw [det3_lin2, det3_self12, mul_zero, zero_add, one_mul]; exact h2
  · rw [det3_lin3, det3_self13, mul_zero, zero_add, one_mul]; exact h1

theorem azim_le_pi {c r o : R3} (hr : Indep2 c r) (ho : Indep2 c o) (h : 0 ≤ det3 c r o) :
    azim c r o ≤ π := by
  by_contra hlt
  push Not at hlt
  have hne : azim c r o ≠ 0 := fun h0 => by rw [h0] at hlt; linarith [Real.pi_pos]
  have hsw := azim_swap hr ho hne
  have hm := azim_mem c r o
  have k := (azim_pos_lt_pi_iff ho r).1 ⟨by linarith [hm.2], by linarith⟩
  rw [det3_swap23] at k
  linarith

/-- A sector inside another one. -/
theorem sub_sector {c r s o : R3} (hr : Indep2 c r) (hs : Indep2 c s) (ho : Indep2 c o)
    (hrs : 0 < det3 c r s) (hos : 0 < det3 c o s) (hnot : ¬ (0 < det3 c o r ∧ 0 < det3 c r s))
    (hz : azim c r o ≠ 0) :
    0 < det3 c r o ∧
      ∀ y, Indep2 c y → 0 < det3 c r y → 0 < det3 c y o → 0 < det3 c r y ∧ 0 < det3 c y s := by
  have h1 : det3 c o r ≤ 0 := by
    by_contra h; push Not at h; exact hnot ⟨h, hrs⟩
  have h2 : 0 ≤ det3 c r o := by rw [det3_swap23] at h1; linarith
  have hle := azim_le_pi hr ho h2
  obtain ⟨k1, k2⟩ := (azim_pos_lt_pi_iff ho s).2 hos
  obtain ⟨m1, m2⟩ := (azim_pos_lt_pi_iff hr s).2 hrs
  have hpos : 0 < azim c r o := lt_of_le_of_ne (azim_mem c r o).1 (Ne.symm hz)
  have hlt : azim c r o < azim c r s := by
    rcases azim_add hr ho hs with e | e
    · linarith
    · linarith
  have hro : 0 < det3 c r o := (azim_pos_lt_pi_iff hr o).1 ⟨hpos, by linarith⟩
  refine ⟨hro, fun y hy h3 h4 => ?_⟩
  obtain ⟨n1, n2⟩ := (sector_iff hr ho hy hro).2 ⟨h3, h4⟩
  exact (sector_iff hr hs hy hrs).1 ⟨n1, by linarith⟩

namespace GGraph

variable {G : GGraph}

/-- An edge `[v, w]` behaves like an edge in the sense of `ETHyp`. -/
theorem edge_hyp (hG : G.Pre) {v w : R3} (hvw : G.E v w) :
    (∀ x ∈ G.N, x ∉ ocone2 v w) ∧
    (∀ a b, G.E a b → ¬ (a = v ∧ b = w) → ¬ (a = w ∧ b = v) → ∀ p ∈ cone2 a b, p ∉ ocone2 v w) := by
  have hi := hG.edge_indep v w hvw
  have hi' := hi.symm
  have hwv := hG.symm v w hvw
  constructor
  · intro x hx hxo
    by_cases hxv : x = v
    · rw [hxv] at hxo; exact ocone2_not_ray hi hxo ⟨1, zero_le_one, (one_smul _ _).symm⟩
    by_cases hxw : x = w
    · rw [hxw] at hxo
      exact ocone2_not_ray hi' (ocone2_comm hxo) ⟨1, zero_le_one, (one_smul _ _).symm⟩
    exact hG.node_off_edge v w x hvw hx hxv hxw (ocone2_sub hxo)
  · intro a b hab h1 h2 p hp hpo
    have hpo' := ocone2_comm hpo
    by_cases hav : a = v
    · rw [hav] at hab hp
      have hbw : b ≠ w := fun h => h1 ⟨hav, h⟩
      exact ocone2_not_ray hi hpo (hG.edges_common v b w hab hvw hbw ⟨hp, ocone2_sub hpo⟩)
    by_cases haw : a = w
    · rw [haw] at hab hp
      have hbv : b ≠ v := fun h => h2 ⟨haw, h⟩
      exact ocone2_not_ray hi' hpo' (hG.edges_common w b v hab hwv hbv ⟨hp, ocone2_sub hpo'⟩)
    by_cases hbv : b = v
    · rw [hbv] at hab hp
      exact ocone2_not_ray hi hpo
        (hG.edges_common v a w (hG.symm a v hab) hvw haw ⟨cone2_comm hp, ocone2_sub hpo⟩)
    by_cases hbw : b = w
    · rw [hbw] at hab hp
      exact ocone2_not_ray hi' hpo'
        (hG.edges_common w a v (hG.symm a w hab) hwv hav ⟨cone2_comm hp, ocone2_sub hpo'⟩)
    have := hG.edges_disjoint a b v w hab hvw hav haw hbv hbw
    have hmem : p ∈ cone2 a b ∩ cone2 v w := ⟨hp, ocone2_sub hpo⟩
    rw [this] at hmem
    exact ocone2_ne_zero hi hpo hmem

/-- If `o` leaves `c` in the direction of the edge `[c, r]`, then `r` lies on the open arc `(o, c)`. -/
theorem dir_zero (hG : G.Pre) {c r o : R3} (hcr : G.E c r) (hoN : o ∈ G.N) (hoc : o ≠ c) (hor : o ≠ r)
    (ho : Indep2 c o) (hz : azim c r o = 0) : r ∈ ocone2 o c := by
  obtain ⟨α, β, hβ, he⟩ := eq_of_azim_zero (hG.edge_indep c r hcr) ho hz
  by_cases hα : 0 ≤ α
  · exact absurd ⟨α, β, hα, hβ.le, he⟩ (hG.node_off_edge c r o hcr hoN hoc hor)
  · push Not at hα
    refine ⟨1 / β, -α / β, one_div_pos.mpr hβ, div_pos (by linarith) hβ, ?_⟩
    rw [solve_b hβ.ne' he]
    abel

variable (G)

/-- `G` misses a set: no edge meets it. -/
def Misses (S : Set R3) : Prop := ∀ a b, G.E a b → ∀ p ∈ cone2 a b, p ∉ S

variable {G}

theorem Misses.node (hG : G.Adm) {S : Set R3} (h : G.Misses S) {y : R3} (hy : y ∈ G.N) : y ∉ S := by
  obtain ⟨b, hb⟩ := (hG.surr y hy).1
  exact h y b hb y ⟨1, 0, zero_le_one, le_rfl, by simp⟩

/-! ## Darts and facial walks -/

variable (G)

/-- The step of a facial walk: from the dart `(u, v)` to `(v, w)`, where `u` follows `w` at `v`. -/
noncomputable def step (d : R3 × R3) : R3 × R3 := (d.2, G.prv d.2 d.1)

/-- The `n`-th node of the facial walk of the dart `d`. -/
noncomputable def vtx (d : R3 × R3) (n : ℕ) : R3 := (G.step^[n] d).1

/-- The length of the facial walk of `d`. -/
noncomputable def per (d : R3 × R3) : ℕ := Function.minimalPeriod G.step d

variable {G}

theorem iter_succ_fst (d : R3 × R3) (n : ℕ) : (G.step^[n + 1] d).1 = (G.step^[n] d).2 := by
  rw [Function.iterate_succ_apply']; rfl

theorem iter_eq (d : R3 × R3) (n : ℕ) : G.step^[n] d = (G.vtx d n, G.vtx d (n + 1)) :=
  Prod.ext rfl (iter_succ_fst d n).symm

theorem iter_dart (hG : G.Adm) {d : R3 × R3} (hd : G.E d.1 d.2) (n : ℕ) :
    G.E (G.step^[n] d).1 (G.step^[n] d).2 := by
  induction n with
  | zero => exact hd
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact prv_mem hG (hG.pre.symm _ _ ih)

theorem edge_vtx (hG : G.Adm) {d : R3 × R3} (hd : G.E d.1 d.2) (n : ℕ) :
    G.E (G.vtx d n) (G.vtx d (n + 1)) := by
  have := iter_dart hG hd n
  rw [iter_eq] at this
  exact this

theorem vtx_succ_succ (d : R3 × R3) (n : ℕ) :
    G.vtx d (n + 2) = G.prv (G.vtx d (n + 1)) (G.vtx d n) := by
  show (G.step^[n + 1 + 1] d).1 = _
  rw [iter_succ_fst, Function.iterate_succ_apply', iter_eq]
  rfl

theorem nxt_vtx (hG : G.Adm) {d : R3 × R3} (hd : G.E d.1 d.2) (n : ℕ) :
    G.nxt (G.vtx d (n + 1)) (G.vtx d (n + 2)) = G.vtx d n := by
  rw [vtx_succ_succ]
  exact nxt_prv hG (hG.pre.symm _ _ (edge_vtx hG hd n))

theorem step_inj (hG : G.Adm) {d d' : R3 × R3} (hd : G.E d.1 d.2) (hd' : G.E d'.1 d'.2)
    (h : G.step d = G.step d') : d = d' := by
  simp only [step, Prod.mk.injEq] at h
  obtain ⟨h2, h1⟩ := h
  have e1 : d.1 = G.nxt d.2 (G.prv d.2 d.1) := (nxt_prv hG (hG.pre.symm _ _ hd)).symm
  have e2 : d'.1 = G.nxt d'.2 (G.prv d'.2 d'.1) := (nxt_prv hG (hG.pre.symm _ _ hd')).symm
  refine Prod.ext ?_ h2
  calc d.1 = G.nxt d.2 (G.prv d.2 d.1) := e1
    _ = G.nxt d'.2 (G.prv d'.2 d'.1) := by rw [h1, h2]
    _ = d'.1 := e2.symm

theorem mem_periodicPts (hG : G.Adm) {d : R3 × R3} (hd : G.E d.1 d.2) :
    d ∈ Function.periodicPts G.step := by
  have hmem : ∀ n, G.step^[n] d ∈ G.N ×ˢ G.N := fun n => by
    have h := iter_dart hG hd n
    exact Finset.mem_product.mpr ⟨(hG.pre.edge_mem _ _ h).1, (hG.pre.edge_mem _ _ h).2.1⟩
  obtain ⟨i, -, j, -, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range ((G.N ×ˢ G.N).card + 1)) (t := G.N ×ˢ G.N) (by simp)
    (f := fun n => G.step^[n] d) (fun n _ => hmem n)
  have key : ∀ i m, G.step^[i] d = G.step^[i + m] d → G.step^[m] d = d := by
    intro i m
    induction i with
    | zero => intro h; simpa using h.symm
    | succ i ih =>
      intro h
      apply ih
      rw [Function.iterate_succ_apply', show i + 1 + m = (i + m) + 1 by omega,
        Function.iterate_succ_apply'] at h
      exact step_inj hG (iter_dart hG hd i) (iter_dart hG hd (i + m)) h
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact ⟨j - i, Nat.sub_pos_of_lt hlt,
      key i (j - i) (by rw [show i + (j - i) = j by omega]; exact heq)⟩
  · exact ⟨i - j, Nat.sub_pos_of_lt hlt,
      key j (i - j) (by rw [show j + (i - j) = i by omega]; exact heq.symm)⟩

theorem per_pos (hG : G.Adm) {d : R3 × R3} (hd : G.E d.1 d.2) : 0 < G.per d :=
  Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts hG hd)

theorem vtx_add_per (d : R3 × R3) (n : ℕ) : G.vtx d (n + G.per d) = G.vtx d n := by
  rw [vtx, vtx, Function.iterate_add_apply, per, Function.iterate_minimalPeriod]

theorem three_le_per (hG : G.Adm) {d : R3 × R3} (hd : G.E d.1 d.2) : 3 ≤ G.per d := by
  have hp := per_pos hG hd
  by_contra h
  push Not at h
  have h0 := vtx_add_per (G := G) d 0
  rcases (show G.per d = 1 ∨ G.per d = 2 by omega) with hk | hk
  · rw [hk] at h0
    exact (hG.pre.edge_mem _ _ (edge_vtx hG hd 0)).2.2 h0.symm
  · rw [hk, vtx_succ_succ] at h0
    exact (prv_spec hG (hG.pre.symm _ _ (edge_vtx hG hd 0))).2.1 h0

/-! ## Abstract facial walks -/

/-- A facial walk `x 0, x 1, …` of length `k`. -/
structure Walk (G : GGraph) (x : ℕ → R3) (k : ℕ) : Prop where
  edge : ∀ n, G.E (x n) (x (n + 1))
  nxt : ∀ n, G.nxt (x (n + 1)) (x (n + 2)) = x n
  per : ∀ n, x (n + k) = x n
  dart : ∀ i j, i < k → j < k → x i = x j → x (i + 1) = x (j + 1) → i = j
  three : 3 ≤ k

theorem walk_of_dart (hG : G.Adm) {d : R3 × R3} (hd : G.E d.1 d.2) : Walk G (G.vtx d) (G.per d) where
  edge := edge_vtx hG hd
  nxt := nxt_vtx hG hd
  per := vtx_add_per d
  dart := fun i j hi hj h1 h2 => by
    have : G.step^[i] d = G.step^[j] d := by rw [iter_eq, iter_eq, h1, h2]
    exact Function.iterate_injOn_Iio_minimalPeriod hi hj this
  three := three_le_per hG hd

theorem Walk.per_mul {x : ℕ → R3} {k : ℕ} (hw : Walk G x k) (n q : ℕ) : x (n + k * q) = x n := by
  induction q with
  | zero => simp
  | succ q ih => rw [show n + k * (q + 1) = (n + k * q) + k by ring, hw.per, ih]

theorem Walk.mod {x : ℕ → R3} {k : ℕ} (hw : Walk G x k) (n : ℕ) : x n = x (n % k) := by
  conv_lhs => rw [← Nat.mod_add_div n k]
  exact hw.per_mul _ _

theorem Walk.mod_succ {x : ℕ → R3} {k : ℕ} (hw : Walk G x k) (n : ℕ) : x (n % k + 1) = x (n + 1) := by
  rw [hw.mod (n % k + 1), hw.mod (n + 1), Nat.add_mod (n % k), Nat.mod_mod, ← Nat.add_mod]

/-- A facial walk started at another of its darts. -/
theorem Walk.shift {x : ℕ → R3} {k : ℕ} (hw : Walk G x k) (m : ℕ) : Walk G (fun n => x (n + m)) k where
  edge n := by
    have := hw.edge (n + m)
    rwa [show n + m + 1 = n + 1 + m by ring] at this
  nxt n := by
    have := hw.nxt (n + m)
    rwa [show n + m + 1 = n + 1 + m by ring, show n + m + 2 = n + 2 + m by ring] at this
  per n := by
    have := hw.per (n + m)
    show x (n + k + m) = x (n + m)
    rwa [show n + m + k = n + k + m by ring] at this
  dart i j hi hj h1 h2 := by
    have hk : 0 < k := by have := hw.three; omega
    have e1 : x ((i + m) % k) = x ((j + m) % k) := by rw [← hw.mod, ← hw.mod]; exact h1
    have e2 : x ((i + m) % k + 1) = x ((j + m) % k + 1) := by
      rw [hw.mod_succ, hw.mod_succ]
      have h2' : x (i + 1 + m) = x (j + 1 + m) := h2
      rwa [show i + 1 + m = i + m + 1 by ring, show j + 1 + m = j + m + 1 by ring] at h2'
    have := hw.dart _ _ (Nat.mod_lt _ hk) (Nat.mod_lt _ hk) e1 e2
    have h3 : i % k = j % k := Nat.ModEq.add_right_cancel' m this
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h3
  three := hw.three

/-! ## The corners of a walk -/

section Corner

variable {x : ℕ → R3} {k : ℕ}

theorem Walk.mem (hG : G.Adm) (hw : Walk G x k) (n : ℕ) : x n ∈ G.N :=
  (hG.pre.edge_mem _ _ (hw.edge n)).1

theorem Walk.edge' (hG : G.Adm) (hw : Walk G x k) (n : ℕ) : G.E (x (n + 1)) (x n) :=
  hG.pre.symm _ _ (hw.edge n)

theorem Walk.prv (hG : G.Adm) (hw : Walk G x k) (n : ℕ) : G.prv (x (n + 1)) (x n) = x (n + 2) := by
  rw [← hw.nxt n]
  exact prv_nxt hG (hw.edge (n + 1))

theorem Walk.corner_det (hG : G.Adm) (hw : Walk G x k) (n : ℕ) : 0 < det3 (x (n + 1)) (x (n + 2)) (x n) := by
  have := det_nxt_pos hG (hw.edge (n + 1))
  rwa [hw.nxt n] at this

theorem Walk.corner_empty (hG : G.Adm) (hw : Walk G x k) (n : ℕ) {y : R3} (hy : G.E (x (n + 1)) y) :
    ¬ (0 < det3 (x (n + 1)) (x (n + 2)) y ∧ 0 < det3 (x (n + 1)) y (x n)) := by
  have := no_edge_between hG (hw.edge (n + 1)) hy
  rwa [hw.nxt n] at this

theorem Walk.x_k (hw : Walk G x k) : x k = x 0 := by simpa using hw.per 0

theorem Walk.x_k1 (hw : Walk G x k) : x (k + 1) = x 1 := by
  have := hw.per 1
  rwa [add_comm] at this

theorem Walk.nxt0 (hw : Walk G x k) : G.nxt (x 0) (x 1) = x (k - 1) := by
  have h3 := hw.three
  have := hw.nxt (k - 1)
  rwa [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega, hw.x_k, hw.x_k1] at this

theorem Walk.edge_last (hG : G.Adm) (hw : Walk G x k) : G.E (x 0) (x (k - 1)) := by
  have h3 := hw.three
  have := hw.edge' hG (k - 1)
  rwa [show k - 1 + 1 = k by omega, hw.x_k] at this

theorem Walk.corner0_det (hG : G.Adm) (hw : Walk G x k) : 0 < det3 (x 0) (x 1) (x (k - 1)) := by
  have := det_nxt_pos hG (hw.edge 0)
  rwa [hw.nxt0] at this

theorem Walk.corner0_azim (hG : G.Adm) (hw : Walk G x k) :
    0 < azim (x 0) (x 1) (x (k - 1)) ∧ azim (x 0) (x 1) (x (k - 1)) < π := by
  have := azim_nxt hG (hw.edge 0)
  rwa [hw.nxt0] at this

theorem Walk.corner0_empty (hG : G.Adm) (hw : Walk G x k) {y : R3} (hy : G.E (x 0) y) :
    ¬ (0 < det3 (x 0) (x 1) y ∧ 0 < det3 (x 0) y (x (k - 1))) := by
  have := no_edge_between hG (hw.edge 0) hy
  rwa [hw.nxt0] at this

end Corner

/-! ## The fan of a facial walk: the induction -/

section Fan

variable {x : ℕ → R3} {k : ℕ}

/-- The invariant `(H i)` of the induction. -/
def FanInv (G : GGraph) (x : ℕ → R3) (k i : ℕ) : Prop :=
  (∀ j l, j ≤ i → l ≤ i → x j = x l → j = l) ∧
  x (i + 1) ≠ x 0 ∧
  (∀ j, 1 ≤ j → j < i → 0 < det3 (x 0) (x j) (x (j + 1)) ∧
      azim (x 0) (x 1) (x (j + 1)) = azim (x 0) (x 1) (x j) + azim (x 0) (x j) (x (j + 1)) ∧
      G.Misses {p | InT (x 0) (x j) (x (j + 1)) p}) ∧
  (∀ j, 1 ≤ j → j ≤ i → azim (x 0) (x 1) (x j) ≤ azim (x 0) (x 1) (x i)) ∧
  (∀ j, 2 ≤ j → j ≤ i → G.Misses (ocone2 (x 0) (x j))) ∧
  azim (x 0) (x 1) (x i) < azim (x 0) (x 1) (x (k - 1)) ∧
  0 < det3 (x i) (x (i + 1)) (x 0) ∧
  ∀ y, G.E (x i) y → ¬ (0 < det3 (x i) (x (i + 1)) y ∧ 0 < det3 (x i) y (x 0))

theorem fan_base (hG : G.Adm) (hw : Walk G x k) : FanInv G x k 1 := by
  have h01 := (hG.pre.edge_mem _ _ (hw.edge 0)).2.2
  refine ⟨?_, ?_, fun j h1 h2 => by omega, ?_, fun j h1 h2 => by omega, ?_, ?_, ?_⟩
  · intro j l hj hl hjl
    interval_cases j <;> interval_cases l
    · rfl
    · exact absurd hjl h01
    · exact absurd hjl.symm h01
    · rfl
  · intro h
    have := hw.prv hG 0
    rw [h] at this
    exact (prv_spec hG (hw.edge' hG 0)).2.1 this
  · intro j h1 h2
    rw [show j = 1 by omega]
  · rw [azim_self (hG.pre.edge_indep _ _ (hw.edge 0))]
    exact (hw.corner0_azim hG).1
  · exact hw.corner_det hG 0
  · intro y hy
    exact hw.corner_empty hG 0 hy

/-- The hypotheses of Lemma `empty-triangle` at the `i`-th triangle. -/
theorem fan_ET (hG : G.Adm) (hw : Walk G x k) {i : ℕ} (h1 : 1 ≤ i) (hI : FanInv G x k i) :
    ETHyp G (x i) (x (i + 1)) (x 0) := by
  obtain ⟨_, _, _, _, hoc, _, hD, hsec⟩ := hI
  refine ⟨hG, hw.mem hG i, hw.edge i, hw.mem hG 0, hD, hsec, ?_, ?_⟩
  · intro y hy hyo
    rcases (show i = 1 ∨ 2 ≤ i by omega) with rfl | h2
    · exact (edge_hyp hG.pre (hw.edge' hG 0)).1 y hy hyo
    · exact (hoc i h2 le_rfl).node hG hy (ocone2_comm hyo)
  · intro a b hab hn1 hn2 p hp hpo
    rcases (show i = 1 ∨ 2 ≤ i by omega) with rfl | h2
    · exact (edge_hyp hG.pre (hw.edge' hG 0)).2 a b hab hn1 hn2 p hp hpo
    · exact hoc i h2 le_rfl a b hab p hp (ocone2_comm hpo)

/-- What Lemma `empty-triangle` says about the `i`-th triangle. -/
theorem fan_T (hG : G.Adm) (hw : Walk G x k) {i : ℕ} (h1 : 1 ≤ i) (hI : FanInv G x k i) :
    0 < det3 (x 0) (x i) (x (i + 1)) ∧ G.Misses {p | InT (x 0) (x i) (x (i + 1)) p} ∧
    (∀ y ∈ G.N, y ∉ ocone2 (x 0) (x (i + 1))) ∧
    (¬ G.E (x 0) (x (i + 1)) → G.Misses (ocone2 (x 0) (x (i + 1)))) := by
  have h := fan_ET hG hw h1 hI
  have hD : 0 < det3 (x i) (x (i + 1)) (x 0) := h.D
  refine ⟨by rw [← det3_cyc]; exact hD, ?_, ?_, ?_⟩
  · intro a b hab p hp hin
    apply h.no_edge_int hab hp
    obtain ⟨k1, k2, k3⟩ := hin
    refine ⟨?_, ?_, ?_⟩
    · rw [det3_cyc (x 0) p (x (i + 1))]; exact k2
    · rw [det3_cyc (x 0) (x i) p]; exact k3
    · rw [det3_cyc p (x i) (x (i + 1))]; exact k1
  · intro y hy hyo
    obtain ⟨c1, c2, c3⟩ := ocone2_coords (ocone2_comm hyo) hD
    exact h.no_node y hy ⟨c1.ge, c2, c3⟩
  · intro hnE a b hab p hp hpo
    obtain ⟨c1, c2, c3⟩ := ocone2_coords (ocone2_comm hpo) hD
    exact h.no_edge_arc (fun h' => hnE (hG.pre.symm _ _ h')) hab hp ⟨c1, c2, c3⟩

theorem fan_phi (hG : G.Adm) (hw : Walk G x k) {i : ℕ} (h1 : 1 ≤ i) (hI : FanInv G x k i) :
    azim (x 0) (x 1) (x (i + 1)) = azim (x 0) (x 1) (x i) + azim (x 0) (x i) (x (i + 1)) ∧
    azim (x 0) (x 1) (x (i + 1)) ≤ azim (x 0) (x 1) (x (k - 1)) := by
  obtain ⟨hT, hM, -, -⟩ := fan_T hG hw h1 hI
  have hlt : azim (x 0) (x 1) (x i) < azim (x 0) (x 1) (x (k - 1)) := hI.2.2.2.2.2.1
  have hi0 : Indep2 (x 0) (x i) := indep_of_det12 hT.ne'
  have hi1 : Indep2 (x 0) (x (i + 1)) := indep_of_det13 hT.ne'
  have hf : Indep2 (x 0) (x 1) := hG.pre.edge_indep _ _ (hw.edge 0)
  have hl : Indep2 (x 0) (x (k - 1)) := hG.pre.edge_indep _ _ (hw.edge_last hG)
  obtain ⟨g1, g2⟩ := (azim_pos_lt_pi_iff hi0 _).2 hT
  obtain ⟨a1, a2⟩ := hw.corner0_azim hG
  have hφ0 := (azim_mem (x 0) (x 1) (x i)).1
  have hφ1 := (azim_mem (x 0) (x 1) (x (i + 1))).1
  have hadd : azim (x 0) (x 1) (x (i + 1)) = azim (x 0) (x 1) (x i) + azim (x 0) (x i) (x (i + 1)) := by
    rcases azim_add hf hi0 hi1 with e | e
    · exact e.symm
    · linarith
  refine ⟨hadd, ?_⟩
  by_contra hgt
  push Not at hgt
  -- the last edge at `x 0` would leave `x 0` inside the angle of the triangle
  have hm : azim (x 0) (x i) (x (k - 1)) = azim (x 0) (x 1) (x (k - 1)) - azim (x 0) (x 1) (x i) := by
    rcases azim_add hf hi0 hl with e | e
    · linarith
    · have := (azim_mem (x 0) (x i) (x (k - 1))).2
      linarith
  obtain ⟨s1, s2⟩ := (sector_iff hi0 hi1 hl hT).1 ⟨by linarith, by linarith⟩
  obtain ⟨p, hp, hin⟩ := exists_int_of_sector hT s1 s2
  exact hM _ _ (hw.edge_last hG) p hp hin

theorem fan_term (hG : G.Adm) (hw : Walk G x k) {i : ℕ} (h1 : 1 ≤ i) (hik : i + 2 ≤ k)
    (hI : FanInv G x k i) (heq : azim (x 0) (x 1) (x (i + 1)) = azim (x 0) (x 1) (x (k - 1))) :
    i + 2 = k := by
  obtain ⟨hT, hM, hN, -⟩ := fan_T hG hw h1 hI
  obtain ⟨hdist, hne0, -, -, -, -, -, -⟩ := hI
  have hi1 : Indep2 (x 0) (x (i + 1)) := indep_of_det13 hT.ne'
  have hf : Indep2 (x 0) (x 1) := hG.pre.edge_indep _ _ (hw.edge 0)
  have hl : Indep2 (x 0) (x (k - 1)) := hG.pre.edge_indep _ _ (hw.edge_last hG)
  have hz1 : azim (x 0) (x (i + 1)) (x (k - 1)) = 0 := by
    rcases azim_add hf hi1 hl with e | e
    · linarith
    · have := (azim_mem (x 0) (x (i + 1)) (x (k - 1))).2
      linarith
  have hz2 : azim (x 0) (x (k - 1)) (x (i + 1)) = 0 := by
    by_contra hne
    have := azim_swap hl hi1 hne
    rw [hz1] at this
    have := (azim_mem (x 0) (x (k - 1)) (x (i + 1))).2
    linarith
  have hlast : x (i + 1) = x (k - 1) := by
    by_contra hne
    have := dir_zero hG.pre (hw.edge_last hG) (hw.mem hG (i + 1)) hne0 hne hi1 hz2
    exact hN _ (hw.mem hG (k - 1)) (ocone2_comm this)
  -- at `x (i+1)`, the edge to `x i` follows the edge to `x 0`
  have hE0 : G.E (x (i + 1)) (x 0) := by
    have := hw.edge (k - 1)
    rwa [show k - 1 + 1 = k by omega, hw.x_k, ← hlast] at this
  have hi0 : x i ≠ x 0 := fun h => by have := hdist i 0 le_rfl (by omega) h; omega
  have hD' : 0 < det3 (x (i + 1)) (x 0) (x i) := by
    rw [det3_cyc (x i) (x (i + 1)) (x 0), det3_cyc]; exact hT
  have hnxt : G.nxt (x (i + 1)) (x 0) = x i := by
    refine nxt_unique hG hE0 (hw.edge' hG i) hi0 fun y hy hy0 => ?_
    by_contra hlt
    push Not at hlt
    have hiy := hG.pre.edge_indep _ _ hy
    have hpos : 0 < azim (x (i + 1)) (x 0) y :=
      lt_of_le_of_ne (azim_mem _ _ _).1 (azim_ne_zero hG.pre hE0 hy (Ne.symm hy0)).symm
    obtain ⟨s1, s2⟩ := (sector_iff (hG.pre.edge_indep _ _ hE0) (hG.pre.edge_indep _ _ (hw.edge' hG i))
      hiy hD').1 ⟨hpos, hlt⟩
    obtain ⟨p, hp, hin⟩ := exists_int_of_sector hD' s1 s2
    exact hM _ _ hy p hp (InT_cyc.1 hin)
  have hx2 : x (i + 2) = x 0 := by
    rw [← hw.prv hG i, ← hnxt, prv_nxt hG hE0]
  have := hw.dart (i + 1) (k - 1) (by omega) (by omega) hlast
    (by rw [show i + 1 + 1 = i + 2 by ring, hx2, show k - 1 + 1 = k by omega, hw.x_k])
  omega

theorem fan_step (hG : G.Adm) (hw : Walk G x k) {i : ℕ} (h1 : 1 ≤ i) (hik : i + 2 < k)
    (hI : FanInv G x k i) : FanInv G x k (i + 1) := by
  obtain ⟨hT, hM, hN, hA⟩ := fan_T hG hw h1 hI
  obtain ⟨hadd, hle⟩ := fan_phi hG hw h1 hI
  have hI' := hI
  obtain ⟨hdist, hne0, hfan, hmono, hoc, hφ, hD, hsec⟩ := hI'
  have hlt : azim (x 0) (x 1) (x (i + 1)) < azim (x 0) (x 1) (x (k - 1)) := by
    rcases hle.lt_or_eq with h | h
    · exact h
    · have := fan_term hG hw h1 (by omega) hI h
      omega
  have hi0 : Indep2 (x 0) (x i) := indep_of_det12 hT.ne'
  have hi1 : Indep2 (x 0) (x (i + 1)) := indep_of_det13 hT.ne'
  have hf : Indep2 (x 0) (x 1) := hG.pre.edge_indep _ _ (hw.edge 0)
  have hl : Indep2 (x 0) (x (k - 1)) := hG.pre.edge_indep _ _ (hw.edge_last hG)
  obtain ⟨g1, g2⟩ := (azim_pos_lt_pi_iff hi0 _).2 hT
  have hφi0 := (azim_mem (x 0) (x 1) (x i)).1
  -- `[x 0, x (i+1)]` is not an edge: it would lie in the corner at `x 0`
  have hnE : ¬ G.E (x 0) (x (i + 1)) := by
    intro hE
    apply hw.corner0_empty hG hE
    exact (sector_iff hf hl hi1 (hw.corner0_det hG)).1 ⟨by linarith, hlt⟩
  have hM' := hA hnE
  have hnE' : ¬ G.E (x (i + 1)) (x 0) := fun h => hnE (hG.pre.symm _ _ h)
  have hne2 : x (i + 2) ≠ x 0 := by
    intro h
    have := hw.edge (i + 1)
    rw [show i + 1 + 1 = i + 2 by ring, h] at this
    exact hnE' this
  have hφeq : ∀ j, x j = x (i + 1) → azim (x 0) (x 1) (x j) = azim (x 0) (x 1) (x (i + 1)) :=
    fun j h => by rw [h]
  refine ⟨?_, hne2, ?_, ?_, ?_, hlt, ?_⟩
  · -- distinct nodes
    have key : ∀ j, j ≤ i → x j ≠ x (i + 1) := by
      intro j hj h
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact hne0 h.symm
      · have := hmono j hjpos hj
        rw [hφeq j h] at this
        linarith
    intro j l hj hl hjl
    rcases (show j ≤ i ∨ j = i + 1 by omega) with hj' | rfl <;>
      rcases (show l ≤ i ∨ l = i + 1 by omega) with hl' | rfl
    · exact hdist j l hj' hl' hjl
    · exact absurd hjl (key j hj')
    · exact absurd hjl.symm (key l hl')
    · rfl
  · intro j hj1 hj2
    rcases (show j < i ∨ j = i by omega) with hj | rfl
    · exact hfan j hj1 hj
    · exact ⟨hT, hadd, hM⟩
  · intro j hj1 hj2
    rcases (show j ≤ i ∨ j = i + 1 by omega) with hj | rfl
    · linarith [hmono j hj1 hj]
    · exact le_rfl
  · intro j hj1 hj2
    rcases (show j ≤ i ∨ j = i + 1 by omega) with hj | rfl
    · exact hoc j hj1 hj
    · exact hM'
  · -- the corner condition at `x (i+1)`
    have hc0 : x 0 ≠ x (i + 1) := hne0.symm
    have hD' : 0 < det3 (x (i + 1)) (x 0) (x i) := by
      rw [det3_cyc (x i) (x (i + 1)) (x 0), det3_cyc]; exact hT
    have hcr := hG.pre.edge_indep _ _ (hw.edge (i + 1))
    have hcs := hG.pre.edge_indep _ _ (hw.edge' hG i)
    have hco : Indep2 (x (i + 1)) (x 0) := indep_of_det12 hD'.ne'
    have hrs : 0 < det3 (x (i + 1)) (x (i + 2)) (x i) := hw.corner_det hG i
    have hnot : ¬ (0 < det3 (x (i + 1)) (x 0) (x (i + 2)) ∧ 0 < det3 (x (i + 1)) (x (i + 2)) (x i)) := by
      rintro ⟨s1, s2⟩
      obtain ⟨p, hp, hin⟩ := exists_int_of_sector hD' s1 s2
      have := hw.edge (i + 1)
      rw [show i + 1 + 1 = i + 2 by ring] at this
      exact hM _ _ this p hp (InT_cyc.1 hin)
    have hz : azim (x (i + 1)) (x (i + 2)) (x 0) ≠ 0 := by
      intro hz
      have hE := hw.edge (i + 1)
      rw [show i + 1 + 1 = i + 2 by ring] at hE
      have := dir_zero hG.pre hE (hw.mem hG 0) hc0 hne2.symm hco hz
      exact hN _ (hw.mem hG (i + 2)) this
    obtain ⟨hpos, hsub⟩ := sub_sector hcr hcs hco hrs hD' hnot hz
    refine ⟨by rw [show i + 1 + 1 = i + 2 by ring]; exact hpos, fun y hy hyy => ?_⟩
    rw [show i + 1 + 1 = i + 2 by ring] at hyy
    exact hw.corner_empty hG i hy (hsub y (hG.pre.edge_indep _ _ hy) hyy.1 hyy.2)

theorem fan_all (hG : G.Adm) (hw : Walk G x k) : ∀ i, 1 ≤ i → i + 2 ≤ k → FanInv G x k i := by
  intro i
  induction i with
  | zero => intro h; omega
  | succ i ih =>
    intro h1 h2
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact fan_base hG hw
    · exact fan_step hG hw hi (by omega) (ih hi (by omega))

/-- **Statement (F) of the text** for a facial walk. -/
theorem Walk.fan (hG : G.Adm) (hw : Walk G x k) :
    (∀ j l, j < k → l < k → x j = x l → j = l) ∧
    (∀ j, 1 ≤ j → j + 2 ≤ k → 0 < det3 (x 0) (x j) (x (j + 1)) ∧
      azim (x 0) (x 1) (x (j + 1)) = azim (x 0) (x 1) (x j) + azim (x 0) (x j) (x (j + 1)) ∧
      G.Misses {p | InT (x 0) (x j) (x (j + 1)) p}) ∧
    (∀ j, 2 ≤ j → j + 2 ≤ k → G.Misses (ocone2 (x 0) (x j))) ∧
    (∀ l, 2 ≤ l → l + 1 ≤ k → 0 < det3 (x 0) (x 1) (x l)) := by
  have h3 := hw.three
  have hlast := fan_all hG hw (k - 2) (by omega) (by omega)
  have hlast' := hlast
  obtain ⟨hdist, hne0, hfan, hmono, hoc, hφ, -, -⟩ := hlast'
  obtain ⟨hT, hM, -, -⟩ := fan_T hG hw (by omega) hlast
  obtain ⟨hadd, -⟩ := fan_phi hG hw (by omega) hlast
  rw [show k - 2 + 1 = k - 1 by omega] at hT hM hadd hne0
  obtain ⟨a1, a2⟩ := hw.corner0_azim hG
  have hf : Indep2 (x 0) (x 1) := hG.pre.edge_indep _ _ (hw.edge 0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- distinct nodes
    have key : ∀ j, j ≤ k - 2 → x j ≠ x (k - 1) := by
      intro j hj h
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact hne0 h.symm
      · have := hmono j hjpos hj
        rw [h] at this
        linarith
    intro j l hj hl hjl
    rcases (show j ≤ k - 2 ∨ j = k - 1 by omega) with hj' | rfl <;>
      rcases (show l ≤ k - 2 ∨ l = k - 1 by omega) with hl' | rfl
    · exact hdist j l hj' hl' hjl
    · exact absurd hjl (key j hj')
    · exact absurd hjl.symm (key l hl')
    · rfl
  · intro j hj1 hj2
    rcases (show j < k - 2 ∨ j = k - 2 by omega) with hj | rfl
    · exact hfan j hj1 hj
    · rw [show k - 2 + 1 = k - 1 by omega]
      exact ⟨hT, hadd, hM⟩
  · intro j hj1 hj2
    exact hoc j hj1 (by omega)
  · -- convexity at `x 0`
    intro l hl1 hl2
    have hT1 := (fan_all hG hw 1 le_rfl (by omega))
    obtain ⟨t1, -, -, -⟩ := fan_T hG hw le_rfl hT1
    obtain ⟨ad1, -⟩ := fan_phi hG hw le_rfl hT1
    have hγ1 := (azim_pos_lt_pi_iff (indep_of_det12 t1.ne') _).2 t1
    rw [azim_self hf] at ad1
    -- `φ 2 > 0`
    have hφ2 : 0 < azim (x 0) (x 1) (x 2) := by rw [show (2 : ℕ) = 1 + 1 from rfl, ad1]; linarith [hγ1.1]
    have hil : Indep2 (x 0) (x l) := by
      rcases (show l + 2 ≤ k ∨ l = k - 1 by omega) with hl | rfl
      · obtain ⟨t, -, -, -⟩ := fan_T hG hw (by omega) (fan_all hG hw l (by omega) hl)
        exact indep_of_det12 t.ne'
      · exact hG.pre.edge_indep _ _ (hw.edge_last hG)
    apply (azim_pos_lt_pi_iff hf _).1
    rcases (show l + 2 ≤ k ∨ l = k - 1 by omega) with hl | rfl
    · have hIl := fan_all hG hw l (by omega) hl
      refine ⟨lt_of_lt_of_le hφ2 (hIl.2.2.2.1 2 (by omega) hl1), ?_⟩
      linarith [hIl.2.2.2.2.2.1]
    · exact ⟨a1, a2⟩

end Fan

end GGraph

end Kepler
