import Kepler.Analytic.Graph.Face
import Kepler.Analytic.Reduction
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The faces of an admissible graph tile the sphere (proof of Lemma `faces`: faces and Euler's formula)

The faces of an admissible graph `G` are the orbits of `step` on the darts (`orbit`, `faces`); the cone of the
face of a dart is `fcone d`, its interior `fint d`.

* `fint_disjoint`: the interiors of the cones of different faces are disjoint.
* `cover`: the cones of the faces cover `ℝ³` (the union is closed, and a neighbourhood of each of its nonzero
  points, so it is all of the connected set `ℝ³ \ {0}`).
* `sum_solid`: the solid angles of the faces add up to `4π`.
* **`euler`**: `n - e + f = 2`, where `e` is half the number of darts; `sum_corner`: the interior angles at each
  node add up to `2π`.
-/

namespace Kepler

open Set Classical GGraph MeasureTheory Filter Topology
open scoped Real RealInnerProductSpace ENNReal

namespace GGraph

variable {G : GGraph}

/-! ## Darts and faces -/

variable (G) in
/-- The darts. -/
noncomputable def darts : Finset (R3 × R3) := (G.N ×ˢ G.N).filter (fun d => G.E d.1 d.2)

theorem mem_darts (hG : G.Pre) {d : R3 × R3} : d ∈ G.darts ↔ G.E d.1 d.2 := by
  simp only [darts, Finset.mem_filter, Finset.mem_product]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨⟨(hG.edge_mem _ _ h).1, (hG.edge_mem _ _ h).2.1⟩, h⟩

variable (G) in
/-- The face of a dart: the darts of its facial walk. -/
noncomputable def orbit (d : R3 × R3) : Finset (R3 × R3) :=
  (Finset.range (G.per d)).image (fun i => G.step^[i] d)

variable (G) in
/-- The faces. -/
noncomputable def faces : Finset (Finset (R3 × R3)) := G.darts.image G.orbit

theorem mem_orbit {d d' : R3 × R3} : d' ∈ G.orbit d ↔ ∃ i < G.per d, G.step^[i] d = d' := by
  simp [orbit]

theorem per_iter (hG : G.Adm) {d : R3 × R3} (hd : G.E d.1 d.2) (i : ℕ) : G.per (G.step^[i] d) = G.per d :=
  Function.minimalPeriod_apply_iterate (mem_periodicPts hG hd) i

theorem vtx_iter (d : R3 × R3) (i n : ℕ) : G.vtx (G.step^[i] d) n = G.vtx d (n + i) := by
  simp only [vtx, ← Function.iterate_add_apply]

theorem card_orbit (_hG : G.Adm) {d : R3 × R3} (_hd : G.E d.1 d.2) : (G.orbit d).card = G.per d := by
  rw [orbit, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  exact Function.iterate_injOn_Iio_minimalPeriod
    (show i < Function.minimalPeriod G.step d from Finset.mem_range.mp (Finset.mem_coe.mp hi))
    (show j < Function.minimalPeriod G.step d from Finset.mem_range.mp (Finset.mem_coe.mp hj)) h

theorem self_mem_orbit (hG : G.Adm) {d : R3 × R3} (hd : G.E d.1 d.2) : d ∈ G.orbit d :=
  mem_orbit.mpr ⟨0, per_pos hG hd, rfl⟩

theorem orbit_iter (hG : G.Adm) {d : R3 × R3} (hd : G.E d.1 d.2) (i : ℕ) :
    G.orbit (G.step^[i] d) = G.orbit d := by
  have hsub : G.orbit (G.step^[i] d) ⊆ G.orbit d := by
    intro d' h
    obtain ⟨j, -, rfl⟩ := mem_orbit.mp h
    rw [← Function.iterate_add_apply]
    exact mem_orbit.mpr ⟨(j + i) % G.per d, Nat.mod_lt _ (per_pos hG hd),
      Function.iterate_mod_minimalPeriod_eq⟩
  exact Finset.eq_of_subset_of_card_le hsub (by
    rw [card_orbit hG hd, card_orbit hG (iter_dart hG hd i), per_iter hG hd])

theorem orbit_eq_of_mem (hG : G.Adm) {d d' : R3 × R3} (hd : G.E d.1 d.2) (h : d' ∈ G.orbit d) :
    G.orbit d' = G.orbit d := by
  obtain ⟨i, -, rfl⟩ := mem_orbit.mp h
  exact orbit_iter hG hd i

theorem per_eq_of_mem (hG : G.Adm) {d d' : R3 × R3} (hd : G.E d.1 d.2) (h : d' ∈ G.orbit d) :
    G.per d' = G.per d := by
  obtain ⟨i, -, rfl⟩ := mem_orbit.mp h
  exact per_iter hG hd i

theorem orbit_sub_darts (hG : G.Adm) {d : R3 × R3} (hd : G.E d.1 d.2) : G.orbit d ⊆ G.darts := by
  intro d' h
  obtain ⟨i, -, rfl⟩ := mem_orbit.mp h
  exact (mem_darts hG.pre).mpr (iter_dart hG hd i)

theorem darts_eq_biUnion (hG : G.Adm) : G.darts = G.faces.biUnion id := by
  ext d
  simp only [faces, Finset.mem_biUnion, Finset.mem_image, id]
  constructor
  · intro hd
    exact ⟨G.orbit d, ⟨d, hd, rfl⟩, self_mem_orbit hG ((mem_darts hG.pre).mp hd)⟩
  · rintro ⟨F, ⟨d0, hd0, rfl⟩, hF⟩
    exact orbit_sub_darts hG ((mem_darts hG.pre).mp hd0) hF

theorem faces_disjoint (hG : G.Adm) : (G.faces : Set (Finset (R3 × R3))).PairwiseDisjoint id := by
  intro F hF F' hF' hne
  simp only [faces, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hF hF'
  obtain ⟨d0, hd0, rfl⟩ := hF
  obtain ⟨d1, hd1, rfl⟩ := hF'
  rw [Function.onFun, Finset.disjoint_left]
  intro d h1 h2
  apply hne
  rw [← orbit_eq_of_mem hG ((mem_darts hG.pre).mp hd0) h1, orbit_eq_of_mem hG ((mem_darts hG.pre).mp hd1) h2]

theorem sum_darts (hG : G.Adm) (h : R3 × R3 → ℝ) : ∑ d ∈ G.darts, h d = ∑ F ∈ G.faces, ∑ d ∈ F, h d := by
  rw [darts_eq_biUnion hG, Finset.sum_biUnion (faces_disjoint hG)]
  rfl

theorem sum_walk (_hG : G.Adm) {d : R3 × R3} (_hd : G.E d.1 d.2) (g : R3 × R3 → ℝ) :
    ∑ j ∈ Finset.range (G.per d), g (G.step^[j] d) = ∑ d' ∈ G.orbit d, g d' := by
  rw [orbit, Finset.sum_image]
  intro i hi j hj h
  exact Function.iterate_injOn_Iio_minimalPeriod
    (show i < Function.minimalPeriod G.step d from Finset.mem_range.mp (Finset.mem_coe.mp hi))
    (show j < Function.minimalPeriod G.step d from Finset.mem_range.mp (Finset.mem_coe.mp hj)) h

/-- Averaging over the walk of each dart and summing over the darts gives the sum over the darts. -/
theorem sum_avg (hG : G.Adm) (g : R3 × R3 → ℝ) :
    ∑ d ∈ G.darts, (∑ j ∈ Finset.range (G.per d), g (G.step^[j] d)) / G.per d = ∑ d ∈ G.darts, g d := by
  rw [sum_darts hG, sum_darts hG]
  apply Finset.sum_congr rfl
  intro F hF
  obtain ⟨d0, hd0, rfl⟩ := Finset.mem_image.mp hF
  have hd0' := (mem_darts hG.pre).mp hd0
  have hk : (0 : ℝ) < G.per d0 := by exact_mod_cast per_pos hG hd0'
  have e : ∀ d ∈ G.orbit d0, (∑ j ∈ Finset.range (G.per d), g (G.step^[j] d)) / G.per d =
      (∑ d' ∈ G.orbit d0, g d') / G.per d0 := by
    intro d hd
    have hdd := (mem_darts hG.pre).mp (orbit_sub_darts hG hd0' hd)
    rw [sum_walk hG hdd, orbit_eq_of_mem hG hd0' hd, per_eq_of_mem hG hd0' hd]
  rw [Finset.sum_congr rfl e, Finset.sum_const, card_orbit hG hd0', nsmul_eq_mul]
  field_simp

theorem sum_inv_per (hG : G.Adm) : ∑ d ∈ G.darts, (1 : ℝ) / G.per d = G.faces.card := by
  rw [sum_darts hG]
  have : ∀ F ∈ G.faces, ∑ d ∈ F, (1 : ℝ) / G.per d = 1 := by
    intro F hF
    obtain ⟨d0, hd0, rfl⟩ := Finset.mem_image.mp hF
    have hd0' := (mem_darts hG.pre).mp hd0
    have hk : (0 : ℝ) < G.per d0 := by exact_mod_cast per_pos hG hd0'
    rw [Finset.sum_congr rfl fun d hd => by rw [per_eq_of_mem hG hd0' hd], Finset.sum_const,
      card_orbit hG hd0', nsmul_eq_mul]
    field_simp
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]

/-! ## The cones of the faces -/

variable (G) in
/-- The cone of the face of a dart. -/
def fcone (d : R3 × R3) : Set R3 := wcone (G.vtx d) (G.per d)

variable (G) in
/-- The interior of the cone of the face of a dart. -/
def fint (d : R3 × R3) : Set R3 := wint (G.vtx d) (G.per d)

theorem Walk.wcone_shift {x : ℕ → R3} {k : ℕ} (hw : Walk G x k) (i : ℕ) :
    wcone (fun n => x (n + i)) k = wcone x k := by
  have hk : 0 < k := by have := hw.three; omega
  have hik : i ≤ k * i := Nat.le_mul_of_pos_left i hk
  ext p
  constructor
  · intro hp j _
    have := (hw.shift i).wcone_all hp (j + k * i - i)
    change 0 ≤ det3 (x (j + k * i - i + i)) (x (j + k * i - i + 1 + i)) p at this
    rwa [show j + k * i - i + i = j + k * i by omega, show j + k * i - i + 1 + i = (j + 1) + k * i by omega,
      hw.per_mul, hw.per_mul] at this
  · intro hp j _
    have := hw.wcone_all hp (j + i)
    change 0 ≤ det3 (x (j + i)) (x (j + 1 + i)) p
    rwa [show j + 1 + i = j + i + 1 by ring]

theorem Walk.wint_shift {x : ℕ → R3} {k : ℕ} (hw : Walk G x k) (i : ℕ) :
    wint (fun n => x (n + i)) k = wint x k := by
  have hk : 0 < k := by have := hw.three; omega
  have hik : i ≤ k * i := Nat.le_mul_of_pos_left i hk
  ext p
  constructor
  · intro hp j _
    have := (hw.shift i).wint_all hp (j + k * i - i)
    change 0 < det3 (x (j + k * i - i + i)) (x (j + k * i - i + 1 + i)) p at this
    rwa [show j + k * i - i + i = j + k * i by omega, show j + k * i - i + 1 + i = (j + 1) + k * i by omega,
      hw.per_mul, hw.per_mul] at this
  · intro hp j _
    have := hw.wint_all hp (j + i)
    change 0 < det3 (x (j + i)) (x (j + 1 + i)) p
    rwa [show j + 1 + i = j + i + 1 by ring]

theorem fcone_iter (hG : G.Adm) {d : R3 × R3} (hd : G.E d.1 d.2) (i : ℕ) :
    G.fcone (G.step^[i] d) = G.fcone d := by
  unfold fcone
  rw [per_iter hG hd, show G.vtx (G.step^[i] d) = fun n => G.vtx d (n + i) from funext (vtx_iter d i),
    (walk_of_dart hG hd).wcone_shift i]

theorem wcone_closed (x : ℕ → R3) (k : ℕ) : IsClosed (wcone x k) := by
  have : wcone x k = ⋂ j ∈ Finset.range k, {p | 0 ≤ det3 (x j) (x (j + 1)) p} := by
    ext p; simp [wcone]
  rw [this]
  exact isClosed_biInter fun j _ => isClosed_le continuous_const (continuous_det3_3 _ _)

/-! ## Disjointness -/

/-- The corners at a node are disjoint. -/
theorem sectors_disjoint (hG : G.Adm) {v b b' p : R3} (hb : G.E v b) (hb' : G.E v b') (hvp : Indep2 v p)
    (h1 : 0 < det3 v b p ∧ 0 < det3 v p (G.nxt v b)) (h2 : 0 < det3 v b' p ∧ 0 < det3 v p (G.nxt v b')) :
    b = b' := by
  by_contra hne
  have hi := hG.pre.edge_indep
  obtain ⟨s1, s1'⟩ := (sector_iff (hi _ _ hb) (hi _ _ (nxt_mem hG hb)) hvp (det_nxt_pos hG hb)).2 h1
  obtain ⟨s2, s2'⟩ := (sector_iff (hi _ _ hb') (hi _ _ (nxt_mem hG hb')) hvp (det_nxt_pos hG hb')).2 h2
  have m1 := (nxt_spec hG hb).2.2 b' hb' (Ne.symm hne)
  have m2 := (nxt_spec hG hb').2.2 b hb hne
  have hsw := azim_swap (hi _ _ hb) (hi _ _ hb') (azim_ne_zero hG.pre hb hb' hne)
  have h0 := (azim_mem v b' p).1
  rcases azim_add (hi _ _ hb') (hi _ _ hb) hvp with e | e
  · linarith
  · linarith

/-- **The interiors of the faces are disjoint.** -/
theorem fint_disjoint (hG : G.Adm) {d d' : R3 × R3} (hd : G.E d.1 d.2) (hd' : G.E d'.1 d'.2) {p : R3}
    (hp : p ∈ G.fint d) (hp' : p ∈ G.fint d') : G.orbit d = G.orbit d' := by
  have hw := walk_of_dart hG hd
  have hw' := walk_of_dart hG hd'
  unfold fint at hp hp'
  have h3 := hw.three
  have h3' := hw'.three
  -- step 1: the node `x 0` lies in the cone of `d'`
  have hv : G.vtx d 0 ∈ wcone (G.vtx d') (G.per d') := by
    by_contra hcon
    simp only [wcone, Set.mem_setOf_eq] at hcon
    push Not at hcon
    set J := (Finset.range (G.per d')).filter
      (fun j => det3 (G.vtx d' j) (G.vtx d' (j + 1)) (G.vtx d 0) < 0) with hJdef
    have hJ : J.Nonempty := by
      obtain ⟨j, hj, h⟩ := hcon
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, h⟩⟩
    obtain ⟨j0, hj0J, hmin⟩ := Finset.exists_min_image J (fun j =>
      det3 (G.vtx d' j) (G.vtx d' (j + 1)) p /
        (det3 (G.vtx d' j) (G.vtx d' (j + 1)) p - det3 (G.vtx d' j) (G.vtx d' (j + 1)) (G.vtx d 0))) hJ
    rw [Finset.mem_filter, Finset.mem_range] at hj0J
    obtain ⟨hj0, hneg⟩ := hj0J
    have hP0 : 0 < det3 (G.vtx d' j0) (G.vtx d' (j0 + 1)) p := hp' j0 hj0
    obtain ⟨t, ht⟩ : ∃ t, t = det3 (G.vtx d' j0) (G.vtx d' (j0 + 1)) p /
        (det3 (G.vtx d' j0) (G.vtx d' (j0 + 1)) p - det3 (G.vtx d' j0) (G.vtx d' (j0 + 1)) (G.vtx d 0)) :=
      ⟨_, rfl⟩
    have ht0 : 0 < t := by rw [ht]; exact div_pos hP0 (by linarith)
    have ht1 : t < 1 := by rw [ht, div_lt_one (by linarith)]; linarith
    have hq : (1 - t) • p + t • G.vtx d 0 ∈ wcone (G.vtx d') (G.per d') := by
      intro j hj
      rw [det3_lin3]
      have hPj := hp' j hj
      by_cases hVj : det3 (G.vtx d' j) (G.vtx d' (j + 1)) (G.vtx d 0) < 0
      · have := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hVj⟩)
        rw [← ht, le_div_iff₀ (by linarith)] at this
        nlinarith
      · push Not at hVj
        nlinarith
    have hq0 : det3 (G.vtx d' j0) (G.vtx d' (j0 + 1)) ((1 - t) • p + t • G.vtx d 0) = 0 := by
      rw [det3_lin3, ht]
      have hne : det3 (G.vtx d' j0) (G.vtx d' (j0 + 1)) p -
          det3 (G.vtx d' j0) (G.vtx d' (j0 + 1)) (G.vtx d 0) ≠ 0 := by linarith
      field_simp
      ring
    have hqe := hw'.face_edge hG hq hq0
    have hqi : (1 - t) • p + t • G.vtx d 0 ∈ wint (G.vtx d) (G.per d) := by
      intro j hj
      rw [det3_lin3]
      have h1 := hp j hj
      have h2 := hw.det_nonneg hG j 0
      nlinarith
    exact hw.wint_misses hG _ _ (hw'.edge j0) _ hqe hqi
  -- step 2: `x 0` is a node of the walk of `d'`
  have hvN := hw.mem hG 0
  obtain ⟨m, hm, hxm⟩ : ∃ m, m < G.per d' ∧ G.vtx d 0 = G.vtx d' m := by
    by_cases hvi : G.vtx d 0 ∈ wint (G.vtx d') (G.per d')
    · exact absurd hvi ((hw'.wint_misses hG).node hG hvN)
    · simp only [wint, Set.mem_setOf_eq] at hvi
      push Not at hvi
      obtain ⟨j, hj, hle⟩ := hvi
      have h0 := le_antisymm hle (hv j hj)
      have hc := hw'.face_edge hG hv h0
      by_cases e1 : G.vtx d 0 = G.vtx d' j
      · exact ⟨j, hj, e1⟩
      by_cases e2 : G.vtx d 0 = G.vtx d' (j + 1)
      · exact ⟨(j + 1) % G.per d', Nat.mod_lt _ (by omega), by rw [e2, hw'.mod (j + 1)]⟩
      · exact absurd hc (hG.pre.node_off_edge _ _ _ (hw'.edge j) hvN e1 e2)
  -- step 3: `p` lies in the corners of both walks at that node
  have hb : G.E (G.vtx d 0) (G.vtx d 1) := hw.edge 0
  have hb' : G.E (G.vtx d 0) (G.vtx d' (m + 1)) := by rw [hxm]; exact hw'.edge m
  have hvp : Indep2 (G.vtx d 0) p := indep_of_det13 (hp 0 (by omega)).ne'
  have c1 : 0 < det3 (G.vtx d 0) (G.vtx d 1) p ∧ 0 < det3 (G.vtx d 0) p (G.nxt (G.vtx d 0) (G.vtx d 1)) := by
    refine ⟨hp 0 (by omega), ?_⟩
    rw [hw.nxt0]
    have := hp (G.per d - 1) (by omega)
    rw [show G.per d - 1 + 1 = G.per d by omega, hw.x_k] at this
    rw [det3_cyc]
    exact this
  have c2 : 0 < det3 (G.vtx d 0) (G.vtx d' (m + 1)) p ∧
      0 < det3 (G.vtx d 0) p (G.nxt (G.vtx d 0) (G.vtx d' (m + 1))) := by
    refine ⟨by rw [hxm]; exact hp' m hm, ?_⟩
    have hn : G.nxt (G.vtx d' m) (G.vtx d' (m + 1)) = G.vtx d' (m + G.per d' - 1) := by
      have := hw'.nxt (m + G.per d' - 1)
      rwa [show m + G.per d' - 1 + 1 = m + G.per d' by omega,
        show m + G.per d' - 1 + 2 = m + 1 + G.per d' by omega, hw'.per, hw'.per] at this
    rw [hxm, hn]
    have := hw'.wint_all hp' (m + G.per d' - 1)
    rw [show m + G.per d' - 1 + 1 = m + G.per d' by omega, hw'.per] at this
    rw [det3_cyc]
    exact this
  have hb1 : G.vtx d 1 = G.vtx d' (m + 1) := sectors_disjoint hG hb hb' hvp c1 c2
  have : d = G.step^[m] d' := by
    rw [iter_eq d' m]
    exact Prod.ext hxm hb1
  rw [this, orbit_iter hG hd' m]

/-! ## Covering -/

theorem fint_nhds {d : R3 × R3} {p : R3} (hp : p ∈ G.fint d) : ∀ᶠ q in 𝓝 p, q ∈ G.fcone d := by
  have : ∀ j ∈ Finset.range (G.per d), ∀ᶠ q in 𝓝 p, 0 < det3 (G.vtx d j) (G.vtx d (j + 1)) q := by
    intro j hj
    exact ((continuous_det3_3 _ _).tendsto p).eventually (lt_mem_nhds (hp j (Finset.mem_range.mp hj)))
  filter_upwards [(Filter.eventually_all_finset _).mpr this] with q hq j hj
  exact (hq j (Finset.mem_range.mpr hj)).le

/-- At a point of the open cone of an edge, the other sides of its two faces are positive. -/
theorem side_pos (hG : G.Adm) {c c' : R3} (hcc : G.E c c') {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j < G.per (c, c')) :
    0 < det3 (G.vtx (c, c') j) (G.vtx (c, c') (j + 1)) (s • c + t • c') := by
  have hw := walk_of_dart hG (d := (c, c')) hcc
  have h3 := hw.three
  have hx0 : G.vtx (c, c') 0 = c := rfl
  have hx1 : G.vtx (c, c') 1 = c' := rfl
  rw [det3_lin3]
  have n0 := hw.det_nonneg hG j 0
  have n1 := hw.det_nonneg hG j 1
  rw [hx0] at n0
  rw [hx1] at n1
  rcases (show j + 1 < G.per (c, c') ∨ j + 1 = G.per (c, c') by omega) with h | h
  · have := hw.det_pos hG (i := j) (l := 0) hj2 (by omega) (by omega) (by omega) (by omega)
    rw [hx0] at this
    linarith [mul_pos hs this, mul_nonneg ht.le n1]
  · have := hw.det_pos hG (i := j) (l := 1) hj2 (by omega) (by omega) (by omega) (by omega)
    rw [hx1] at this
    linarith [mul_pos ht this, mul_nonneg hs.le n0]

theorem edge_nhds (hG : G.Adm) {a b : R3} (hab : G.E a b) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∀ᶠ q in 𝓝 (s • a + t • b), q ∈ G.fcone (a, b) ∨ q ∈ G.fcone (b, a) := by
  have hba := hG.pre.symm a b hab
  have e1 : ∀ j ∈ Finset.range (G.per (a, b)), ∀ᶠ q in 𝓝 (s • a + t • b),
      1 ≤ j → 0 < det3 (G.vtx (a, b) j) (G.vtx (a, b) (j + 1)) q := by
    intro j hj
    by_cases hj1 : 1 ≤ j
    · have := side_pos hG hab hs ht hj1 (Finset.mem_range.mp hj)
      filter_upwards [((continuous_det3_3 _ _).tendsto _).eventually (lt_mem_nhds this)] with q hq _
      exact hq
    · exact Filter.Eventually.of_forall fun q h => absurd h hj1
  have e2 : ∀ j ∈ Finset.range (G.per (b, a)), ∀ᶠ q in 𝓝 (s • a + t • b),
      1 ≤ j → 0 < det3 (G.vtx (b, a) j) (G.vtx (b, a) (j + 1)) q := by
    intro j hj
    by_cases hj1 : 1 ≤ j
    · have := side_pos hG hba ht hs hj1 (Finset.mem_range.mp hj)
      rw [add_comm (t • b) (s • a)] at this
      filter_upwards [((continuous_det3_3 _ _).tendsto _).eventually (lt_mem_nhds this)] with q hq _
      exact hq
    · exact Filter.Eventually.of_forall fun q h => absurd h hj1
  filter_upwards [(Filter.eventually_all_finset _).mpr e1, (Filter.eventually_all_finset _).mpr e2]
    with q h1 h2
  by_cases hq : 0 ≤ det3 a b q
  · left
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact hq
    · exact (h1 j (Finset.mem_range.mpr hj) hjpos).le
  · right
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · show 0 ≤ det3 b a q
      rw [det3_swap12]
      linarith
    · exact (h2 j (Finset.mem_range.mpr hj) hjpos).le

/-- Every direction at a node lies in the closed sector between two consecutive edges. -/
theorem sector_cover (hG : G.Adm) {v : R3} (hv : v ∈ G.N) (q : R3) :
    ∃ b, G.E v b ∧ 0 ≤ det3 v b q ∧ 0 ≤ det3 v q (G.nxt v b) := by
  obtain ⟨b0, hb0⟩ := (hG.surr v hv).1
  have hi := hG.pre.edge_indep
  have hv0 := hG.pre.ne_zero v hv
  by_cases hq : Indep2 v q
  · set S := (G.nbrs v).filter (fun b => azim v b0 b ≤ azim v b0 q) with hSdef
    have hS : S.Nonempty := ⟨b0, Finset.mem_filter.mpr ⟨G.mem_nbrs.mpr ⟨(hG.pre.edge_mem _ _ hb0).2.1, hb0⟩,
      by rw [azim_self (hi _ _ hb0)]; exact (azim_mem _ _ _).1⟩⟩
    obtain ⟨b, hbS, hbmax⟩ := Finset.exists_max_image S (azim v b0) hS
    rw [Finset.mem_filter, G.mem_nbrs] at hbS
    obtain ⟨⟨-, hvb⟩, hbq⟩ := hbS
    have hc := nxt_mem hG hvb
    obtain ⟨α1, α2⟩ := azim_nxt hG hvb
    have hbq' : azim v b q = azim v b0 q - azim v b0 b := by
      rcases azim_add (hi _ _ hb0) (hi _ _ hvb) hq with e | e
      · linarith
      · have := (azim_mem v b q).2
        linarith
    have hle : azim v b q ≤ azim v b (G.nxt v b) := by
      by_contra hlt
      push Not at hlt
      rcases azim_add (hi _ _ hb0) (hi _ _ hvb) (hi _ _ hc) with e | e
      · have hcS : G.nxt v b ∈ S :=
          Finset.mem_filter.mpr ⟨G.mem_nbrs.mpr ⟨(hG.pre.edge_mem _ _ hc).2.1, hc⟩, by linarith⟩
        have := hbmax _ hcS
        linarith
      · have := (azim_mem v b0 q).2
        have := (azim_mem v b0 (G.nxt v b)).1
        linarith
    refine ⟨b, hvb, det_nonneg_of_azim (hi _ _ hvb) hq (by linarith), ?_⟩
    apply det_nonneg_of_azim hq (hi _ _ hc)
    rcases azim_add (hi _ _ hvb) hq (hi _ _ hc) with e | e
    · linarith [(azim_mem v b q).1]
    · have := (azim_mem v q (G.nxt v b)).2
      linarith
  · have hq' := smul_of_not_indep hv0 hq
    refine ⟨b0, hb0, ?_, ?_⟩
    · rw [hq', det3_smul3, det3_self13, mul_zero]
    · rw [hq', det3_smul2, det3_self12, mul_zero]

theorem vertex_nhds (hG : G.Adm) {v : R3} (hv : v ∈ G.N) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ q in 𝓝 (c • v), ∃ b, G.E v b ∧ q ∈ G.fcone (v, b) := by
  have key : ∀ b ∈ G.nbrs v, ∀ᶠ q in 𝓝 (c • v), ∀ j ∈ Finset.range (G.per (v, b)),
      1 ≤ j → j + 1 < G.per (v, b) → 0 < det3 (G.vtx (v, b) j) (G.vtx (v, b) (j + 1)) q := by
    intro b hb
    have hvb := (G.mem_nbrs.mp hb).2
    have hw := walk_of_dart hG (d := (v, b)) hvb
    rw [Filter.eventually_all_finset]
    intro j hj
    by_cases hj' : 1 ≤ j ∧ j + 1 < G.per (v, b)
    · have := hw.det_pos hG (i := j) (l := 0) (Finset.mem_range.mp hj) (by omega) (by omega) (by omega)
        (by omega)
      have hpos : 0 < det3 (G.vtx (v, b) j) (G.vtx (v, b) (j + 1)) (c • v) := by
        rw [det3_smul3]; exact mul_pos hc this
      filter_upwards [((continuous_det3_3 _ _).tendsto _).eventually (lt_mem_nhds hpos)] with q hq _ _
      exact hq
    · exact Filter.Eventually.of_forall fun q h1 h2 => absurd ⟨h1, h2⟩ hj'
  filter_upwards [(Filter.eventually_all_finset _).mpr key] with q hq
  obtain ⟨b, hvb, h1, h2⟩ := sector_cover hG hv q
  have hb : b ∈ G.nbrs v := G.mem_nbrs.mpr ⟨(hG.pre.edge_mem _ _ hvb).2.1, hvb⟩
  have hw := walk_of_dart hG (d := (v, b)) hvb
  have h3 := hw.three
  refine ⟨b, hvb, fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · exact h1
  · rcases (show j + 1 < G.per (v, b) ∨ j + 1 = G.per (v, b) by omega) with hj' | hj'
    · exact (hq b hb j (Finset.mem_range.mpr hj) hjpos hj').le
    · have e1 : G.vtx (v, b) j = G.nxt v b := by
        rw [show j = G.per (v, b) - 1 by omega]; exact hw.nxt0.symm
      have e2 : G.vtx (v, b) (j + 1) = v := by rw [hj']; exact hw.x_k
      rw [e1, e2, ← det3_cyc]
      exact h2

theorem local_cover (hG : G.Adm) {d : R3 × R3} (hd : G.E d.1 d.2) {p : R3} (hp : p ∈ G.fcone d)
    (hp0 : p ≠ 0) : ∀ᶠ q in 𝓝 p, ∃ d' ∈ G.darts, q ∈ G.fcone d' := by
  have hw := walk_of_dart hG hd
  by_cases hint : p ∈ G.fint d
  · filter_upwards [fint_nhds hint] with q hq
    exact ⟨d, (mem_darts hG.pre).mpr hd, hq⟩
  · simp only [fint, wint, Set.mem_setOf_eq] at hint
    push Not at hint
    obtain ⟨j, hj, hle⟩ := hint
    have h0 : det3 (G.vtx d j) (G.vtx d (j + 1)) p = 0 := le_antisymm hle (hp j hj)
    obtain ⟨s, t, hs, ht, rfl⟩ := hw.face_edge hG hp h0
    have hE := hw.edge j
    rcases hs.lt_or_eq with hs' | hs'
    · rcases ht.lt_or_eq with ht' | ht'
      · filter_upwards [edge_nhds hG hE hs' ht'] with q hq
        rcases hq with hq | hq
        · exact ⟨_, (mem_darts hG.pre).mpr hE, hq⟩
        · exact ⟨_, (mem_darts hG.pre).mpr (hG.pre.symm _ _ hE), hq⟩
      · rw [← ht', zero_smul, add_zero]
        filter_upwards [vertex_nhds hG (hw.mem hG j) hs'] with q ⟨b, hb, hq⟩
        exact ⟨_, (mem_darts hG.pre).mpr hb, hq⟩
    · rcases ht.lt_or_eq with ht' | ht'
      · rw [← hs', zero_smul, zero_add]
        filter_upwards [vertex_nhds hG (hw.mem hG (j + 1)) ht'] with q ⟨b, hb, hq⟩
        exact ⟨_, (mem_darts hG.pre).mpr hb, hq⟩
      · exact absurd (by rw [← hs', ← ht']; simp) hp0

theorem one_lt_rank : 1 < Module.rank ℝ R3 := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- **The cones of the faces cover `ℝ³`.** -/
theorem cover (hG : G.Adm) (hN : G.N.Nonempty) (p : R3) : ∃ d ∈ G.darts, p ∈ G.fcone d := by
  set S := ⋃ d ∈ G.darts, G.fcone d with hSdef
  have hS : ∀ q, q ∈ S ↔ ∃ d ∈ G.darts, q ∈ G.fcone d := by
    intro q; simp [hSdef]
  have hclosed : IsClosed S :=
    Set.Finite.isClosed_biUnion G.darts.finite_toSet fun d _ => wcone_closed _ _
  have hconn : IsPreconnected ({0}ᶜ : Set R3) :=
    (isConnected_compl_singleton_of_one_lt_rank one_lt_rank 0).isPreconnected
  -- a point of the interior of `S`
  obtain ⟨v, hv⟩ := hN
  obtain ⟨b, hb⟩ := (hG.surr v hv).1
  have hw := walk_of_dart hG (d := (v, b)) hb
  have h3 := hw.three
  set p0 := G.vtx (v, b) 0 + G.vtx (v, b) 1 + G.vtx (v, b) 2 with hp0def
  have hp0 : p0 ∈ G.fint (v, b) := by
    intro j hj
    have e : det3 (G.vtx (v, b) j) (G.vtx (v, b) (j + 1)) p0 =
        det3 (G.vtx (v, b) j) (G.vtx (v, b) (j + 1)) (G.vtx (v, b) 0) +
        det3 (G.vtx (v, b) j) (G.vtx (v, b) (j + 1)) (G.vtx (v, b) 1) +
        det3 (G.vtx (v, b) j) (G.vtx (v, b) (j + 1)) (G.vtx (v, b) 2) := by
      rw [hp0def]; simp only [det3, PiLp.add_apply]; ring
    rw [e]
    have n0 := hw.det_nonneg hG j 0
    have n1 := hw.det_nonneg hG j 1
    have n2 := hw.det_nonneg hG j 2
    rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj2
    · have := hw.det_pos hG (i := 0) (l := 2) (by omega) (by omega) (by omega) (by omega) (by omega)
      linarith
    · have := hw.det_pos hG (i := 1) (l := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
      linarith
    · have := hw.det_pos hG (i := j) (l := 1) hj (by omega) (by omega) (by omega) (by omega)
      linarith
  have hp0ne : p0 ≠ 0 := by
    intro h
    have := hp0 0 (by omega)
    rw [h] at this
    simp [det3] at this
  have hp0int : p0 ∈ interior S := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [fint_nhds hp0] with q hq
    exact (hS q).mpr ⟨(v, b), (mem_darts hG.pre).mpr hb, hq⟩
  have hsub := hconn.subset_of_closure_inter_subset isOpen_interior ⟨p0, hp0ne, hp0int⟩ (by
    rintro q ⟨hq1, hq2⟩
    have hqS : q ∈ S := hclosed.closure_subset (closure_mono interior_subset hq1)
    obtain ⟨d, hd, hqd⟩ := (hS q).mp hqS
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [local_cover hG ((mem_darts hG.pre).mp hd) hqd hq2] with q' hq'
    exact (hS q').mpr hq')
  by_cases hp : p = 0
  · refine ⟨(v, b), (mem_darts hG.pre).mpr hb, ?_⟩
    rw [hp]
    intro j _
    simp [det3]
  · exact (hS p).mp (interior_subset (hsub hp))

/-! ## The solid angles of the faces add up to `4π` -/

theorem sum_solid (hG : G.Adm) (hN : G.N.Nonempty) :
    ∑ d ∈ G.darts, solid (G.fcone d) / G.per d = 4 * π := by
  set B := Metric.ball (0 : R3) 1 with hB
  -- the planes through two nodes
  set Z := ⋃ ab ∈ (↑(G.N ×ˢ G.N) : Set (R3 × R3)), {p : R3 | Indep2 ab.1 ab.2 ∧ det3 ab.1 ab.2 p = 0}
    with hZdef
  have hZ : volume Z = 0 := by
    apply (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr
    intro ab _
    by_cases hi : Indep2 ab.1 ab.2
    · apply measure_mono_null (t := {p | det3 p ab.1 ab.2 = 0})
      · intro p hp
        show det3 p ab.1 ab.2 = 0
        rw [← det3_cyc]
        exact hp.2
      · apply volume_det_zero (cross ab.1 ab.2)
        rw [← det3_cyc, det3_eq_inner_cross, real_inner_self_eq_norm_sq]
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (cross_ne_zero_of_indep hi))
    · exact measure_mono_null (fun p hp => absurd hp.1 hi) measure_empty
  have hgen : ∀ p, p ∉ Z → ∀ d ∈ G.darts, p ∈ G.fcone d → p ∈ G.fint d := by
    intro p hpZ d hd hpd j hj
    have hd' := (mem_darts hG.pre).mp hd
    have hw := walk_of_dart hG hd'
    rcases (hpd j hj).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hpZ
      simp only [hZdef, Set.mem_iUnion, Finset.coe_product, Set.mem_prod, Finset.mem_coe]
      exact ⟨(G.vtx d j, G.vtx d (j + 1)), ⟨hw.mem hG j, hw.mem hG (j + 1)⟩,
        hG.pre.edge_indep _ _ (hw.edge j), h.symm⟩
  -- pointwise, the weighted indicators of the faces add up to `1`
  set f : R3 × R3 → R3 → ℝ≥0∞ := fun d => (G.fcone d).indicator (fun _ => ((G.per d : ℝ≥0∞))⁻¹) with hf
  have hpt : ∀ p, p ∉ Z → ∑ d ∈ G.darts, f d p = 1 := by
    intro p hpZ
    obtain ⟨d0, hd0, hp0⟩ := cover hG hN p
    have hd0' := (mem_darts hG.pre).mp hd0
    have hfil : G.darts.filter (fun d => p ∈ G.fcone d) = G.orbit d0 := by
      ext d
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hd, hpd⟩
        have hd' := (mem_darts hG.pre).mp hd
        have := fint_disjoint hG hd' hd0' (hgen p hpZ d hd hpd) (hgen p hpZ d0 hd0 hp0)
        rw [← this]
        exact self_mem_orbit hG hd'
      · intro h
        refine ⟨orbit_sub_darts hG hd0' h, ?_⟩
        obtain ⟨i, -, rfl⟩ := mem_orbit.mp h
        rw [fcone_iter hG hd0']
        exact hp0
    simp only [hf, Set.indicator_apply]
    rw [← Finset.sum_filter, hfil]
    rw [Finset.sum_congr rfl fun d hd => by rw [per_eq_of_mem hG hd0' hd], Finset.sum_const,
      card_orbit hG hd0', nsmul_eq_mul]
    have hk := per_pos hG hd0'
    exact ENNReal.mul_inv_cancel (by exact_mod_cast hk.ne') (ENNReal.natCast_ne_top _)
  -- integrate over the unit ball
  have hmeas : ∀ d ∈ G.darts, MeasurableSet (G.fcone d) := fun d _ => (wcone_closed _ _).measurableSet
  have hint : ∫⁻ p in B, ∑ d ∈ G.darts, f d p = ∑ d ∈ G.darts, ((G.per d : ℝ≥0∞))⁻¹ * volume (G.fcone d ∩ B) := by
    rw [lintegral_finset_sum _ fun d hd => (measurable_const.indicator (hmeas d hd))]
    apply Finset.sum_congr rfl
    intro d hd
    rw [lintegral_indicator_const (hmeas d hd), Measure.restrict_apply (hmeas d hd)]
  have hone : ∫⁻ p in B, ∑ d ∈ G.darts, f d p = volume B := by
    rw [lintegral_congr_ae (g := fun _ => 1)]
    · simp
    · exact ae_restrict_of_ae ((measure_eq_zero_iff_ae_notMem.mp hZ).mono fun p hp => hpt p hp)
  rw [hone] at hint
  -- to real numbers
  have hBfin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hBval : (volume B).toReal = π * 4 / 3 := by
    rw [hB, volume_ball_one, ENNReal.toReal_ofReal (by positivity)]
  have hreal := congrArg ENNReal.toReal hint
  rw [ENNReal.toReal_sum (fun d hd => ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr
    (by exact_mod_cast (per_pos hG ((mem_darts hG.pre).mp hd)).ne'))
    (ne_top_of_le_ne_top hBfin (measure_mono inter_subset_right)))] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast] at hreal
  rw [hBval] at hreal
  unfold solid
  have : ∑ d ∈ G.darts, 3 * (volume (G.fcone d ∩ B)).toReal / G.per d =
      3 * ∑ d ∈ G.darts, ((G.per d : ℝ))⁻¹ * (volume (G.fcone d ∩ B)).toReal := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [this, ← hreal]
  ring

/-! ## Euler's formula -/

/-- The interior angle at the head of a dart (the corner of its face there). -/
noncomputable def cornerA (G : GGraph) (d : R3 × R3) : ℝ := azim d.2 (G.prv d.2 d.1) d.1

theorem solid_fcone (hG : G.Adm) {d : R3 × R3} (hd : G.E d.1 d.2) :
    solid (G.fcone d) = ∑ j ∈ Finset.range (G.per d), G.cornerA (G.step^[j] d) - (G.per d - 2) * π := by
  have hw := walk_of_dart hG hd
  rw [fcone, hw.solid_wcone hG]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [cornerA, iter_eq, ← vtx_succ_succ]

/-- Sums over the darts, grouped by their heads. -/
theorem sum_darts_head (hG : G.Adm) (g : R3 × R3 → ℝ) :
    ∑ d ∈ G.darts, g d = ∑ b ∈ G.N, ∑ a ∈ G.nbrs b, g (a, b) := by
  rw [darts, Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [nbrs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  simp only
  by_cases h : G.E a b
  · rw [if_pos h, if_pos (hG.pre.symm _ _ h)]
  · rw [if_neg h, if_neg fun h' => h (hG.pre.symm _ _ h')]

/-- **The interior angles at each node add up to `2π`** (weighted form). -/
theorem sum_corner (hG : G.Adm) (w : R3 → ℝ) :
    ∑ d ∈ G.darts, w d.2 * G.cornerA d = ∑ b ∈ G.N, w b * (2 * π) := by
  rw [sum_darts_head hG]
  apply Finset.sum_congr rfl
  intro b hb
  rw [← angle_sum hG hb, Finset.mul_sum]
  refine Finset.sum_nbij' (G.prv b) (G.nxt b) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    have hba := (G.mem_nbrs.mp ha).2
    exact G.mem_nbrs.mpr ⟨(hG.pre.edge_mem _ _ (prv_mem hG hba)).2.1, prv_mem hG hba⟩
  · intro c hc
    have hbc := (G.mem_nbrs.mp hc).2
    exact G.mem_nbrs.mpr ⟨(hG.pre.edge_mem _ _ (nxt_mem hG hbc)).2.1, nxt_mem hG hbc⟩
  · intro a ha
    exact nxt_prv hG (G.mem_nbrs.mp ha).2
  · intro c hc
    exact prv_nxt hG (G.mem_nbrs.mp hc).2
  · intro a ha
    simp only [cornerA]
    rw [nxt_prv hG (G.mem_nbrs.mp ha).2]

/-- **Euler's formula** `n - e + f = 2`, with `2e` the number of darts. -/
theorem euler (hG : G.Adm) (hN : G.N.Nonempty) :
    (G.N.card : ℝ) - G.darts.card / 2 + G.faces.card = 2 := by
  have h := sum_solid hG hN
  have e1 : ∀ d ∈ G.darts, solid (G.fcone d) / G.per d =
      (∑ j ∈ Finset.range (G.per d), G.cornerA (G.step^[j] d)) / G.per d - π + 2 * π * (1 / G.per d) := by
    intro d hd
    have hd' := (mem_darts hG.pre).mp hd
    have hk : (0 : ℝ) < G.per d := by exact_mod_cast per_pos hG hd'
    rw [solid_fcone hG hd']
    field_simp
    ring
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_avg hG, ← Finset.mul_sum,
    sum_inv_per hG] at h
  have h2 := sum_corner hG (fun _ => 1)
  simp only [one_mul] at h2
  rw [h2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h
  have hπ := Real.pi_pos
  have : ((G.N.card : ℝ) - G.darts.card / 2 + G.faces.card - 2) * (2 * π) = 0 := by linarith
  rcases mul_eq_zero.mp this with h' | h'
  · linarith
  · linarith

end GGraph

end Kepler
