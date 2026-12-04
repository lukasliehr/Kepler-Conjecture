import Kepler.Analytic.Final.S9Base

/-!
# Section 9: first consequences of `Realizes`

For a contravening packing `W` realizing the graph `a` through `σ`:

* the faces of `a` have at least three nodes, all below `n`, without repetition; `pp σ F` is the facial walk;
* `σ` is a bijection from `0, …, n-1` onto `W`, so `n = |W| ≤ 15`, sums over `W` are sums over the nodes;
* every node lies on a face;
* `𝓛(W) = Σ_{i<n} (2.52 - |σ i|) / 0.52`.
-/

namespace Kepler.S9

open Kepler.LP GGraph

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

/-- The polygon of a list of nodes. -/
def pp (σ : ℕ → R3) (l : List ℕ) : ℕ → R3 := fun t => σ (fnode l t)

theorem pp_mod (σ : ℕ → R3) (l : List ℕ) (t : ℕ) : pp σ l (t % l.length) = pp σ l t := by
  unfold pp; rw [fnode_mod]

theorem pp_add_len (σ : ℕ → R3) (l : List ℕ) (t : ℕ) : pp σ l (t + l.length) = pp σ l t := by
  unfold pp; rw [fnode_add_len]

namespace RealizesF

theorem walk (hR : Realizes W a n σ) {F : List ℕ} (hF : F ∈ a) : Walk (pgraph W) (pp σ F) F.length :=
  hR.walk F hF

theorem three (hR : Realizes W a n σ) {F : List ℕ} (hF : F ∈ a) : 3 ≤ F.length := (walk hR hF).three

theorem ne_nil (hR : Realizes W a n σ) {F : List ℕ} (hF : F ∈ a) : F ≠ [] := by
  intro h; have := three hR hF; rw [h] at this; simp at this

theorem mem_lt (hR : Realizes W a n σ) {F : List ℕ} (hF : F ∈ a) {v : ℕ} (hv : v ∈ F) : v < n :=
  hR.nodes F hF v hv

theorem fnode_lt' (hR : Realizes W a n σ) {F : List ℕ} (hF : F ∈ a) (t : ℕ) : fnode F t < n :=
  mem_lt hR hF (fnode_mem (ne_nil hR hF) t)

theorem sep (hR : Realizes W a n σ) (hC : Contravening W) {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    2 ≤ dist (σ i) (σ j) :=
  hC.pack.sep _ (hR.mem i hi) _ (hR.mem j hj) (fun h => hij (hR.inj i hi j hj h))

theorem norm_ge (hR : Realizes W a n σ) (hC : Contravening W) {i : ℕ} (hi : i < n) : 2 ≤ ‖σ i‖ :=
  hC.pack.norm_ge _ (hR.mem i hi)

theorem norm_le (hR : Realizes W a n σ) (hC : Contravening W) {i : ℕ} (hi : i < n) : ‖σ i‖ ≤ 2.52 := by
  have := hC.pack.norm_le _ (hR.mem i hi)
  have h0 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
  linarith

/-- The nodes of a face are distinct. -/
theorem nodup (hR : Realizes W a n σ) (hC : Contravening W) {F : List ℕ} (hF : F ∈ a) : F.Nodup := by
  have hw := walk hR hF
  have hd := (hw.fan hC.adm).1
  rw [List.nodup_iff_injective_get]
  intro i j hij
  apply Fin.ext
  apply hd i j i.2 j.2
  show σ (fnode F i) = σ (fnode F j)
  rw [fnode_lt i.2, fnode_lt j.2, getD_lt i.2, getD_lt j.2]
  simp only [List.get_eq_getElem] at hij
  rw [hij]

theorem fnode_inj (hR : Realizes W a n σ) (hC : Contravening W) {F : List ℕ} (hF : F ∈ a) {i j : ℕ}
    (hi : i < F.length) (hj : j < F.length) (h : fnode F i = fnode F j) : i = j := by
  have hn := nodup hR hC hF
  rw [fnode_lt hi, fnode_lt hj, getD_lt hi, getD_lt hj] at h
  exact (List.Nodup.getElem_inj_iff hn).mp h

theorem image_eq (hR : Realizes W a n σ) : (Finset.range n).image σ = W := by
  ext w
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hR.mem i hi
  · intro hw; obtain ⟨i, hi, e⟩ := hR.surj w hw; exact ⟨i, hi, e⟩

theorem injOn (hR : Realizes W a n σ) : Set.InjOn σ (Finset.range n : Set ℕ) := by
  intro i hi j hj h
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  exact hR.inj i hi j hj h

theorem sum_W (hR : Realizes W a n σ) (f : R3 → ℝ) : ∑ w ∈ W, f w = ∑ i ∈ Finset.range n, f (σ i) := by
  rw [← image_eq hR, Finset.sum_image (fun i hi j hj h => injOn hR hi hj h)]

theorem card (hR : Realizes W a n σ) : W.card = n := by
  rw [← image_eq hR, Finset.card_image_of_injOn (injOn hR), Finset.card_range]

theorem n_le (hR : Realizes W a n σ) (hC : Contravening W) : n ≤ 15 := by
  rw [← card hR]; exact hC.card15

theorem n_ge (hR : Realizes W a n σ) (hC : Contravening W) : 13 ≤ n := by
  rw [← card hR]; exact hC.card13

/-- Every node lies on a face. -/
theorem exists_face (hR : Realizes W a n σ) (hC : Contravening W) {i : ℕ} (hi : i < n) : ∃ F ∈ a, i ∈ F := by
  obtain ⟨b, hb⟩ := (hC.adm.surr (σ i) (hR.mem i hi)).1
  obtain ⟨⟨j, t⟩, ⟨hj, ht, e⟩, -⟩ := hR.darts (σ i, b) hb
  simp only at hj ht e
  have hjm : a.getD j [] ∈ a := by rw [getD_lt' hj]; exact List.getElem_mem _
  refine ⟨a.getD j [], hjm, ?_⟩
  have e1 : σ i = σ (fnode (a.getD j []) t) := congrArg Prod.fst e
  have hlt := fnode_lt' hR hjm t
  rw [hR.inj i hi _ hlt e1]
  exact fnode_mem (ne_nil hR hjm) t
where
  getD_lt' {l : List (List ℕ)} {j : ℕ} (h : j < l.length) : l.getD j [] = l[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem node_iff (hR : Realizes W a n σ) (hC : Contravening W) (i : ℕ) : (∃ F ∈ a, i ∈ F) ↔ i < n :=
  ⟨fun ⟨_, hF, hv⟩ => mem_lt hR hF hv, exists_face hR hC⟩

/-- `𝓛(W)` as a sum over the nodes. -/
theorem calLW_eq (hR : Realizes W a n σ) (hC : Contravening W) :
    calLW W = ∑ i ∈ Finset.range n, (2.52 - ‖σ i‖) / 0.52 := by
  unfold calLW
  rw [sum_W hR]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hle := norm_le hR hC hi'
  rw [Lfun_of_le (by rw [h0_val]; linarith)]
  rw [h0_val]
  ring

/-- **(L3)**: `Σ (2.52 - |v|) / 0.52 > 12`. -/
theorem L3 (hR : Realizes W a n σ) (hC : Contravening W) : 12 < ∑ i ∈ Finset.range n, (2.52 - ‖σ i‖) / 0.52 := by
  rw [← calLW_eq hR hC]; exact hC.big

/-- For `13` nodes, `Σ (|v| - 2) < 0.52`. -/
theorem sum13 (hR : Realizes W a n σ) (hC : Contravening W) (h13 : n = 13) :
    ∑ i ∈ Finset.range n, (‖σ i‖ - 2) < 0.52 := by
  have h := L3 hR hC
  have e : ∑ i ∈ Finset.range n, (2.52 - ‖σ i‖) / 0.52 = (∑ i ∈ Finset.range n, (2.52 - ‖σ i‖)) / 0.52 := by
    rw [Finset.sum_div]
  rw [e, lt_div_iff₀ (by norm_num)] at h
  have e2 : ∑ i ∈ Finset.range n, (2.52 - ‖σ i‖) = 2.52 * n - ∑ i ∈ Finset.range n, ‖σ i‖ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have e3 : ∑ i ∈ Finset.range n, (‖σ i‖ - 2) = ∑ i ∈ Finset.range n, ‖σ i‖ - 2 * n := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [e2] at h
  rw [e3, h13]
  rw [h13] at h
  push_cast at h ⊢
  linarith

end RealizesF

end Kepler.S9
