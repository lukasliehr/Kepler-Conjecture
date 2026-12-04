import Kepler.Complete.Map

/-!
# Completeness of the generation: cyclic lists of vertices

`cycPairs l = [(l₀, l₁), …, (l_{n-1}, l₀)]`. A simple cycle `SCyc G l`: distinct vertices, at least three,
consecutive ones adjacent. Its edges are distinct (`edge_inj`), the edges of the cycle at a vertex `l_k` join it
to `l_{k-1}` and `l_{k+1}` (`zedge_at`).
-/

set_option linter.unusedSectionVars false

namespace Kepler.Complete

open PMap

variable {V : Type} {G : SimpleGraph V}

theorem mod_succ_eq {j n : ℕ} (h : j < n) : (j + 1) % n = if j + 1 = n then 0 else j + 1 := by
  split_ifs with h1
  · rw [h1, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem length_cycPairs (l : List V) : (cycPairs l).length = l.length := by
  simp [cycPairs]

theorem getElem_cycPairs (l : List V) (i : ℕ) (h : i < (cycPairs l).length) :
    (cycPairs l)[i] = (l[i]'(by rw [length_cycPairs] at h; exact h),
      l[(i + 1) % l.length]'(Nat.mod_lt _ (by rw [length_cycPairs] at h; omega))) := by
  simp only [cycPairs, List.getElem_zip, List.getElem_rotate]

theorem mem_cycPairs {l : List V} {p : V × V} :
    p ∈ cycPairs l ↔ ∃ (i : ℕ) (h : i < l.length), p = (l[i], l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < l.length := by rw [length_cycPairs] at hi; exact hi
    exact ⟨i, hi', getElem_cycPairs l i hi⟩
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < (cycPairs l).length := by rw [length_cycPairs]; exact hi
    exact ⟨i, hi', getElem_cycPairs l i hi'⟩

theorem fst_mem_of_cycPairs {l : List V} {p : V × V} (h : p ∈ cycPairs l) : p.1 ∈ l := by
  obtain ⟨i, hi, rfl⟩ := mem_cycPairs.mp h
  exact List.getElem_mem hi

theorem snd_mem_of_cycPairs {l : List V} {p : V × V} (h : p ∈ cycPairs l) : p.2 ∈ l := by
  obtain ⟨i, hi, rfl⟩ := mem_cycPairs.mp h
  exact List.getElem_mem _

theorem map_fst_cycPairs (l : List V) : (cycPairs l).map Prod.fst = l := by
  unfold cycPairs
  rw [List.map_fst_zip]
  rw [List.length_rotate]

theorem map_snd_cycPairs (l : List V) : (cycPairs l).map Prod.snd = l.rotate 1 := by
  unfold cycPairs
  rw [List.map_snd_zip]
  rw [List.length_rotate]

/-- `Σ_{(a, b)} (f a + f b) = 2 Σ f`. -/
theorem sum_cycPairs {M : Type*} [AddCommMonoid M] (l : List V) (f : V → M) :
    ((cycPairs l).map fun p => f p.1 + f p.2).sum = (l.map f).sum + (l.map f).sum := by
  rw [List.sum_map_add]
  have e1 : ((cycPairs l).map fun p => f p.1) = l.map f := by
    conv_rhs => rw [← map_fst_cycPairs l]
    rw [List.map_map]
    rfl
  have e2 : ((cycPairs l).map fun p => f p.2) = (l.rotate 1).map f := by
    rw [← map_snd_cycPairs l, List.map_map]
    rfl
  rw [e1, e2, ((List.rotate_perm l 1).map f).sum_eq]

variable (G) in
/-- **A simple cycle** of `G`: distinct vertices, at least three, consecutive ones adjacent. -/
def SCyc (l : List V) : Prop := l.Nodup ∧ 3 ≤ l.length ∧ ∀ p ∈ cycPairs l, G.Adj p.1 p.2

/-- The edges of a simple cycle are distinct. -/
theorem edge_inj {l : List V} (hl : l.Nodup) (h3 : 3 ≤ l.length) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length)
    (h : s(l[i], l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) =
      s(l[j], l[(j + 1) % l.length]'(Nat.mod_lt _ (by omega)))) : i = j := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact (hl.getElem_inj_iff).mp h1
  · have e1 := (hl.getElem_inj_iff).mp h1
    have e2 := (hl.getElem_inj_iff).mp h2
    rw [mod_succ_eq hj] at e1
    rw [mod_succ_eq hi] at e2
    split_ifs at e1 e2 <;> omega

/-- The edges of a simple cycle at the vertex `l_k` join it to its two neighbours on the cycle. -/
theorem zedge_at {l : List V} (hl : l.Nodup) {k : ℕ} (hk : k < l.length) {x : V} {p : V × V}
    (hp : p ∈ cycPairs l) (h : s(p.1, p.2) = s(x, l[k])) :
    x = l[(k + 1) % l.length]'(Nat.mod_lt _ (by omega)) ∨
      x = l[(k + l.length - 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  obtain ⟨j, hj, rfl⟩ := mem_cycPairs.mp hp
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- `l_j = x`, `l_{j+1} = l_k`
    right
    have e := (hl.getElem_inj_iff).mp h2
    subst e
    rw [← h1]
    dsimp only
    congr 1
    rw [mod_succ_eq hj]
    split_ifs with h3
    · rw [show 0 + l.length - 1 = j by omega, Nat.mod_eq_of_lt hj]
    · rw [show j + 1 + l.length - 1 = j + l.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · -- `l_j = l_k`, `l_{j+1} = x`
    left
    have e := (hl.getElem_inj_iff).mp h1
    rw [← h2]
    subst e
    rfl

theorem mem_cycPairs_of_rotate {l : List V} {k : ℕ} {p : V × V} (h : p ∈ cycPairs (l.rotate k)) :
    p ∈ cycPairs l := by
  obtain ⟨i, hi, rfl⟩ := mem_cycPairs.mp h
  have hn : (l.rotate k).length = l.length := List.length_rotate l k
  have hi' : i < l.length := by omega
  rw [mem_cycPairs]
  refine ⟨(i + k) % l.length, Nat.mod_lt _ (by omega), ?_⟩
  have e1 : (l.rotate k)[i] = l[(i + k) % l.length]'(Nat.mod_lt _ (by omega)) := List.getElem_rotate ..
  have e2 : (l.rotate k)[(i + 1) % (l.rotate k).length]'(Nat.mod_lt _ (by omega)) =
      l[((i + k) % l.length + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
    rw [List.getElem_rotate]
    congr 1
    rw [hn, Nat.mod_add_mod, Nat.mod_add_mod, show i + 1 + k = i + k + 1 by omega]
  rw [e1, e2]

theorem mem_cycPairs_rotate (l : List V) (k : ℕ) (p : V × V) : p ∈ cycPairs (l.rotate k) ↔ p ∈ cycPairs l := by
  constructor
  · exact mem_cycPairs_of_rotate
  · intro h
    rcases Nat.eq_zero_or_pos l.length with h0 | hpos
    · rw [List.length_eq_zero_iff] at h0
      subst h0
      simp [cycPairs] at h
    · have e : (l.rotate k).rotate (l.length - k % l.length) = l := by
        rw [List.rotate_rotate]
        have : k + (l.length - k % l.length) = l.length * (k / l.length + 1) := by
          have := Nat.mod_add_div k l.length
          have := Nat.mod_lt k hpos
          rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [this, List.rotate_length_mul]
      rw [← e] at h
      exact mem_cycPairs_of_rotate h

theorem SCyc.rotate {l : List V} (h : SCyc G l) (k : ℕ) : SCyc G (l.rotate k) := by
  refine ⟨List.nodup_rotate.mpr h.1, by rw [List.length_rotate]; exact h.2.1, fun p hp => ?_⟩
  exact h.2.2 p ((mem_cycPairs_rotate l k p).mp hp)

end Kepler.Complete
