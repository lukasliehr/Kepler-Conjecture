import Kepler.Analytic.Graph.Rot

/-!
# The rotation at a node is one cycle

For an admissible graph and a node `a`, the map `nxt a` permutes the neighbours of `a`, and **every neighbour is
reached from every other one** (`rot_one_cycle`): along an orbit of `nxt a` the angles `azim a c (nxt a c)` add up
to a positive multiple of `2π` (the azimuths from a fixed neighbour telescope, plus `2π` at each wrap), while all
the angles at `a` add up to `2π` (`angle_sum`).
-/

namespace Kepler

namespace GGraph

open Classical
open scoped Real

variable {G : GGraph}

theorem nxt_mem_nbrs (hG : G.Adm) {a b : R3} (hb : b ∈ G.nbrs a) : G.nxt a b ∈ G.nbrs a := by
  have hab := (G.mem_nbrs.mp hb).2
  exact G.mem_nbrs.mpr ⟨(hG.pre.edge_mem a _ (nxt_mem hG hab)).2.1, nxt_mem hG hab⟩

theorem prv_mem_nbrs (hG : G.Adm) {a b : R3} (hb : b ∈ G.nbrs a) : G.prv a b ∈ G.nbrs a := by
  have hab := (G.mem_nbrs.mp hb).2
  exact G.mem_nbrs.mpr ⟨(hG.pre.edge_mem a _ (prv_mem hG hab)).2.1, prv_mem hG hab⟩

theorem iter_nxt_mem (hG : G.Adm) {a b : R3} (hb : b ∈ G.nbrs a) (n : ℕ) : (G.nxt a)^[n] b ∈ G.nbrs a := by
  induction n with
  | zero => exact hb
  | succ n ih => rw [Function.iterate_succ_apply']; exact nxt_mem_nbrs hG ih

/-- Every neighbour comes back under `nxt a`. -/
theorem nxt_periodic (hG : G.Adm) {a b : R3} (hb : b ∈ G.nbrs a) : ∃ p, 0 < p ∧ (G.nxt a)^[p] b = b := by
  -- two iterates agree, by finiteness
  obtain ⟨i, -, j, -, hij, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range ((G.nbrs a).card + 1)) (t := G.nbrs a) (f := fun n => (G.nxt a)^[n] b)
    (by simp) (fun n _ => iter_nxt_mem hG hb n)
  -- cancel the smaller one with `prv`
  have cancel : ∀ m n, (G.nxt a)^[m] b = (G.nxt a)^[n] b → m ≤ n → (G.nxt a)^[n - m] b = b := by
    intro m
    induction m with
    | zero => intro n h _; simpa using h.symm
    | succ m ih =>
      intro n h hmn
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      have h' := congrArg (G.prv a) h
      rw [prv_nxt hG (G.mem_nbrs.mp (iter_nxt_mem hG hb m)).2,
        prv_nxt hG (G.mem_nbrs.mp (iter_nxt_mem hG hb n')).2] at h'
      rw [show n' + 1 - (m + 1) = n' - m by omega]
      exact ih n' h' (by omega)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact ⟨j - i, by omega, cancel i j h hlt.le⟩
  · exact ⟨i - j, by omega, cancel j i h.symm hlt.le⟩

/-- **The rotation at a node is one cycle.** -/
theorem rot_one_cycle (hG : G.Adm) {a b b' : R3} (hb : b ∈ G.nbrs a) (hb' : b' ∈ G.nbrs a) :
    ∃ n, (G.nxt a)^[n] b = b' := by
  have ha : a ∈ G.N := (hG.pre.edge_mem a b (G.mem_nbrs.mp hb).2).1
  have hi := hG.pre.edge_indep
  have hE : ∀ c ∈ G.nbrs a, G.E a c := fun c hc => (G.mem_nbrs.mp hc).2
  set S := (G.nbrs a).filter (fun c => ∃ n, (G.nxt a)^[n] b = c) with hS
  have hSsub : S ⊆ G.nbrs a := Finset.filter_subset _ _
  have hbS : b ∈ S := Finset.mem_filter.mpr ⟨hb, 0, rfl⟩
  have hnxtS : ∀ c ∈ S, G.nxt a c ∈ S := by
    intro c hc
    obtain ⟨hcN, n, rfl⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨nxt_mem_nbrs hG hcN, n + 1, by rw [Function.iterate_succ_apply']⟩
  have hprvS : ∀ c ∈ S, G.prv a c ∈ S := by
    intro c hc
    obtain ⟨hcN, n, rfl⟩ := Finset.mem_filter.mp hc
    refine Finset.mem_filter.mpr ⟨prv_mem_nbrs hG hcN, ?_⟩
    obtain ⟨p, hp, hpb⟩ := nxt_periodic hG hb
    refine ⟨n + p - 1, ?_⟩
    have e : (G.nxt a)^[n + p - 1 + 1] b = (G.nxt a)^[n] b := by
      rw [show n + p - 1 + 1 = n + p by omega, Function.iterate_add_apply, hpb]
    rw [← e, Function.iterate_succ_apply', prv_nxt hG (hE _ (iter_nxt_mem hG hb _))]
  -- the decomposition of each angle (as in `angle_sum`), with the azimuths from `b`
  have step1 : ∀ c ∈ G.nbrs a, azim a c (G.nxt a c) =
      azim a b (G.nxt a c) - azim a b c + 2 * π * (if azim a b (G.nxt a c) < azim a b c then 1 else 0) := by
    intro c hc
    have hac := hE c hc
    have hn := nxt_mem hG hac
    obtain ⟨k1, k2⟩ := azim_nxt hG hac
    have h0 := (azim_mem a c (G.nxt a c)).2
    rcases azim_add (hi a b (hE b hb)) (hi a c hac) (hi a _ hn) with h1 | h1
    · split_ifs with h
      · linarith
      · linarith
    · split_ifs with h
      · linarith
      · push Not at h
        linarith
  -- the azimuths telescope along `S`
  have tele : ∑ c ∈ S, azim a b (G.nxt a c) = ∑ c ∈ S, azim a b c := by
    refine Finset.sum_nbij' (G.nxt a) (G.prv a) hnxtS hprvS ?_ ?_ ?_
    · intro c hc; exact prv_nxt hG (hE c (hSsub hc))
    · intro c hc; exact nxt_prv hG (hE c (hSsub hc))
    · intro c _; rfl
  -- the angles along `S` add up to `2π` times the number of wraps
  set w := (S.filter (fun c => azim a b (G.nxt a c) < azim a b c)).card with hw
  have hSsum : ∑ c ∈ S, azim a c (G.nxt a c) = 2 * π * w := by
    rw [Finset.sum_congr rfl (fun c hc => step1 c (hSsub hc)), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      tele, sub_self, zero_add, ← Finset.mul_sum, Finset.sum_boole]
  have hpos : ∀ c ∈ G.nbrs a, 0 < azim a c (G.nxt a c) := fun c hc => (azim_nxt hG (hE c hc)).1
  have hSpos : 0 < ∑ c ∈ S, azim a c (G.nxt a c) :=
    Finset.sum_pos (fun c hc => hpos c (hSsub hc)) ⟨b, hbS⟩
  have hw1 : 1 ≤ w := by
    by_contra h
    push Not at h
    have : w = 0 := by omega
    rw [hSsum, this] at hSpos
    simp at hSpos
  -- the remaining angles add up to `2π - 2π w ≤ 0`, so there are none
  have htot := angle_sum hG ha
  rw [← Finset.sum_sdiff hSsub, hSsum] at htot
  by_contra hno
  push Not at hno
  have hb'S : b' ∈ G.nbrs a \ S := Finset.mem_sdiff.mpr ⟨hb', fun h => by
    obtain ⟨-, n, hn⟩ := Finset.mem_filter.mp h
    exact hno n hn⟩
  have hrest : 0 < ∑ c ∈ G.nbrs a \ S, azim a c (G.nxt a c) :=
    Finset.sum_pos (fun c hc => hpos c (Finset.mem_sdiff.mp hc).1) ⟨b', hb'S⟩
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  nlinarith [Real.pi_pos]

end GGraph

end Kepler

#print axioms Kepler.GGraph.rot_one_cycle
