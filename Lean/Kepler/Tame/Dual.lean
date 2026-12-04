import Kepler.Tame.TameDef

/-!
# (C2) Tame plane graphs: a final graph with a dual solution is not tame

The test `dualOK s Y ys` reads a multiplier `y_v` (16 bits of `ys`) for every vertex `v`. A vertex with a
multiplier is a vertex of the graph without a larger face (its bound `b(p, q)` is for all its faces: `yA`) or of
the type `(5, 0, 1)` (its bound `0.6295` is for its triangles: `yT`). For every face `F` the sum `c_F` of the
multipliers of the bounds that contain `F` is at most `Y`, and

  `Y · target ≤ Σ_F (Y - c_F) d(F) + Σ_v y_v · bound_v`.

For an admissible weight `t`: `Y Σ t_F = Σ (Y - c_F) t_F + Σ c_F t_F ≥ Σ (Y - c_F) d(F) + Σ_v y_v · bound_v`,
so the sum of the weights is at least the target (`dual_sound`).

The kernel keeps the multipliers of the two kinds in two numbers with fields of 16 bits; `fld_packF` reads a
field back.
-/

set_option linter.unusedSimpArgs false

namespace Kepler.Tame

open Kepler.LP (frc sel band bor nb nth len BT frc_eq sel_true sel_false)

/-! ## Numbers with fields of 16 bits -/

/-- The number with the fields `A 0, ..., A (n - 1)`. -/
def packF (A : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => packF A n + A n * 2 ^ (16 * n)

theorem packF_lt (A : ℕ → ℕ) (hA : ∀ v, A v < 2 ^ 16) : ∀ n, packF A n < 2 ^ (16 * n) := by
  intro n
  induction n with
  | zero => simp [packF]
  | succ n ih =>
    have h1 := hA n
    have e : 2 ^ (16 * (n + 1)) = 2 ^ 16 * 2 ^ (16 * n) := by
      rw [Nat.mul_succ, pow_add, Nat.mul_comm]
    show packF A n + A n * 2 ^ (16 * n) < 2 ^ (16 * (n + 1))
    rw [e]
    have h2 : A n * 2 ^ (16 * n) ≤ (2 ^ 16 - 1) * 2 ^ (16 * n) := Nat.mul_le_mul_right _ (by omega)
    have h3 : (2 ^ 16 - 1) * 2 ^ (16 * n) + 2 ^ (16 * n) = 2 ^ 16 * 2 ^ (16 * n) := by
      have : (2 : ℕ) ^ 16 - 1 + 1 = 2 ^ 16 := by norm_num
      calc (2 ^ 16 - 1) * 2 ^ (16 * n) + 2 ^ (16 * n) = (2 ^ 16 - 1 + 1) * 2 ^ (16 * n) := by ring
        _ = 2 ^ 16 * 2 ^ (16 * n) := by rw [this]
    omega

theorem fld_eq (t i : ℕ) : fld t i = t / 2 ^ (16 * i) % 2 ^ 16 := by
  show Nat.land (Nat.shiftRight t (Nat.mul 16 i)) 65535 = _
  rw [nland, nshr, nmul, Nat.shiftRight_eq_div_pow]
  have e : (65535 : ℕ) = 2 ^ 16 - 1 := by norm_num
  rw [e, Nat.and_two_pow_sub_one_eq_mod]

theorem fld_lt (t i : ℕ) : fld t i < 2 ^ 16 := by
  rw [fld_eq]
  exact Nat.mod_lt _ (by norm_num)

/-- A field of a number with fields. -/
theorem fld_packF (A : ℕ → ℕ) (hA : ∀ v, A v < 2 ^ 16) : ∀ n v, v < n → fld (packF A n) v = A v := by
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ih =>
    intro v hv
    rw [fld_eq]
    show (packF A n + A n * 2 ^ (16 * n)) / 2 ^ (16 * v) % 2 ^ 16 = A v
    rcases Nat.lt_or_ge v n with h | h
    · have e : 2 ^ (16 * n) = 2 ^ (16 * v) * (2 ^ 16 * 2 ^ (16 * (n - v - 1))) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      have e2 : A n * 2 ^ (16 * n) = 2 ^ (16 * v) * (A n * 2 ^ (16 * (n - v - 1)) * 2 ^ 16) := by
        rw [e]
        ring
      rw [e2, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_right, ← fld_eq]
      exact ih v h
    · have hvn : v = n := by omega
      subst hvn
      rw [Nat.mul_comm (A v), Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (packF_lt A hA v), Nat.zero_add]
      exact Nat.mod_eq_of_lt (hA v)

/-! ## The multipliers -/

/-- The multiplier of the vertex `v` if its bound is for all its faces. -/
noncomputable def yA (s : PG) (ys v : ℕ) : ℕ := if tR v s.fin = 0 then fld ys v else 0

/-- The multiplier of the vertex `v` if its bound is for its triangles. -/
noncomputable def yT (s : PG) (ys v : ℕ) : ℕ := if tR v s.fin = 0 then 0 else fld ys v

/-- The sum of the multipliers times the bounds, over the vertices below `n`. -/
noncomputable def bsum (s : PG) (ys : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bsum s ys n + (yA s ys n * bOf (tP n s.fin) (tQ n s.fin) + yT s ys n * A501)

theorem yA_lt (s : PG) (ys v : ℕ) : yA s ys v < 2 ^ 16 := by
  unfold yA
  split_ifs
  · exact fld_lt ys v
  · norm_num

theorem yT_lt (s : PG) (ys v : ℕ) : yT s ys v < 2 ^ 16 := by
  unfold yT
  split_ifs
  · norm_num
  · exact fld_lt ys v

theorem dualVerts_succ (s : PG) (ys n ya yt b : ℕ) (K : ℕ → ℕ → ℕ → Bool) :
    dualVerts s ys (n + 1) ya yt b K =
      frc (fld ys n) fun y =>
        sel (Nat.beq y 0) (dualVerts s ys n ya yt b K)
          (sel (Nat.blt n s.nv)
            (vdata s n fun p q r _ _ =>
              sel (Nat.beq r 0)
                (dualVerts s ys n (Nat.add ya (Nat.shiftLeft y (Nat.mul 16 n))) yt
                  (Nat.add b (Nat.mul y (bOf p q))) K)
                (sel (band (Nat.beq p 5) (band (Nat.beq q 0) (Nat.beq r 1)))
                  (dualVerts s ys n ya (Nat.add yt (Nat.shiftLeft y (Nat.mul 16 n)))
                    (Nat.add b (Nat.mul y A501)) K)
                  false))
            false) := rfl

/-- **The loop over the vertices.** -/
theorem dualVerts_spec (s : PG) (ys : ℕ) (hfin : ∀ f ∈ s.fin, f.WF) (hnon : ∀ f ∈ s.non, f.WF) :
    ∀ n, n ≤ 16 → ∀ (ya yt b : ℕ) (K : ℕ → ℕ → ℕ → Bool), dualVerts s ys n ya yt b K = true →
      K (ya + packF (yA s ys) n) (yt + packF (yT s ys) n) (b + bsum s ys n) = true ∧
        ∀ v, v < n → fld ys v ≠ 0 → v < s.nv ∧
          (tR v s.fin = 0 ∨ (tP v s.fin = 5 ∧ tQ v s.fin = 0 ∧ tR v s.fin = 1)) := by
  intro n
  induction n with
  | zero =>
    intro _ ya yt b K h
    exact ⟨h, fun v hv => absurd hv (Nat.not_lt_zero v)⟩
  | succ n ih =>
    intro hn ya yt b K h
    rw [dualVerts_succ, frc_eq] at h
    have step : ∀ (ya' yt' b' : ℕ), dualVerts s ys n ya' yt' b' K = true →
        ya' + packF (yA s ys) n = ya + packF (yA s ys) (n + 1) →
        yt' + packF (yT s ys) n = yt + packF (yT s ys) (n + 1) →
        b' + bsum s ys n = b + bsum s ys (n + 1) →
        (fld ys n ≠ 0 → n < s.nv ∧ (tR n s.fin = 0 ∨ (tP n s.fin = 5 ∧ tQ n s.fin = 0 ∧ tR n s.fin = 1))) →
        K (ya + packF (yA s ys) (n + 1)) (yt + packF (yT s ys) (n + 1)) (b + bsum s ys (n + 1)) = true ∧
          ∀ v, v < n + 1 → fld ys v ≠ 0 → v < s.nv ∧
            (tR v s.fin = 0 ∨ (tP v s.fin = 5 ∧ tQ v s.fin = 0 ∧ tR v s.fin = 1)) := by
      intro ya' yt' b' h' e1 e2 e3 hv
      obtain ⟨h1, h2⟩ := ih (by omega) ya' yt' b' K h'
      rw [e1, e2, e3] at h1
      refine ⟨h1, fun v hvn hne => ?_⟩
      rcases Nat.lt_or_ge v n with h0 | h0
      · exact h2 v h0 hne
      · have : v = n := by omega
        rw [this] at hne ⊢
        exact hv hne
    have eA : packF (yA s ys) (n + 1) = packF (yA s ys) n + yA s ys n * 2 ^ (16 * n) := rfl
    have eT : packF (yT s ys) (n + 1) = packF (yT s ys) n + yT s ys n * 2 ^ (16 * n) := rfl
    have eB : bsum s ys (n + 1) =
        bsum s ys n + (yA s ys n * bOf (tP n s.fin) (tQ n s.fin) + yT s ys n * A501) := rfl
    by_cases hy : fld ys n = 0
    · rw [beq_true hy, sel_true] at h
      have hA0 : yA s ys n = 0 := by unfold yA; rw [hy]; simp
      have hT0 : yT s ys n = 0 := by unfold yT; rw [hy]; simp
      refine step ya yt b h ?_ ?_ ?_ (fun hne => absurd hy hne)
      · rw [eA, hA0]; omega
      · rw [eT, hT0]; omega
      · rw [eB, hA0, hT0]; omega
    · rw [beq_false hy, sel_false] at h
      by_cases hlt : n < s.nv
      · rw [blt_true hlt, sel_true, vdata_eq s n (by omega) hfin hnon] at h
        by_cases hr : tR n s.fin = 0
        · rw [beq_true hr, sel_true] at h
          have hA0 : yA s ys n = fld ys n := by unfold yA; rw [if_pos hr]
          have hT0 : yT s ys n = 0 := by unfold yT; rw [if_pos hr]
          refine step _ _ _ h ?_ ?_ ?_ (fun _ => ⟨hlt, Or.inl hr⟩)
          · rw [eA, hA0, nadd, nshl, nmul, Nat.shiftLeft_eq]; omega
          · rw [eT, hT0]; omega
          · rw [eB, hA0, hT0, nadd, nmul]; omega
        · rw [beq_false hr, sel_false] at h
          cases hc : band (Nat.beq (tP n s.fin) 5) (band (Nat.beq (tQ n s.fin) 0) (Nat.beq (tR n s.fin) 1)) with
          | false =>
            rw [hc, sel_false] at h
            exact absurd h (by simp)
          | true =>
            rw [hc, sel_true] at h
            obtain ⟨c1, c23⟩ := band_true hc
            obtain ⟨c2, c3⟩ := band_true c23
            have hA0 : yA s ys n = 0 := by unfold yA; rw [if_neg hr]
            have hT0 : yT s ys n = fld ys n := by unfold yT; rw [if_neg hr]
            refine step _ _ _ h ?_ ?_ ?_
              (fun _ => ⟨hlt, Or.inr ⟨(nbeq_iff _ _).mp c1, (nbeq_iff _ _).mp c2, (nbeq_iff _ _).mp c3⟩⟩)
            · rw [eA, hA0]; omega
            · rw [eT, hT0, nadd, nshl, nmul, Nat.shiftLeft_eq]; omega
            · rw [eB, hA0, hT0, nadd, nmul]; omega
      · rw [blt_false hlt, sel_false] at h
        exact absurd h (by simp)

/-! ## The loop over the faces -/

/-- The sum of the multipliers of the bounds that contain the face `f`. -/
noncomputable def cF (ya yt : ℕ) (f : Face) : ℕ :=
  sumFld ya f.vs + if f.len ≤ 3 then sumFld yt f.vs else 0

/-- The sum of `(Y - c_F) d(F)` over the faces. -/
noncomputable def dSum (Y ya yt : ℕ) : List Face → ℕ
  | [] => 0
  | f :: fs => (Y - cF ya yt f) * dW f.len + dSum Y ya yt fs

theorem dualFaces_spec (Y ya yt : ℕ) : ∀ (fs : List Face) (tot : ℕ) (K : ℕ → Bool),
    dualFaces Y ya yt fs tot K = true →
      (∀ f ∈ fs, cF ya yt f ≤ Y) ∧ K (tot + dSum Y ya yt fs) = true := by
  intro fs
  induction fs with
  | nil =>
    intro tot K h
    exact ⟨fun f hf => absurd hf List.not_mem_nil, h⟩
  | cons f fs ih =>
    intro tot K h
    have e : dualFaces Y ya yt (f :: fs) tot K =
        frc (Nat.add (sumFld ya f.vs) (sel (Nat.ble f.len 3) (sumFld yt f.vs) 0)) fun c =>
          sel (Nat.ble c Y) (dualFaces Y ya yt fs (Nat.add tot (Nat.mul (Nat.sub Y c) (dW f.len))) K) false := rfl
    rw [e, frc_eq] at h
    have ec : Nat.add (sumFld ya f.vs) (sel (Nat.ble f.len 3) (sumFld yt f.vs) 0) = cF ya yt f := by
      unfold cF
      by_cases h3 : f.len ≤ 3
      · rw [ble_true h3, sel_true, if_pos h3]
        rfl
      · rw [ble_false h3, sel_false, if_neg h3]
    rw [ec] at h
    by_cases hle : cF ya yt f ≤ Y
    · rw [ble_true hle, sel_true] at h
      obtain ⟨h1, h2⟩ := ih _ K h
      refine ⟨fun g hg => ?_, ?_⟩
      · rcases List.mem_cons.mp hg with h0 | h0
        · rw [h0]; exact hle
        · exact h1 g h0
      · have e2 : Nat.add tot (Nat.mul (Nat.sub Y (cF ya yt f)) (dW f.len)) + dSum Y ya yt fs =
            tot + dSum Y ya yt (f :: fs) := by
          show tot + (Y - cF ya yt f) * dW f.len + dSum Y ya yt fs =
            tot + ((Y - cF ya yt f) * dW f.len + dSum Y ya yt fs)
          omega
        rw [← e2]
        exact h2
    · rw [ble_false hle, sel_false] at h
      exact absurd h (by simp)

theorem sumFld_cons (t v : ℕ) (l : List ℕ) : sumFld t (v :: l) = fld t v + sumFld t l := rfl

theorem sumFld_packF (A : ℕ → ℕ) (hA : ∀ v, A v < 2 ^ 16) (l : List ℕ) (hl : ∀ v ∈ l, v < 16) :
    sumFld (packF A 16) l = (l.map A).sum := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [sumFld_cons, fld_packF A hA 16 v (hl v List.mem_cons_self),
      ih fun u hu => hl u (List.mem_cons_of_mem _ hu)]
    simp

/-! ## The inequality -/

/-- The sum of `c(F) t_F` over the faces. -/
def fsum (c : Face → ℝ) : List Face → List ℝ → ℝ
  | f :: fs, t :: ts => c f * t + fsum c fs ts
  | _, _ => 0

theorem fsum_cons (c : Face → ℝ) (f : Face) (fs : List Face) (t : ℝ) (ts : List ℝ) :
    fsum c (f :: fs) (t :: ts) = c f * t + fsum c fs ts := rfl

theorem total_ge (Y ya yt : ℕ) : ∀ (fs : List Face) (ts : List ℝ), Adm fs ts → (∀ f ∈ fs, f.WF) →
    (∀ f ∈ fs, cF ya yt f ≤ Y) →
    (dSum Y ya yt fs : ℝ) + fsum (fun f => (cF ya yt f : ℝ)) fs ts ≤ (Y : ℝ) * wsum (fun _ => true) fs ts := by
  intro fs
  induction fs with
  | nil => intro ts _ _ _; simp [dSum, fsum, wsum]
  | cons f fs ih =>
    intro ts h hwf hc
    obtain ⟨t, ts', rfl, h1, h2⟩ := adm_cons h
    have h3 := ih ts' h2 (fun g hg => hwf g (List.mem_cons_of_mem _ hg))
      (fun g hg => hc g (List.mem_cons_of_mem _ hg))
    have hcf := hc f List.mem_cons_self
    have hlen : f.len = f.vs.length := Face.len_eq (hwf f List.mem_cons_self)
    show (((Y - cF ya yt f) * dW f.len + dSum Y ya yt fs : ℕ) : ℝ) +
      ((cF ya yt f : ℝ) * t + fsum (fun f => (cF ya yt f : ℝ)) fs ts') ≤
      (Y : ℝ) * ((if (fun _ => true) f = true then t else 0) + wsum (fun _ => true) fs ts')
    rw [hlen]
    simp only [if_true]
    push_cast [Nat.cast_sub hcf]
    have h4 : (0 : ℝ) ≤ (Y : ℝ) - (cF ya yt f : ℝ) := by
      have : (cF ya yt f : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hcf
      linarith
    have h5 := mul_le_mul_of_nonneg_left h1 h4
    nlinarith [h5, h3]

theorem sum_ite_eq_le (α : ℕ → ℝ) (hα : ∀ v, 0 ≤ α v) (u : ℕ) : ∀ L : List ℕ, L.Nodup →
    (L.map fun v => if v = u then α v else 0).sum ≤ α u := by
  intro L
  induction L with
  | nil => intro _; simpa using hα u
  | cons a L ih =>
    intro hn
    have hn' := List.nodup_cons.mp hn
    rw [List.map_cons, List.sum_cons]
    by_cases ha : a = u
    · have hz : (L.map fun v => if v = u then α v else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        have : v ≠ u := fun e => hn'.1 (ha ▸ e ▸ hv)
        simp [this]
      rw [hz, if_pos ha, ha]
      simp
    · rw [if_neg ha]
      have := ih hn'.2
      linarith

/-- The multipliers of the vertices of a face, over the list `L` of vertices without repetition, are at most
the sum over the list of the vertices of the face. -/
theorem sum_mem_le (α : ℕ → ℝ) (hα : ∀ v, 0 ≤ α v) (L : List ℕ) (hn : L.Nodup) : ∀ l : List ℕ,
    (L.map fun v => if v ∈ l then α v else 0).sum ≤ (l.map α).sum := by
  intro l
  induction l with
  | nil => simp
  | cons u l ih =>
    have h1 : (L.map fun v => if v ∈ u :: l then α v else 0).sum ≤
        (L.map fun v => (if v = u then α v else 0) + (if v ∈ l then α v else 0)).sum := by
      apply List.sum_le_sum
      intro v _
      have hnn : (0 : ℝ) ≤ (if v ∈ l then α v else 0) := by
        split_ifs
        · exact hα v
        · exact le_refl 0
      by_cases hvu : v = u
      · rw [if_pos (by rw [hvu]; exact List.mem_cons_self), if_pos hvu]
        linarith
      · by_cases hvl : v ∈ l
        · rw [if_pos (List.mem_cons_of_mem _ hvl), if_neg hvu, if_pos hvl]
          linarith
        · have hnm : v ∉ u :: l := by
            intro hm
            rcases List.mem_cons.mp hm with h0 | h0
            · exact hvu h0
            · exact hvl h0
          rw [if_neg hnm, if_neg hvu, if_neg hvl]
          linarith
    rw [List.sum_map_add] at h1
    have h2 := sum_ite_eq_le α hα u L hn
    rw [List.map_cons, List.sum_cons]
    linarith

/-- The sum of `c(F) t_F` is at least the sum over the vertices of the multipliers times the weights at the
vertices. -/
theorem fsum_ge (A T : ℕ → ℕ) (L : List ℕ) (hn : L.Nodup) : ∀ (fs : List Face) (ts : List ℝ), Adm fs ts →
    (L.map fun v => (A v : ℝ) * wsum (atV v) fs ts).sum + (L.map fun v => (T v : ℝ) * wsum (triV v) fs ts).sum ≤
      fsum (fun f => (((f.vs.map A).sum + if f.vs.length ≤ 3 then (f.vs.map T).sum else 0 : ℕ) : ℝ)) fs ts := by
  intro fs
  induction fs with
  | nil => intro ts _; simp [wsum, fsum]
  | cons f fs ih =>
    intro ts h
    obtain ⟨t, ts', rfl, h1, h2⟩ := adm_cons h
    have h3 := ih ts' h2
    have ht : (0 : ℝ) ≤ t := le_trans (Nat.cast_nonneg _) h1
    have eA : (L.map fun v => (A v : ℝ) * wsum (atV v) (f :: fs) (t :: ts')).sum =
        t * (L.map fun v => if v ∈ f.vs then (A v : ℝ) else 0).sum +
          (L.map fun v => (A v : ℝ) * wsum (atV v) fs ts').sum := by
      rw [← List.sum_map_mul_left, ← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro v _
      rw [wsum_cons]
      by_cases hm : v ∈ f.vs
      · simp [atV, hm]; ring
      · simp [atV, hm]
    have eT : (L.map fun v => (T v : ℝ) * wsum (triV v) (f :: fs) (t :: ts')).sum =
        t * (L.map fun v => if v ∈ f.vs ∧ f.vs.length ≤ 3 then (T v : ℝ) else 0).sum +
          (L.map fun v => (T v : ℝ) * wsum (triV v) fs ts').sum := by
      rw [← List.sum_map_mul_left, ← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro v _
      rw [wsum_cons]
      by_cases hm : v ∈ f.vs ∧ f.vs.length ≤ 3
      · simp [triV, hm]; ring
      · simp [triV, hm]
    rw [eA, eT]
    show _ ≤ (((f.vs.map A).sum + if f.vs.length ≤ 3 then (f.vs.map T).sum else 0 : ℕ) : ℝ) * t + fsum _ fs ts'
    have hA := sum_mem_le (fun v => (A v : ℝ)) (fun v => Nat.cast_nonneg _) L hn f.vs
    have hAc : ((f.vs.map fun v => (A v : ℝ)).sum) = (((f.vs.map A).sum : ℕ) : ℝ) := by
      rw [Nat.cast_list_sum, List.map_map]
      rfl
    have hT : (L.map fun v => if v ∈ f.vs ∧ f.vs.length ≤ 3 then (T v : ℝ) else 0).sum ≤
        (((if f.vs.length ≤ 3 then (f.vs.map T).sum else 0 : ℕ)) : ℝ) := by
      by_cases h3' : f.vs.length ≤ 3
      · rw [if_pos h3']
        have := sum_mem_le (fun v => (T v : ℝ)) (fun v => Nat.cast_nonneg _) L hn f.vs
        have hTc : ((f.vs.map fun v => (T v : ℝ)).sum) = (((f.vs.map T).sum : ℕ) : ℝ) := by
          rw [Nat.cast_list_sum, List.map_map]
          rfl
        rw [hTc] at this
        simpa [h3'] using this
      · rw [if_neg h3']
        simp [h3']
    rw [hAc] at hA
    rw [Nat.cast_add]
    have pA := mul_le_mul_of_nonneg_left hA ht
    have pT := mul_le_mul_of_nonneg_left hT ht
    linarith

theorem bsum_eq (s : PG) (ys : ℕ) : ∀ n, (bsum s ys n : ℝ) =
    ((List.range n).map fun v => (yA s ys v : ℝ) * (bOf (tP v s.fin) (tQ v s.fin) : ℝ) +
      (yT s ys v : ℝ) * (A501 : ℝ)).sum := by
  intro n
  induction n with
  | zero => simp [bsum]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    show (((bsum s ys n + (yA s ys n * bOf (tP n s.fin) (tQ n s.fin) + yT s ys n * A501) : ℕ)) : ℝ) = _
    push_cast
    rw [ih]
    simp

/-- **A final graph with a dual solution is not tame.** -/
theorem dual_sound {M : ℕ} {s : PG} {Y ys : ℕ} (hw : s.WF M) (h : dualOK s Y ys = true) (ht : Tame s) :
    False := by
  unfold dualOK at h
  obtain ⟨hY, h2⟩ := band_true h
  have hYpos : 0 < Y := Nat.blt_eq.mp hY
  have hfin : ∀ f ∈ s.fin, f.WF := fun f hf => (hw.fin f hf).1
  obtain ⟨h3, hv⟩ := dualVerts_spec s ys hfin (fun f hf => (hw.non f hf).1) 16 (Nat.le_refl _) 0 0 0 _ h2
  obtain ⟨hc, h4⟩ := dualFaces_spec Y _ _ s.fin 0 _ h3
  have h5 : Y * TGT ≤ 0 + dSum Y (0 + packF (yA s ys) 16) (0 + packF (yT s ys) 16) s.fin + (0 + bsum s ys 16) :=
    Nat.le_of_ble_eq_true h4
  simp only [Nat.zero_add] at h5 hc
  obtain ⟨ts, ha, hb, h501, htot⟩ := ht.wt
  have h6 := total_ge Y _ _ s.fin ts ha hfin hc
  -- the sums `c_F` in terms of the multipliers
  have hcF : ∀ f ∈ s.fin, cF (packF (yA s ys) 16) (packF (yT s ys) 16) f =
      (f.vs.map (yA s ys)).sum + if f.vs.length ≤ 3 then (f.vs.map (yT s ys)).sum else 0 := by
    intro f hf
    have hf16 := (hfin f hf).2
    unfold cF
    rw [sumFld_packF _ (yA_lt s ys) f.vs hf16, sumFld_packF _ (yT_lt s ys) f.vs hf16, Face.len_eq (hfin f hf)]
  have hfs : ∀ (fs : List Face) (ts : List ℝ), (∀ f ∈ fs, cF (packF (yA s ys) 16) (packF (yT s ys) 16) f =
      (f.vs.map (yA s ys)).sum + if f.vs.length ≤ 3 then (f.vs.map (yT s ys)).sum else 0) →
      fsum (fun f => (cF (packF (yA s ys) 16) (packF (yT s ys) 16) f : ℝ)) fs ts =
        fsum (fun f => (((f.vs.map (yA s ys)).sum +
          if f.vs.length ≤ 3 then (f.vs.map (yT s ys)).sum else 0 : ℕ) : ℝ)) fs ts := by
    intro fs
    induction fs with
    | nil => intro ts _; simp [fsum]
    | cons f fs ih =>
      intro ts hh
      cases ts with
      | nil => simp [fsum]
      | cons t ts' =>
        have e1 := ih ts' fun g hg => hh g (List.mem_cons_of_mem _ hg)
        have e2 := hh f List.mem_cons_self
        rw [fsum_cons, fsum_cons, e1]
        simp only [e2]
  rw [hfs s.fin ts hcF] at h6
  have h7 := fsum_ge (yA s ys) (yT s ys) (List.range 16) List.nodup_range s.fin ts ha
  -- the bounds at the vertices
  have h8 : ((List.range 16).map fun v => (yA s ys v : ℝ) * (bOf (tP v s.fin) (tQ v s.fin) : ℝ) +
      (yT s ys v : ℝ) * (A501 : ℝ)).sum ≤
      ((List.range 16).map fun v => (yA s ys v : ℝ) * wsum (atV v) s.fin ts).sum +
        ((List.range 16).map fun v => (yT s ys v : ℝ) * wsum (triV v) s.fin ts).sum := by
    rw [← List.sum_map_add]
    apply List.sum_le_sum
    intro v hv16
    have hv16' : v < 16 := List.mem_range.mp hv16
    by_cases hy : fld ys v = 0
    · have hA0 : yA s ys v = 0 := by unfold yA; rw [hy]; simp
      have hT0 : yT s ys v = 0 := by unfold yT; rw [hy]; simp
      rw [hA0, hT0]
      simp
    · obtain ⟨hvn, hty⟩ := hv v hv16' hy
      by_cases hr : tR v s.fin = 0
      · have hT0 : yT s ys v = 0 := by unfold yT; rw [if_pos hr]
        have := hb v hvn hr
        rw [hT0]
        have hnn : (0 : ℝ) ≤ (yA s ys v : ℝ) := Nat.cast_nonneg _
        have := mul_le_mul_of_nonneg_left this hnn
        simp
        linarith
      · have hA0 : yA s ys v = 0 := by unfold yA; rw [if_neg hr]
        rcases hty with h0 | ⟨c1, c2, c3⟩
        · exact absurd h0 hr
        · have := h501 v hvn c1 c2 c3
          rw [hA0]
          have hnn : (0 : ℝ) ≤ (yT s ys v : ℝ) := Nat.cast_nonneg _
          have := mul_le_mul_of_nonneg_left this hnn
          simp
          linarith
  rw [← bsum_eq] at h8
  have h9 : ((Y * TGT : ℕ) : ℝ) ≤ ((dSum Y (packF (yA s ys) 16) (packF (yT s ys) 16) s.fin + bsum s ys 16 : ℕ) : ℝ) := by
    exact_mod_cast h5
  push_cast at h9
  have hYr : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hYpos
  have h10 : (Y : ℝ) * (TGT : ℝ) ≤ (Y : ℝ) * wsum (fun _ => true) s.fin ts := by linarith
  have h11 := le_of_mul_le_mul_left h10 hYr
  linarith

end Kepler.Tame
