import Kepler.Analytic.Marchal.ClSide

/-!
# The leaves of an edge, sorted by angle

`LeafSeq V u₀ u₁ F`: the leaves `v j` (`j ∈ ℤ`, period `n > 0`) of the edge `u₀ u₁` with lifted angles `θ j` about
the edge in the frame `F`: `θ` strictly increasing, `θ (j + n) = θ j + 2π`, every leaf at every lifted angle is some
`(v j, θ j)` (`all`). It exists as soon as there is a leaf (`exists_leafSeq`): sort the angles `F.θ (v - u₀) ∈ (-π, π]`
(distinct for distinct leaves, `leaf_angle_ne`) with `Finset.orderEmbOfFin` and extend periodically.
-/

namespace Kepler.Marchal

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

variable {V : Set R3}

/-- The leaves of the edge `u₀ u₁`, sorted by their angles about the edge, extended periodically. -/
structure LeafSeq (V : Set R3) (u0 u1 : R3) (F : Frame) where
  n : ℕ
  n_pos : 0 < n
  θ : ℤ → ℝ
  v : ℤ → R3
  mono : StrictMono θ
  per_θ : ∀ j : ℤ, θ (j + n) = θ j + 2 * π
  per_v : ∀ j : ℤ, v (j + n) = v j
  leaf : ∀ j : ℤ, IsLeafPt V u0 u1 (v j)
  rep : ∀ j : ℤ, ∃ r z : ℝ, 0 < r ∧ v j - u0 = r • F.nu (θ j) + z • F.e
  all : ∀ (w : R3) (r z t : ℝ), IsLeafPt V u0 u1 w → 0 < r → w - u0 = r • F.nu t + z • F.e →
    ∃ j : ℤ, θ j = t ∧ v j = w

theorem ediv_emod_of {n q k j : ℤ} (hn : 0 < n) (hk0 : 0 ≤ k) (hkn : k < n) (hj : j = n * q + k) :
    j / n = q ∧ j % n = k := by
  subst hj
  rw [show n * q + k = k + n * q by ring, Int.add_mul_ediv_left k q hn.ne', Int.ediv_eq_zero_of_lt hk0 hkn,
    zero_add, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hk0 hkn]
  exact ⟨rfl, rfl⟩

/-- **The leaves can be sorted by angle.** -/
theorem exists_leafSeq (hV : IsPacking V) {u0 u1 : R3} (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) {F : Frame} {L : ℝ}
    (hL : 0 < L) (hwu : u1 - u0 = L • F.e) (hne : ∃ w, IsLeafPt V u0 u1 w) : Nonempty (LeafSeq V u0 u1 F) := by
  classical
  have h01 := edge_ne hL hwu
  set S := (finite_leaves hV u0 u1).toFinset with hS
  have hmemS : ∀ w, w ∈ S ↔ IsLeafPt V u0 u1 w := fun w => Set.Finite.mem_toFinset _
  set θ0 : R3 → ℝ := fun w => F.θ (w - u0) with hθ0
  have hinj : Set.InjOn θ0 S := by
    intro w hw w' hw' heq
    by_contra hne'
    exact leaf_angle_ne hV hu0 hu1 h01 F hL hwu ((hmemS w).mp hw) ((hmemS w').mp hw') hne' heq
  have hrpos : ∀ w, IsLeafPt V u0 u1 w → 0 < F.r (w - u0) := fun w hw => by
    have hc := hw.2.1
    rw [hwu] at hc
    exact frame_r_pos F hc
  set T := S.image θ0 with hT
  set n := T.card with hn
  obtain ⟨w0, hw0⟩ := hne
  have hnpos : 0 < n := Finset.card_pos.mpr ⟨θ0 w0, Finset.mem_image_of_mem _ ((hmemS w0).mpr hw0)⟩
  set φ := T.orderEmbOfFin (rfl : T.card = n) with hφ
  have hlv : ∀ k : Fin n, ∃ w ∈ S, θ0 w = φ k := fun k => by
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem T rfl k)
    exact ⟨w, hw, he⟩
  choose lv hlvS hlvθ using hlv
  have hrange : ∀ k, -π < φ k ∧ φ k ≤ π := fun k => by
    rw [← hlvθ k]
    exact parg_mem _
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hnpos.ne'
  have hnz : (0 : ℤ) < n := by exact_mod_cast hnpos
  let idx : ℤ → Fin n := fun j => ⟨(j % n).toNat, by
    have h1 := Int.emod_nonneg j hn0
    have h2 := Int.emod_lt_of_pos j hnz
    omega⟩
  have hidx : ∀ j : ℤ, ((idx j : ℕ) : ℤ) = j % n := fun j => Int.toNat_of_nonneg (Int.emod_nonneg j hn0)
  let θ : ℤ → ℝ := fun j => φ (idx j) + 2 * π * ((j / n : ℤ) : ℝ)
  let v : ℤ → R3 := fun j => lv (idx j)
  have hmono : StrictMono θ := by
    intro j j' hjj
    have dj := Int.mul_ediv_add_emod j n
    have dj' := Int.mul_ediv_add_emod j' n
    have k0 := Int.emod_nonneg j hn0
    have k0' := Int.emod_nonneg j' hn0
    have k1' := Int.emod_lt_of_pos j' hnz
    show φ (idx j) + 2 * π * ((j / n : ℤ) : ℝ) < φ (idx j') + 2 * π * ((j' / n : ℤ) : ℝ)
    rcases lt_trichotomy (j / n) (j' / n) with hq | hq | hq
    · have hq' : ((j / n : ℤ) : ℝ) + 1 ≤ ((j' / n : ℤ) : ℝ) := by exact_mod_cast hq
      have a1 := (hrange (idx j)).2
      have a2 := (hrange (idx j')).1
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hq')]
    · have hk : j % n < j' % n := by rw [hq] at dj; linarith
      have hlt : idx j < idx j' := by
        show (idx j : ℕ) < (idx j' : ℕ)
        have e1 := hidx j
        have e2 := hidx j'
        omega
      rw [hq]
      linarith [φ.strictMono hlt]
    · exfalso
      have h1 := mul_le_mul_of_nonneg_left (show j' / n + 1 ≤ j / n by omega) hnz.le
      rw [mul_add, mul_one] at h1
      linarith
  have hper : ∀ j : ℤ, idx (j + n) = idx j ∧ (j + n) / n = j / n + 1 := by
    intro j
    have h := ediv_emod_of hnz (Int.emod_nonneg j hn0) (Int.emod_lt_of_pos j hnz)
      (show j + n = n * (j / n + 1) + j % n by have := Int.mul_ediv_add_emod j n; linarith)
    refine ⟨Fin.ext ?_, h.1⟩
    show ((j + n) % n).toNat = (j % n).toNat
    rw [h.2]
  refine ⟨⟨n, hnpos, θ, v, hmono, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    show φ (idx (j + n)) + 2 * π * (((j + n) / n : ℤ) : ℝ) = φ (idx j) + 2 * π * ((j / n : ℤ) : ℝ) + 2 * π
    rw [(hper j).1, (hper j).2]
    push_cast
    ring
  · intro j
    show lv (idx (j + n)) = lv (idx j)
    rw [(hper j).1]
  · intro j
    exact (hmemS _).mp (hlvS _)
  · intro j
    have hw := (hmemS _).mp (hlvS (idx j))
    refine ⟨F.r (lv (idx j) - u0), F.z (lv (idx j) - u0), hrpos _ hw, ?_⟩
    show lv (idx j) - u0 = F.r (lv (idx j) - u0) • F.nu (φ (idx j) + 2 * π * ((j / n : ℤ) : ℝ)) +
      F.z (lv (idx j) - u0) • F.e
    rw [Frame.nu_add_int, ← hlvθ (idx j)]
    exact frame_rep F _
  · intro w r z t hw hr hwt
    have hwS := (hmemS w).mpr hw
    have hmem : θ0 w ∈ Set.range φ := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hwS)
    obtain ⟨k, hk⟩ := hmem
    have hlvw : lv k = w := hinj (hlvS k) hwS (by rw [hlvθ k, hk])
    obtain ⟨-, -, m, hm⟩ := nu_unique F (hrpos w hw) hr ((frame_rep F (w - u0)).symm.trans hwt)
    have hd := ediv_emod_of hnz (k := (k : ℤ)) (q := m) (j := (k : ℤ) + n * m) (by positivity)
      (by exact_mod_cast k.isLt) (by ring)
    have hik : idx ((k : ℤ) + n * m) = k := by
      apply Fin.ext
      show (((k : ℤ) + n * m) % n).toNat = k
      rw [hd.2]
      exact Int.toNat_natCast k
    refine ⟨(k : ℤ) + n * m, ?_, ?_⟩
    · show φ (idx ((k : ℤ) + n * m)) + 2 * π * ((((k : ℤ) + n * m) / n : ℤ) : ℝ) = t
      rw [hik, hd.1, hk, hm]
    · show lv (idx ((k : ℤ) + n * m)) = w
      rw [hik, hlvw]

namespace LeafSeq

variable {u0 u1 : R3} {F : Frame} (Λ : LeafSeq V u0 u1 F)

theorem θ_add_mul (j m : ℤ) : Λ.θ (j + Λ.n * m) = Λ.θ j + 2 * π * m := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show j + Λ.n * ((k : ℤ) + 1) = (j + Λ.n * k) + Λ.n by ring, Λ.per_θ, ih]
    push_cast
    ring
  | pred k ih =>
    have h := Λ.per_θ (j + Λ.n * (-(k : ℤ) - 1))
    rw [show j + Λ.n * (-(k : ℤ) - 1) + Λ.n = j + Λ.n * (-(k : ℤ)) by ring, ih] at h
    push_cast at h ⊢
    linarith

theorem v_add_mul (j m : ℤ) : Λ.v (j + Λ.n * m) = Λ.v j := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih => rw [show j + Λ.n * ((k : ℤ) + 1) = (j + Λ.n * k) + Λ.n by ring, Λ.per_v, ih]
  | pred k ih =>
    have h := Λ.per_v (j + Λ.n * (-(k : ℤ) - 1))
    rw [show j + Λ.n * (-(k : ℤ) - 1) + Λ.n = j + Λ.n * (-(k : ℤ)) by ring, ih] at h
    exact h.symm

theorem θ_succ_le (j : ℤ) : Λ.θ (j + 1) ≤ Λ.θ j + 2 * π := by
  rw [← Λ.per_θ]
  exact Λ.mono.monotone (by have := Λ.n_pos; omega)

theorem θ_lt_succ (j : ℤ) : Λ.θ j < Λ.θ (j + 1) := Λ.mono (by omega)

theorem not_between {i j : ℤ} (h1 : Λ.θ i < Λ.θ j) (h2 : Λ.θ j < Λ.θ (i + 1)) : False := by
  have a := Λ.mono.lt_iff_lt.mp h1
  have b := Λ.mono.lt_iff_lt.mp h2
  omega

/-- Two indices of the same leaf differ by a multiple of `n`. -/
theorem eq_of_v_eq {j j' : ℤ} (h : Λ.v j = Λ.v j') : ∃ m : ℤ, j' = j + Λ.n * m := by
  obtain ⟨r, z, hr, hj⟩ := Λ.rep j
  obtain ⟨r', z', hr', hj'⟩ := Λ.rep j'
  rw [h] at hj
  obtain ⟨-, -, m, hm⟩ := nu_unique F hr hr' (hj.symm.trans hj')
  refine ⟨m, Λ.mono.injective ?_⟩
  rw [θ_add_mul, hm]

theorem sum_gaps : ∑ i ∈ Finset.range Λ.n, (Λ.θ ((i : ℤ) + 1) - Λ.θ i) = 2 * π := by
  have h := Finset.sum_range_sub (fun i : ℕ => Λ.θ i) Λ.n
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h
  rw [h]
  have := Λ.per_θ 0
  rw [zero_add] at this
  rw [this]
  ring

theorem reduce (j : ℤ) : ∃ i : ℕ, i < Λ.n ∧ ∃ m : ℤ, j = i + Λ.n * m := by
  have hn0 : (Λ.n : ℤ) ≠ 0 := by exact_mod_cast Λ.n_pos.ne'
  have hnz : (0 : ℤ) < Λ.n := by exact_mod_cast Λ.n_pos
  have k0 := Int.emod_nonneg j hn0
  have k1 := Int.emod_lt_of_pos j hnz
  refine ⟨(j % Λ.n).toNat, by omega, j / Λ.n, ?_⟩
  rw [Int.toNat_of_nonneg k0]
  have := Int.mul_ediv_add_emod j Λ.n
  linarith

end LeafSeq

end Kepler.Marchal
