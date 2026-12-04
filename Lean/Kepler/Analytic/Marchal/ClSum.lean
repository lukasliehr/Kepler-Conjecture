import Kepler.Analytic.Marchal.Cell2

/-!
# The dihedral angles along an edge of length `< √8` add up to exactly `2π`

At the midpoint `m` of an edge `u v` (`u, v ∈ V`, `|u - v| < √8`) the tangent cones of the cells containing `u` and
`v` cover space: a direction `y` with `m + y ∉ Forb V u v` lies in the tangent cone `K2m` of the 2-cell
(`tcone_C2_mid`), and a direction with `m + y` in the wedge `wedge u v p q` of a 3- or 4-cell `tetra u v p q` lies in
the tangent cone `wedgeA (v - u) (p - u) (q - u)` of that cell (`tcone_tetra_mid`). With `locCone_mid` and
`cells_aedisjoint`, `sum_solid_eq` gives **`dih_sum_eq`**: `Σ_{X ∋ u, v} dih X u v = 2π`.
-/

namespace Kepler.Marchal

open MeasureTheory Metric
open scoped Real

variable {V : Set R3}

theorem mem_wedgeA_of_wedge {u v p q y : R3} (h : (1 / 2 : ℝ) • (u + v) + y ∈ wedge u v p q) :
    y ∈ wedgeA (v - u) (p - u) (q - u) := by
  have em : (1 / 2 : ℝ) • (u + v) + y - u = y + (1 / 2 : ℝ) • (v - u) := by module
  obtain ⟨h1, h2⟩ := h
  rw [em, det3_add_smul_left2] at h1
  rw [em, det3_add_smul_left3] at h2
  exact ⟨h1, h2⟩

/-- **The tangent cones at the midpoint of an edge of the cells containing the edge cover space.** -/
theorem tcone_cover_mid (hV : IsPacking V) {u v : R3} (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v)
    (hd : dist u v < Real.sqrt 8) (y : R3) :
    ∃ X ∈ cells V, u ∈ X ∧ v ∈ X ∧ y ∈ tcone X ((1 / 2 : ℝ) • (u + v)) := by
  by_cases hF : (1 / 2 : ℝ) • (u + v) + y ∈ Forb V u v
  · obtain ⟨p, q, hpq, hW⟩ := hF
    have hy := mem_wedgeA_of_wedge hW
    rcases hpq with h | h
    · refine ⟨tetra u v p q, Or.inr (Or.inr (Or.inl ⟨u, v, p, q, h, rfl⟩)), mem_tetra_a _ _ _ _,
        mem_tetra_b _ _ _ _, ?_⟩
      rw [tcone_tetra_mid h.2.2.2.2.2.2.1]
      exact hy
    · refine ⟨tetra u v p q, Or.inr (Or.inr (Or.inr ⟨u, v, p, q, h, rfl⟩)), mem_tetra_a _ _ _ _,
        mem_tetra_b _ _ _ _, ?_⟩
      rw [tcone_tetra_mid h.2.2.2.2.1]
      exact hy
  · refine ⟨C2 V u v, Or.inr (Or.inl ⟨u, hu, v, hv, huv, hd, rfl⟩), Or.inr (Or.inl rfl),
      Or.inr (Or.inr rfl), ?_⟩
    rw [tcone_C2_mid huv hd]
    exact hF

/-- **The dihedral angles of the cells along an edge of length `< √8` add up to `2π`.** -/
theorem dih_sum_eq (hV : IsPacking V) {u v : R3} (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v)
    (hd : dist u v < Real.sqrt 8) (F : Finset (Set R3))
    (hF : (F : Set (Set R3)) = {X ∈ cells V | u ∈ X ∧ v ∈ X}) : ∑ X ∈ F, dih X u v = 2 * π := by
  have hmem : ∀ X, X ∈ F ↔ X ∈ cells V ∧ u ∈ X ∧ v ∈ X := fun X => by
    rw [← Finset.mem_coe, hF]
    rfl
  have hL : ∀ X ∈ F, LocCone X ((1 / 2 : ℝ) • (u + v)) := fun X hX => by
    obtain ⟨hXc, huX, hvX⟩ := (hmem X).mp hX
    exact locCone_mid hV hXc ⟨hu, huX⟩ ⟨hv, hvX⟩ huv
  have hD : ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → volume (X ∩ Y) = 0 := fun X hX Y hY hXY =>
    cells_aedisjoint hV ((hmem X).mp hX).1 ((hmem Y).mp hY).1 hXY
  have hcov : ∀ y : R3, ∃ X ∈ F, y ∈ tcone X ((1 / 2 : ℝ) • (u + v)) := fun y => by
    obtain ⟨X, hX, huX, hvX, hy⟩ := tcone_cover_mid hV hu hv huv hd y
    exact ⟨X, (hmem X).mpr ⟨hX, huX, hvX⟩, hy⟩
  have h := sum_solid_eq hL hD hcov
  have e : ∑ X ∈ F, dih X u v = (∑ X ∈ F, solid (tcone X ((1 / 2 : ℝ) • (u + v)))) / 2 := by
    rw [Finset.sum_div]
    rfl
  rw [e, h]
  ring

end Kepler.Marchal
