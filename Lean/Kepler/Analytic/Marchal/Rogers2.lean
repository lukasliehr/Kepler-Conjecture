import Kepler.Analytic.Marchal.Rogers

/-!
# Rogers simplices: the decomposition of a pyramid over a small triangle

`face_rogers`: under the hypotheses `FaceData V b c d P` (see the module `Rogers`), the pyramid `tetra P b c d`
lies, up to a null set, in the union of the six facet cones of the ordered edges of the triangle `b c d`.
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

/-- The hypotheses on a triangle `b c d` and a point `P` for the Rogers decomposition of `tetra P b c d`. -/
structure FaceData (V : Set R3) (b c d P : R3) : Prop where
  gram : gram (c - b) (d - b) ≠ 0
  co1 : 0 ≤ ‖c - b‖ ^ 2 - ⟪c - b, d - b⟫
  co2 : 0 ≤ ‖d - b‖ ^ 2 - ⟪c - b, d - b⟫
  co3 : 0 ≤ ⟪c - b, d - b⟫
  qb : cc3 b c d ∈ voronoi V b
  qc : cc3 b c d ∈ voronoi V c
  qd : cc3 b c d ∈ voronoi V d
  Pb : P ∈ voronoi V b
  Pc : P ∈ voronoi V c
  Pd : P ∈ voronoi V d
  Pbc : dist P b = dist P c
  Pbd : dist P b = dist P d
  mbc_b : mid b c ∈ voronoi V b
  mbc_c : mid b c ∈ voronoi V c
  mbd_b : mid b d ∈ voronoi V b
  mbd_d : mid b d ∈ voronoi V d
  mcd_c : mid c d ∈ voronoi V c
  mcd_d : mid c d ∈ voronoi V d

theorem dist_mid_left (x y : R3) : dist (mid x y) x = dist (mid x y) y := by
  rw [mid, dist_eq_norm, dist_eq_norm, show (1 / 2 : ℝ) • (x + y) - x = (1 / 2 : ℝ) • (y - x) by module,
    show (1 / 2 : ℝ) • (x + y) - y = -((1 / 2 : ℝ) • (y - x)) by module, norm_neg]

/-- The degenerate tetrahedra of the decomposition. -/
def faceNull (b c d P : R3) : Set R3 :=
  tetra (cc3 b c d) b c d ∪ tetra (mid c d) (cc3 b c d) c d ∪ tetra P (mid c d) c d ∪
    tetra (mid b d) b (cc3 b c d) d ∪ tetra P b (mid b d) d ∪ tetra (mid b c) b c (cc3 b c d) ∪
    tetra P b c (mid b c)

theorem volume_faceNull (b c d P : R3) : volume (faceNull b c d P) = 0 := by
  have hq := cc3_sub b c d
  set α := ‖d - b‖ ^ 2 * (‖c - b‖ ^ 2 - ⟪c - b, d - b⟫) / (2 * gram (c - b) (d - b))
  set β := ‖c - b‖ ^ 2 * (‖d - b‖ ^ 2 - ⟪c - b, d - b⟫) / (2 * gram (c - b) (d - b))
  have hq' : cc3 b c d = b + α • (c - b) + β • (d - b) := by rw [add_assoc, ← hq]; abel
  simp only [faceNull, measure_union_null_iff]
  refine ⟨⟨⟨⟨⟨⟨volume_tetra_zero ?_, volume_tetra_zero ?_⟩, volume_tetra_zero ?_⟩, volume_tetra_zero ?_⟩,
    volume_tetra_zero ?_⟩, volume_tetra_zero ?_⟩, volume_tetra_zero ?_⟩ <;>
    simp only [hq', mid, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- **The Rogers decomposition of a pyramid over a small triangle.** -/
theorem face_rogers {V : Set R3} {b c d P : R3} (h : FaceData V b c d P) :
    tetra P b c d ⊆ faceNull b c d P ∪ (facetCone V b c ∪ facetCone V c b ∪ facetCone V c d ∪
      facetCone V d c ∪ facetCone V b d ∪ facetCone V d b) := by
  intro x hx
  have hq := cc3_sub b c d
  set α := ‖d - b‖ ^ 2 * (‖c - b‖ ^ 2 - ⟪c - b, d - b⟫) / (2 * gram (c - b) (d - b)) with hα
  set β := ‖c - b‖ ^ 2 * (‖d - b‖ ^ 2 - ⟪c - b, d - b⟫) / (2 * gram (c - b) (d - b)) with hβ
  have hG : 0 < gram (c - b) (d - b) := lt_of_le_of_ne (gram_nonneg' _ _) (Ne.symm h.gram)
  have hα0 : 0 ≤ α := by rw [hα]; exact div_nonneg (mul_nonneg (by positivity) h.co1) (by positivity)
  have hβ0 : 0 ≤ β := by rw [hβ]; exact div_nonneg (mul_nonneg (by positivity) h.co2) (by positivity)
  have hαβ : α + β ≤ 1 := by
    have e : 1 - α - β = ⟪c - b, d - b⟫ * ‖(d - b) - (c - b)‖ ^ 2 / (2 * gram (c - b) (d - b)) := by
      rw [hα, hβ, norm_sub_sq_real (d - b) (c - b), real_inner_comm (c - b) (d - b)]
      have hG0 := h.gram
      field_simp
      unfold gram
      ring
    have : 0 ≤ 1 - α - β := by rw [e]; exact div_nonneg (mul_nonneg h.co3 (by positivity)) (by positivity)
    linarith
  have hq' : cc3 b c d = b + α • (c - b) + β • (d - b) := by rw [add_assoc, ← hq]; abel
  -- distances
  have qbc : dist (cc3 b c d) b = dist (cc3 b c d) c := by rw [dist_cc3_v h.gram]; rfl
  have qbd : dist (cc3 b c d) b = dist (cc3 b c d) d := by rw [dist_cc3_w h.gram]; rfl
  have mbc := dist_mid_left b c
  have mbd := dist_mid_left b d
  have mcd := dist_mid_left c d
  -- the circumcentre lies in the pyramid
  have hqT : cc3 b c d ∈ tetra P b c d := by
    refine ⟨0, 1 - α - β, α, β, le_rfl, by linarith, hα0, hβ0, by ring, ?_⟩
    rw [hq']
    simp only [zero_smul, zero_add, smul_sub, sub_smul, one_smul]
    abel
  have F1 : ∀ z, z ∈ facetCone V b c → z ∈ facetCone V b c ∪ facetCone V c b ∪ facetCone V c d ∪
      facetCone V d c ∪ facetCone V b d ∪ facetCone V d b := fun z hz => by simp [hz]
  rcases tetra_stellar hqT hx with h1 | h1 | h1 | h1
  · left; simp [faceNull, h1]
  · -- the edge `c d`
    have hm : mid c d ∈ tetra P (cc3 b c d) c d :=
      ⟨0, 0, 1 / 2, 1 / 2, le_rfl, le_rfl, by norm_num, by norm_num, by norm_num, by simp [mid, smul_add]⟩
    rcases tetra_stellar hm h1 with h2 | h2 | h2 | h2
    · left; simp [faceNull, h2]
    · left; simp [faceNull, h2]
    · right
      have := tetra_sub_facetCone (x1 := c) h.Pd h.qd h.mcd_d (by rw [← h.Pbd, h.Pbc])
        (by rw [← qbd, qbc]) mcd.symm h2
      simp [this]
    · right
      rw [tetra_swap34] at h2
      have := tetra_sub_facetCone (x1 := d) h.Pc h.qc h.mcd_c (by rw [← h.Pbc, h.Pbd])
        (by rw [← qbc, qbd]) mcd h2
      simp [this]
  · -- the edge `b d`
    have hm : mid b d ∈ tetra P b (cc3 b c d) d :=
      ⟨0, 1 / 2, 0, 1 / 2, le_rfl, by norm_num, le_rfl, by norm_num, by norm_num, by simp [mid, smul_add]⟩
    rcases tetra_stellar hm h1 with h2 | h2 | h2 | h2
    · left; simp [faceNull, h2]
    · right
      rw [tetra_swap23] at h2
      have := tetra_sub_facetCone (x1 := b) h.Pd h.qd h.mbd_d h.Pbd.symm qbd.symm mbd.symm h2
      simp [this]
    · left; simp [faceNull, h2]
    · right
      rw [tetra_swap23, tetra_swap34] at h2
      have := tetra_sub_facetCone (x1 := d) h.Pb h.qb h.mbd_b h.Pbd qbd mbd h2
      simp [this]
  · -- the edge `b c`
    have hm : mid b c ∈ tetra P b c (cc3 b c d) :=
      ⟨0, 1 / 2, 1 / 2, 0, le_rfl, by norm_num, by norm_num, le_rfl, by norm_num, by simp [mid, smul_add]⟩
    rcases tetra_stellar hm h1 with h2 | h2 | h2 | h2
    · left; simp [faceNull, h2]
    · right
      rw [tetra_swap34, tetra_swap23] at h2
      have := tetra_sub_facetCone (x1 := b) h.Pc h.qc h.mbc_c h.Pbc.symm qbc.symm mbc.symm h2
      simp [this]
    · right
      rw [tetra_swap23, tetra_swap34, tetra_swap23] at h2
      have := tetra_sub_facetCone (x1 := c) h.Pb h.qb h.mbc_b h.Pbc qbc mbc h2
      simp [this]
    · left; simp [faceNull, h2]

end Kepler.Marchal
