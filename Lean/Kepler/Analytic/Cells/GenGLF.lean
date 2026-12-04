import Kepler.Analytic.Cells.GenSupport

/-!
# `γ₄ > 0` for the non-quarters (equation `qxpos` of Section 5.7), from `GLFVCVK4 2477216213`

Written by a script (the case split over the 64 cutoff patterns of the entries 248 to 311: each `yᵢ` below or
above `2 h₀ = 2.52`, where `L(yᵢ/2)` becomes `0`).
-/

namespace Kepler

open scoped Real

namespace Cells

open Ineq Kepler.Nonlinear

/-- The entries `GLFVCVK4 2477216213 split(i/64)`. -/
structure EntriesGLF : Prop where
  e248 : Entry0248
  e249 : Entry0249
  e250 : Entry0250
  e251 : Entry0251
  e252 : Entry0252
  e253 : Entry0253
  e254 : Entry0254
  e255 : Entry0255
  e256 : Entry0256
  e257 : Entry0257
  e258 : Entry0258
  e259 : Entry0259
  e260 : Entry0260
  e261 : Entry0261
  e262 : Entry0262
  e263 : Entry0263
  e264 : Entry0264
  e265 : Entry0265
  e266 : Entry0266
  e267 : Entry0267
  e268 : Entry0268
  e269 : Entry0269
  e270 : Entry0270
  e271 : Entry0271
  e272 : Entry0272
  e273 : Entry0273
  e274 : Entry0274
  e275 : Entry0275
  e276 : Entry0276
  e277 : Entry0277
  e278 : Entry0278
  e279 : Entry0279
  e280 : Entry0280
  e281 : Entry0281
  e282 : Entry0282
  e283 : Entry0283
  e284 : Entry0284
  e285 : Entry0285
  e286 : Entry0286
  e287 : Entry0287
  e288 : Entry0288
  e289 : Entry0289
  e290 : Entry0290
  e291 : Entry0291
  e292 : Entry0292
  e293 : Entry0293
  e294 : Entry0294
  e295 : Entry0295
  e296 : Entry0296
  e297 : Entry0297
  e298 : Entry0298
  e299 : Entry0299
  e300 : Entry0300
  e301 : Entry0301
  e302 : Entry0302
  e303 : Entry0303
  e304 : Entry0304
  e305 : Entry0305
  e306 : Entry0306
  e307 : Entry0307
  e308 : Entry0308
  e309 : Entry0309
  e310 : Entry0310
  e311 : Entry0311

set_option maxHeartbeats 4000000 in
/-- **`γ₄ > 0` for every non-quarter** (from `GLFVCVK4 2477216213`: `γ₄ > 0`, or `R² > 2`, or all edges other
than the spine are `< 2 + (h₊ - h₋)`, which makes the cell a quarter). -/
theorem gamma4_pos_of_nonquarter (hG : EntriesGLF) {y1 y2 y3 y4 y5 y6 : ℝ} (hc : Cell4 y1 y2 y3 y4 y5 y6)
    (hq : ¬ Quarter y2 y3 y4 y5 y6) : 0 < gamma4 y1 y2 y3 y4 y5 y6 := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := cell4_nonneg hc
  obtain ⟨⟨c1, c2⟩, a2, u2, a3, u3, a4, u4, a5, u5, a6, u6, -, hR, -, -⟩ := hc
  have s1 := Real.sqrt_sq n1
  have s2 := Real.sqrt_sq n2
  have s3 := Real.sqrt_sq n3
  have s4 := Real.sqrt_sq n4
  have s5 := Real.sqrt_sq n5
  have s6 := Real.sqrt_sq n6
  rw [gamma4_eq]
  rcases le_total y1 (2 * 1.26) with L1 | H1
  · rcases le_total y2 (2 * 1.26) with L2 | H2
    · rcases le_total y3 (2 * 1.26) with L3 | H3
      · rcases le_total y4 (2 * 1.26) with L4 | H4
        · rcases le_total y5 (2 * 1.26) with L5 | H5
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e248 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
                rw [← cf_low L1, ← cf_low L2, ← cf_low L3, ← cf_low L4, ← cf_low L5, ← cf_low L6] at H
                simp only [e8] at H
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e249 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s2, s3, s4, s5] at H
                rw [← cf_low L1, ← cf_low L2, ← cf_low L3, ← cf_low L4, ← cf_low L5] at H
                simp only [e4, e8] at H
                rw [cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e260 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s2, s3, s4, s6] at H
                rw [← cf_low L1, ← cf_low L2, ← cf_low L3, ← cf_low L4, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H5]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e271 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s2, s3, s4] at H
                rw [← cf_low L1, ← cf_low L2, ← cf_low L3, ← cf_low L4] at H
                simp only [e4, e8] at H
                rw [cf_high H5, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
        · rcases le_total y5 (2 * 1.26) with L5 | H5
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e282 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s2, s3, s5, s6] at H
                rw [← cf_low L1, ← cf_low L2, ← cf_low L3, ← cf_low L5, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H4]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e293 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s2, s3, s5] at H
                rw [← cf_low L1, ← cf_low L2, ← cf_low L3, ← cf_low L5] at H
                simp only [e4, e8] at H
                rw [cf_high H4, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e304 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s2, s3, s6] at H
                rw [← cf_low L1, ← cf_low L2, ← cf_low L3, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H4, cf_high H5]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e309 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s2, s3] at H
                rw [← cf_low L1, ← cf_low L2, ← cf_low L3] at H
                simp only [e4, e8] at H
                rw [cf_high H4, cf_high H5, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
      · rcases le_total y4 (2 * 1.26) with L4 | H4
        · rcases le_total y5 (2 * 1.26) with L5 | H5
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e310 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s2, s4, s5, s6] at H
                rw [← cf_low L1, ← cf_low L2, ← cf_low L4, ← cf_low L5, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H3]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e311 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s2, s4, s5] at H
                rw [← cf_low L1, ← cf_low L2, ← cf_low L4, ← cf_low L5] at H
                simp only [e4, e8] at H
                rw [cf_high H3, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e250 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s2, s4, s6] at H
                rw [← cf_low L1, ← cf_low L2, ← cf_low L4, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H3, cf_high H5]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e251 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s2, s4] at H
                rw [← cf_low L1, ← cf_low L2, ← cf_low L4] at H
                simp only [e4, e8] at H
                rw [cf_high H3, cf_high H5, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
        · rcases le_total y5 (2 * 1.26) with L5 | H5
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e252 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s2, s5, s6] at H
                rw [← cf_low L1, ← cf_low L2, ← cf_low L5, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H3, cf_high H4]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e253 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s2, s5] at H
                rw [← cf_low L1, ← cf_low L2, ← cf_low L5] at H
                simp only [e4, e8] at H
                rw [cf_high H3, cf_high H4, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e254 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s2, s6] at H
                rw [← cf_low L1, ← cf_low L2, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H3, cf_high H4, cf_high H5]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e255 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s2] at H
                rw [← cf_low L1, ← cf_low L2] at H
                simp only [e4, e8] at H
                rw [cf_high H3, cf_high H4, cf_high H5, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
    · rcases le_total y3 (2 * 1.26) with L3 | H3
      · rcases le_total y4 (2 * 1.26) with L4 | H4
        · rcases le_total y5 (2 * 1.26) with L5 | H5
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e256 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s3, s4, s5, s6] at H
                rw [← cf_low L1, ← cf_low L3, ← cf_low L4, ← cf_low L5, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H2]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e257 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s3, s4, s5] at H
                rw [← cf_low L1, ← cf_low L3, ← cf_low L4, ← cf_low L5] at H
                simp only [e4, e8] at H
                rw [cf_high H2, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e258 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s3, s4, s6] at H
                rw [← cf_low L1, ← cf_low L3, ← cf_low L4, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H2, cf_high H5]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e259 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s3, s4] at H
                rw [← cf_low L1, ← cf_low L3, ← cf_low L4] at H
                simp only [e4, e8] at H
                rw [cf_high H2, cf_high H5, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
        · rcases le_total y5 (2 * 1.26) with L5 | H5
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e261 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s3, s5, s6] at H
                rw [← cf_low L1, ← cf_low L3, ← cf_low L5, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H2, cf_high H4]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e262 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s3, s5] at H
                rw [← cf_low L1, ← cf_low L3, ← cf_low L5] at H
                simp only [e4, e8] at H
                rw [cf_high H2, cf_high H4, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e263 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s3, s6] at H
                rw [← cf_low L1, ← cf_low L3, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H2, cf_high H4, cf_high H5]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e264 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s3] at H
                rw [← cf_low L1, ← cf_low L3] at H
                simp only [e4, e8] at H
                rw [cf_high H2, cf_high H4, cf_high H5, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
      · rcases le_total y4 (2 * 1.26) with L4 | H4
        · rcases le_total y5 (2 * 1.26) with L5 | H5
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e265 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s4, s5, s6] at H
                rw [← cf_low L1, ← cf_low L4, ← cf_low L5, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H2, cf_high H3]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e266 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s4, s5] at H
                rw [← cf_low L1, ← cf_low L4, ← cf_low L5] at H
                simp only [e4, e8] at H
                rw [cf_high H2, cf_high H3, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e267 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s4, s6] at H
                rw [← cf_low L1, ← cf_low L4, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H2, cf_high H3, cf_high H5]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e268 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s4] at H
                rw [← cf_low L1, ← cf_low L4] at H
                simp only [e4, e8] at H
                rw [cf_high H2, cf_high H3, cf_high H5, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
        · rcases le_total y5 (2 * 1.26) with L5 | H5
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e269 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s5, s6] at H
                rw [← cf_low L1, ← cf_low L5, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H2, cf_high H3, cf_high H4]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e270 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s5] at H
                rw [← cf_low L1, ← cf_low L5] at H
                simp only [e4, e8] at H
                rw [cf_high H2, cf_high H3, cf_high H4, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e272 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s1, s6] at H
                rw [← cf_low L1, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H2, cf_high H3, cf_high H4, cf_high H5]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e273 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s1] at H
                rw [← cf_low L1] at H
                simp only [e4, e8] at H
                rw [cf_high H2, cf_high H3, cf_high H4, cf_high H5, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
  · rcases le_total y2 (2 * 1.26) with L2 | H2
    · rcases le_total y3 (2 * 1.26) with L3 | H3
      · rcases le_total y4 (2 * 1.26) with L4 | H4
        · rcases le_total y5 (2 * 1.26) with L5 | H5
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e274 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s2, s3, s4, s5, s6] at H
                rw [← cf_low L2, ← cf_low L3, ← cf_low L4, ← cf_low L5, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H1]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e275 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s2, s3, s4, s5] at H
                rw [← cf_low L2, ← cf_low L3, ← cf_low L4, ← cf_low L5] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e276 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s2, s3, s4, s6] at H
                rw [← cf_low L2, ← cf_low L3, ← cf_low L4, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H5]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e277 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s2, s3, s4] at H
                rw [← cf_low L2, ← cf_low L3, ← cf_low L4] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H5, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
        · rcases le_total y5 (2 * 1.26) with L5 | H5
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e278 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s2, s3, s5, s6] at H
                rw [← cf_low L2, ← cf_low L3, ← cf_low L5, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H4]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e279 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s2, s3, s5] at H
                rw [← cf_low L2, ← cf_low L3, ← cf_low L5] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H4, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e280 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s2, s3, s6] at H
                rw [← cf_low L2, ← cf_low L3, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H4, cf_high H5]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e281 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s2, s3] at H
                rw [← cf_low L2, ← cf_low L3] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H4, cf_high H5, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
      · rcases le_total y4 (2 * 1.26) with L4 | H4
        · rcases le_total y5 (2 * 1.26) with L5 | H5
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e283 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s2, s4, s5, s6] at H
                rw [← cf_low L2, ← cf_low L4, ← cf_low L5, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H3]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e284 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s2, s4, s5] at H
                rw [← cf_low L2, ← cf_low L4, ← cf_low L5] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H3, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e285 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s2, s4, s6] at H
                rw [← cf_low L2, ← cf_low L4, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H3, cf_high H5]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e286 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s2, s4] at H
                rw [← cf_low L2, ← cf_low L4] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H3, cf_high H5, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
        · rcases le_total y5 (2 * 1.26) with L5 | H5
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e287 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s2, s5, s6] at H
                rw [← cf_low L2, ← cf_low L5, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H3, cf_high H4]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e288 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s2, s5] at H
                rw [← cf_low L2, ← cf_low L5] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H3, cf_high H4, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e289 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s2, s6] at H
                rw [← cf_low L2, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H3, cf_high H4, cf_high H5]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e290 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 a2, bx_hi252 n2 L2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s2] at H
                rw [← cf_low L2] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H3, cf_high H4, cf_high H5, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
    · rcases le_total y3 (2 * 1.26) with L3 | H3
      · rcases le_total y4 (2 * 1.26) with L4 | H4
        · rcases le_total y5 (2 * 1.26) with L5 | H5
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e291 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s3, s4, s5, s6] at H
                rw [← cf_low L3, ← cf_low L4, ← cf_low L5, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H2]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e292 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s3, s4, s5] at H
                rw [← cf_low L3, ← cf_low L4, ← cf_low L5] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H2, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e294 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s3, s4, s6] at H
                rw [← cf_low L3, ← cf_low L4, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H2, cf_high H5]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e295 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s3, s4] at H
                rw [← cf_low L3, ← cf_low L4] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H2, cf_high H5, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
        · rcases le_total y5 (2 * 1.26) with L5 | H5
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e296 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s3, s5, s6] at H
                rw [← cf_low L3, ← cf_low L5, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H2, cf_high H4]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e297 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s3, s5] at H
                rw [← cf_low L3, ← cf_low L5] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H2, cf_high H4, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e298 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s3, s6] at H
                rw [← cf_low L3, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H2, cf_high H4, cf_high H5]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e299 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo4 a3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s3] at H
                rw [← cf_low L3] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H2, cf_high H4, cf_high H5, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
      · rcases le_total y4 (2 * 1.26) with L4 | H4
        · rcases le_total y5 (2 * 1.26) with L5 | H5
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e300 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s4, s5, s6] at H
                rw [← cf_low L4, ← cf_low L5, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H2, cf_high H3]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e301 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s4, s5] at H
                rw [← cf_low L4, ← cf_low L5] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H2, cf_high H3, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e302 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s4, s6] at H
                rw [← cf_low L4, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H2, cf_high H3, cf_high H5]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e303 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo4 a4, bx_hi252 n4 L4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s4] at H
                rw [← cf_low L4] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H2, cf_high H3, cf_high H5, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
        · rcases le_total y5 (2 * 1.26) with L5 | H5
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e305 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s5, s6] at H
                rw [← cf_low L5, ← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H2, cf_high H3, cf_high H4]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e306 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo4 a5, bx_hi252 n5 L5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6, s5] at H
                rw [← cf_low L5] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H2, cf_high H3, cf_high H4, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
          · rcases le_total y6 (2 * 1.26) with L6 | H6
            · have H := hG.e307 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo4 a6, bx_hi252 n6 L6⟩
              rcases H with H | H | H
              · simp only [unit6, s6] at H
                rw [← cf_low L6] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H2, cf_high H3, cf_high H4, cf_high H5]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)
            · have H := hG.e308 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo252 H2, bx_hi8 n2 u2⟩ ⟨bx_lo252 H3, bx_hi8 n3 u3⟩ ⟨bx_lo252 H4, bx_hi8 n4 u4⟩ ⟨bx_lo252 H5, bx_hi8 n5 u5⟩ ⟨bx_lo252 H6, bx_hi8 n6 u6⟩
              rcases H with H | H | H
              · simp only [unit6] at H
                simp only [e4, e8] at H
                rw [cf_high H1, cf_high H2, cf_high H3, cf_high H4, cf_high H5, cf_high H6]
                linarith
              · exact absurd (quarter_of_norm n1 n2 n3 n4 n5 n6 a2 a3 a4 a5 a6 H) hq
              · exact absurd H (rad_contra hR)

end Cells

end Kepler
