import Kepler.Nonlinear.MatanReal

/-!
# (C1) Nonlinear inequalities: the functions of the list

Written by `certgen/linkgen.py` from the function library of
`Certificates/NonlinearInequalities/src/ineqfront.py` (the definitions of Flyspeck), in the order of their
dependencies. This file needs Mathlib only.

The variables of the functions with six arguments are squares of edge lengths. `acs` and `asn` are the arc
cosine and the arc sine in terms of the arc tangent; `matan` and `hminus` are defined in
`Kepler/Nonlinear/MatanReal.lean`.
-/

set_option linter.unusedVariables false

namespace Kepler.Ineq

open Kepler.Nonlinear (matan hminus)

noncomputable def unit6 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (1 : ℝ)

noncomputable def sqrt8 : ℝ :=
  (Real.sqrt (8 : ℝ))

noncomputable def sol0 : ℝ :=
  (((3 : ℝ) * (Real.arctan sqrt8)) - Real.pi)

noncomputable def const1 : ℝ :=
  (sol0 / Real.pi)

noncomputable def rho_fun (x1 : ℝ) : ℝ :=
  ((1 : ℝ) + ((const1 * (x1 - (2 : ℝ))) / (0.52 : ℝ)))

noncomputable def delta_x4 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (((((((-x2) * x3) - (x1 * x4)) + (x2 * x5)) + (x3 * x6)) - (x5 * x6)) + (x1 * ((((((-x1) + x2) + x3) - x4) + x5) + x6)))

noncomputable def delta_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((((((((x1 * x4) * ((((((-x1) + x2) + x3) - x4) + x5) + x6)) + ((x2 * x5) * (((((x1 - x2) + x3) + x4) - x5) + x6))) + ((x3 * x6) * (((((x1 + x2) - x3) + x4) + x5) - x6))) - ((x2 * x3) * x4)) - ((x1 * x3) * x5)) - ((x1 * x2) * x6)) - ((x4 * x5) * x6))

noncomputable def dihatn_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((Real.pi / (2 : ℝ)) + (Real.arctan ((-(delta_x4 x1 x2 x3 x4 x5 x6)) / (Real.sqrt (((4 : ℝ) * x1) * (delta_x x1 x2 x3 x4 x5 x6))))))

noncomputable def rhazimatn_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((rho_fun (Real.sqrt x1)) * (dihatn_x x1 x2 x3 x4 x5 x6))

noncomputable def rhazim2atn_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((rho_fun (Real.sqrt x2)) * (dihatn_x x2 x3 x1 x5 x6 x4))

noncomputable def rhazim3atn_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((rho_fun (Real.sqrt x3)) * (dihatn_x x3 x1 x2 x6 x4 x5))

noncomputable def flat_term (x1 : ℝ) : ℝ :=
  ((sol0 * (x1 - ((2 : ℝ) * (1.26 : ℝ)))) / (((2 : ℝ) * (1.26 : ℝ)) - (2 : ℝ)))

noncomputable def flat_term_x (x1 : ℝ) : ℝ :=
  (flat_term (Real.sqrt x1))

noncomputable def delta_x1 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (((((((-x1) * x4) + (x2 * x5)) - (x3 * x5)) - (x2 * x6)) + (x3 * x6)) + (x4 * ((((((-x1) + x2) + x3) - x4) + x5) + x6)))

noncomputable def edge2_flatD_x1 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (((delta_x1 (0 : ℝ) x2 x3 x4 x5 x6) + (Real.sqrt (((delta_x1 (0 : ℝ) x2 x3 x4 x5 x6) ^ 2) - (((4 : ℝ) * x4) * (x1 - (delta_x (0 : ℝ) x2 x3 x4 x5 x6)))))) / ((2 : ℝ) * x4))

noncomputable def flat_term2_135_x (x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (flat_term_x (edge2_flatD_x1 x1 x4 x6 x8 x2 x3))

noncomputable def sqrt_x1 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (Real.sqrt x1)

noncomputable def sqrt_x3 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (Real.sqrt x3)

noncomputable def flat_term2_126_x (x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (flat_term_x (edge2_flatD_x1 x1 x4 x5 x9 x2 x3))

noncomputable def delta_135_x (x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (delta_x x4 x1 x6 x2 x8 x3)

noncomputable def delta_126_x (x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (delta_x x4 x5 x1 x2 x3 x9)

noncomputable def sqrt_x2 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (Real.sqrt x2)

noncomputable def sqrt_x5 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (Real.sqrt x5)

noncomputable def sqrt_x6 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (Real.sqrt x6)

noncomputable def sqrt_x4 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (Real.sqrt x4)

noncomputable def dih2atn_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (dihatn_x x2 x3 x1 x5 x6 x4)

noncomputable def mu_y (x1 x2 x3 : ℝ) : ℝ :=
  (((0.012 : ℝ) + ((0.07 : ℝ) * ((2.52 : ℝ) - x1))) + ((0.01 : ℝ) * (((5.04 : ℝ) - x2) - x3)))

noncomputable def taud_D1_num_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((((-0.07 : ℝ) * (delta_x x1 x2 x3 x4 x5 x6)) + (((((0.5 : ℝ) * (mu_y (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3))) * (delta_x1 x1 x2 x3 x4 x5 x6)) * (2 : ℝ)) * (Real.sqrt x1))) + ((sol0 / (0.52 : ℝ)) * (Real.sqrt (delta_x x1 x2 x3 x4 x5 x6))))

noncomputable def taud_D2_num_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (((((((-0.07 : ℝ) * (delta_x x1 x2 x3 x4 x5 x6)) * (delta_x1 x1 x2 x3 x4 x5 x6)) * (2 : ℝ)) * (Real.sqrt x1)) - (((0.25 : ℝ) * (mu_y (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3))) * ((((delta_x1 x1 x2 x3 x4 x5 x6) * (2 : ℝ)) * (Real.sqrt x1)) ^ 2))) + ((((0.5 : ℝ) * (mu_y (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3))) * (delta_x x1 x2 x3 x4 x5 x6)) * ((((-8 : ℝ) * x1) * x4) + ((delta_x1 x1 x2 x3 x4 x5 x6) * (2 : ℝ)))))

noncomputable def taud_x' (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((flat_term_x x1) + ((Real.sqrt (delta_x x1 x2 x3 x4 x5 x6)) * (mu_y (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3))))

noncomputable def num1 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((-4 : ℝ) * ((((x4 ^ 2) * x1) + (((8 : ℝ) * (x5 - x6)) * (x2 - x3))) - (x4 * ((((16 : ℝ) * x1) + ((x5 - (8 : ℝ)) * x2)) + ((x6 - (8 : ℝ)) * x3)))))

noncomputable def dnum1 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (((((16 : ℝ) - ((2 : ℝ) * x4)) * x1) + ((x5 - (8 : ℝ)) * x2)) + ((x6 - (8 : ℝ)) * x3))

noncomputable def mu6_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (mu_y (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3))

noncomputable def lfun (x1 : ℝ) : ℝ :=
  (((1.26 : ℝ) - x1) / ((1.26 : ℝ) - (1 : ℝ)))

noncomputable def lfun_y1 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (lfun x1)

noncomputable def proj_x2 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x2

noncomputable def asn (x1 : ℝ) : ℝ :=
  (Real.arctan (x1 / (Real.sqrt ((1 : ℝ) - (x1 * x1)))))

noncomputable def sqrt3 : ℝ :=
  (Real.sqrt (3 : ℝ))

noncomputable def asnFnhk (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (x2 * (asn ((((x1 * sqrt3) / (4 : ℝ)) + ((Real.sqrt ((1 : ℝ) - ((x1 / (2 : ℝ)) ^ 2))) / (2 : ℝ))) * (Real.sin (Real.pi / x2)))))

noncomputable def x1_delta_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (x1 * (delta_x x1 x2 x3 x4 x5 x6))

noncomputable def delta4_squared_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((delta_x4 x1 x2 x3 x4 x5 x6) ^ 2)

noncomputable def delta_234_x (x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (delta_x x1 x5 x6 x7 x2 x3)

noncomputable def dih3atn_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (dihatn_x x3 x1 x2 x6 x4 x5)

noncomputable def cayleyR6u (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((-(((x1 * x1) * x4) * x4)) + (((((2 : ℝ) * x1) * x6) * x4) * x4)) - (((x6 * x6) * x4) * x4)) + (((((2 : ℝ) * x2) * x1) * x4) * x5)) - (((((2 : ℝ) * x2) * x6) * x4) * x5)) - (((((2 : ℝ) * x1) * x6) * x4) * x5)) + (((((2 : ℝ) * x6) * x6) * x4) * x5)) - (((x2 * x2) * x5) * x5)) + (((((2 : ℝ) * x2) * x6) * x5) * x5)) - (((x6 * x6) * x5) * x5)) - (((((2 : ℝ) * x2) * x1) * x4) * (4 : ℝ))) + (((((2 : ℝ) * x1) * x1) * x4) * (4 : ℝ))) + (((((2 : ℝ) * x2) * x6) * x4) * (4 : ℝ))) - (((((2 : ℝ) * x1) * x6) * x4) * (4 : ℝ))) + (((((2 : ℝ) * x2) * x2) * x5) * (4 : ℝ))) - (((((2 : ℝ) * x2) * x1) * x5) * (4 : ℝ))) - (((((2 : ℝ) * x2) * x6) * x5) * (4 : ℝ))) + (((((2 : ℝ) * x1) * x6) * x5) * (4 : ℝ))) - (((x2 * x2) * (4 : ℝ)) * (4 : ℝ))) + (((((2 : ℝ) * x2) * x1) * (4 : ℝ)) * (4 : ℝ))) - (((x1 * x1) * (4 : ℝ)) * (4 : ℝ))) + (((((2 : ℝ) * x3) * x1) * x4) * (4 : ℝ))) - (((((2 : ℝ) * x3) * x6) * x4) * (4 : ℝ))) - (((((2 : ℝ) * x1) * x6) * x4) * (4 : ℝ))) + (((((2 : ℝ) * x6) * x6) * x4) * (4 : ℝ))) + (((((2 : ℝ) * x3) * x2) * x5) * (4 : ℝ))) - (((((2 : ℝ) * x3) * x6) * x5) * (4 : ℝ))) - (((((2 : ℝ) * x2) * x6) * x5) * (4 : ℝ))) + (((((2 : ℝ) * x6) * x6) * x5) * (4 : ℝ))) + (((((4 : ℝ) * x6) * x4) * x5) * (4 : ℝ))) - (((((2 : ℝ) * x3) * x2) * (4 : ℝ)) * (4 : ℝ))) - (((((2 : ℝ) * x3) * x1) * (4 : ℝ)) * (4 : ℝ))) + (((((4 : ℝ) * x2) * x1) * (4 : ℝ)) * (4 : ℝ))) + (((((4 : ℝ) * x3) * x6) * (4 : ℝ)) * (4 : ℝ))) - (((((2 : ℝ) * x2) * x6) * (4 : ℝ)) * (4 : ℝ))) - (((((2 : ℝ) * x1) * x6) * (4 : ℝ)) * (4 : ℝ))) - (((((2 : ℝ) * x1) * x4) * (4 : ℝ)) * (4 : ℝ))) - (((((2 : ℝ) * x6) * x4) * (4 : ℝ)) * (4 : ℝ))) - (((((2 : ℝ) * x2) * x5) * (4 : ℝ)) * (4 : ℝ))) - (((((2 : ℝ) * x6) * x5) * (4 : ℝ)) * (4 : ℝ))) + (((((2 : ℝ) * x2) * (4 : ℝ)) * (4 : ℝ)) * (4 : ℝ))) + (((((2 : ℝ) * x1) * (4 : ℝ)) * (4 : ℝ)) * (4 : ℝ))) - (((x3 * x3) * (4 : ℝ)) * (4 : ℝ))) + (((((2 : ℝ) * x3) * x6) * (4 : ℝ)) * (4 : ℝ))) - (((x6 * x6) * (4 : ℝ)) * (4 : ℝ))) + (((((2 : ℝ) * x3) * (4 : ℝ)) * (4 : ℝ)) * (4 : ℝ))) + (((((2 : ℝ) * x6) * (4 : ℝ)) * (4 : ℝ)) * (4 : ℝ))) - (256 : ℝ)) - ((((((2 : ℝ) * x3) * x1) * x4) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x1) * x1) * x4) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x3) * x6) * x4) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x1) * x6) * x4) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x3) * x2) * x5) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((4 : ℝ) * x3) * x1) * x5) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x2) * x1) * x5) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x3) * x6) * x5) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((4 : ℝ) * x2) * x6) * x5) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x1) * x6) * x5) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x1) * x4) * x5) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x6) * x4) * x5) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x2) * x5) * x5) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x6) * x5) * x5) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x3) * x2) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x3) * x1) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x2) * x1) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x1) * x1) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((4 : ℝ) * x1) * x4) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x2) * x5) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x1) * x5) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x3) * x3) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x3) * x1) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x3) * x6) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x1) * x6) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x3) * x5) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x6) * x5) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x3) * (4 : ℝ)) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x1) * (4 : ℝ)) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x5) * (4 : ℝ)) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((x3 * x3) * (9.0601 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x3) * x1) * (9.0601 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((x1 * x1) * (9.0601 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x3) * x5) * (9.0601 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x1) * x5) * (9.0601 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((x5 * x5) * (9.0601 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((4 : ℝ) * x3) * x2) * x4) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x3) * x1) * x4) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x2) * x1) * x4) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x3) * x6) * x4) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x2) * x6) * x4) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((4 : ℝ) * x1) * x6) * x4) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x1) * x4) * x4) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x6) * x4) * x4) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x3) * x2) * x5) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x2) * x2) * x5) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x3) * x6) * x5) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x2) * x6) * x5) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x2) * x4) * x5) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x6) * x4) * x5) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x3) * x2) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x2) * x2) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x3) * x1) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x2) * x1) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x2) * x4) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x1) * x4) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((4 : ℝ) * x2) * x5) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x3) * x3) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x3) * x2) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x3) * x6) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x2) * x6) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x3) * x4) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x6) * x4) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x3) * (4 : ℝ)) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x2) * (4 : ℝ)) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x4) * (4 : ℝ)) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x3) * x3) * (9.0601 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x3) * x2) * (9.0601 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x3) * x1) * (9.0601 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x2) * x1) * (9.0601 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x3) * x4) * (9.0601 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x1) * x4) * (9.0601 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x3) * x5) * (9.0601 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((((2 : ℝ) * x2) * x5) * (9.0601 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x4) * x5) * (9.0601 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((4 : ℝ) * x3) * (4 : ℝ)) * (9.0601 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((x3 * x3) * (9.0601 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x3) * x2) * (9.0601 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((x2 * x2) * (9.0601 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x3) * x4) * (9.0601 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((((2 : ℝ) * x2) * x4) * (9.0601 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) - ((((x4 * x4) * (9.0601 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ)))

noncomputable def deltaL_x (x1 x2 x3 x4 x5 x6 x7 : ℝ) : ℝ :=
  (delta_x x2 x3 x4 x5 x6 x1)

noncomputable def deltaL_x4 (x1 x2 x3 x4 x5 x6 x7 : ℝ) : ℝ :=
  (delta_x4 x2 x3 x4 x5 x6 x1)

noncomputable def ups_x (x1 x2 x3 : ℝ) : ℝ :=
  (((((((-x1) * x1) - (x2 * x2)) - (x3 * x3)) + (((2 : ℝ) * x1) * x3)) + (((2 : ℝ) * x1) * x2)) + (((2 : ℝ) * x2) * x3))

noncomputable def ups234_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (ups_x x2 x3 x4)

noncomputable def cayleytr6u (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (((((((((((((((((((((((((((((((((((((((((((((((((2 : ℝ) * x4) * (4 : ℝ)) * (4 : ℝ)) + (((((2 : ℝ) * x4) * x5) * (3.01 : ℝ)) * (3.01 : ℝ))) + (((-1 : ℝ) * (x4 ^ 2)) * (0 : ℝ))) + ((((-2 : ℝ) * x6) * x4) * (4 : ℝ))) + ((((-2 : ℝ) * x6) * x4) * x5)) + (((2 : ℝ) * x6) * (x4 ^ 2))) + (((((-2 : ℝ) * x1) * x4) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((-2 : ℝ) * x1) * x4) * (4 : ℝ))) + (((2 : ℝ) * x1) * (x4 ^ 2))) + ((((4 : ℝ) * x1) * x6) * x4)) + ((((-2 : ℝ) * x2) * (4 : ℝ)) * (4 : ℝ))) + (((((-2 : ℝ) * x2) * x5) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((4 : ℝ) * x2) * x5) * (4 : ℝ))) + ((((2 : ℝ) * x2) * x4) * (0 : ℝ))) + ((((-2 : ℝ) * x2) * x4) * (4 : ℝ))) + ((((-2 : ℝ) * x2) * x4) * x5)) + ((((2 : ℝ) * x2) * x6) * (4 : ℝ))) + ((((-2 : ℝ) * x2) * x6) * x5)) + ((((-2 : ℝ) * x2) * x6) * x4)) + (((((2 : ℝ) * x2) * x1) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((-2 : ℝ) * x2) * x1) * (4 : ℝ))) + ((((-2 : ℝ) * x2) * x1) * x4)) + (((-1 : ℝ) * (x2 ^ 2)) * (0 : ℝ))) + (((2 : ℝ) * (x2 ^ 2)) * (4 : ℝ))) + (((2 : ℝ) * (x2 ^ 2)) * x5)) + (((((4 : ℝ) * x3) * (4 : ℝ)) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((-2 : ℝ) * x3) * (4 : ℝ)) * (4 : ℝ))) + (((((-2 : ℝ) * x3) * x5) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((2 : ℝ) * x3) * x4) * (0 : ℝ))) + (((((-2 : ℝ) * x3) * x4) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((-2 : ℝ) * x3) * x4) * (4 : ℝ))) + ((((-2 : ℝ) * x3) * x6) * (4 : ℝ))) + ((((2 : ℝ) * x3) * x6) * x5)) + ((((-2 : ℝ) * x3) * x6) * x4)) + (((((-2 : ℝ) * x3) * x1) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((2 : ℝ) * x3) * x1) * (4 : ℝ))) + ((((-2 : ℝ) * x3) * x1) * x4)) + ((((2 : ℝ) * x3) * x2) * (0 : ℝ))) + (((((-2 : ℝ) * x3) * x2) * (3.01 : ℝ)) * (3.01 : ℝ))) + ((((-2 : ℝ) * x3) * x2) * (4 : ℝ))) + ((((-2 : ℝ) * x3) * x2) * (4 : ℝ))) + ((((-2 : ℝ) * x3) * x2) * x5)) + ((((4 : ℝ) * x3) * x2) * x4)) + (((-1 : ℝ) * (x3 ^ 2)) * (0 : ℝ))) + ((((2 : ℝ) * (x3 ^ 2)) * (3.01 : ℝ)) * (3.01 : ℝ))) + (((2 : ℝ) * (x3 ^ 2)) * (4 : ℝ)))

noncomputable def eulerA_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((((((Real.sqrt x1) * (Real.sqrt x2)) * (Real.sqrt x3)) + (((Real.sqrt x1) * ((x2 + x3) - x4)) / (2 : ℝ))) + (((Real.sqrt x2) * ((x1 + x3) - x5)) / (2 : ℝ))) + (((Real.sqrt x3) * ((x1 + x2) - x6)) / (2 : ℝ)))

noncomputable def dih_x_div_sqrtdelta_posbranch (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (((Real.sqrt ((4 : ℝ) * x1)) / (delta_x4 x1 x2 x3 x4 x5 x6)) * (matan ((((4 : ℝ) * x1) * (delta_x x1 x2 x3 x4 x5 x6)) / ((delta_x4 x1 x2 x3 x4 x5 x6) ^ 2))))

noncomputable def tau_residual_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((((rho_fun (Real.sqrt x1)) * (dih_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6)) + ((rho_fun (Real.sqrt x2)) * (dih_x_div_sqrtdelta_posbranch x2 x3 x1 x5 x6 x4))) + ((rho_fun (Real.sqrt x3)) * (dih_x_div_sqrtdelta_posbranch x3 x1 x2 x6 x4 x5)))

noncomputable def proj_x1 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x1

noncomputable def asn797k (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (x1 * (asn ((Real.cos (0.797 : ℝ)) * (Real.sin (Real.pi / x1)))))

noncomputable def flat_term2_234_x (x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (flat_term_x (edge2_flatD_x1 x1 x5 x6 x7 x2 x3))

noncomputable def mudLs_135_x (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : ℝ) : ℝ :=
  ((mu_y (Real.sqrt (x3 * x3)) (Real.sqrt x6) (Real.sqrt x8)) * ((((1 : ℝ) / (x1 + x2)) * ((delta_x x6 (x3 * x3) x8 (x4 * x4) x10 (x5 * x5)) - (x1 * x1))) + x1))

noncomputable def mudLs_126_x (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : ℝ) : ℝ :=
  ((mu_y (Real.sqrt (x3 * x3)) (Real.sqrt x6) (Real.sqrt x7)) * ((((1 : ℝ) / (x1 + x2)) * ((delta_x x6 x7 (x3 * x3) (x4 * x4) (x5 * x5) x11) - (x1 * x1))) + x1))

noncomputable def mudLs_234_x (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : ℝ) : ℝ :=
  ((mu_y (Real.sqrt (x3 * x3)) (Real.sqrt x7) (Real.sqrt x8)) * ((((1 : ℝ) / (x1 + x2)) * ((delta_x (x3 * x3) x7 x8 x9 (x4 * x4) (x5 * x5)) - (x1 * x1))) + x1))

noncomputable def acs (x1 : ℝ) : ℝ :=
  ((Real.pi / (2 : ℝ)) - (Real.arctan (x1 / (Real.sqrt ((1 : ℝ) - (x1 * x1))))))

noncomputable def acs_sqrt_x1_d4 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (acs ((Real.sqrt x1) / (4 : ℝ)))

noncomputable def arclength_x_123' (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (acs (((x1 + x2) - x3) / (Real.sqrt ((x1 * x2) * (4 : ℝ)))))

noncomputable def vol_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((Real.sqrt (delta_x x1 x2 x3 x4 x5 x6)) / (12 : ℝ))

noncomputable def tau0 : ℝ :=
  (((4 : ℝ) * Real.pi) - ((20 : ℝ) * sol0))

noncomputable def mm1 : ℝ :=
  ((sol0 * sqrt8) / tau0)

noncomputable def sqrt2 : ℝ :=
  (Real.sqrt (2 : ℝ))

noncomputable def mm2 : ℝ :=
  (((((6 : ℝ) * sol0) - Real.pi) * sqrt2) / ((6 : ℝ) * tau0))

noncomputable def gchi (x1 : ℝ) : ℝ :=
  (((((4 : ℝ) * mm1) / Real.pi) - (((504 : ℝ) * (mm2 / Real.pi)) / (13 : ℝ))) + ((((200 : ℝ) * x1) * (mm2 / Real.pi)) / (13 : ℝ)))

noncomputable def dih4atn_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (dihatn_x x4 x2 x6 x1 x5 x3)

noncomputable def dih5atn_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (dihatn_x x5 x3 x4 x2 x6 x1)

noncomputable def dih6atn_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (dihatn_x x6 x1 x5 x3 x4 x2)

noncomputable def eta_x (x1 x2 x3 : ℝ) : ℝ :=
  (Real.sqrt (((x1 * x2) * x3) / (ups_x x1 x2 x3)))

noncomputable def rho_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (((((((((-x1) * x1) * x4) * x4) - (((x2 * x2) * x5) * x5)) - (((x3 * x3) * x6) * x6)) + (((((2 : ℝ) * x1) * x2) * x4) * x5)) + (((((2 : ℝ) * x1) * x3) * x4) * x6)) + (((((2 : ℝ) * x2) * x3) * x5) * x6))

noncomputable def rad2_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((rho_x x1 x2 x3 x4 x5 x6) / ((delta_x x1 x2 x3 x4 x5 x6) * (4 : ℝ)))

noncomputable def ldihatn_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((lfun ((Real.sqrt x1) / (2 : ℝ))) * (dihatn_x x1 x2 x3 x4 x5 x6))

noncomputable def ldih2atn_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((lfun ((Real.sqrt x2) / (2 : ℝ))) * (dihatn_x x2 x3 x1 x5 x6 x4))

noncomputable def ldih6atn_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((lfun ((Real.sqrt x6) / (2 : ℝ))) * (dihatn_x x6 x1 x5 x3 x4 x2))

noncomputable def norm2hh_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (((((Real.sqrt x1) - hminus) - (1.3254 : ℝ)) ^ 2) + ((((((0 : ℝ) + (((Real.sqrt x2) - (2 : ℝ)) ^ 2)) + (((Real.sqrt x3) - (2 : ℝ)) ^ 2)) + (((Real.sqrt x4) - (2 : ℝ)) ^ 2)) + (((Real.sqrt x5) - (2 : ℝ)) ^ 2)) + (((Real.sqrt x6) - (2 : ℝ)) ^ 2)))

noncomputable def bump (x1 : ℝ) : ℝ :=
  ((0.005 : ℝ) * ((1 : ℝ) - (((x1 - (1.26 : ℝ)) ^ 2) / (0.00427716 : ℝ))))

noncomputable def halfbump_x1 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (bump ((Real.sqrt x1) / (2 : ℝ)))

noncomputable def halfbump_x4 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (bump ((Real.sqrt x4) / (2 : ℝ)))

noncomputable def gamma2_x_div_azim_v2 (x1 x2 : ℝ) : ℝ :=
  (((((8 : ℝ) - x2) * (Real.sqrt x2)) / (24 : ℝ)) - ((((2 : ℝ) * (((2 : ℝ) * mm1) / Real.pi)) * ((1 : ℝ) - ((Real.sqrt x2) / sqrt8))) - (((((8 : ℝ) * mm2) / Real.pi) * x1) * (lfun ((Real.sqrt x2) / (2 : ℝ))))))

noncomputable def gamma2_x1_div_a_v2 (x1 x2 x3 x4 x5 x6 x7 : ℝ) : ℝ :=
  (gamma2_x_div_azim_v2 x1 x2)

noncomputable def gamma3atn_x (x1 x2 x3 x4 : ℝ) : ℝ :=
  ((vol_x (2 : ℝ) (2 : ℝ) (2 : ℝ) x2 x3 x4) - (((((2 : ℝ) * mm1) / Real.pi) * ((((((((2 : ℝ) * (dihatn_x x2 (2 : ℝ) x4 (2 : ℝ) x3 (2 : ℝ))) + ((2 : ℝ) * (dihatn_x x3 (2 : ℝ) x2 (2 : ℝ) x4 (2 : ℝ)))) + ((2 : ℝ) * (dihatn_x x4 (2 : ℝ) x3 (2 : ℝ) x2 (2 : ℝ)))) + (dihatn_x (2 : ℝ) (2 : ℝ) (2 : ℝ) x2 x3 x4)) + (dihatn_x (2 : ℝ) (2 : ℝ) (2 : ℝ) x3 x4 x2)) + (dihatn_x (2 : ℝ) (2 : ℝ) (2 : ℝ) x4 x2 x3)) - ((3 : ℝ) * Real.pi))) - ((((((((lfun ((Real.sqrt x2) * (0.5 : ℝ))) * x1) * (dihatn_x x2 (2 : ℝ) x4 (2 : ℝ) x3 (2 : ℝ))) + ((lfun ((Real.sqrt x3) * (0.5 : ℝ))) * (dihatn_x x3 (2 : ℝ) x2 (2 : ℝ) x4 (2 : ℝ)))) + ((lfun ((Real.sqrt x4) * (0.5 : ℝ))) * (dihatn_x x4 (2 : ℝ) x3 (2 : ℝ) x2 (2 : ℝ)))) * (8 : ℝ)) * mm2) / Real.pi)))

noncomputable def proj_x3 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x3

noncomputable def proj_x4 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x4

noncomputable def proj_x5 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x5

noncomputable def sol_euler_x_div_sqrtdelta (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((matan ((delta_x x1 x2 x3 x4 x5 x6) / ((4 : ℝ) * (((((Real.sqrt ((x1 * x2) * x3)) + (((Real.sqrt x1) * ((x2 + x3) - x4)) / (2 : ℝ))) + (((Real.sqrt x2) * ((x1 + x3) - x5)) / (2 : ℝ))) + (((Real.sqrt x3) * ((x1 + x2) - x6)) / (2 : ℝ))) ^ 2)))) / ((((Real.sqrt ((x1 * x2) * x3)) + (((Real.sqrt x1) * ((x2 + x3) - x4)) / (2 : ℝ))) + (((Real.sqrt x2) * ((x1 + x3) - x5)) / (2 : ℝ))) + (((Real.sqrt x3) * ((x1 + x2) - x6)) / (2 : ℝ))))

noncomputable def gamma3f_x_div_sqrtdelta (x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (((1 : ℝ) / 12) - (((((sol_euler_x_div_sqrtdelta x8 (2 : ℝ) x7 (2 : ℝ) x9 (2 : ℝ)) + (sol_euler_x_div_sqrtdelta x9 (2 : ℝ) x8 (2 : ℝ) x7 (2 : ℝ))) + (sol_euler_x_div_sqrtdelta x7 (2 : ℝ) x9 (2 : ℝ) x8 (2 : ℝ))) * (((2 : ℝ) * mm1) / Real.pi)) - ((((((lfun ((Real.sqrt x7) * (0.5 : ℝ))) * x1) * (dih_x_div_sqrtdelta_posbranch x7 (2 : ℝ) x9 (2 : ℝ) x8 (2 : ℝ))) + (((lfun ((Real.sqrt x8) * (0.5 : ℝ))) * x2) * (dih_x_div_sqrtdelta_posbranch x8 (2 : ℝ) x7 (2 : ℝ) x9 (2 : ℝ)))) + (((lfun ((Real.sqrt x9) * (0.5 : ℝ))) * x3) * (dih_x_div_sqrtdelta_posbranch x9 (2 : ℝ) x8 (2 : ℝ) x7 (2 : ℝ)))) * (((8 : ℝ) * mm2) / Real.pi))))

noncomputable def dih4_x_div_sqrtdelta_posbranch (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (dih_x_div_sqrtdelta_posbranch x4 x2 x6 x1 x5 x3)

noncomputable def arclength_x1' (x1 x2 x3 x4 x5 x6 x7 x8 : ℝ) : ℝ :=
  (acs (((x3 + (x1 * x1)) - (x2 * x2)) / (Real.sqrt (((x3 * x1) * x1) * (4 : ℝ)))))

noncomputable def arc_hhn : ℝ :=
  ((Real.pi / (2 : ℝ)) + (Real.arctan ((-8.7008 : ℝ) / (Real.sqrt (85.6064 : ℝ)))))

noncomputable def sol_euler345_x_div_sqrtdelta (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (sol_euler_x_div_sqrtdelta x5 x3 x4 x2 x6 x1)

noncomputable def sol_euler156_x_div_sqrtdelta (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (sol_euler_x_div_sqrtdelta x6 x1 x5 x3 x4 x2)

noncomputable def sol_euler246_x_div_sqrtdelta (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (sol_euler_x_div_sqrtdelta x4 x2 x6 x1 x5 x3)

noncomputable def ldih2_x_div_sqrtdelta_posbranch (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((lfun ((Real.sqrt x2) / (2 : ℝ))) * (dih_x_div_sqrtdelta_posbranch x2 x3 x1 x5 x6 x4))

noncomputable def ldih3_x_div_sqrtdelta_posbranch (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((lfun ((Real.sqrt x3) / (2 : ℝ))) * (dih_x_div_sqrtdelta_posbranch x3 x1 x2 x6 x4 x5))

noncomputable def ldih5_x_div_sqrtdelta_posbranch (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((lfun ((Real.sqrt x5) / (2 : ℝ))) * (dih_x_div_sqrtdelta_posbranch x5 x3 x4 x2 x6 x1))

noncomputable def ldih6_x_div_sqrtdelta_posbranch (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((lfun ((Real.sqrt x6) / (2 : ℝ))) * (dih_x_div_sqrtdelta_posbranch x6 x1 x5 x3 x4 x2))

end Kepler.Ineq
