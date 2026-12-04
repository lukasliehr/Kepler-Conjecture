import Kepler.Nonlinear.Link
import Kepler.Ineq.Statements

/-!
# (C1) Nonlinear inequalities: the expressions of the functions of the list

Written by `certgen/linkgen.py`. For every function of `Kepler/Ineq/Functions.lean`: its expression (`lib`),
the table of the real functions (`L`), and the proof that the expressions compute the functions
(`lib_ok`).
-/

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Kepler.Nonlinear.Lib

open Kepler.Ineq Kepler.Nonlinear

/-- The expression of `unit6`. -/
def b0 : RExpr :=
  (.rat false 1 1)

/-- The expression of `sqrt8`. -/
def b1 : RExpr :=
  (.sqrt (.rat false 8 1))

/-- The expression of `sol0`. -/
def b2 : RExpr :=
  (.sub (.mul (.rat false 3 1) (.atan (.call 1 []))) .pi)

/-- The expression of `const1`. -/
def b3 : RExpr :=
  (.div (.call 2 []) .pi)

/-- The expression of `rho_fun`. -/
def b4 : RExpr :=
  (.add (.rat false 1 1) (.div (.mul (.call 3 []) (.sub (.var 0) (.rat false 2 1))) (.rat false 13 25)))

/-- The expression of `delta_x4`. -/
def b5 : RExpr :=
  (.add (.sub (.add (.add (.sub (.mul (.neg (.var 1)) (.var 2)) (.mul (.var 0) (.var 3))) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5))) (.mul (.var 4) (.var 5))) (.mul (.var 0) (.add (.add (.sub (.add (.add (.neg (.var 0)) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5))))

/-- The expression of `delta_x`. -/
def b6 : RExpr :=
  (.sub (.sub (.sub (.sub (.add (.add (.mul (.mul (.var 0) (.var 3)) (.add (.add (.sub (.add (.add (.neg (.var 0)) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5))) (.mul (.mul (.var 1) (.var 4)) (.add (.sub (.add (.add (.sub (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5)))) (.mul (.mul (.var 2) (.var 5)) (.sub (.add (.add (.sub (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5)))) (.mul (.mul (.var 1) (.var 2)) (.var 3))) (.mul (.mul (.var 0) (.var 2)) (.var 4))) (.mul (.mul (.var 0) (.var 1)) (.var 5))) (.mul (.mul (.var 3) (.var 4)) (.var 5)))

/-- The expression of `dihatn_x`. -/
def b7 : RExpr :=
  (.add (.div .pi (.rat false 2 1)) (.atan (.div (.neg (.call 5 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)])) (.sqrt (.mul (.mul (.rat false 4 1) (.var 0)) (.call 6 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)]))))))

/-- The expression of `rhazimatn_x`. -/
def b8 : RExpr :=
  (.mul (.call 4 [(.sqrt (.var 0))]) (.call 7 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)]))

/-- The expression of `rhazim2atn_x`. -/
def b9 : RExpr :=
  (.mul (.call 4 [(.sqrt (.var 1))]) (.call 7 [(.var 1), (.var 2), (.var 0), (.var 4), (.var 5), (.var 3)]))

/-- The expression of `rhazim3atn_x`. -/
def b10 : RExpr :=
  (.mul (.call 4 [(.sqrt (.var 2))]) (.call 7 [(.var 2), (.var 0), (.var 1), (.var 5), (.var 3), (.var 4)]))

/-- The expression of `flat_term`. -/
def b11 : RExpr :=
  (.div (.mul (.call 2 []) (.sub (.var 0) (.mul (.rat false 2 1) (.rat false 63 50)))) (.sub (.mul (.rat false 2 1) (.rat false 63 50)) (.rat false 2 1)))

/-- The expression of `flat_term_x`. -/
def b12 : RExpr :=
  (.call 11 [(.sqrt (.var 0))])

/-- The expression of `delta_x1`. -/
def b13 : RExpr :=
  (.add (.add (.sub (.sub (.add (.mul (.neg (.var 0)) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 4))) (.mul (.var 1) (.var 5))) (.mul (.var 2) (.var 5))) (.mul (.var 3) (.add (.add (.sub (.add (.add (.neg (.var 0)) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5))))

/-- The expression of `edge2_flatD_x1`. -/
def b14 : RExpr :=
  (.div (.add (.call 13 [(.rat false 0 1), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)]) (.sqrt (.sub (.pow (.call 13 [(.rat false 0 1), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)]) 2) (.mul (.mul (.rat false 4 1) (.var 3)) (.sub (.var 0) (.call 6 [(.rat false 0 1), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)])))))) (.mul (.rat false 2 1) (.var 3)))

/-- The expression of `flat_term2_135_x`. -/
def b15 : RExpr :=
  (.call 12 [(.call 14 [(.var 0), (.var 3), (.var 5), (.var 7), (.var 1), (.var 2)])])

/-- The expression of `sqrt_x1`. -/
def b16 : RExpr :=
  (.sqrt (.var 0))

/-- The expression of `sqrt_x3`. -/
def b17 : RExpr :=
  (.sqrt (.var 2))

/-- The expression of `flat_term2_126_x`. -/
def b18 : RExpr :=
  (.call 12 [(.call 14 [(.var 0), (.var 3), (.var 4), (.var 8), (.var 1), (.var 2)])])

/-- The expression of `delta_135_x`. -/
def b19 : RExpr :=
  (.call 6 [(.var 3), (.var 0), (.var 5), (.var 1), (.var 7), (.var 2)])

/-- The expression of `delta_126_x`. -/
def b20 : RExpr :=
  (.call 6 [(.var 3), (.var 4), (.var 0), (.var 1), (.var 2), (.var 8)])

/-- The expression of `sqrt_x2`. -/
def b21 : RExpr :=
  (.sqrt (.var 1))

/-- The expression of `sqrt_x5`. -/
def b22 : RExpr :=
  (.sqrt (.var 4))

/-- The expression of `sqrt_x6`. -/
def b23 : RExpr :=
  (.sqrt (.var 5))

/-- The expression of `sqrt_x4`. -/
def b24 : RExpr :=
  (.sqrt (.var 3))

/-- The expression of `dih2atn_x`. -/
def b25 : RExpr :=
  (.call 7 [(.var 1), (.var 2), (.var 0), (.var 4), (.var 5), (.var 3)])

/-- The expression of `mu_y`. -/
def b26 : RExpr :=
  (.add (.add (.rat false 3 250) (.mul (.rat false 7 100) (.sub (.rat false 63 25) (.var 0)))) (.mul (.rat false 1 100) (.sub (.sub (.rat false 126 25) (.var 1)) (.var 2))))

/-- The expression of `taud_D1_num_x`. -/
def b27 : RExpr :=
  (.add (.add (.mul (.rat true 7 100) (.call 6 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)])) (.mul (.mul (.mul (.mul (.rat false 1 2) (.call 26 [(.sqrt (.var 0)), (.sqrt (.var 1)), (.sqrt (.var 2))])) (.call 13 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)])) (.rat false 2 1)) (.sqrt (.var 0)))) (.mul (.div (.call 2 []) (.rat false 13 25)) (.sqrt (.call 6 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)]))))

/-- The expression of `taud_D2_num_x`. -/
def b28 : RExpr :=
  (.add (.sub (.mul (.mul (.mul (.mul (.rat true 7 100) (.call 6 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)])) (.call 13 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)])) (.rat false 2 1)) (.sqrt (.var 0))) (.mul (.mul (.rat false 1 4) (.call 26 [(.sqrt (.var 0)), (.sqrt (.var 1)), (.sqrt (.var 2))])) (.pow (.mul (.mul (.call 13 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)]) (.rat false 2 1)) (.sqrt (.var 0))) 2))) (.mul (.mul (.mul (.rat false 1 2) (.call 26 [(.sqrt (.var 0)), (.sqrt (.var 1)), (.sqrt (.var 2))])) (.call 6 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)])) (.add (.mul (.mul (.rat true 8 1) (.var 0)) (.var 3)) (.mul (.call 13 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)]) (.rat false 2 1)))))

/-- The expression of `taud_x'`. -/
def b29 : RExpr :=
  (.add (.call 12 [(.var 0)]) (.mul (.sqrt (.call 6 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)])) (.call 26 [(.sqrt (.var 0)), (.sqrt (.var 1)), (.sqrt (.var 2))])))

/-- The expression of `num1`. -/
def b30 : RExpr :=
  (.mul (.rat true 4 1) (.sub (.add (.mul (.pow (.var 3) 2) (.var 0)) (.mul (.mul (.rat false 8 1) (.sub (.var 4) (.var 5))) (.sub (.var 1) (.var 2)))) (.mul (.var 3) (.add (.add (.mul (.rat false 16 1) (.var 0)) (.mul (.sub (.var 4) (.rat false 8 1)) (.var 1))) (.mul (.sub (.var 5) (.rat false 8 1)) (.var 2))))))

/-- The expression of `dnum1`. -/
def b31 : RExpr :=
  (.add (.add (.mul (.sub (.rat false 16 1) (.mul (.rat false 2 1) (.var 3))) (.var 0)) (.mul (.sub (.var 4) (.rat false 8 1)) (.var 1))) (.mul (.sub (.var 5) (.rat false 8 1)) (.var 2)))

/-- The expression of `mu6_x`. -/
def b32 : RExpr :=
  (.call 26 [(.sqrt (.var 0)), (.sqrt (.var 1)), (.sqrt (.var 2))])

/-- The expression of `lfun`. -/
def b33 : RExpr :=
  (.div (.sub (.rat false 63 50) (.var 0)) (.sub (.rat false 63 50) (.rat false 1 1)))

/-- The expression of `lfun_y1`. -/
def b34 : RExpr :=
  (.call 33 [(.var 0)])

/-- The expression of `proj_x2`. -/
def b35 : RExpr :=
  (.var 1)

/-- The expression of `asn`. -/
def b36 : RExpr :=
  (.atan (.div (.var 0) (.sqrt (.sub (.rat false 1 1) (.mul (.var 0) (.var 0))))))

/-- The expression of `sqrt3`. -/
def b37 : RExpr :=
  (.sqrt (.rat false 3 1))

/-- The expression of `asnFnhk`. -/
def b38 : RExpr :=
  (.mul (.var 1) (.call 36 [(.mul (.add (.div (.mul (.var 0) (.call 37 [])) (.rat false 4 1)) (.div (.sqrt (.sub (.rat false 1 1) (.pow (.div (.var 0) (.rat false 2 1)) 2))) (.rat false 2 1))) (.sin (.div .pi (.var 1))))]))

/-- The expression of `x1_delta_x`. -/
def b39 : RExpr :=
  (.mul (.var 0) (.call 6 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)]))

/-- The expression of `delta4_squared_x`. -/
def b40 : RExpr :=
  (.pow (.call 5 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)]) 2)

/-- The expression of `delta_234_x`. -/
def b41 : RExpr :=
  (.call 6 [(.var 0), (.var 4), (.var 5), (.var 6), (.var 1), (.var 2)])

/-- The expression of `dih3atn_x`. -/
def b42 : RExpr :=
  (.call 7 [(.var 2), (.var 0), (.var 1), (.var 5), (.var 3), (.var 4)])

/-- The expression of `cayleyR6u`. -/
def b43 : RExpr :=
  (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.sub (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.sub (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.sub (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.sub (.add (.sub (.add (.add (.sub (.add (.sub (.add (.sub (.sub (.sub (.sub (.add (.sub (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.add (.add (.add (.sub (.sub (.sub (.add (.sub (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.sub (.sub (.sub (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.add (.sub (.add (.sub (.add (.sub (.sub (.add (.sub (.add (.add (.sub (.sub (.add (.sub (.add (.sub (.sub (.add (.sub (.add (.neg (.mul (.mul (.mul (.var 0) (.var 0)) (.var 3)) (.var 3))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 0)) (.var 5)) (.var 3)) (.var 3))) (.mul (.mul (.mul (.var 5) (.var 5)) (.var 3)) (.var 3))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 0)) (.var 3)) (.var 4))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 5)) (.var 3)) (.var 4))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 0)) (.var 5)) (.var 3)) (.var 4))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 5)) (.var 5)) (.var 3)) (.var 4))) (.mul (.mul (.mul (.var 1) (.var 1)) (.var 4)) (.var 4))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 5)) (.var 4)) (.var 4))) (.mul (.mul (.mul (.var 5) (.var 5)) (.var 4)) (.var 4))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 0)) (.var 3)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 0)) (.var 0)) (.var 3)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 5)) (.var 3)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 0)) (.var 5)) (.var 3)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 1)) (.var 4)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 0)) (.var 4)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 5)) (.var 4)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 0)) (.var 5)) (.var 4)) (.rat false 4 1))) (.mul (.mul (.mul (.var 1) (.var 1)) (.rat false 4 1)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 0)) (.rat false 4 1)) (.rat false 4 1))) (.mul (.mul (.mul (.var 0) (.var 0)) (.rat false 4 1)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 0)) (.var 3)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 5)) (.var 3)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 0)) (.var 5)) (.var 3)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 5)) (.var 5)) (.var 3)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 1)) (.var 4)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 5)) (.var 4)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 5)) (.var 4)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 5)) (.var 5)) (.var 4)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 4 1) (.var 5)) (.var 3)) (.var 4)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 1)) (.rat false 4 1)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 0)) (.rat false 4 1)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 4 1) (.var 1)) (.var 0)) (.rat false 4 1)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 4 1) (.var 2)) (.var 5)) (.rat false 4 1)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 5)) (.rat false 4 1)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 0)) (.var 5)) (.rat false 4 1)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 0)) (.var 3)) (.rat false 4 1)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 5)) (.var 3)) (.rat false 4 1)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 4)) (.rat false 4 1)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 5)) (.var 4)) (.rat false 4 1)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.rat false 4 1)) (.rat false 4 1)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 0)) (.rat false 4 1)) (.rat false 4 1)) (.rat false 4 1))) (.mul (.mul (.mul (.var 2) (.var 2)) (.rat false 4 1)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 5)) (.rat false 4 1)) (.rat false 4 1))) (.mul (.mul (.mul (.var 5) (.var 5)) (.rat false 4 1)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.rat false 4 1)) (.rat false 4 1)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 5)) (.rat false 4 1)) (.rat false 4 1)) (.rat false 4 1))) (.rat false 256 1)) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 0)) (.var 3)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 0)) (.var 0)) (.var 3)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 5)) (.var 3)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 0)) (.var 5)) (.var 3)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 1)) (.var 4)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 4 1) (.var 2)) (.var 0)) (.var 4)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 0)) (.var 4)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 5)) (.var 4)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 4 1) (.var 1)) (.var 5)) (.var 4)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 0)) (.var 5)) (.var 4)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 0)) (.var 3)) (.var 4)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 5)) (.var 3)) (.var 4)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 4)) (.var 4)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 5)) (.var 4)) (.var 4)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 1)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 0)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 0)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 0)) (.var 0)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 4 1) (.var 0)) (.var 3)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 4)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 0)) (.var 4)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 2)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 0)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 5)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 0)) (.var 5)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 4)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 5)) (.var 4)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.rat false 4 1)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 0)) (.rat false 4 1)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 4)) (.rat false 4 1)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.var 2) (.var 2)) (.rat false 90601 10000)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 0)) (.rat false 90601 10000)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.rat false 90601 10000)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 4)) (.rat false 90601 10000)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 0)) (.var 4)) (.rat false 90601 10000)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.var 4) (.var 4)) (.rat false 90601 10000)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 4 1) (.var 2)) (.var 1)) (.var 3)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 0)) (.var 3)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 0)) (.var 3)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 5)) (.var 3)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 5)) (.var 3)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 4 1) (.var 0)) (.var 5)) (.var 3)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 0)) (.var 3)) (.var 3)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 5)) (.var 3)) (.var 3)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 1)) (.var 4)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 1)) (.var 4)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 5)) (.var 4)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 5)) (.var 4)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 3)) (.var 4)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 5)) (.var 3)) (.var 4)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 1)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 1)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 0)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 0)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 3)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 0)) (.var 3)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 4 1) (.var 1)) (.var 4)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 2)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 1)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 5)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 5)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 3)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 5)) (.var 3)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.rat false 4 1)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.rat false 4 1)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 3)) (.rat false 4 1)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 2)) (.rat false 90601 10000)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 1)) (.rat false 90601 10000)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 0)) (.rat false 90601 10000)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 0)) (.rat false 90601 10000)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 3)) (.rat false 90601 10000)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 0)) (.var 3)) (.rat false 90601 10000)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 4)) (.rat false 90601 10000)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 4)) (.rat false 90601 10000)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 3)) (.var 4)) (.rat false 90601 10000)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 4 1) (.var 2)) (.rat false 4 1)) (.rat false 90601 10000)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.var 2) (.var 2)) (.rat false 90601 10000)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 1)) (.rat false 90601 10000)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.var 1) (.var 1)) (.rat false 90601 10000)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 3)) (.rat false 90601 10000)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 3)) (.rat false 90601 10000)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.mul (.var 3) (.var 3)) (.rat false 90601 10000)) (.rat false 301 100)) (.rat false 301 100)))

/-- The expression of `deltaL_x`. -/
def b44 : RExpr :=
  (.call 6 [(.var 1), (.var 2), (.var 3), (.var 4), (.var 5), (.var 0)])

/-- The expression of `deltaL_x4`. -/
def b45 : RExpr :=
  (.call 5 [(.var 1), (.var 2), (.var 3), (.var 4), (.var 5), (.var 0)])

/-- The expression of `ups_x`. -/
def b46 : RExpr :=
  (.add (.add (.add (.sub (.sub (.mul (.neg (.var 0)) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.mul (.mul (.rat false 2 1) (.var 0)) (.var 2))) (.mul (.mul (.rat false 2 1) (.var 0)) (.var 1))) (.mul (.mul (.rat false 2 1) (.var 1)) (.var 2)))

/-- The expression of `ups234_x`. -/
def b47 : RExpr :=
  (.call 46 [(.var 1), (.var 2), (.var 3)])

/-- The expression of `cayleytr6u`. -/
def b48 : RExpr :=
  (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.rat false 2 1) (.var 3)) (.rat false 4 1)) (.rat false 4 1)) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 3)) (.var 4)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.rat true 1 1) (.pow (.var 3) 2)) (.rat false 0 1))) (.mul (.mul (.mul (.rat true 2 1) (.var 5)) (.var 3)) (.rat false 4 1))) (.mul (.mul (.mul (.rat true 2 1) (.var 5)) (.var 3)) (.var 4))) (.mul (.mul (.rat false 2 1) (.var 5)) (.pow (.var 3) 2))) (.mul (.mul (.mul (.mul (.rat true 2 1) (.var 0)) (.var 3)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.rat true 2 1) (.var 0)) (.var 3)) (.rat false 4 1))) (.mul (.mul (.rat false 2 1) (.var 0)) (.pow (.var 3) 2))) (.mul (.mul (.mul (.rat false 4 1) (.var 0)) (.var 5)) (.var 3))) (.mul (.mul (.mul (.rat true 2 1) (.var 1)) (.rat false 4 1)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat true 2 1) (.var 1)) (.var 4)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.rat false 4 1) (.var 1)) (.var 4)) (.rat false 4 1))) (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 3)) (.rat false 0 1))) (.mul (.mul (.mul (.rat true 2 1) (.var 1)) (.var 3)) (.rat false 4 1))) (.mul (.mul (.mul (.rat true 2 1) (.var 1)) (.var 3)) (.var 4))) (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 5)) (.rat false 4 1))) (.mul (.mul (.mul (.rat true 2 1) (.var 1)) (.var 5)) (.var 4))) (.mul (.mul (.mul (.rat true 2 1) (.var 1)) (.var 5)) (.var 3))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 0)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.rat true 2 1) (.var 1)) (.var 0)) (.rat false 4 1))) (.mul (.mul (.mul (.rat true 2 1) (.var 1)) (.var 0)) (.var 3))) (.mul (.mul (.rat true 1 1) (.pow (.var 1) 2)) (.rat false 0 1))) (.mul (.mul (.rat false 2 1) (.pow (.var 1) 2)) (.rat false 4 1))) (.mul (.mul (.rat false 2 1) (.pow (.var 1) 2)) (.var 4))) (.mul (.mul (.mul (.mul (.rat false 4 1) (.var 2)) (.rat false 4 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.rat true 2 1) (.var 2)) (.rat false 4 1)) (.rat false 4 1))) (.mul (.mul (.mul (.mul (.rat true 2 1) (.var 2)) (.var 4)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 3)) (.rat false 0 1))) (.mul (.mul (.mul (.mul (.rat true 2 1) (.var 2)) (.var 3)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.rat true 2 1) (.var 2)) (.var 3)) (.rat false 4 1))) (.mul (.mul (.mul (.rat true 2 1) (.var 2)) (.var 5)) (.rat false 4 1))) (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 5)) (.var 4))) (.mul (.mul (.mul (.rat true 2 1) (.var 2)) (.var 5)) (.var 3))) (.mul (.mul (.mul (.mul (.rat true 2 1) (.var 2)) (.var 0)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 0)) (.rat false 4 1))) (.mul (.mul (.mul (.rat true 2 1) (.var 2)) (.var 0)) (.var 3))) (.mul (.mul (.mul (.rat false 2 1) (.var 2)) (.var 1)) (.rat false 0 1))) (.mul (.mul (.mul (.mul (.rat true 2 1) (.var 2)) (.var 1)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.mul (.rat true 2 1) (.var 2)) (.var 1)) (.rat false 4 1))) (.mul (.mul (.mul (.rat true 2 1) (.var 2)) (.var 1)) (.rat false 4 1))) (.mul (.mul (.mul (.rat true 2 1) (.var 2)) (.var 1)) (.var 4))) (.mul (.mul (.mul (.rat false 4 1) (.var 2)) (.var 1)) (.var 3))) (.mul (.mul (.rat true 1 1) (.pow (.var 2) 2)) (.rat false 0 1))) (.mul (.mul (.mul (.rat false 2 1) (.pow (.var 2) 2)) (.rat false 301 100)) (.rat false 301 100))) (.mul (.mul (.rat false 2 1) (.pow (.var 2) 2)) (.rat false 4 1)))

/-- The expression of `eulerA_x`. -/
def b49 : RExpr :=
  (.add (.add (.add (.mul (.mul (.sqrt (.var 0)) (.sqrt (.var 1))) (.sqrt (.var 2))) (.div (.mul (.sqrt (.var 0)) (.sub (.add (.var 1) (.var 2)) (.var 3))) (.rat false 2 1))) (.div (.mul (.sqrt (.var 1)) (.sub (.add (.var 0) (.var 2)) (.var 4))) (.rat false 2 1))) (.div (.mul (.sqrt (.var 2)) (.sub (.add (.var 0) (.var 1)) (.var 5))) (.rat false 2 1)))

/-- The expression of `dih_x_div_sqrtdelta_posbranch`. -/
def b50 : RExpr :=
  (.mul (.div (.sqrt (.mul (.rat false 4 1) (.var 0))) (.call 5 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)])) (.matan (.div (.mul (.mul (.rat false 4 1) (.var 0)) (.call 6 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)])) (.pow (.call 5 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)]) 2))))

/-- The expression of `tau_residual_x`. -/
def b51 : RExpr :=
  (.add (.add (.mul (.call 4 [(.sqrt (.var 0))]) (.call 50 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)])) (.mul (.call 4 [(.sqrt (.var 1))]) (.call 50 [(.var 1), (.var 2), (.var 0), (.var 4), (.var 5), (.var 3)]))) (.mul (.call 4 [(.sqrt (.var 2))]) (.call 50 [(.var 2), (.var 0), (.var 1), (.var 5), (.var 3), (.var 4)])))

/-- The expression of `proj_x1`. -/
def b52 : RExpr :=
  (.var 0)

/-- The expression of `asn797k`. -/
def b53 : RExpr :=
  (.mul (.var 0) (.call 36 [(.mul (.cos (.rat false 797 1000)) (.sin (.div .pi (.var 0))))]))

/-- The expression of `flat_term2_234_x`. -/
def b54 : RExpr :=
  (.call 12 [(.call 14 [(.var 0), (.var 4), (.var 5), (.var 6), (.var 1), (.var 2)])])

/-- The expression of `mudLs_135_x`. -/
def b55 : RExpr :=
  (.mul (.call 26 [(.sqrt (.mul (.var 2) (.var 2))), (.sqrt (.var 5)), (.sqrt (.var 7))]) (.add (.mul (.div (.rat false 1 1) (.add (.var 0) (.var 1))) (.sub (.call 6 [(.var 5), (.mul (.var 2) (.var 2)), (.var 7), (.mul (.var 3) (.var 3)), (.var 9), (.mul (.var 4) (.var 4))]) (.mul (.var 0) (.var 0)))) (.var 0)))

/-- The expression of `mudLs_126_x`. -/
def b56 : RExpr :=
  (.mul (.call 26 [(.sqrt (.mul (.var 2) (.var 2))), (.sqrt (.var 5)), (.sqrt (.var 6))]) (.add (.mul (.div (.rat false 1 1) (.add (.var 0) (.var 1))) (.sub (.call 6 [(.var 5), (.var 6), (.mul (.var 2) (.var 2)), (.mul (.var 3) (.var 3)), (.mul (.var 4) (.var 4)), (.var 10)]) (.mul (.var 0) (.var 0)))) (.var 0)))

/-- The expression of `mudLs_234_x`. -/
def b57 : RExpr :=
  (.mul (.call 26 [(.sqrt (.mul (.var 2) (.var 2))), (.sqrt (.var 6)), (.sqrt (.var 7))]) (.add (.mul (.div (.rat false 1 1) (.add (.var 0) (.var 1))) (.sub (.call 6 [(.mul (.var 2) (.var 2)), (.var 6), (.var 7), (.var 8), (.mul (.var 3) (.var 3)), (.mul (.var 4) (.var 4))]) (.mul (.var 0) (.var 0)))) (.var 0)))

/-- The expression of `acs`. -/
def b58 : RExpr :=
  (.sub (.div .pi (.rat false 2 1)) (.atan (.div (.var 0) (.sqrt (.sub (.rat false 1 1) (.mul (.var 0) (.var 0)))))))

/-- The expression of `acs_sqrt_x1_d4`. -/
def b59 : RExpr :=
  (.call 58 [(.div (.sqrt (.var 0)) (.rat false 4 1))])

/-- The expression of `arclength_x_123'`. -/
def b60 : RExpr :=
  (.call 58 [(.div (.sub (.add (.var 0) (.var 1)) (.var 2)) (.sqrt (.mul (.mul (.var 0) (.var 1)) (.rat false 4 1))))])

/-- The expression of `vol_x`. -/
def b61 : RExpr :=
  (.div (.sqrt (.call 6 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)])) (.rat false 12 1))

/-- The expression of `tau0`. -/
def b62 : RExpr :=
  (.sub (.mul (.rat false 4 1) .pi) (.mul (.rat false 20 1) (.call 2 [])))

/-- The expression of `mm1`. -/
def b63 : RExpr :=
  (.div (.mul (.call 2 []) (.call 1 [])) (.call 62 []))

/-- The expression of `sqrt2`. -/
def b64 : RExpr :=
  (.sqrt (.rat false 2 1))

/-- The expression of `mm2`. -/
def b65 : RExpr :=
  (.div (.mul (.sub (.mul (.rat false 6 1) (.call 2 [])) .pi) (.call 64 [])) (.mul (.rat false 6 1) (.call 62 [])))

/-- The expression of `gchi`. -/
def b66 : RExpr :=
  (.add (.sub (.div (.mul (.rat false 4 1) (.call 63 [])) .pi) (.div (.mul (.rat false 504 1) (.div (.call 65 []) .pi)) (.rat false 13 1))) (.div (.mul (.mul (.rat false 200 1) (.var 0)) (.div (.call 65 []) .pi)) (.rat false 13 1)))

/-- The expression of `dih4atn_x`. -/
def b67 : RExpr :=
  (.call 7 [(.var 3), (.var 1), (.var 5), (.var 0), (.var 4), (.var 2)])

/-- The expression of `dih5atn_x`. -/
def b68 : RExpr :=
  (.call 7 [(.var 4), (.var 2), (.var 3), (.var 1), (.var 5), (.var 0)])

/-- The expression of `dih6atn_x`. -/
def b69 : RExpr :=
  (.call 7 [(.var 5), (.var 0), (.var 4), (.var 2), (.var 3), (.var 1)])

/-- The expression of `eta_x`. -/
def b70 : RExpr :=
  (.sqrt (.div (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.call 46 [(.var 0), (.var 1), (.var 2)])))

/-- The expression of `rho_x`. -/
def b71 : RExpr :=
  (.add (.add (.add (.sub (.sub (.mul (.mul (.mul (.neg (.var 0)) (.var 0)) (.var 3)) (.var 3)) (.mul (.mul (.mul (.var 1) (.var 1)) (.var 4)) (.var 4))) (.mul (.mul (.mul (.var 2) (.var 2)) (.var 5)) (.var 5))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 0)) (.var 1)) (.var 3)) (.var 4))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 0)) (.var 2)) (.var 3)) (.var 5))) (.mul (.mul (.mul (.mul (.rat false 2 1) (.var 1)) (.var 2)) (.var 4)) (.var 5)))

/-- The expression of `rad2_x`. -/
def b72 : RExpr :=
  (.div (.call 71 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)]) (.mul (.call 6 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)]) (.rat false 4 1)))

/-- The expression of `ldihatn_x`. -/
def b73 : RExpr :=
  (.mul (.call 33 [(.div (.sqrt (.var 0)) (.rat false 2 1))]) (.call 7 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)]))

/-- The expression of `ldih2atn_x`. -/
def b74 : RExpr :=
  (.mul (.call 33 [(.div (.sqrt (.var 1)) (.rat false 2 1))]) (.call 7 [(.var 1), (.var 2), (.var 0), (.var 4), (.var 5), (.var 3)]))

/-- The expression of `ldih6atn_x`. -/
def b75 : RExpr :=
  (.mul (.call 33 [(.div (.sqrt (.var 5)) (.rat false 2 1))]) (.call 7 [(.var 5), (.var 0), (.var 4), (.var 2), (.var 3), (.var 1)]))

/-- The expression of `norm2hh_x`. -/
def b76 : RExpr :=
  (.add (.pow (.sub (.sub (.sqrt (.var 0)) .hminus) (.rat false 6627 5000)) 2) (.add (.add (.add (.add (.add (.rat false 0 1) (.pow (.sub (.sqrt (.var 1)) (.rat false 2 1)) 2)) (.pow (.sub (.sqrt (.var 2)) (.rat false 2 1)) 2)) (.pow (.sub (.sqrt (.var 3)) (.rat false 2 1)) 2)) (.pow (.sub (.sqrt (.var 4)) (.rat false 2 1)) 2)) (.pow (.sub (.sqrt (.var 5)) (.rat false 2 1)) 2)))

/-- The expression of `bump`. -/
def b77 : RExpr :=
  (.mul (.rat false 1 200) (.sub (.rat false 1 1) (.div (.pow (.sub (.var 0) (.rat false 63 50)) 2) (.rat false 106929 25000000))))

/-- The expression of `halfbump_x1`. -/
def b78 : RExpr :=
  (.call 77 [(.div (.sqrt (.var 0)) (.rat false 2 1))])

/-- The expression of `halfbump_x4`. -/
def b79 : RExpr :=
  (.call 77 [(.div (.sqrt (.var 3)) (.rat false 2 1))])

/-- The expression of `gamma2_x_div_azim_v2`. -/
def b80 : RExpr :=
  (.sub (.div (.mul (.sub (.rat false 8 1) (.var 1)) (.sqrt (.var 1))) (.rat false 24 1)) (.sub (.mul (.mul (.rat false 2 1) (.div (.mul (.rat false 2 1) (.call 63 [])) .pi)) (.sub (.rat false 1 1) (.div (.sqrt (.var 1)) (.call 1 [])))) (.mul (.mul (.div (.mul (.rat false 8 1) (.call 65 [])) .pi) (.var 0)) (.call 33 [(.div (.sqrt (.var 1)) (.rat false 2 1))]))))

/-- The expression of `gamma2_x1_div_a_v2`. -/
def b81 : RExpr :=
  (.call 80 [(.var 0), (.var 1)])

/-- The expression of `gamma3atn_x`. -/
def b82 : RExpr :=
  (.sub (.call 61 [(.rat false 2 1), (.rat false 2 1), (.rat false 2 1), (.var 1), (.var 2), (.var 3)]) (.sub (.mul (.div (.mul (.rat false 2 1) (.call 63 [])) .pi) (.sub (.add (.add (.add (.add (.add (.mul (.rat false 2 1) (.call 7 [(.var 1), (.rat false 2 1), (.var 3), (.rat false 2 1), (.var 2), (.rat false 2 1)])) (.mul (.rat false 2 1) (.call 7 [(.var 2), (.rat false 2 1), (.var 1), (.rat false 2 1), (.var 3), (.rat false 2 1)]))) (.mul (.rat false 2 1) (.call 7 [(.var 3), (.rat false 2 1), (.var 2), (.rat false 2 1), (.var 1), (.rat false 2 1)]))) (.call 7 [(.rat false 2 1), (.rat false 2 1), (.rat false 2 1), (.var 1), (.var 2), (.var 3)])) (.call 7 [(.rat false 2 1), (.rat false 2 1), (.rat false 2 1), (.var 2), (.var 3), (.var 1)])) (.call 7 [(.rat false 2 1), (.rat false 2 1), (.rat false 2 1), (.var 3), (.var 1), (.var 2)])) (.mul (.rat false 3 1) .pi))) (.div (.mul (.mul (.add (.add (.mul (.mul (.call 33 [(.mul (.sqrt (.var 1)) (.rat false 1 2))]) (.var 0)) (.call 7 [(.var 1), (.rat false 2 1), (.var 3), (.rat false 2 1), (.var 2), (.rat false 2 1)])) (.mul (.call 33 [(.mul (.sqrt (.var 2)) (.rat false 1 2))]) (.call 7 [(.var 2), (.rat false 2 1), (.var 1), (.rat false 2 1), (.var 3), (.rat false 2 1)]))) (.mul (.call 33 [(.mul (.sqrt (.var 3)) (.rat false 1 2))]) (.call 7 [(.var 3), (.rat false 2 1), (.var 2), (.rat false 2 1), (.var 1), (.rat false 2 1)]))) (.rat false 8 1)) (.call 65 [])) .pi)))

/-- The expression of `proj_x3`. -/
def b83 : RExpr :=
  (.var 2)

/-- The expression of `proj_x4`. -/
def b84 : RExpr :=
  (.var 3)

/-- The expression of `proj_x5`. -/
def b85 : RExpr :=
  (.var 4)

/-- The expression of `sol_euler_x_div_sqrtdelta`. -/
def b86 : RExpr :=
  (.div (.matan (.div (.call 6 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4), (.var 5)]) (.mul (.rat false 4 1) (.pow (.add (.add (.add (.sqrt (.mul (.mul (.var 0) (.var 1)) (.var 2))) (.div (.mul (.sqrt (.var 0)) (.sub (.add (.var 1) (.var 2)) (.var 3))) (.rat false 2 1))) (.div (.mul (.sqrt (.var 1)) (.sub (.add (.var 0) (.var 2)) (.var 4))) (.rat false 2 1))) (.div (.mul (.sqrt (.var 2)) (.sub (.add (.var 0) (.var 1)) (.var 5))) (.rat false 2 1))) 2)))) (.add (.add (.add (.sqrt (.mul (.mul (.var 0) (.var 1)) (.var 2))) (.div (.mul (.sqrt (.var 0)) (.sub (.add (.var 1) (.var 2)) (.var 3))) (.rat false 2 1))) (.div (.mul (.sqrt (.var 1)) (.sub (.add (.var 0) (.var 2)) (.var 4))) (.rat false 2 1))) (.div (.mul (.sqrt (.var 2)) (.sub (.add (.var 0) (.var 1)) (.var 5))) (.rat false 2 1))))

/-- The expression of `gamma3f_x_div_sqrtdelta`. -/
def b87 : RExpr :=
  (.sub (.rat false 1 12) (.sub (.mul (.add (.add (.call 86 [(.var 7), (.rat false 2 1), (.var 6), (.rat false 2 1), (.var 8), (.rat false 2 1)]) (.call 86 [(.var 8), (.rat false 2 1), (.var 7), (.rat false 2 1), (.var 6), (.rat false 2 1)])) (.call 86 [(.var 6), (.rat false 2 1), (.var 8), (.rat false 2 1), (.var 7), (.rat false 2 1)])) (.div (.mul (.rat false 2 1) (.call 63 [])) .pi)) (.mul (.add (.add (.mul (.mul (.call 33 [(.mul (.sqrt (.var 6)) (.rat false 1 2))]) (.var 0)) (.call 50 [(.var 6), (.rat false 2 1), (.var 8), (.rat false 2 1), (.var 7), (.rat false 2 1)])) (.mul (.mul (.call 33 [(.mul (.sqrt (.var 7)) (.rat false 1 2))]) (.var 1)) (.call 50 [(.var 7), (.rat false 2 1), (.var 6), (.rat false 2 1), (.var 8), (.rat false 2 1)]))) (.mul (.mul (.call 33 [(.mul (.sqrt (.var 8)) (.rat false 1 2))]) (.var 2)) (.call 50 [(.var 8), (.rat false 2 1), (.var 7), (.rat false 2 1), (.var 6), (.rat false 2 1)]))) (.div (.mul (.rat false 8 1) (.call 65 [])) .pi))))

/-- The expression of `dih4_x_div_sqrtdelta_posbranch`. -/
def b88 : RExpr :=
  (.call 50 [(.var 3), (.var 1), (.var 5), (.var 0), (.var 4), (.var 2)])

/-- The expression of `arclength_x1'`. -/
def b89 : RExpr :=
  (.call 58 [(.div (.sub (.add (.var 2) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 1))) (.sqrt (.mul (.mul (.mul (.var 2) (.var 0)) (.var 0)) (.rat false 4 1))))])

/-- The expression of `arc_hhn`. -/
def b90 : RExpr :=
  (.add (.div .pi (.rat false 2 1)) (.atan (.div (.rat true 5438 625) (.sqrt (.rat false 53504 625)))))

/-- The expression of `sol_euler345_x_div_sqrtdelta`. -/
def b91 : RExpr :=
  (.call 86 [(.var 4), (.var 2), (.var 3), (.var 1), (.var 5), (.var 0)])

/-- The expression of `sol_euler156_x_div_sqrtdelta`. -/
def b92 : RExpr :=
  (.call 86 [(.var 5), (.var 0), (.var 4), (.var 2), (.var 3), (.var 1)])

/-- The expression of `sol_euler246_x_div_sqrtdelta`. -/
def b93 : RExpr :=
  (.call 86 [(.var 3), (.var 1), (.var 5), (.var 0), (.var 4), (.var 2)])

/-- The expression of `ldih2_x_div_sqrtdelta_posbranch`. -/
def b94 : RExpr :=
  (.mul (.call 33 [(.div (.sqrt (.var 1)) (.rat false 2 1))]) (.call 50 [(.var 1), (.var 2), (.var 0), (.var 4), (.var 5), (.var 3)]))

/-- The expression of `ldih3_x_div_sqrtdelta_posbranch`. -/
def b95 : RExpr :=
  (.mul (.call 33 [(.div (.sqrt (.var 2)) (.rat false 2 1))]) (.call 50 [(.var 2), (.var 0), (.var 1), (.var 5), (.var 3), (.var 4)]))

/-- The expression of `ldih5_x_div_sqrtdelta_posbranch`. -/
def b96 : RExpr :=
  (.mul (.call 33 [(.div (.sqrt (.var 4)) (.rat false 2 1))]) (.call 50 [(.var 4), (.var 2), (.var 3), (.var 1), (.var 5), (.var 0)]))

/-- The expression of `ldih6_x_div_sqrtdelta_posbranch`. -/
def b97 : RExpr :=
  (.mul (.call 33 [(.div (.sqrt (.var 5)) (.rat false 2 1))]) (.call 50 [(.var 5), (.var 0), (.var 4), (.var 2), (.var 3), (.var 1)]))

/-- The expressions of the functions. -/
def lib : List RExpr := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63, b64, b65, b66, b67, b68, b69, b70, b71, b72, b73, b74, b75, b76, b77, b78, b79, b80, b81, b82, b83, b84, b85, b86, b87, b88, b89, b90, b91, b92, b93, b94, b95, b96, b97]

/-- The real functions, on the list of their arguments. -/
noncomputable def fns : List (List ℝ → ℝ) := [
  fun a => unit6 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun _ => sqrt8,
  fun _ => sol0,
  fun _ => const1,
  fun a => rho_fun (a.getD 0 0),
  fun a => delta_x4 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => delta_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => dihatn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => rhazimatn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => rhazim2atn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => rhazim3atn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => flat_term (a.getD 0 0),
  fun a => flat_term_x (a.getD 0 0),
  fun a => delta_x1 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => edge2_flatD_x1 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => flat_term2_135_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) (a.getD 7 0) (a.getD 8 0),
  fun a => sqrt_x1 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => sqrt_x3 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => flat_term2_126_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) (a.getD 7 0) (a.getD 8 0),
  fun a => delta_135_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) (a.getD 7 0) (a.getD 8 0),
  fun a => delta_126_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) (a.getD 7 0) (a.getD 8 0),
  fun a => sqrt_x2 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => sqrt_x5 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => sqrt_x6 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => sqrt_x4 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => dih2atn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => mu_y (a.getD 0 0) (a.getD 1 0) (a.getD 2 0),
  fun a => taud_D1_num_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => taud_D2_num_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => taud_x' (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => num1 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => dnum1 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => mu6_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => lfun (a.getD 0 0),
  fun a => lfun_y1 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => proj_x2 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => asn (a.getD 0 0),
  fun _ => sqrt3,
  fun a => asnFnhk (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => x1_delta_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => delta4_squared_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => delta_234_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) (a.getD 7 0) (a.getD 8 0),
  fun a => dih3atn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => cayleyR6u (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => deltaL_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0),
  fun a => deltaL_x4 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0),
  fun a => ups_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0),
  fun a => ups234_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => cayleytr6u (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => eulerA_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => dih_x_div_sqrtdelta_posbranch (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => tau_residual_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => proj_x1 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => asn797k (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => flat_term2_234_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) (a.getD 7 0) (a.getD 8 0),
  fun a => mudLs_135_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) (a.getD 7 0) (a.getD 8 0) (a.getD 9 0) (a.getD 10 0),
  fun a => mudLs_126_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) (a.getD 7 0) (a.getD 8 0) (a.getD 9 0) (a.getD 10 0),
  fun a => mudLs_234_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) (a.getD 7 0) (a.getD 8 0) (a.getD 9 0) (a.getD 10 0),
  fun a => acs (a.getD 0 0),
  fun a => acs_sqrt_x1_d4 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => arclength_x_123' (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => vol_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun _ => tau0,
  fun _ => mm1,
  fun _ => sqrt2,
  fun _ => mm2,
  fun a => gchi (a.getD 0 0),
  fun a => dih4atn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => dih5atn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => dih6atn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => eta_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0),
  fun a => rho_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => rad2_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => ldihatn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => ldih2atn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => ldih6atn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => norm2hh_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => bump (a.getD 0 0),
  fun a => halfbump_x1 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => halfbump_x4 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => gamma2_x_div_azim_v2 (a.getD 0 0) (a.getD 1 0),
  fun a => gamma2_x1_div_a_v2 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0),
  fun a => gamma3atn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0),
  fun a => proj_x3 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => proj_x4 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => proj_x5 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => sol_euler_x_div_sqrtdelta (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => gamma3f_x_div_sqrtdelta (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) (a.getD 7 0) (a.getD 8 0),
  fun a => dih4_x_div_sqrtdelta_posbranch (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => arclength_x1' (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) (a.getD 7 0),
  fun _ => arc_hhn,
  fun a => sol_euler345_x_div_sqrtdelta (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => sol_euler156_x_div_sqrtdelta (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => sol_euler246_x_div_sqrtdelta (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => ldih2_x_div_sqrtdelta_posbranch (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => ldih3_x_div_sqrtdelta_posbranch (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => ldih5_x_div_sqrtdelta_posbranch (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0),
  fun a => ldih6_x_div_sqrtdelta_posbranch (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0)]

/-- The table of the real functions. -/
noncomputable def L (f : ℕ) (args : List ℝ) : ℝ := (fns.getD f (fun _ => 0)) args

theorem L_0 (x1 x2 x3 x4 x5 x6 : ℝ) : L 0 [x1, x2, x3, x4, x5, x6] = unit6 x1 x2 x3 x4 x5 x6 := rfl
theorem L_1 : L 1 [] = sqrt8 := rfl
theorem L_2 : L 2 [] = sol0 := rfl
theorem L_3 : L 3 [] = const1 := rfl
theorem L_4 (x1 : ℝ) : L 4 [x1] = rho_fun x1 := rfl
theorem L_5 (x1 x2 x3 x4 x5 x6 : ℝ) : L 5 [x1, x2, x3, x4, x5, x6] = delta_x4 x1 x2 x3 x4 x5 x6 := rfl
theorem L_6 (x1 x2 x3 x4 x5 x6 : ℝ) : L 6 [x1, x2, x3, x4, x5, x6] = delta_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_7 (x1 x2 x3 x4 x5 x6 : ℝ) : L 7 [x1, x2, x3, x4, x5, x6] = dihatn_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_8 (x1 x2 x3 x4 x5 x6 : ℝ) : L 8 [x1, x2, x3, x4, x5, x6] = rhazimatn_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_9 (x1 x2 x3 x4 x5 x6 : ℝ) : L 9 [x1, x2, x3, x4, x5, x6] = rhazim2atn_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_10 (x1 x2 x3 x4 x5 x6 : ℝ) : L 10 [x1, x2, x3, x4, x5, x6] = rhazim3atn_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_11 (x1 : ℝ) : L 11 [x1] = flat_term x1 := rfl
theorem L_12 (x1 : ℝ) : L 12 [x1] = flat_term_x x1 := rfl
theorem L_13 (x1 x2 x3 x4 x5 x6 : ℝ) : L 13 [x1, x2, x3, x4, x5, x6] = delta_x1 x1 x2 x3 x4 x5 x6 := rfl
theorem L_14 (x1 x2 x3 x4 x5 x6 : ℝ) : L 14 [x1, x2, x3, x4, x5, x6] = edge2_flatD_x1 x1 x2 x3 x4 x5 x6 := rfl
theorem L_15 (x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : L 15 [x1, x2, x3, x4, x5, x6, x7, x8, x9] = flat_term2_135_x x1 x2 x3 x4 x5 x6 x7 x8 x9 := rfl
theorem L_16 (x1 x2 x3 x4 x5 x6 : ℝ) : L 16 [x1, x2, x3, x4, x5, x6] = sqrt_x1 x1 x2 x3 x4 x5 x6 := rfl
theorem L_17 (x1 x2 x3 x4 x5 x6 : ℝ) : L 17 [x1, x2, x3, x4, x5, x6] = sqrt_x3 x1 x2 x3 x4 x5 x6 := rfl
theorem L_18 (x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : L 18 [x1, x2, x3, x4, x5, x6, x7, x8, x9] = flat_term2_126_x x1 x2 x3 x4 x5 x6 x7 x8 x9 := rfl
theorem L_19 (x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : L 19 [x1, x2, x3, x4, x5, x6, x7, x8, x9] = delta_135_x x1 x2 x3 x4 x5 x6 x7 x8 x9 := rfl
theorem L_20 (x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : L 20 [x1, x2, x3, x4, x5, x6, x7, x8, x9] = delta_126_x x1 x2 x3 x4 x5 x6 x7 x8 x9 := rfl
theorem L_21 (x1 x2 x3 x4 x5 x6 : ℝ) : L 21 [x1, x2, x3, x4, x5, x6] = sqrt_x2 x1 x2 x3 x4 x5 x6 := rfl
theorem L_22 (x1 x2 x3 x4 x5 x6 : ℝ) : L 22 [x1, x2, x3, x4, x5, x6] = sqrt_x5 x1 x2 x3 x4 x5 x6 := rfl
theorem L_23 (x1 x2 x3 x4 x5 x6 : ℝ) : L 23 [x1, x2, x3, x4, x5, x6] = sqrt_x6 x1 x2 x3 x4 x5 x6 := rfl
theorem L_24 (x1 x2 x3 x4 x5 x6 : ℝ) : L 24 [x1, x2, x3, x4, x5, x6] = sqrt_x4 x1 x2 x3 x4 x5 x6 := rfl
theorem L_25 (x1 x2 x3 x4 x5 x6 : ℝ) : L 25 [x1, x2, x3, x4, x5, x6] = dih2atn_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_26 (x1 x2 x3 : ℝ) : L 26 [x1, x2, x3] = mu_y x1 x2 x3 := rfl
theorem L_27 (x1 x2 x3 x4 x5 x6 : ℝ) : L 27 [x1, x2, x3, x4, x5, x6] = taud_D1_num_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_28 (x1 x2 x3 x4 x5 x6 : ℝ) : L 28 [x1, x2, x3, x4, x5, x6] = taud_D2_num_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_29 (x1 x2 x3 x4 x5 x6 : ℝ) : L 29 [x1, x2, x3, x4, x5, x6] = taud_x' x1 x2 x3 x4 x5 x6 := rfl
theorem L_30 (x1 x2 x3 x4 x5 x6 : ℝ) : L 30 [x1, x2, x3, x4, x5, x6] = num1 x1 x2 x3 x4 x5 x6 := rfl
theorem L_31 (x1 x2 x3 x4 x5 x6 : ℝ) : L 31 [x1, x2, x3, x4, x5, x6] = dnum1 x1 x2 x3 x4 x5 x6 := rfl
theorem L_32 (x1 x2 x3 x4 x5 x6 : ℝ) : L 32 [x1, x2, x3, x4, x5, x6] = mu6_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_33 (x1 : ℝ) : L 33 [x1] = lfun x1 := rfl
theorem L_34 (x1 x2 x3 x4 x5 x6 : ℝ) : L 34 [x1, x2, x3, x4, x5, x6] = lfun_y1 x1 x2 x3 x4 x5 x6 := rfl
theorem L_35 (x1 x2 x3 x4 x5 x6 : ℝ) : L 35 [x1, x2, x3, x4, x5, x6] = proj_x2 x1 x2 x3 x4 x5 x6 := rfl
theorem L_36 (x1 : ℝ) : L 36 [x1] = asn x1 := rfl
theorem L_37 : L 37 [] = sqrt3 := rfl
theorem L_38 (x1 x2 x3 x4 x5 x6 : ℝ) : L 38 [x1, x2, x3, x4, x5, x6] = asnFnhk x1 x2 x3 x4 x5 x6 := rfl
theorem L_39 (x1 x2 x3 x4 x5 x6 : ℝ) : L 39 [x1, x2, x3, x4, x5, x6] = x1_delta_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_40 (x1 x2 x3 x4 x5 x6 : ℝ) : L 40 [x1, x2, x3, x4, x5, x6] = delta4_squared_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_41 (x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : L 41 [x1, x2, x3, x4, x5, x6, x7, x8, x9] = delta_234_x x1 x2 x3 x4 x5 x6 x7 x8 x9 := rfl
theorem L_42 (x1 x2 x3 x4 x5 x6 : ℝ) : L 42 [x1, x2, x3, x4, x5, x6] = dih3atn_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_43 (x1 x2 x3 x4 x5 x6 : ℝ) : L 43 [x1, x2, x3, x4, x5, x6] = cayleyR6u x1 x2 x3 x4 x5 x6 := rfl
theorem L_44 (x1 x2 x3 x4 x5 x6 x7 : ℝ) : L 44 [x1, x2, x3, x4, x5, x6, x7] = deltaL_x x1 x2 x3 x4 x5 x6 x7 := rfl
theorem L_45 (x1 x2 x3 x4 x5 x6 x7 : ℝ) : L 45 [x1, x2, x3, x4, x5, x6, x7] = deltaL_x4 x1 x2 x3 x4 x5 x6 x7 := rfl
theorem L_46 (x1 x2 x3 : ℝ) : L 46 [x1, x2, x3] = ups_x x1 x2 x3 := rfl
theorem L_47 (x1 x2 x3 x4 x5 x6 : ℝ) : L 47 [x1, x2, x3, x4, x5, x6] = ups234_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_48 (x1 x2 x3 x4 x5 x6 : ℝ) : L 48 [x1, x2, x3, x4, x5, x6] = cayleytr6u x1 x2 x3 x4 x5 x6 := rfl
theorem L_49 (x1 x2 x3 x4 x5 x6 : ℝ) : L 49 [x1, x2, x3, x4, x5, x6] = eulerA_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_50 (x1 x2 x3 x4 x5 x6 : ℝ) : L 50 [x1, x2, x3, x4, x5, x6] = dih_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 := rfl
theorem L_51 (x1 x2 x3 x4 x5 x6 : ℝ) : L 51 [x1, x2, x3, x4, x5, x6] = tau_residual_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_52 (x1 x2 x3 x4 x5 x6 : ℝ) : L 52 [x1, x2, x3, x4, x5, x6] = proj_x1 x1 x2 x3 x4 x5 x6 := rfl
theorem L_53 (x1 x2 x3 x4 x5 x6 : ℝ) : L 53 [x1, x2, x3, x4, x5, x6] = asn797k x1 x2 x3 x4 x5 x6 := rfl
theorem L_54 (x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : L 54 [x1, x2, x3, x4, x5, x6, x7, x8, x9] = flat_term2_234_x x1 x2 x3 x4 x5 x6 x7 x8 x9 := rfl
theorem L_55 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : ℝ) : L 55 [x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11] = mudLs_135_x x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 := rfl
theorem L_56 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : ℝ) : L 56 [x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11] = mudLs_126_x x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 := rfl
theorem L_57 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : ℝ) : L 57 [x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11] = mudLs_234_x x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 := rfl
theorem L_58 (x1 : ℝ) : L 58 [x1] = acs x1 := rfl
theorem L_59 (x1 x2 x3 x4 x5 x6 : ℝ) : L 59 [x1, x2, x3, x4, x5, x6] = acs_sqrt_x1_d4 x1 x2 x3 x4 x5 x6 := rfl
theorem L_60 (x1 x2 x3 x4 x5 x6 : ℝ) : L 60 [x1, x2, x3, x4, x5, x6] = arclength_x_123' x1 x2 x3 x4 x5 x6 := rfl
theorem L_61 (x1 x2 x3 x4 x5 x6 : ℝ) : L 61 [x1, x2, x3, x4, x5, x6] = vol_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_62 : L 62 [] = tau0 := rfl
theorem L_63 : L 63 [] = mm1 := rfl
theorem L_64 : L 64 [] = sqrt2 := rfl
theorem L_65 : L 65 [] = mm2 := rfl
theorem L_66 (x1 : ℝ) : L 66 [x1] = gchi x1 := rfl
theorem L_67 (x1 x2 x3 x4 x5 x6 : ℝ) : L 67 [x1, x2, x3, x4, x5, x6] = dih4atn_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_68 (x1 x2 x3 x4 x5 x6 : ℝ) : L 68 [x1, x2, x3, x4, x5, x6] = dih5atn_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_69 (x1 x2 x3 x4 x5 x6 : ℝ) : L 69 [x1, x2, x3, x4, x5, x6] = dih6atn_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_70 (x1 x2 x3 : ℝ) : L 70 [x1, x2, x3] = eta_x x1 x2 x3 := rfl
theorem L_71 (x1 x2 x3 x4 x5 x6 : ℝ) : L 71 [x1, x2, x3, x4, x5, x6] = rho_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_72 (x1 x2 x3 x4 x5 x6 : ℝ) : L 72 [x1, x2, x3, x4, x5, x6] = rad2_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_73 (x1 x2 x3 x4 x5 x6 : ℝ) : L 73 [x1, x2, x3, x4, x5, x6] = ldihatn_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_74 (x1 x2 x3 x4 x5 x6 : ℝ) : L 74 [x1, x2, x3, x4, x5, x6] = ldih2atn_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_75 (x1 x2 x3 x4 x5 x6 : ℝ) : L 75 [x1, x2, x3, x4, x5, x6] = ldih6atn_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_76 (x1 x2 x3 x4 x5 x6 : ℝ) : L 76 [x1, x2, x3, x4, x5, x6] = norm2hh_x x1 x2 x3 x4 x5 x6 := rfl
theorem L_77 (x1 : ℝ) : L 77 [x1] = bump x1 := rfl
theorem L_78 (x1 x2 x3 x4 x5 x6 : ℝ) : L 78 [x1, x2, x3, x4, x5, x6] = halfbump_x1 x1 x2 x3 x4 x5 x6 := rfl
theorem L_79 (x1 x2 x3 x4 x5 x6 : ℝ) : L 79 [x1, x2, x3, x4, x5, x6] = halfbump_x4 x1 x2 x3 x4 x5 x6 := rfl
theorem L_80 (x1 x2 : ℝ) : L 80 [x1, x2] = gamma2_x_div_azim_v2 x1 x2 := rfl
theorem L_81 (x1 x2 x3 x4 x5 x6 x7 : ℝ) : L 81 [x1, x2, x3, x4, x5, x6, x7] = gamma2_x1_div_a_v2 x1 x2 x3 x4 x5 x6 x7 := rfl
theorem L_82 (x1 x2 x3 x4 : ℝ) : L 82 [x1, x2, x3, x4] = gamma3atn_x x1 x2 x3 x4 := rfl
theorem L_83 (x1 x2 x3 x4 x5 x6 : ℝ) : L 83 [x1, x2, x3, x4, x5, x6] = proj_x3 x1 x2 x3 x4 x5 x6 := rfl
theorem L_84 (x1 x2 x3 x4 x5 x6 : ℝ) : L 84 [x1, x2, x3, x4, x5, x6] = proj_x4 x1 x2 x3 x4 x5 x6 := rfl
theorem L_85 (x1 x2 x3 x4 x5 x6 : ℝ) : L 85 [x1, x2, x3, x4, x5, x6] = proj_x5 x1 x2 x3 x4 x5 x6 := rfl
theorem L_86 (x1 x2 x3 x4 x5 x6 : ℝ) : L 86 [x1, x2, x3, x4, x5, x6] = sol_euler_x_div_sqrtdelta x1 x2 x3 x4 x5 x6 := rfl
theorem L_87 (x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : L 87 [x1, x2, x3, x4, x5, x6, x7, x8, x9] = gamma3f_x_div_sqrtdelta x1 x2 x3 x4 x5 x6 x7 x8 x9 := rfl
theorem L_88 (x1 x2 x3 x4 x5 x6 : ℝ) : L 88 [x1, x2, x3, x4, x5, x6] = dih4_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 := rfl
theorem L_89 (x1 x2 x3 x4 x5 x6 x7 x8 : ℝ) : L 89 [x1, x2, x3, x4, x5, x6, x7, x8] = arclength_x1' x1 x2 x3 x4 x5 x6 x7 x8 := rfl
theorem L_90 : L 90 [] = arc_hhn := rfl
theorem L_91 (x1 x2 x3 x4 x5 x6 : ℝ) : L 91 [x1, x2, x3, x4, x5, x6] = sol_euler345_x_div_sqrtdelta x1 x2 x3 x4 x5 x6 := rfl
theorem L_92 (x1 x2 x3 x4 x5 x6 : ℝ) : L 92 [x1, x2, x3, x4, x5, x6] = sol_euler156_x_div_sqrtdelta x1 x2 x3 x4 x5 x6 := rfl
theorem L_93 (x1 x2 x3 x4 x5 x6 : ℝ) : L 93 [x1, x2, x3, x4, x5, x6] = sol_euler246_x_div_sqrtdelta x1 x2 x3 x4 x5 x6 := rfl
theorem L_94 (x1 x2 x3 x4 x5 x6 : ℝ) : L 94 [x1, x2, x3, x4, x5, x6] = ldih2_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 := rfl
theorem L_95 (x1 x2 x3 x4 x5 x6 : ℝ) : L 95 [x1, x2, x3, x4, x5, x6] = ldih3_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 := rfl
theorem L_96 (x1 x2 x3 x4 x5 x6 : ℝ) : L 96 [x1, x2, x3, x4, x5, x6] = ldih5_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 := rfl
theorem L_97 (x1 x2 x3 x4 x5 x6 : ℝ) : L 97 [x1, x2, x3, x4, x5, x6] = ldih6_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 := rfl

theorem ok_0 (a : List ℝ) : b0.eval L a = unit6 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold unit6
  simp only [b0, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]
  norm_num [CAP.TaylorModel.qval]

theorem ok_1 (a : List ℝ) : b1.eval L a = sqrt8 := by
  unfold sqrt8
  simp only [b1, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]
  norm_num [CAP.TaylorModel.qval]

theorem ok_2 (a : List ℝ) : b2.eval L a = sol0 := by
  unfold sol0
  simp only [b2, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_1]
  norm_num [CAP.TaylorModel.qval]

theorem ok_3 (a : List ℝ) : b3.eval L a = const1 := by
  unfold const1
  simp only [b3, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_2]

theorem ok_4 (a : List ℝ) : b4.eval L a = rho_fun (a.getD 0 0) := by
  unfold rho_fun
  simp only [b4, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_3]
  norm_num [CAP.TaylorModel.qval]

theorem ok_5 (a : List ℝ) : b5.eval L a = delta_x4 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold delta_x4
  simp only [b5, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]

theorem ok_6 (a : List ℝ) : b6.eval L a = delta_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold delta_x
  simp only [b6, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]

theorem ok_7 (a : List ℝ) : b7.eval L a = dihatn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold dihatn_x
  simp only [b7, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_5, L_6]
  norm_num [CAP.TaylorModel.qval]

theorem ok_8 (a : List ℝ) : b8.eval L a = rhazimatn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold rhazimatn_x
  simp only [b8, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_4, L_7]

theorem ok_9 (a : List ℝ) : b9.eval L a = rhazim2atn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold rhazim2atn_x
  simp only [b9, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_4, L_7]

theorem ok_10 (a : List ℝ) : b10.eval L a = rhazim3atn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold rhazim3atn_x
  simp only [b10, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_4, L_7]

theorem ok_11 (a : List ℝ) : b11.eval L a = flat_term (a.getD 0 0) := by
  unfold flat_term
  simp only [b11, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_2]
  norm_num [CAP.TaylorModel.qval]

theorem ok_12 (a : List ℝ) : b12.eval L a = flat_term_x (a.getD 0 0) := by
  unfold flat_term_x
  simp only [b12, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_11]

theorem ok_13 (a : List ℝ) : b13.eval L a = delta_x1 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold delta_x1
  simp only [b13, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]

theorem ok_14 (a : List ℝ) : b14.eval L a = edge2_flatD_x1 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold edge2_flatD_x1
  simp only [b14, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_6, L_13]
  norm_num [CAP.TaylorModel.qval]

theorem ok_15 (a : List ℝ) : b15.eval L a = flat_term2_135_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) (a.getD 7 0) (a.getD 8 0) := by
  unfold flat_term2_135_x
  simp only [b15, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_12, L_14]

theorem ok_16 (a : List ℝ) : b16.eval L a = sqrt_x1 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold sqrt_x1
  simp only [b16, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]

theorem ok_17 (a : List ℝ) : b17.eval L a = sqrt_x3 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold sqrt_x3
  simp only [b17, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]

theorem ok_18 (a : List ℝ) : b18.eval L a = flat_term2_126_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) (a.getD 7 0) (a.getD 8 0) := by
  unfold flat_term2_126_x
  simp only [b18, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_12, L_14]

theorem ok_19 (a : List ℝ) : b19.eval L a = delta_135_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) (a.getD 7 0) (a.getD 8 0) := by
  unfold delta_135_x
  simp only [b19, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_6]

theorem ok_20 (a : List ℝ) : b20.eval L a = delta_126_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) (a.getD 7 0) (a.getD 8 0) := by
  unfold delta_126_x
  simp only [b20, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_6]

theorem ok_21 (a : List ℝ) : b21.eval L a = sqrt_x2 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold sqrt_x2
  simp only [b21, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]

theorem ok_22 (a : List ℝ) : b22.eval L a = sqrt_x5 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold sqrt_x5
  simp only [b22, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]

theorem ok_23 (a : List ℝ) : b23.eval L a = sqrt_x6 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold sqrt_x6
  simp only [b23, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]

theorem ok_24 (a : List ℝ) : b24.eval L a = sqrt_x4 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold sqrt_x4
  simp only [b24, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]

theorem ok_25 (a : List ℝ) : b25.eval L a = dih2atn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold dih2atn_x
  simp only [b25, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_7]

theorem ok_26 (a : List ℝ) : b26.eval L a = mu_y (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) := by
  unfold mu_y
  simp only [b26, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]
  norm_num [CAP.TaylorModel.qval]

theorem ok_27 (a : List ℝ) : b27.eval L a = taud_D1_num_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold taud_D1_num_x
  simp only [b27, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_2, L_6, L_13, L_26]
  norm_num [CAP.TaylorModel.qval]

theorem ok_28 (a : List ℝ) : b28.eval L a = taud_D2_num_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold taud_D2_num_x
  simp only [b28, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_6, L_13, L_26]
  norm_num [CAP.TaylorModel.qval]

theorem ok_29 (a : List ℝ) : b29.eval L a = taud_x' (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold taud_x'
  simp only [b29, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_6, L_12, L_26]

theorem ok_30 (a : List ℝ) : b30.eval L a = num1 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold num1
  simp only [b30, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]
  norm_num [CAP.TaylorModel.qval]

theorem ok_31 (a : List ℝ) : b31.eval L a = dnum1 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold dnum1
  simp only [b31, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]
  norm_num [CAP.TaylorModel.qval]

theorem ok_32 (a : List ℝ) : b32.eval L a = mu6_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold mu6_x
  simp only [b32, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_26]

theorem ok_33 (a : List ℝ) : b33.eval L a = lfun (a.getD 0 0) := by
  unfold lfun
  simp only [b33, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]
  norm_num [CAP.TaylorModel.qval]

theorem ok_34 (a : List ℝ) : b34.eval L a = lfun_y1 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold lfun_y1
  simp only [b34, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_33]

theorem ok_35 (a : List ℝ) : b35.eval L a = proj_x2 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold proj_x2
  simp only [b35, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]

theorem ok_36 (a : List ℝ) : b36.eval L a = asn (a.getD 0 0) := by
  unfold asn
  simp only [b36, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]
  norm_num [CAP.TaylorModel.qval]

theorem ok_37 (a : List ℝ) : b37.eval L a = sqrt3 := by
  unfold sqrt3
  simp only [b37, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]
  norm_num [CAP.TaylorModel.qval]

theorem ok_38 (a : List ℝ) : b38.eval L a = asnFnhk (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold asnFnhk
  simp only [b38, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_36, L_37]
  norm_num [CAP.TaylorModel.qval]

theorem ok_39 (a : List ℝ) : b39.eval L a = x1_delta_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold x1_delta_x
  simp only [b39, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_6]

theorem ok_40 (a : List ℝ) : b40.eval L a = delta4_squared_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold delta4_squared_x
  simp only [b40, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_5]

theorem ok_41 (a : List ℝ) : b41.eval L a = delta_234_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) (a.getD 7 0) (a.getD 8 0) := by
  unfold delta_234_x
  simp only [b41, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_6]

theorem ok_42 (a : List ℝ) : b42.eval L a = dih3atn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold dih3atn_x
  simp only [b42, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_7]

theorem ok_43 (a : List ℝ) : b43.eval L a = cayleyR6u (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold cayleyR6u
  simp only [b43, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]
  norm_num [CAP.TaylorModel.qval]

theorem ok_44 (a : List ℝ) : b44.eval L a = deltaL_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) := by
  unfold deltaL_x
  simp only [b44, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_6]

theorem ok_45 (a : List ℝ) : b45.eval L a = deltaL_x4 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) := by
  unfold deltaL_x4
  simp only [b45, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_5]

theorem ok_46 (a : List ℝ) : b46.eval L a = ups_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) := by
  unfold ups_x
  simp only [b46, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]
  norm_num [CAP.TaylorModel.qval]

theorem ok_47 (a : List ℝ) : b47.eval L a = ups234_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold ups234_x
  simp only [b47, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_46]

theorem ok_48 (a : List ℝ) : b48.eval L a = cayleytr6u (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold cayleytr6u
  simp only [b48, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]
  norm_num [CAP.TaylorModel.qval]

theorem ok_49 (a : List ℝ) : b49.eval L a = eulerA_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold eulerA_x
  simp only [b49, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]
  norm_num [CAP.TaylorModel.qval]

theorem ok_50 (a : List ℝ) : b50.eval L a = dih_x_div_sqrtdelta_posbranch (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold dih_x_div_sqrtdelta_posbranch
  simp only [b50, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_5, L_6]
  norm_num [CAP.TaylorModel.qval]

theorem ok_51 (a : List ℝ) : b51.eval L a = tau_residual_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold tau_residual_x
  simp only [b51, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_4, L_50]

theorem ok_52 (a : List ℝ) : b52.eval L a = proj_x1 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold proj_x1
  simp only [b52, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]

theorem ok_53 (a : List ℝ) : b53.eval L a = asn797k (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold asn797k
  simp only [b53, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_36]
  norm_num [CAP.TaylorModel.qval]

theorem ok_54 (a : List ℝ) : b54.eval L a = flat_term2_234_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) (a.getD 7 0) (a.getD 8 0) := by
  unfold flat_term2_234_x
  simp only [b54, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_12, L_14]

theorem ok_55 (a : List ℝ) : b55.eval L a = mudLs_135_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) (a.getD 7 0) (a.getD 8 0) (a.getD 9 0) (a.getD 10 0) := by
  unfold mudLs_135_x
  simp only [b55, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_6, L_26]
  norm_num [CAP.TaylorModel.qval]

theorem ok_56 (a : List ℝ) : b56.eval L a = mudLs_126_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) (a.getD 7 0) (a.getD 8 0) (a.getD 9 0) (a.getD 10 0) := by
  unfold mudLs_126_x
  simp only [b56, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_6, L_26]
  norm_num [CAP.TaylorModel.qval]

theorem ok_57 (a : List ℝ) : b57.eval L a = mudLs_234_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) (a.getD 7 0) (a.getD 8 0) (a.getD 9 0) (a.getD 10 0) := by
  unfold mudLs_234_x
  simp only [b57, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_6, L_26]
  norm_num [CAP.TaylorModel.qval]

theorem ok_58 (a : List ℝ) : b58.eval L a = acs (a.getD 0 0) := by
  unfold acs
  simp only [b58, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]
  norm_num [CAP.TaylorModel.qval]

theorem ok_59 (a : List ℝ) : b59.eval L a = acs_sqrt_x1_d4 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold acs_sqrt_x1_d4
  simp only [b59, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_58]
  norm_num [CAP.TaylorModel.qval]

theorem ok_60 (a : List ℝ) : b60.eval L a = arclength_x_123' (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold arclength_x_123'
  simp only [b60, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_58]
  norm_num [CAP.TaylorModel.qval]

theorem ok_61 (a : List ℝ) : b61.eval L a = vol_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold vol_x
  simp only [b61, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_6]
  norm_num [CAP.TaylorModel.qval]

theorem ok_62 (a : List ℝ) : b62.eval L a = tau0 := by
  unfold tau0
  simp only [b62, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_2]
  norm_num [CAP.TaylorModel.qval]

theorem ok_63 (a : List ℝ) : b63.eval L a = mm1 := by
  unfold mm1
  simp only [b63, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_1, L_2, L_62]

theorem ok_64 (a : List ℝ) : b64.eval L a = sqrt2 := by
  unfold sqrt2
  simp only [b64, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]
  norm_num [CAP.TaylorModel.qval]

theorem ok_65 (a : List ℝ) : b65.eval L a = mm2 := by
  unfold mm2
  simp only [b65, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_2, L_62, L_64]
  norm_num [CAP.TaylorModel.qval]

theorem ok_66 (a : List ℝ) : b66.eval L a = gchi (a.getD 0 0) := by
  unfold gchi
  simp only [b66, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_63, L_65]
  norm_num [CAP.TaylorModel.qval]

theorem ok_67 (a : List ℝ) : b67.eval L a = dih4atn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold dih4atn_x
  simp only [b67, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_7]

theorem ok_68 (a : List ℝ) : b68.eval L a = dih5atn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold dih5atn_x
  simp only [b68, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_7]

theorem ok_69 (a : List ℝ) : b69.eval L a = dih6atn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold dih6atn_x
  simp only [b69, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_7]

theorem ok_70 (a : List ℝ) : b70.eval L a = eta_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) := by
  unfold eta_x
  simp only [b70, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_46]

theorem ok_71 (a : List ℝ) : b71.eval L a = rho_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold rho_x
  simp only [b71, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]
  norm_num [CAP.TaylorModel.qval]

theorem ok_72 (a : List ℝ) : b72.eval L a = rad2_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold rad2_x
  simp only [b72, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_6, L_71]
  norm_num [CAP.TaylorModel.qval]

theorem ok_73 (a : List ℝ) : b73.eval L a = ldihatn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold ldihatn_x
  simp only [b73, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_7, L_33]
  norm_num [CAP.TaylorModel.qval]

theorem ok_74 (a : List ℝ) : b74.eval L a = ldih2atn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold ldih2atn_x
  simp only [b74, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_7, L_33]
  norm_num [CAP.TaylorModel.qval]

theorem ok_75 (a : List ℝ) : b75.eval L a = ldih6atn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold ldih6atn_x
  simp only [b75, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_7, L_33]
  norm_num [CAP.TaylorModel.qval]

theorem ok_76 (a : List ℝ) : b76.eval L a = norm2hh_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold norm2hh_x
  simp only [b76, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]
  norm_num [CAP.TaylorModel.qval]

theorem ok_77 (a : List ℝ) : b77.eval L a = bump (a.getD 0 0) := by
  unfold bump
  simp only [b77, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]
  norm_num [CAP.TaylorModel.qval]

theorem ok_78 (a : List ℝ) : b78.eval L a = halfbump_x1 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold halfbump_x1
  simp only [b78, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_77]
  norm_num [CAP.TaylorModel.qval]

theorem ok_79 (a : List ℝ) : b79.eval L a = halfbump_x4 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold halfbump_x4
  simp only [b79, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_77]
  norm_num [CAP.TaylorModel.qval]

theorem ok_80 (a : List ℝ) : b80.eval L a = gamma2_x_div_azim_v2 (a.getD 0 0) (a.getD 1 0) := by
  unfold gamma2_x_div_azim_v2
  simp only [b80, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_1, L_33, L_63, L_65]
  norm_num [CAP.TaylorModel.qval]

theorem ok_81 (a : List ℝ) : b81.eval L a = gamma2_x1_div_a_v2 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) := by
  unfold gamma2_x1_div_a_v2
  simp only [b81, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_80]

theorem ok_82 (a : List ℝ) : b82.eval L a = gamma3atn_x (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) := by
  unfold gamma3atn_x
  simp only [b82, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_7, L_33, L_61, L_63, L_65]
  norm_num [CAP.TaylorModel.qval]

theorem ok_83 (a : List ℝ) : b83.eval L a = proj_x3 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold proj_x3
  simp only [b83, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]

theorem ok_84 (a : List ℝ) : b84.eval L a = proj_x4 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold proj_x4
  simp only [b84, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]

theorem ok_85 (a : List ℝ) : b85.eval L a = proj_x5 (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold proj_x5
  simp only [b85, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]

theorem ok_86 (a : List ℝ) : b86.eval L a = sol_euler_x_div_sqrtdelta (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold sol_euler_x_div_sqrtdelta
  simp only [b86, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_6]
  norm_num [CAP.TaylorModel.qval]

theorem ok_87 (a : List ℝ) : b87.eval L a = gamma3f_x_div_sqrtdelta (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) (a.getD 7 0) (a.getD 8 0) := by
  unfold gamma3f_x_div_sqrtdelta
  simp only [b87, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_33, L_50, L_63, L_65, L_86]
  norm_num [CAP.TaylorModel.qval]

theorem ok_88 (a : List ℝ) : b88.eval L a = dih4_x_div_sqrtdelta_posbranch (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold dih4_x_div_sqrtdelta_posbranch
  simp only [b88, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_50]

theorem ok_89 (a : List ℝ) : b89.eval L a = arclength_x1' (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) (a.getD 7 0) := by
  unfold arclength_x1'
  simp only [b89, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_58]
  norm_num [CAP.TaylorModel.qval]

theorem ok_90 (a : List ℝ) : b90.eval L a = arc_hhn := by
  unfold arc_hhn
  simp only [b90, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ]
  norm_num [CAP.TaylorModel.qval]

theorem ok_91 (a : List ℝ) : b91.eval L a = sol_euler345_x_div_sqrtdelta (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold sol_euler345_x_div_sqrtdelta
  simp only [b91, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_86]

theorem ok_92 (a : List ℝ) : b92.eval L a = sol_euler156_x_div_sqrtdelta (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold sol_euler156_x_div_sqrtdelta
  simp only [b92, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_86]

theorem ok_93 (a : List ℝ) : b93.eval L a = sol_euler246_x_div_sqrtdelta (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold sol_euler246_x_div_sqrtdelta
  simp only [b93, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_86]

theorem ok_94 (a : List ℝ) : b94.eval L a = ldih2_x_div_sqrtdelta_posbranch (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold ldih2_x_div_sqrtdelta_posbranch
  simp only [b94, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_33, L_50]
  norm_num [CAP.TaylorModel.qval]

theorem ok_95 (a : List ℝ) : b95.eval L a = ldih3_x_div_sqrtdelta_posbranch (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold ldih3_x_div_sqrtdelta_posbranch
  simp only [b95, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_33, L_50]
  norm_num [CAP.TaylorModel.qval]

theorem ok_96 (a : List ℝ) : b96.eval L a = ldih5_x_div_sqrtdelta_posbranch (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold ldih5_x_div_sqrtdelta_posbranch
  simp only [b96, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_33, L_50]
  norm_num [CAP.TaylorModel.qval]

theorem ok_97 (a : List ℝ) : b97.eval L a = ldih6_x_div_sqrtdelta_posbranch (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) := by
  unfold ldih6_x_div_sqrtdelta_posbranch
  simp only [b97, RExpr.eval, RExpr.evals, List.getD_cons_zero, List.getD_cons_succ, L_33, L_50]
  norm_num [CAP.TaylorModel.qval]

/-- **The expressions compute the functions.** -/
theorem lib_ok : LibOK lib L :=
  libOK_of_forall (fun _ _ => rfl) (List.Forall₂.cons ok_0 (List.Forall₂.cons ok_1 (List.Forall₂.cons ok_2 (List.Forall₂.cons ok_3 (List.Forall₂.cons ok_4 (List.Forall₂.cons ok_5 (List.Forall₂.cons ok_6 (List.Forall₂.cons ok_7 (List.Forall₂.cons ok_8 (List.Forall₂.cons ok_9 (List.Forall₂.cons ok_10 (List.Forall₂.cons ok_11 (List.Forall₂.cons ok_12 (List.Forall₂.cons ok_13 (List.Forall₂.cons ok_14 (List.Forall₂.cons ok_15 (List.Forall₂.cons ok_16 (List.Forall₂.cons ok_17 (List.Forall₂.cons ok_18 (List.Forall₂.cons ok_19 (List.Forall₂.cons ok_20 (List.Forall₂.cons ok_21 (List.Forall₂.cons ok_22 (List.Forall₂.cons ok_23 (List.Forall₂.cons ok_24 (List.Forall₂.cons ok_25 (List.Forall₂.cons ok_26 (List.Forall₂.cons ok_27 (List.Forall₂.cons ok_28 (List.Forall₂.cons ok_29 (List.Forall₂.cons ok_30 (List.Forall₂.cons ok_31 (List.Forall₂.cons ok_32 (List.Forall₂.cons ok_33 (List.Forall₂.cons ok_34 (List.Forall₂.cons ok_35 (List.Forall₂.cons ok_36 (List.Forall₂.cons ok_37 (List.Forall₂.cons ok_38 (List.Forall₂.cons ok_39 (List.Forall₂.cons ok_40 (List.Forall₂.cons ok_41 (List.Forall₂.cons ok_42 (List.Forall₂.cons ok_43 (List.Forall₂.cons ok_44 (List.Forall₂.cons ok_45 (List.Forall₂.cons ok_46 (List.Forall₂.cons ok_47 (List.Forall₂.cons ok_48 (List.Forall₂.cons ok_49 (List.Forall₂.cons ok_50 (List.Forall₂.cons ok_51 (List.Forall₂.cons ok_52 (List.Forall₂.cons ok_53 (List.Forall₂.cons ok_54 (List.Forall₂.cons ok_55 (List.Forall₂.cons ok_56 (List.Forall₂.cons ok_57 (List.Forall₂.cons ok_58 (List.Forall₂.cons ok_59 (List.Forall₂.cons ok_60 (List.Forall₂.cons ok_61 (List.Forall₂.cons ok_62 (List.Forall₂.cons ok_63 (List.Forall₂.cons ok_64 (List.Forall₂.cons ok_65 (List.Forall₂.cons ok_66 (List.Forall₂.cons ok_67 (List.Forall₂.cons ok_68 (List.Forall₂.cons ok_69 (List.Forall₂.cons ok_70 (List.Forall₂.cons ok_71 (List.Forall₂.cons ok_72 (List.Forall₂.cons ok_73 (List.Forall₂.cons ok_74 (List.Forall₂.cons ok_75 (List.Forall₂.cons ok_76 (List.Forall₂.cons ok_77 (List.Forall₂.cons ok_78 (List.Forall₂.cons ok_79 (List.Forall₂.cons ok_80 (List.Forall₂.cons ok_81 (List.Forall₂.cons ok_82 (List.Forall₂.cons ok_83 (List.Forall₂.cons ok_84 (List.Forall₂.cons ok_85 (List.Forall₂.cons ok_86 (List.Forall₂.cons ok_87 (List.Forall₂.cons ok_88 (List.Forall₂.cons ok_89 (List.Forall₂.cons ok_90 (List.Forall₂.cons ok_91 (List.Forall₂.cons ok_92 (List.Forall₂.cons ok_93 (List.Forall₂.cons ok_94 (List.Forall₂.cons ok_95 (List.Forall₂.cons ok_96 (List.Forall₂.cons ok_97 List.Forall₂.nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Kepler.Nonlinear.Lib
