import Kepler.Analytic.Local.P5eProof
import Kepler.Analytic.Local.MainLocalRed

/-!
# Theorem `main-local` without the claim `P5e` (Section 7)

`P5e` is proved (`p5e`, `Local/P5eProof.lean`, entries `6843920790`, `6459846571`), so
**`main_local_of_open5`**: `MainLocal` from the entries and the claims `Q4M7`, `Q4M8`, `P6T1`, `P5str`, `P6str`.
-/

namespace Kepler

/-- **Theorem `main-local`** from the entries and `Q4M7`, `Q4M8`, `P6T1`, `P5str`, `P6str`. -/
theorem main_local_of_open5 (h019 : Ineq.Entry0019) (h084 : Ineq.Entry0084) (h100 : Ineq.Entry0100)
    (h809 : Ineq.Entry0809) (h810 : Ineq.Entry0810) (h811 : Ineq.Entry0811) (hc2 : Ineq.Corner2)
    (h036 : Ineq.Entry0036) (h037 : Ineq.Entry0037) (h087 : Ineq.Entry0087) (h107 : Ineq.Entry0107)
    (h220 : Ineq.Entry0220) (h221 : Ineq.Entry0221) (h222 : Ineq.Entry0222) (h057 : Ineq.Entry0057)
    (h095 : Ineq.Entry0095) (h212 : Ineq.Entry0212) (h034 : Ineq.Entry0034) (h203 : Ineq.Entry0203)
    (h083 : Ineq.Entry0083) (h080 : Ineq.Entry0080) (h081 : Ineq.Entry0081) (h078 : Ineq.Entry0078)
    (h079 : Ineq.Entry0079) (h030 : Ineq.Entry0030) (h185 : Ineq.Entry0185) (h820 : Ineq.Entry0820)
    (h821 : Ineq.Entry0821) (h822 : Ineq.Entry0822) (h132 : Ineq.Entry0132) (h065 : Ineq.Entry0065)
    (h092 : Ineq.Entry0092) (h059 : Ineq.Entry0059) (h190 : Ineq.Entry0190) (h192 : Ineq.Entry0192)
    (h031 : Ineq.Entry0031) (h097 : Ineq.Entry0097) (h108 : Ineq.Entry0108) (h101 : Ineq.Entry0101)
    (h040 : Ineq.Entry0040) (h022 : Ineq.Entry0022) (h000 : Ineq.Entry0000) (h010 : Ineq.Entry0010)
    (h211 : Ineq.Entry0211) (h005 : Ineq.Entry0005) (h126 : Ineq.Entry0126) (h140 : Ineq.Entry0140)
    (h131 : Ineq.Entry0131) (h090 : Ineq.Entry0090) (h134 : Ineq.Entry0134) (h125 : Ineq.Entry0125)
    (hM7 : Q4M7) (hM8 : Q4M8) (hT6 : P6T1) (h5s : P5str) (h6s : P6str) : MainLocal :=
  main_local_of_open h019 h084 h100 h809 h810 h811 hc2 h036 h037 h087 h107 h220 h221 h222 h057 h095 h212 h034
    h203 h083 h080 h081 h078 h079 h030 h185 h820 h821 h822 h132 h065 h092 h059 h190 h192 h031 h097 h108 h101 h040
    h022 h000 h010 h211 h005 h126 h140 h131 h090 hM7 hM8 hT6 h5s (p5e h134 h125) h6s

end Kepler

#print axioms Kepler.main_local_of_open5
