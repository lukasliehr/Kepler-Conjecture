import Kepler.Analytic.Final.S9Pair2

/-!
# Section 9: no graph whose linear programs are refuted is realized

`hardRows`: the rows `perimZ` (`row_perimZ`), `yapexSupFlat` (`row_yapex`) and `crossdiag` (`row_crossdiag`) hold
at the point of every realized branch. With `lp_not_realized_of_hard` this gives the theorem of Section 9:

**`lp_not_realized`**: if `MainLocal` (Theorem `main-local` (1)–(5)) and the 114 entries of the list used here hold,
then a contravening packing `W` does not realize any graph `a` whose linear programs are refuted
(`Kepler.LP.Refutable (Kepler.LP.init a)`).
-/

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

/-- **The rows `perimZ`, `yapexSupFlat`, `crossdiag`** hold at the point of every realized branch. -/
theorem hardRows (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W) :
    HardRows σ a n := by
  intro br h h' x b r hh hr
  have e1 := hE.e0138
  have e2 := hE.e0088
  have e3 := hE.e0194
  rcases hh with rfl | rfl | rfl
  · exact row_perimZ hML e1 e2 e3 hR hC h hE.e0107 hr
  · exact row_yapex hML e1 e2 e3 hR hC h hE.e0208 hE.e0209 hE.e0210 hr
  · exact row_crossdiag hML e1 e2 e3 hR hC h hE.e0001 hE.e0813 hr

/-- **No refuted graph is realized** (with the entries collected in `S9Entries`). -/
theorem lp_not_realized_E (hE : S9Entries) (hML : MainLocal) {W : Finset R3} (hC : Contravening W)
    {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3} (hR : Realizes W a n σ) :
    ¬ Kepler.LP.Refutable (Kepler.LP.init a) :=
  lp_not_realized_of_hard hE hML hC hR (hardRows hE hML hR hC)

/-- **Section 9: a contravening packing does not realize a graph whose linear programs are refuted.** The
hypotheses are `MainLocal` and the entries of the list (C1) used by the linear programs. -/
theorem lp_not_realized (hML : MainLocal)
    (h0001 : Ineq.Entry0001) (h0003 : Ineq.Entry0003) (h0004 : Ineq.Entry0004) (h0008 : Ineq.Entry0008)
    (h0009 : Ineq.Entry0009) (h0011 : Ineq.Entry0011) (h0012 : Ineq.Entry0012) (h0013 : Ineq.Entry0013)
    (h0014 : Ineq.Entry0014) (h0015 : Ineq.Entry0015) (h0016 : Ineq.Entry0016) (h0017 : Ineq.Entry0017)
    (h0018 : Ineq.Entry0018) (h0020 : Ineq.Entry0020) (h0021 : Ineq.Entry0021) (h0025 : Ineq.Entry0025)
    (h0028 : Ineq.Entry0028) (h0033 : Ineq.Entry0033) (h0038 : Ineq.Entry0038) (h0039 : Ineq.Entry0039)
    (h0042 : Ineq.Entry0042) (h0043 : Ineq.Entry0043) (h0044 : Ineq.Entry0044) (h0045 : Ineq.Entry0045)
    (h0047 : Ineq.Entry0047) (h0048 : Ineq.Entry0048) (h0049 : Ineq.Entry0049) (h0051 : Ineq.Entry0051)
    (h0052 : Ineq.Entry0052) (h0053 : Ineq.Entry0053) (h0054 : Ineq.Entry0054) (h0055 : Ineq.Entry0055)
    (h0056 : Ineq.Entry0056) (h0058 : Ineq.Entry0058) (h0062 : Ineq.Entry0062) (h0063 : Ineq.Entry0063)
    (h0064 : Ineq.Entry0064) (h0066 : Ineq.Entry0066) (h0067 : Ineq.Entry0067) (h0069 : Ineq.Entry0069)
    (h0071 : Ineq.Entry0071) (h0072 : Ineq.Entry0072) (h0077 : Ineq.Entry0077) (h0085 : Ineq.Entry0085)
    (h0088 : Ineq.Entry0088) (h0089 : Ineq.Entry0089) (h0091 : Ineq.Entry0091) (h0094 : Ineq.Entry0094)
    (h0096 : Ineq.Entry0096) (h0098 : Ineq.Entry0098) (h0099 : Ineq.Entry0099) (h0107 : Ineq.Entry0107)
    (h0109 : Ineq.Entry0109) (h0111 : Ineq.Entry0111) (h0112 : Ineq.Entry0112) (h0113 : Ineq.Entry0113)
    (h0114 : Ineq.Entry0114) (h0115 : Ineq.Entry0115) (h0116 : Ineq.Entry0116) (h0120 : Ineq.Entry0120)
    (h0121 : Ineq.Entry0121) (h0122 : Ineq.Entry0122) (h0123 : Ineq.Entry0123) (h0124 : Ineq.Entry0124)
    (h0127 : Ineq.Entry0127) (h0128 : Ineq.Entry0128) (h0129 : Ineq.Entry0129) (h0133 : Ineq.Entry0133)
    (h0137 : Ineq.Entry0137) (h0138 : Ineq.Entry0138) (h0141 : Ineq.Entry0141) (h0142 : Ineq.Entry0142)
    (h0143 : Ineq.Entry0143) (h0144 : Ineq.Entry0144) (h0181 : Ineq.Entry0181) (h0182 : Ineq.Entry0182)
    (h0183 : Ineq.Entry0183) (h0184 : Ineq.Entry0184) (h0186 : Ineq.Entry0186) (h0188 : Ineq.Entry0188)
    (h0191 : Ineq.Entry0191) (h0194 : Ineq.Entry0194) (h0195 : Ineq.Entry0195) (h0196 : Ineq.Entry0196)
    (h0197 : Ineq.Entry0197) (h0199 : Ineq.Entry0199) (h0200 : Ineq.Entry0200) (h0202 : Ineq.Entry0202)
    (h0204 : Ineq.Entry0204) (h0205 : Ineq.Entry0205) (h0207 : Ineq.Entry0207) (h0208 : Ineq.Entry0208)
    (h0209 : Ineq.Entry0209) (h0210 : Ineq.Entry0210) (h0213 : Ineq.Entry0213) (h0214 : Ineq.Entry0214)
    (h0215 : Ineq.Entry0215) (h0216 : Ineq.Entry0216) (h0217 : Ineq.Entry0217) (h0219 : Ineq.Entry0219)
    (h0223 : Ineq.Entry0223) (h0225 : Ineq.Entry0225) (h0226 : Ineq.Entry0226) (h0227 : Ineq.Entry0227)
    (h0228 : Ineq.Entry0228) (h0229 : Ineq.Entry0229) (h0334 : Ineq.Entry0334) (h0813 : Ineq.Entry0813)
    (h0814 : Ineq.Entry0814) (h0815 : Ineq.Entry0815) (h0816 : Ineq.Entry0816) (h0817 : Ineq.Entry0817)
    (h0818 : Ineq.Entry0818) (h0819 : Ineq.Entry0819)
    {W : Finset R3} (hC : Contravening W) {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}
    (hR : Realizes W a n σ) : ¬ Kepler.LP.Refutable (Kepler.LP.init a) :=
  lp_not_realized_E
    ⟨h0001, h0003, h0004, h0008, h0009, h0011, h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0020, h0021, h0025,
      h0028, h0033, h0038, h0039, h0042, h0043, h0044, h0045, h0047, h0048, h0049, h0051, h0052, h0053, h0054, h0055,
      h0056, h0058, h0062, h0063, h0064, h0066, h0067, h0069, h0071, h0072, h0077, h0085, h0088, h0089, h0091, h0094,
      h0096, h0098, h0099, h0107, h0109, h0111, h0112, h0113, h0114, h0115, h0116, h0120, h0121, h0122, h0123, h0124,
      h0127, h0128, h0129, h0133, h0137, h0138, h0141, h0142, h0143, h0144, h0181, h0182, h0183, h0184, h0186, h0188,
      h0191, h0194, h0195, h0196, h0197, h0199, h0200, h0202, h0204, h0205, h0207, h0208, h0209, h0210, h0213, h0214,
      h0215, h0216, h0217, h0219, h0223, h0225, h0226, h0227, h0228, h0229, h0334, h0813, h0814, h0815, h0816, h0817,
      h0818, h0819⟩
    hML hC hR

end Kepler.S9

#print axioms Kepler.S9.lp_not_realized
