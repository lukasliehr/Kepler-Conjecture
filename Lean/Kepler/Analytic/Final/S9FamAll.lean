import Kepler.Analytic.Final.S9FamSpecial
import Kepler.Analytic.Final.S9FamD0
import Kepler.Analytic.Final.S9FamD1
import Kepler.Analytic.Final.S9FamD2
import Kepler.Analytic.Final.S9FamD3

/-!
# Section 9: the rows of all families at a realized branch (written by `certgen/s9/famgen.py`)
-/

set_option maxHeartbeats 4000000

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

/-- **(L5)**: every row of an inequality family holds at the point of a realized branch. -/
theorem famRow_holds (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {f j t : ℕ} {r : Row} (hr : famRow br f j t = some r) :
    r.holds (zz σ br.faces) := by
  rcases Nat.lt_or_ge f 120 with hf | hf
  · interval_cases f
    · exact famRow_0 hE hML hR hC h hr
    · exact famRow_1 hE hML hR hC h hr
    · exact famRow_2 hE hML hR hC h hr
    · exact famRow_3 hE hML hR hC h hr
    · exact famRow_4 hE hML hR hC h hr
    · exact famRow_5 hE hML hR hC h hr
    · exact famRow_6 hE hML hR hC h hr
    · exact famRow_7 hE hML hR hC h hr
    · exact famRow_8 hE hML hR hC h hr
    · exact famRow_9 hE hML hR hC h hr
    · exact famRow_10 hE hML hR hC h hr
    · exact famRow_11 hE hML hR hC h hr
    · exact famRow_12 hE hML hR hC h hr
    · exact famRow_13 hE hML hR hC h hr
    · exact famRow_14 hE hML hR hC h hr
    · exact famRow_15 hE hML hR hC h hr
    · exact famRow_16 hE hML hR hC h hr
    · exact famRow_17 hE hML hR hC h hr
    · exact famRow_18 hE hML hR hC h hr
    · exact famRow_19 hE hML hR hC h hr
    · exact famRow_20 hE hML hR hC h hr
    · exact famRow_21 hE hML hR hC h hr
    · exact famRow_22 hE hML hR hC h hr
    · exact famRow_23 hE hML hR hC h hr
    · exact famRow_24 hE hML hR hC h hr
    · exact famRow_25 hE hML hR hC h hr
    · exact famRow_26 hE hML hR hC h hr
    · exact famRow_27 hE hML hR hC h hr
    · exact famRow_28 hE hML hR hC h hr
    · exact famRow_29 hE hML hR hC h hr
    · exact famRow_30 hE hML hR hC h hr
    · exact famRow_31 hE hML hR hC h hr
    · exact famRow_32 hE hML hR hC h hr
    · exact famRow_33 hE hML hR hC h hr
    · exact famRow_34 hE hML hR hC h hr
    · exact famRow_35 hE hML hR hC h hr
    · exact famRow_36 hE hML hR hC h hr
    · exact famRow_37 hE hML hR hC h hr
    · exact famRow_38 hE hML hR hC h hr
    · exact famRow_39 hE hML hR hC h hr
    · exact famRow_40 hE hML hR hC h hr
    · exact famRow_41 hE hML hR hC h hr
    · exact famRow_42 hE hML hR hC h hr
    · exact famRow_43 hE hML hR hC h hr
    · exact famRow_44 hE hML hR hC h hr
    · exact famRow_45 hE hML hR hC h hr
    · exact famRow_46 hE hML hR hC h hr
    · exact famRow_47 hE hML hR hC h hr
    · exact famRow_48 hE hML hR hC h hr
    · exact famRow_49 hE hML hR hC h hr
    · exact famRow_50 hE hML hR hC h hr
    · exact famRow_51 hE hML hR hC h hr
    · exact famRow_52 hE hML hR hC h hr
    · exact famRow_53 hE hML hR hC h hr
    · exact famRow_54 hE hML hR hC h hr
    · exact famRow_55 hE hML hR hC h hr
    · exact famRow_56 hE hML hR hC h hr
    · exact famRow_57 hE hML hR hC h hr
    · exact famRow_58 hE hML hR hC h hr
    · exact famRow_59 hE hML hR hC h hr
    · exact famRow_60 hE hML hR hC h hr
    · exact famRow_61 hE hML hR hC h hr
    · exact famRow_62 hE hML hR hC h hr
    · exact famRow_63 hE hML hR hC h hr
    · exact famRow_64 hE hML hR hC h hr
    · exact famRow_65 hE hML hR hC h hr
    · exact famRow_66 hE hML hR hC h hr
    · exact famRow_67 hE hML hR hC h hr
    · exact famRow_68 hE hML hR hC h hr
    · exact famRow_69 hE hML hR hC h hr
    · exact famRow_70 hE hML hR hC h hr
    · exact famRow_71 hE hML hR hC h hr
    · exact famRow_72 hE hML hR hC h hr
    · exact famRow_73 hE hML hR hC h hr
    · exact famRow_74 hE hML hR hC h hr
    · exact famRow_75 hE hML hR hC h hr
    · exact famRow_76 hE hML hR hC h hr
    · exact famRow_77 hE hML hR hC h hr
    · exact famRow_78 hE hML hR hC h hr
    · exact famRow_79 hE hML hR hC h hr
    · exact famRow_80 hE hML hR hC h hr
    · exact famRow_81 hE hML hR hC h hr
    · exact famRow_82 hE hML hR hC h hr
    · exact famRow_83 hE hML hR hC h hr
    · exact famRow_84 hE hML hR hC h hr
    · exact famRow_85 hE hML hR hC h hr
    · exact famRow_86 hE hML hR hC h hr
    · exact famRow_87 hE hML hR hC h hr
    · exact famRow_88 hE hML hR hC h hr
    · exact famRow_89 hE hML hR hC h hr
    · exact famRow_90 hE hML hR hC h hr
    · exact famRow_91 hE hML hR hC h hr
    · exact famRow_92 hE hML hR hC h hr
    · exact famRow_93 hE hML hR hC h hr
    · exact famRow_94 hE hML hR hC h hr
    · exact famRow_95 hE hML hR hC h hr
    · exact famRow_96 hE hML hR hC h hr
    · exact famRow_97 hE hML hR hC h hr
    · exact famRow_98 hE hML hR hC h hr
    · exact famRow_99 hE hML hR hC h hr
    · exact famRow_100 hE hML hR hC h hr
    · exact famRow_101 hE hML hR hC h hr
    · exact famRow_102 hE hML hR hC h hr
    · exact famRow_103 hE hML hR hC h hr
    · exact famRow_104 hE hML hR hC h hr
    · exact famRow_105 hE hML hR hC h hr
    · exact famRow_106 hE hML hR hC h hr
    · exact famRow_107 hE hML hR hC h hr
    · exact famRow_108 hE hML hR hC h hr
    · exact famRow_109 hE hML hR hC h hr
    · exact famRow_110 hE hML hR hC h hr
    · exact famRow_111 hE hML hR hC h hr
    · exact famRow_112 hE hML hR hC h hr
    · exact famRow_113 hE hML hR hC h hr
    · exact famRow_114 hE hML hR hC h hr
    · exact famRow_115 hE hML hR hC h hr
    · exact famRow_116 hE hML hR hC h hr
    · exact famRow_117 hE hML hR hC h hr
    · exact famRow_118 hE hML hR hC h hr
    · exact famRow_119 hE hML hR hC h hr
  · exfalso
    have : family f = none := by
      unfold family; rw [sel_eq, if_neg (by rw [nblt_eq]; simp; omega)]
    unfold famRow at hr
    rw [this] at hr
    exact absurd hr (by simp)

end Kepler.S9

#print axioms Kepler.S9.famRow_holds
