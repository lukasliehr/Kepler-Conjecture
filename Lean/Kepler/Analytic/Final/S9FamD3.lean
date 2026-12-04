import Kepler.Analytic.Final.S9FamDBase
import Kepler.Analytic.Final.S9FamG0
import Kepler.Analytic.Final.S9FamG1
import Kepler.Analytic.Final.S9FamG2
import Kepler.Analytic.Final.S9FamG3
import Kepler.Analytic.Final.S9FamG4
import Kepler.Analytic.Final.S9FamG5

/-!
# Section 9: the rows of the families at a realized branch (written by `certgen/s9/famgen.py`)

The rows of the families `fam92`, `fam93`, `fam94`, `fam95`, `fam96`, `fam97`, `fam98`, `fam99`, `fam100`, `fam101`, `fam102`, `fam103`, `fam104`, `fam105`, `fam106`, `fam107`, `fam108`, `fam109`, `fam110`, `fam111`, `fam112`, `fam113`, `fam114`, `fam115`, `fam116`, `fam117`, `fam118`, `fam119`.
-/

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

theorem famRow_92 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 92 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam92) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_lhh hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_92 hE.e0003 hv hb

theorem famRow_93 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 93 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam93) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_lhh hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_93 hE.e0020 hv hb

theorem famRow_94 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 94 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam94) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_sup_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_94 hE.e0114 hv hb

theorem famRow_95 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 95 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam95) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_sup_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_95 hE.e0043 hv hb

theorem famRow_96 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 96 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam96) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_mll_n hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_96 hE.e0071 hv hb

theorem famRow_97 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 97 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam97) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_mll_n hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_97 hE.e0044 hv hb

theorem famRow_98 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 98 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam98) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_lll_wxx hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_98 hE.e0124 hv hb

theorem famRow_99 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 99 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam99) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_lll_wxx hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_99 hE.e0142 hv hb

theorem famRow_100 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 100 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam100) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_100 hE.e0053 hv hb

theorem famRow_101 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 101 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam101) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_lll_wxx hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_101 hE.e0111 hv hb

theorem famRow_102 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 102 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam102) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_lll_xww hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_102 hE.e0069 hv hb

theorem famRow_103 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 103 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam103) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_flat_l hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_103 hE.e0223 hv hb

theorem famRow_104 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 104 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam104) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_std3_mini hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_104 hE.e0033 hv hb

theorem famRow_105 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 105 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam105) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_105 hE.e0141 hv hb

theorem famRow_106 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 106 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam106) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_mll_w hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_106 hE.e0137 hv hb

theorem famRow_107 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 107 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam107) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_std3_lw hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_107 hE.e0186 hv hb

theorem famRow_108 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 108 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam108) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_108 hE.e0200 hv hb

theorem famRow_109 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 109 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam109) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_109 hE.e0085 hv hb

theorem famRow_110 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 110 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam110) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_Hll_w hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_110 hE.e0021 hv hb

theorem famRow_111 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 111 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam111) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_Hll_n hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_111 hE.e0113 hv hb

theorem famRow_112 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 112 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam112) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_mll_n hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_112 hE.e0064 hv hb

theorem famRow_113 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 113 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam113) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_mll_w hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_113 hE.e0144 hv hb

theorem famRow_114 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 114 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam114) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_small_hll hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_114 hE.e0066 hv hb

theorem famRow_115 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 115 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam115) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_small_hll hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_115 hE.e0004 hv hb

theorem famRow_116 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 116 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam116) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_hll hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_116 hE.e0183 hv hb

theorem famRow_117 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 117 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam117) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_hll hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_117 hE.e0094 hv hb

theorem famRow_118 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 118 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam118) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_118 hE.e0225 hv hb

theorem famRow_119 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 119 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam119) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_119 hE.e0091 hv hb

end Kepler.S9
