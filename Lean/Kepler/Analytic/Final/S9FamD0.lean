import Kepler.Analytic.Final.S9FamDBase
import Kepler.Analytic.Final.S9FamG0
import Kepler.Analytic.Final.S9FamG1
import Kepler.Analytic.Final.S9FamG2
import Kepler.Analytic.Final.S9FamG3
import Kepler.Analytic.Final.S9FamG4
import Kepler.Analytic.Final.S9FamG5

/-!
# Section 9: the rows of the families at a realized branch (written by `certgen/s9/famgen.py`)

The rows of the families `fam0`, `fam1`, `fam2`, `fam3`, `fam4`, `fam5`, `fam6`, `fam7`, `fam8`, `fam9`, `fam10`, `fam11`, `fam12`, `fam13`, `fam14`, `fam15`, `fam16`, `fam17`, `fam18`, `fam19`, `fam20`, `fam21`, `fam22`, `fam23`, `fam24`, `fam25`, `fam26`, `fam27`, `fam28`, `fam29`.
-/

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

theorem famRow_0 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 0 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam0) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_flat_h hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_0 hE.e0047 hv hb

theorem famRow_1 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 1 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam1) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_hll hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_1 hE.e0122 hv hb

theorem famRow_2 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 2 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam2) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_hll hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_2 hE.e0213 hv hb

theorem famRow_3 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 3 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam3) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_3 hE.e0129 hv hb

theorem famRow_4 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 4 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam4) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_lhh hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_4 hE.e0003 hv hb

theorem famRow_5 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 5 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam5) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_lhh hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_5 hE.e0020 hv hb

theorem famRow_6 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 6 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam6) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_sup_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_6 hE.e0114 hv hb

theorem famRow_7 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 7 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam7) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_sup_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_7 hE.e0043 hv hb

theorem famRow_8 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 8 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam8) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_mll_n hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_8 hE.e0071 hv hb

theorem famRow_9 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 9 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam9) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_mll_n hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_9 hE.e0044 hv hb

theorem famRow_10 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 10 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam10) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_lll_wxx hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_10 hE.e0124 hv hb

theorem famRow_11 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 11 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam11) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_lll_wxx hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_11 hE.e0142 hv hb

theorem famRow_12 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 12 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam12) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_12 hE.e0053 hv hb

theorem famRow_13 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 13 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam13) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_lll_wxx hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_13 hE.e0111 hv hb

theorem famRow_14 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 14 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam14) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_lll_xww hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_14 hE.e0069 hv hb

theorem famRow_15 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 15 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam15) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_flat_l hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_15 hE.e0223 hv hb

theorem famRow_16 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 16 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam16) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_std3_mini hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_16 hE.e0033 hv hb

theorem famRow_17 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 17 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam17) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_17 hE.e0141 hv hb

theorem famRow_18 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 18 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam18) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_mll_w hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_18 hE.e0137 hv hb

theorem famRow_19 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 19 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam19) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_std3_lw hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_19 hE.e0186 hv hb

theorem famRow_20 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 20 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam20) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_20 hE.e0200 hv hb

theorem famRow_21 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 21 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam21) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_21 hE.e0085 hv hb

theorem famRow_22 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 22 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam22) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_Hll_w hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_22 hE.e0021 hv hb

theorem famRow_23 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 23 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam23) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_Hll_n hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_23 hE.e0113 hv hb

theorem famRow_24 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 24 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam24) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_mll_n hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_24 hE.e0064 hv hb

theorem famRow_25 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 25 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam25) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_mll_w hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_25 hE.e0144 hv hb

theorem famRow_26 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 26 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam26) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_Hll_w hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_26 hE.e0228 hv hb

theorem famRow_27 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 27 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam27) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_Hll_n hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_27 hE.e0089 hv hb

theorem famRow_28 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 28 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam28) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_mll_n hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_28 hE.e0048 hv hb

theorem famRow_29 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 29 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam29) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_mll_w hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_29 hE.e0063 hv hb

end Kepler.S9
