import Kepler.Analytic.Final.S9FamDBase
import Kepler.Analytic.Final.S9FamG0
import Kepler.Analytic.Final.S9FamG1
import Kepler.Analytic.Final.S9FamG2
import Kepler.Analytic.Final.S9FamG3
import Kepler.Analytic.Final.S9FamG4
import Kepler.Analytic.Final.S9FamG5

/-!
# Section 9: the rows of the families at a realized branch (written by `certgen/s9/famgen.py`)

The rows of the families `fam30`, `fam31`, `fam32`, `fam33`, `fam34`, `fam35`, `fam36`, `fam37`, `fam38`, `fam39`, `fam40`, `fam41`, `fam42`, `fam43`, `fam44`, `fam45`, `fam46`, `fam47`, `fam48`, `fam49`, `fam50`, `fam51`, `fam52`, `fam53`, `fam54`, `fam55`, `fam56`, `fam57`, `fam58`, `fam59`.
-/

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

theorem famRow_30 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 30 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam30) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_small_hll hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_30 hE.e0066 hv hb

theorem famRow_31 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 31 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam31) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_small_hll hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_31 hE.e0004 hv hb

theorem famRow_32 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 32 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam32) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_small_hll hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_32 hE.e0127 hv hb

theorem famRow_33 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 33 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam33) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_small_hll hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_33 hE.e0207 hv hb

theorem famRow_34 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 34 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam34) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_hll hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_34 hE.e0183 hv hb

theorem famRow_35 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 35 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam35) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_hll hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_35 hE.e0094 hv hb

theorem famRow_36 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 36 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam36) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_hll hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_36 hE.e0058 hv hb

theorem famRow_37 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 37 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam37) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_hll hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_37 hE.e0133 hv hb

theorem famRow_38 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 38 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam38) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_hll hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_38 hE.e0028 hv hb

theorem famRow_39 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 39 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam39) rfl hr
  obtain ⟨hv, hb⟩ := kind_apexff5 hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_39 hE.e0018 hE.e0819 hv hb

theorem famRow_40 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 40 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam40) rfl hr
  obtain ⟨hv, hb⟩ := kind_apexf5 hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_40 hE.e0017 hE.e0818 hv hb

theorem famRow_41 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 41 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam41) rfl hr
  obtain ⟨hv, hb⟩ := kind_apexff4 hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_41 hE.e0016 hE.e0817 hv hb

theorem famRow_42 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 42 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam42) rfl hr
  obtain ⟨hv, hb⟩ := kind_apexf4 hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_42 hE.e0015 hE.e0816 hv hb

theorem famRow_43 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 43 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam43) rfl hr
  obtain ⟨hv, hb⟩ := kind_apexfA hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_43 hE.e0014 hv hb

theorem famRow_44 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 44 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam44) rfl hr
  obtain ⟨hv, hb⟩ := kind_apexffA hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_44 hE.e0013 hv hb

theorem famRow_45 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 45 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam45) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_std3_big_200_218 hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_45 hE.e0205 hv hb

theorem famRow_46 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 46 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam46) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_flat_hll hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_46 hE.e0196 hv hb

theorem famRow_47 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 47 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam47) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_std3_mini hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_47 hE.e0072 hv hb

theorem famRow_48 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 48 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam48) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_std3_mini hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_48 hE.e0009 hv hb

theorem famRow_49 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 49 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam49) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_std3_mini hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_49 hE.e0215 hv hb

theorem famRow_50 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 50 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam50) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_sup_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_50 hE.e0001 hv hb

theorem famRow_51 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 51 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam51) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_sup_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_51 hE.e0056 hv hb

theorem famRow_52 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 52 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam52) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_sup_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_52 hE.e0181 hv hb

theorem famRow_53 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 53 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam53) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_sup_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_53 hE.e0188 hv hb

theorem famRow_54 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 54 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam54) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_sup_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_54 hE.e0012 hv hb

theorem famRow_55 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 55 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam55) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_sup_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_55 hE.e0088 hv hb

theorem famRow_56 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 56 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam56) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_sup_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_56 hE.e0098 hv hb

theorem famRow_57 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 57 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam57) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_std3_big hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_57 hE.e0121 hv hb

theorem famRow_58 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 58 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam58) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_std3_big hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_58 hE.e0184 hv hb

theorem famRow_59 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 59 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam59) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_std3_small hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_59 hE.e0217 hv hb

end Kepler.S9
