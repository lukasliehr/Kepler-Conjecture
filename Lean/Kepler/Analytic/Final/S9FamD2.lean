import Kepler.Analytic.Final.S9FamDBase
import Kepler.Analytic.Final.S9FamG0
import Kepler.Analytic.Final.S9FamG1
import Kepler.Analytic.Final.S9FamG2
import Kepler.Analytic.Final.S9FamG3
import Kepler.Analytic.Final.S9FamG4
import Kepler.Analytic.Final.S9FamG5

/-!
# Section 9: the rows of the families at a realized branch (written by `certgen/s9/famgen.py`)

The rows of the families `fam60`, `fam61`, `fam62`, `fam63`, `fam64`, `fam65`, `fam66`, `fam67`, `fam68`, `fam69`, `fam70`, `fam71`, `fam72`, `fam73`, `fam74`, `fam75`, `fam76`, `fam77`, `fam78`, `fam79`, `fam80`, `fam81`, `fam82`, `fam83`, `fam84`, `fam85`, `fam88`, `fam89`, `fam90`, `fam91`.
-/

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

theorem famRow_60 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 60 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam60) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_std3_small hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_60 hE.e0214 hv hb

theorem famRow_61 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 61 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam61) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_A hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_61 hE.e0191 hv hb

theorem famRow_62 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 62 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam62) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_A hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_62 hE.e0039 hv hb

theorem famRow_63 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 63 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam63) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_A hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_63 hE.e0112 hv hb

theorem famRow_64 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 64 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam64) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_A hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_64 hE.e0194 hv hb

theorem famRow_65 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 65 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam65) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_65 hE.e0225 hv hb

theorem famRow_66 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 66 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam66) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_66 hE.e0216 hv hb

theorem famRow_67 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 67 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam67) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_67 hE.e0091 hv hb

theorem famRow_68 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 68 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam68) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_68 hE.e0227 hv hb

theorem famRow_69 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 69 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam69) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_69 hE.e0052 hv hb

theorem famRow_70 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 70 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam70) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_70 hE.e0195 hv hb

theorem famRow_71 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 71 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam71) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_71 hE.e0138 hv hb

theorem famRow_72 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 72 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam72) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart4_diag3 hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_72 hE.e0229 hE.e0813 hv hb

theorem famRow_73 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 73 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam73) rfl hr
  obtain ⟨hv, hb⟩ := kind_dartY hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_73 hE.e0219 hE.e0815 hv hb

theorem famRow_74 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 74 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam74) rfl hr
  obtain ⟨hv, hb⟩ := kind_dartX hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_74 hE.e0045 hE.e0814 hv hb

theorem famRow_75 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 75 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam75) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_std3 hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_75 hE.e0115 hv hb

theorem famRow_76 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 76 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam76) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_std3 hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_76 hE.e0055 hv hb

theorem famRow_77 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 77 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam77) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_std3 hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_77 hE.e0067 hv hb

theorem famRow_78 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 78 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam78) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_std3 hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_78 hE.e0182 hv hb

theorem famRow_79 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 79 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam79) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_std3 hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_79 hE.e0143 hv hb

theorem famRow_80 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 80 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam80) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_std3 hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_80 hE.e0008 hv hb

theorem famRow_81 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 81 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam81) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_std3 hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_81 hE.e0077 hv hb

theorem famRow_82 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 82 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam82) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_std3 hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_82 hE.e0204 hv hb

theorem famRow_83 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 83 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam83) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_std3 hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_83 hE.e0051 hv hb

theorem famRow_84 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 84 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam84) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_std3 hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_84 hE.e0099 hv hb

theorem famRow_85 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 85 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam85) rfl hr
  obtain ⟨hv, hb⟩ := kind_dart_std3 hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_85 hE.e0109 hv hb

theorem famRow_88 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 88 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam88) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_flat_h hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_88 hE.e0047 hv hb

theorem famRow_89 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 89 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam89) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_hll hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_89 hE.e0122 hv hb

theorem famRow_90 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 90 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam90) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_std3_hll hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_90 hE.e0213 hv hb

theorem famRow_91 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 91 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam91) rfl hr
  obtain ⟨hv, hb⟩ := kind_apex_flat hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_91 hE.e0129 hv hb

end Kepler.S9
