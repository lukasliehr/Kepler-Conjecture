import Kepler.Complete.SimStep

/-!
# Completeness of the generation of plane graphs

**`completeness`**: let `H` be a plane map (`PMap`: a connected simple graph with a rotation system satisfying
Euler's formula) whose faces are simple cycles with `3` to `M` vertices, one of them with exactly `M`
(`3 ≤ M ≤ 6`), on at most `15` vertices. Then the generation of `Kepler/Tame/Basic.lean` reaches from the seed of
the series `M` a final graph `g` (`Reach M (seed M) g`, `isFinal g`) that is isomorphic to `H` (`Corr`): a
bijection of the vertices of `g` onto the vertices of `H` that maps the final faces of `g`, as cyclic lists with
their orientation, onto the vertex cycles of the faces of `H`, every face of `H` being the image of exactly one
final face.

The choice of face and vertex of the generation is arbitrary for this proof: at every step the face of `H` inside
the chosen nonfinal face along its edge `y_{L-1} y₀` is a candidate (`inv_step`).
-/

set_option linter.unusedSectionVars false

namespace Kepler.Complete

open Kepler.Tame PMap

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace PMap

variable (H : PMap G)

/-- **The final graph `g` and the plane map `H` are isomorphic** by the map `φ` of the vertex numbers. -/
structure Corr (g : PG) (φ : ℕ → V) : Prop where
  inj : ∀ a b, a < g.nv → b < g.nv → φ a = φ b → a = b
  surj : ∀ v, ∃ a, a < g.nv ∧ φ a = v
  vs : ∀ f ∈ g.fin, ∀ a ∈ f.vs, a < g.nv
  face : ∀ f ∈ g.fin, ∃ d, H.fcyc d = f.vs.map φ
  uniq : ∀ F, (g.fin.map fun f => ind (H.FinRep (f.vs.map φ) F)).sum = 1

theorem sum_fin_le {M : ℕ} {s : PG} {φ : ℕ → V} (hI : H.Inv M s φ) : s.fin.length ≤ Fintype.card H.Fc := by
  classical
  have hswap : ∀ l : List Face, (∑ F : H.Fc, (l.map fun f => ind (H.FinRep (f.vs.map φ) F)).sum) =
      (l.map fun f => ∑ F : H.Fc, ind (H.FinRep (f.vs.map φ) F)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons f l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  have hone : ∀ f ∈ s.fin, (∑ F : H.Fc, ind (H.FinRep (f.vs.map φ) F)) = 1 := by
    intro f hf
    obtain ⟨F₀, hF₀⟩ := hI.fin f hf
    have e : ∀ F, ind (H.FinRep (f.vs.map φ) F) = if F = F₀ then 1 else 0 := by
      intro F
      by_cases h : F = F₀
      · rw [if_pos h, ind_pos (h ▸ hF₀)]
      · rw [if_neg h, ind_neg (fun h' => h (H.finRep_unique h' hF₀))]
    rw [Finset.sum_congr rfl fun F _ => e F, Finset.sum_ite_eq']
    simp
  have hlen : (s.fin.map fun f => ∑ F : H.Fc, ind (H.FinRep (f.vs.map φ) F)).sum = s.fin.length := by
    rw [List.map_congr_left hone]
    simp
  have hle : ∀ F, (s.fin.map fun f => ind (H.FinRep (f.vs.map φ) F)).sum ≤ 1 := by
    intro F
    have := hI.part F
    have := sum_ind_nonneg s.non (fun g => F ∈ H.reg (g.vs.map φ))
    linarith
  have h1 : (s.fin.length : ℤ) ≤ ∑ _F : H.Fc, (1 : ℤ) := by
    rw [← hlen, ← hswap]
    exact Finset.sum_le_sum fun F _ => hle F
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
  exact_mod_cast h1

theorem isFinal_of_nil {s : PG} (h : s.non = []) : isFinal s = true := by
  unfold isFinal
  rw [h]

/-- **The simulation reaches a final graph.** -/
theorem reach_of_inv {M : ℕ} (hM1 : 3 ≤ M) (hM2 : M ≤ 6) (hV : Fintype.card V ≤ 15)
    (hsimp : ∀ d, H.FaceSimple d) (hle : ∀ d, H.flen d ≤ M) :
    ∀ m (s : PG) (φ : ℕ → V), Fintype.card H.Fc - s.fin.length = m → H.Inv M s φ →
      ∃ g φ', Reach M s g ∧ isFinal g = true ∧ H.Inv M g φ' := by
  intro m
  induction m with
  | zero =>
    intro s φ hm hI
    by_cases hne : s.non = []
    · exact ⟨s, φ, Reach.refl s, isFinal_of_nil hne, hI⟩
    · exfalso
      obtain ⟨ch, c, φ', _, _, hIc, hlen⟩ := H.inv_step hM1 hM2 hV hsimp hle hI hne
      have := H.sum_fin_le hIc
      omega
  | succ m ih =>
    intro s φ hm hI
    by_cases hne : s.non = []
    · exact ⟨s, φ, Reach.refl s, isFinal_of_nil hne, hI⟩
    · obtain ⟨ch, c, φ', hc, hkid, hIc, hlen⟩ := H.inv_step hM1 hM2 hV hsimp hle hI hne
      obtain ⟨g, φ'', hr, hfin, hIg⟩ := ih c φ' (by omega) hIc
      exact ⟨g, φ'', Reach.step hc hkid hr, hfin, hIg⟩

/-- A final graph of the simulation is isomorphic to `H`. -/
theorem corr_of_inv {M : ℕ} {g : PG} {φ : ℕ → V} (hI : H.Inv M g φ) (hf : isFinal g = true) : H.Corr g φ := by
  have hnil : g.non = [] := non_nil_of_final hf
  have huniq : ∀ F, (g.fin.map fun f => ind (H.FinRep (f.vs.map φ) F)).sum = 1 := by
    intro F
    have := hI.part F
    rw [hnil] at this
    simpa using this
  refine ⟨hI.inj, ?_, fun f hf a ha => (hI.wf.fin f hf).2.1 a ha, ?_, huniq⟩
  · intro v
    -- a dart out of `v`
    obtain ⟨d0⟩ := H.nonempty_dart
    have hex : ∃ d : G.Dart, d.fst = v := by
      obtain ⟨p⟩ := H.conn.preconnected v d0.fst
      cases p with
      | nil => exact ⟨d0, rfl⟩
      | cons hadj _ => exact ⟨⟨(v, _), hadj⟩, rfl⟩
    obtain ⟨d, rfl⟩ := hex
    have hpos : 1 ≤ (g.fin.map fun f => ind (H.FinRep (f.vs.map φ) (H.face d))).sum := by
      rw [huniq]
    obtain ⟨f, hf, hrep⟩ : ∃ f ∈ g.fin, H.FinRep (f.vs.map φ) (H.face d) := by
      by_contra hno
      push Not at hno
      have : (g.fin.map fun f => ind (H.FinRep (f.vs.map φ) (H.face d))).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨f, hf, rfl⟩ := hx
        exact ind_neg (hno f hf)
      omega
    obtain ⟨d', hd'F, hd'c⟩ := hrep
    have hdc : d.fst ∈ H.fcyc d' := by
      have h1 := (H.mem_cycPairs_fcyc d' d).mpr hd'F.symm
      exact fst_mem_of_cycPairs h1
    rw [hd'c, List.mem_map] at hdc
    obtain ⟨a, ha, hav⟩ := hdc
    exact ⟨a, (hI.wf.fin f hf).2.1 a ha, hav⟩
  · intro f hf
    obtain ⟨F, d, _, hd⟩ := hI.fin f hf
    exact ⟨d, hd⟩

/-- **Completeness of the generation of plane graphs.** -/
theorem completeness {M : ℕ} (hM1 : 3 ≤ M) (hM2 : M ≤ 6) (hV : Fintype.card V ≤ 15)
    (hsimp : ∀ d, H.FaceSimple d) (hle : ∀ d, H.flen d ≤ M) (hex : ∃ d, H.flen d = M) :
    ∃ g φ, Reach M (seed M) g ∧ isFinal g = true ∧ g.WF M ∧ H.Corr g φ := by
  obtain ⟨d₀, hd₀⟩ := hex
  obtain ⟨φ₀, hI₀⟩ := H.inv_seed hM1 hM2 hsimp d₀ hd₀
  obtain ⟨g, φ, hr, hf, hIg⟩ := H.reach_of_inv hM1 hM2 hV hsimp hle _ (seed M) φ₀ rfl hI₀
  exact ⟨g, φ, hr, hf, hIg.wf, H.corr_of_inv hIg hf⟩

end PMap

end Kepler.Complete

#print axioms Kepler.Complete.PMap.completeness
