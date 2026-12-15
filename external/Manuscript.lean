import Complete
import ES.GeometricRelative

/-!
# Manuscript formulations

The group law here uses biholomorphisms with specified inverse functions.
The exceptional set can be cut out by a whole family of equations. The
geometric generic fiber is tested over the algebraic closure of the base
function field, allowing every component.
-/
noncomputable section
namespace ES
open MvPolynomial

/-- Theorem 1.2 with the open sets and inverses of Definition 1.1. -/
theorem elekes_szabo (d h : ℕ) (hd : 0 < d) (hh : 0 < h) (ε : ℝ) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ F : Poly, Irreducible F → F.totalDegree ≤ d →
    pderiv 0 F * pderiv 1 F * pderiv 2 F ≠ 0 → ¬ BiholomorphicGroupType F →
    ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → Module.finrank ℚ K ≤ h →
    ∀ (N : ℕ) (A B C : Finset ℂ), A.card ≤ N → B.card ≤ N → C.card ≤ N →
    Within K A → Within K B → Within K C →
    (incidences F A B C : ℝ) ≤ c * (N : ℝ) ^ (3/2 + ε) := by
  obtain ⟨c,hc,hb⟩ := numberFieldES d h hd hh ε he
  refine ⟨c,hc,fun F hi hf hp hn => hb F ⟨hi,?_,hf,fun hg =>
    hn (groupType_iff_biholomorphic.mp hg)⟩⟩
  rw [mul_ne_zero_iff,mul_ne_zero_iff] at hp
  intro i
  fin_cases i
  · exact hp.1.1
  · exact hp.1.2
  · exact hp.2

/-- The coloring and Proposition 6.1 for the selected projection.
The ideal is a minimal prime of the original edge equations. The four
boundary entries generate the base field of the geometric generic fiber. -/
theorem coloredComponents {F : Poly} (hi : Irreducible F) (ha : AllVariables F)
    (hm : Mixed F) (L : ℕ) (hl : 1 ≤ L) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (_ : IsAlgClosed Ω)
      (v : Vertex L → Ω) (z : Cuts.Edge L → Ω),
      AlgebraicIndependent ℂ v ∧
      Sheet.ideal v z ∈ (Sheet.edgeIdeal F L).minimalPrimes ∧
      GeometricGT (Deform.boundaryField ℂ (Raw.inside v z)) (Raw.Generated v z) ∧
      ∃ (Δ : MvPolynomial (Fin 2) ℂ) (κ : ℂ → ℂ → ℂ → Fin (F.degreeOf 2)), Δ ≠ 0 ∧
        ∀ (p : Vertex L → ℂ) (w : Cuts.Edge L → ℂ), Sheet.Monochromatic Δ κ p w →
          Sum.elim p w ∈ zeroLocus ℂ (Sheet.ideal v z) := by
  obtain ⟨m,_⟩ := sheet_transfer verifiedInputs.special verifiedInputs.descend hi ha hm L hl
  obtain ⟨Ω,_,_,_,v,z,hv,hz,hmin,hc⟩ := m.coloring hi ha L
  refine ⟨Ω,inferInstance,inferInstance,inferInstance,v,z,hv,hmin,?_,hc⟩
  intro k M _ _ _ _ _ _ _ j hg
  exact geometricComponents hi ha hm m hv hz j hg

open UniformBombieriLang.UniformBounds.GeneralPosition

/-- Proposition 7.3. All geometric generic components are of general type. -/
theorem geometricRelativePoints {ι : Type} {n : ℕ} [Finite ι]
    (Y : Set (ι ⊕ Fin n → ℂ)) (hY : zeroLocus ℂ (vanishingIdeal ℂ Y) = Y)
    (hp : (vanishingIdeal ℂ Y).IsPrime) (hg : (totalFamily Y).GeometricGenericGT) (h : ℕ) :
    ∃ (E : Set (ι ⊕ Fin n → ℂ)) (B : ℕ), E ⊂ Y ∧
      zeroLocus ℂ (vanishingIdeal ℂ E) = E ∧
      ∀ (s : ι → ℂ) (K : IntermediateField ℚ ℂ), FiniteDimensional ℚ K →
        Module.finrank ℚ K ≤ h →
        (points (K : Set ℂ) {x : Fin n → ℂ | Sum.elim s x ∈ Y} \
          {x | Sum.elim s x ∈ E}).encard ≤ B :=
  geometric_relative_points verifiedInputs.lang verifiedInputs.restrict verifiedInputs.limit
    verifiedInputs.descend Y hY hp hg h

end ES
