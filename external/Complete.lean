import ES
import Descent
import Limit
import Expected

/-!
# The exponent 3/2 in the Elekes–Szabó problem over the integers

The arithmetic theorem is the proof checked in ArithmeticReplay. The
geometric results come from Geometry, Descent and Limit. No separate
input is required from the user of any of the following statements.
-/
noncomputable section
namespace ES

theorem verifiedInputs : Inputs :=
  ⟨w823025.w765667, ER.Project04.restrictGT, ER.Project04.limitGT,
    ER.Project04.specialGT, ER.Project04.descendGT⟩

/-- Theorem 1.2, uniform in the complex coefficients and the number field. -/
theorem numberFieldES : NumberFieldES := verifiedInputs.numberField

/-- The integer part of Theorem 1.2. -/
theorem integerES : IntegerES := verifiedInputs.integer

/-- Corollary 8.1. No size restriction on the witness set. -/
theorem unrestricted {F : Poly} (hi : Irreducible F) (ha : AllVariables F)
    (hm : Mixed F) : PairBound F :=
  verifiedInputs.unrestricted hi ha hm

/-- The square-difference surface is of group type and has mixed ramification. -/
theorem squareDifferences : PairBound Square.F :=
  unrestricted Square.irreducible Square.allVariables Square.mixed

/-- An independent proof using the power equations directly. -/
theorem squareDirect : PairBound Square.F :=
  Square.pairBound verifiedInputs.lang verifiedInputs.restrict verifiedInputs.limit

namespace Square

theorem numberField_pairs_bound (h : ℕ) (hh : 0 < h) (ε : ℝ) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K →
      Module.finrank ℚ K ≤ h → ∀ (plus : Bool) (N : ℕ) (A B : Finset K),
      A.card ≤ N → B.card ≤ N → ((squarePairs plus A B).card : ℝ) ≤ c * (N : ℝ)^(3/2+ε) :=
  numberField_pairs squareDifferences h hh ε he

theorem rational_pairs_bound (ε : ℝ) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (plus : Bool) (N : ℕ) (A B : Finset ℚ), A.card ≤ N → B.card ≤ N →
      ((squarePairs plus A B).card : ℝ) ≤ c * (N : ℝ)^(3/2+ε) :=
  rational_pairs squareDifferences ε he

theorem integer_pairs_bound (ε : ℝ) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (plus : Bool) (N : ℕ) (A B : Finset ℤ), A.card ≤ N → B.card ≤ N →
      ((squarePairs plus A B).card : ℝ) ≤ c * (N : ℝ)^(3/2+ε) :=
  integer_pairs squareDifferences ε he

end Square

open MvPolynomial UniformBombieriLang
open UniformBombieriLang.DynamicalSetting UniformBombieriLang.UniformBounds.GeneralPosition

theorem arithmeticCover (n d h : ℕ) :
    ∃ B : ℕ, ∀ X : Set (Fin n → ℂ), CutOutInWeight d X →
      ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → Module.finrank ℚ K ≤ h →
      ∃ C : Set (Set (Fin n → ℂ)), C.encard ≤ B ∧ points (K : Set ℂ) X ⊆ ⋃₀ C ∧
        ∀ Z ∈ C, Z ⊆ X ∧ Irred X Z ∧ CutOutInWeight B Z ∧
          (Z.Nontrivial → ¬ ER.HasCoordinateForms Z) :=
  arithmetic_input verifiedInputs.lang n d h

theorem relativePoints {ι : Type} {n : ℕ} [Finite ι]
    (Y : Set (ι ⊕ Fin n → ℂ)) (hY : zeroLocus ℂ (vanishingIdeal ℂ Y) = Y)
    (hp : (vanishingIdeal ℂ Y).IsPrime) (hg : (totalFamily Y).GenericGT) (h : ℕ) :
    ∃ (E : Set (ι ⊕ Fin n → ℂ)) (B : ℕ), E ⊂ Y ∧
      zeroLocus ℂ (vanishingIdeal ℂ E) = E ∧
      ∀ (s : ι → ℂ) (K : IntermediateField ℚ ℂ), FiniteDimensional ℚ K →
        Module.finrank ℚ K ≤ h →
        (points (K : Set ℂ) {x : Fin n → ℂ | Sum.elim s x ∈ Y} \
          {x | Sum.elim s x ∈ E}).encard ≤ B :=
  relative_points verifiedInputs.lang verifiedInputs.restrict verifiedInputs.limit Y hY hp hg h

theorem geometricComponents
    {F : Poly} (hi : Irreducible F) (ha : AllVariables F) (hm : Mixed F)
    (m : Sheet F) {L : ℕ} {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    {v : Vertex L → Ω} {z : Cuts.Edge L → Ω}
    (hv : AlgebraicIndependent ℂ v) (hmatch : m.Matches v z)
    {k M : Type} [Field k] [Field M]
    [Algebra (Deform.boundaryField ℂ (Raw.inside v z)) k]
    [Algebra (Deform.boundaryField ℂ (Raw.inside v z)) M]
    [Algebra k M] [IsScalarTower (Deform.boundaryField ℂ (Raw.inside v z)) k M]
    (j : Raw.Generated v z →ₐ[Deform.boundaryField ℂ (Raw.inside v z)] M)
    (hg : IntermediateField.adjoin k (Set.range j) = ⊤) : BirationalTypes.GeneralType k M :=
  every_sheet_components verifiedInputs.special verifiedInputs.descend verifiedInputs.restrict
    hi ha hm m hv hmatch j hg

end ES

#check (ES.numberFieldES : ExpectedNumberFieldBound)
#check (ES.integerES : ExpectedIntegerBound)
