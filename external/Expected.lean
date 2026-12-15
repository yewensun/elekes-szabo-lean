import Mathlib

/-!
# The two target statements of the integer Elekes–Szabó manuscript

This file depends only on Mathlib. All quantifiers, the analytic exception,
and the counted sets are specified independently of the proof library.
A nonzero derivative at the center and holomorphy on a neighborhood give
a biholomorphic coordinate change after shrinking that neighborhood.
-/

set_option autoImplicit false
open scoped Topology

/-- On a nonempty principal open of the surface, each point admits its own
three local holomorphic coordinate changes to the additive equation. -/
def ExpectedGroupType (P : MvPolynomial (Fin 3) ℂ) : Prop :=
  ∃ Q : MvPolynomial (Fin 3) ℂ,
    (∃ a b c : ℂ, MvPolynomial.eval ![a,b,c] P = 0 ∧ MvPolynomial.eval ![a,b,c] Q ≠ 0) ∧
    ∀ a b c : ℂ, MvPolynomial.eval ![a,b,c] P = 0 → MvPolynomial.eval ![a,b,c] Q ≠ 0 →
      ∃ f g h : ℂ → ℂ, deriv f a ≠ 0 ∧ deriv g b ≠ 0 ∧ deriv h c ≠ 0 ∧
        ∃ U ∈ 𝓝 a, ∃ V ∈ 𝓝 b, ∃ W ∈ 𝓝 c,
          DifferentiableOn ℂ f U ∧ DifferentiableOn ℂ g V ∧ DifferentiableOn ℂ h W ∧
          ∀ x ∈ U, ∀ y ∈ V, ∀ z ∈ W,
            (MvPolynomial.eval ![x,y,z] P = 0 ↔ f x + g y + h z = 0)

/-- The coefficient field of P is unrestricted. The constant is uniform
in P, the common number field, the three sets and the size bound N. -/
def ExpectedNumberFieldBound : Prop :=
  ∀ d h : ℕ, 0 < d → 0 < h → ∀ ε : ℝ, 0 < ε →
    ∃ M : ℝ, 0 < M ∧
      ∀ P : MvPolynomial (Fin 3) ℂ,
        (Irreducible P ∧ (∀ i : Fin 3, MvPolynomial.pderiv i P ≠ 0) ∧
          P.totalDegree ≤ d ∧ ¬ ExpectedGroupType P) →
      ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → Module.finrank ℚ K ≤ h →
      ∀ (N : ℕ) (A B C : Finset ℂ), A.card ≤ N → B.card ≤ N → C.card ≤ N →
        (∀ a ∈ A, a ∈ K) → (∀ b ∈ B, b ∈ K) → (∀ c ∈ C, c ∈ K) →
        (((A ×ˢ B ×ˢ C).filter fun t =>
          MvPolynomial.eval ![t.1,t.2.1,t.2.2] P = 0).card : ℝ) ≤
          M * (N : ℝ) ^ ((3 : ℝ) / 2 + ε)

/-- For integer sets the constant depends only on d and ε.
The three finite sets are embedded into ℂ before evaluating P. -/
def ExpectedIntegerBound : Prop :=
  ∀ d : ℕ, 0 < d → ∀ ε : ℝ, 0 < ε →
    ∃ M : ℝ, 0 < M ∧
      ∀ P : MvPolynomial (Fin 3) ℂ,
        (Irreducible P ∧ (∀ i : Fin 3, MvPolynomial.pderiv i P ≠ 0) ∧
          P.totalDegree ≤ d ∧ ¬ ExpectedGroupType P) →
      ∀ (N : ℕ) (A B C : Finset ℤ), A.card ≤ N → B.card ≤ N → C.card ≤ N →
        ((((A.image (Int.cast : ℤ → ℂ)) ×ˢ (B.image (Int.cast : ℤ → ℂ)) ×ˢ
          (C.image (Int.cast : ℤ → ℂ))).filter fun t =>
          MvPolynomial.eval ![t.1,t.2.1,t.2.2] P = 0).card : ℝ) ≤
          M * (N : ℝ) ^ ((3 : ℝ) / 2 + ε)
