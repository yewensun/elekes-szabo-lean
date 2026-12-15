import Mathlib

/-! Statements for the supplied Elekes–Szabó manuscript, §1.
A nonsingular holomorphic germ in one variable is locally biholomorphic.
A principal open contained in the good locus suffices, since the exceptional
algebraic subset is proper. All constants are quantified before the samples. -/
noncomputable section
open scoped Topology
namespace ES

abbrev Poly := MvPolynomial (Fin 3) ℂ

def value (F : Poly) (x y z : ℂ) := MvPolynomial.eval ![x,y,z] F

def LocalAdd (F : Poly) (x y z : ℂ) : Prop :=
  ∃ φ ψ χ : ℂ → ℂ, deriv φ x ≠ 0 ∧ deriv ψ y ≠ 0 ∧ deriv χ z ≠ 0 ∧
    ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∃ W ∈ 𝓝 z,
      DifferentiableOn ℂ φ U ∧ DifferentiableOn ℂ ψ V ∧ DifferentiableOn ℂ χ W ∧
      ∀ a ∈ U, ∀ b ∈ V, ∀ c ∈ W, (value F a b c = 0 ↔ φ a + ψ b + χ c = 0)

def GroupType (F : Poly) : Prop :=
  ∃ Q : Poly, (∃ x y z, value F x y z = 0 ∧ value Q x y z ≠ 0) ∧
    ∀ x y z, value F x y z = 0 → value Q x y z ≠ 0 → LocalAdd F x y z

def AllVariables (F : Poly) := ∀ i, MvPolynomial.pderiv i F ≠ 0

def incidences (F : Poly) (A B C : Finset ℂ) :=
  ((A ×ˢ B ×ˢ C).filter fun p => value F p.1 p.2.1 p.2.2 = 0).card

def Within (K : IntermediateField ℚ ℂ) (A : Finset ℂ) : Prop := ∀ a ∈ A, a ∈ K

def Surface (d : ℕ) (F : Poly) : Prop :=
  Irreducible F ∧ AllVariables F ∧ F.totalDegree ≤ d ∧ ¬ GroupType F

def NumberFieldES : Prop :=
  ∀ d h : ℕ, 0 < d → 0 < h → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ F : Poly, Surface d F →
    ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → Module.finrank ℚ K ≤ h →
    ∀ (N : ℕ) (A B C : Finset ℂ), A.card ≤ N → B.card ≤ N → C.card ≤ N →
    Within K A → Within K B → Within K C →
    (incidences F A B C : ℝ) ≤ c * (N : ℝ) ^ (3/2 + ε)

def integers (A : Finset ℤ) : Finset ℂ := A.image Int.cast

def IntegerES : Prop :=
  ∀ d : ℕ, 0 < d → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ F : Poly, Surface d F →
    ∀ (N : ℕ) (A B C : Finset ℤ), A.card ≤ N → B.card ≤ N → C.card ≤ N →
    (incidences F (integers A) (integers B) (integers C) : ℝ) ≤ c * (N : ℝ) ^ (3/2 + ε)

open scoped Classical in
def witnessed (F : Poly) (K : IntermediateField ℚ ℂ) (A B : Finset ℂ) :=
  (A ×ˢ B).filter fun p => ∃ z ∈ K, value F p.1 p.2 z = 0

def PairBound (F : Poly) : Prop :=
  ∀ h : ℕ, 0 < h → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → Module.finrank ℚ K ≤ h →
    ∀ (N : ℕ) (A B : Finset ℂ), A.card ≤ N → B.card ≤ N → Within K A → Within K B →
    ((witnessed F K A B).card : ℝ) ≤ c * (N : ℝ) ^ (3/2 + ε)

end ES
