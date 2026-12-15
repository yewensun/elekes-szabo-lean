import ES.Statement
import ER.DiscreteOrder

/-!
# Mixed ramification (Section 4)

Use the normalized integer pole weight of a discrete valuation ring.
The two coordinate residues must both be nonconstant. Over the algebraically
closed field ℂ this says precisely that both projections of the centre
are dominant. A polynomial of weight -1 would be a local parameter pulled
back from the plane. The edge coordinate is allowed to have a pole.
-/

noncomputable section
namespace ES
open ER.DiscreteOrder MvPolynomial

/-- A presentation of the function field with distinguished coordinate functions. -/
def FieldModel (F : Poly) {E : Type} [Field E] [Algebra ℂ E] (p : Fin 3 → E) : Prop :=
  (∀ P : Poly, aeval p P = 0 ↔ F ∣ P) ∧
    IntermediateField.adjoin ℂ (Set.range p) = ⊤

namespace Branch

variable {E : Type} [Field E] [Algebra ℂ E] (O : ValuationSubring E)
    [IsDiscreteValuationRing O]

/-- The map to the projective line is nonconstant along the divisor. -/
def Varies (a : E) : Prop :=
  a ∈ O ∧ ∀ c : ℂ, a - algebraMap ℂ E c ∉ O.nonunits

/-- The pullback of the plane ideal contains a uniformizer. -/
def Simple (x y : E) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℂ, w O (aeval ![x,y] P) = -1

/-- Both projections are dominant, the plane centre is a curve, and
all nonzero plane polynomials vanishing there have order at least two. -/
def Ramified (x y : E) : Prop :=
  Varies O x ∧ Varies O y ∧
    (∃ P : MvPolynomial (Fin 2) ℂ, w O (aeval ![x,y] P) < 0) ∧ ¬Simple O x y

theorem Ramified.order {x y : E} (hr : Ramified O x y) (P : MvPolynomial (Fin 2) ℂ)
    (hp : w O (aeval ![x,y] P) < 0) : w O (aeval ![x,y] P) ≤ -2 := by
  have hn : w O (aeval ![x,y] P) ≠ -1 := fun h => hr.2.2.2 ⟨P, h⟩
  omega

end Branch

/-- Mixed ramification of the projection to coordinates 0 and 1. -/
def Mixed (F : Poly) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : Algebra ℂ E) (p : Fin 3 → E), FieldModel F p ∧
    ∃ (O : ValuationSubring E) (_ : IsDiscreteValuationRing O),
      (∀ c : ℂ, algebraMap ℂ E c ∈ O) ∧ Branch.Ramified O (p 0) (p 1)

/-- The numerator of ∂y log-derivative in x of the implicit slope. -/
def traceCurvature {R : Type} [CommRing R] (F : MvPolynomial (Fin 3) R) : MvPolynomial (Fin 3) R :=
  let A := pderiv 0 F
  let B := pderiv 1 F
  let C := pderiv 2 F
  let Dx := fun P : MvPolynomial (Fin 3) R => C * pderiv 0 P - A * pderiv 2 P
  let Dy := fun P : MvPolynomial (Fin 3) R => C * pderiv 1 P - B * pderiv 2 P
  let H := Dx A * B - A * Dx B
  let K := C * A * B
  Dy H * K - H * Dy K

end ES
