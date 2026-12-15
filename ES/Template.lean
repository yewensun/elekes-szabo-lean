import ES.Marked

/-! A choice of one generic sheet with all its algebraic axis extensions.
The two compatibility conditions only concern equal vertices on the same side. -/
noncomputable section
namespace ES
open IntermediateField MvPolynomial

structure Sheet (F : Poly) where
  J : Type
  [field : Field J]
  [alg : Algebra ℂ J]
  [closed : IsAlgClosed J]
  p : Fin 3 → J
  ker : ∀ P : Poly, aeval p P = 0 ↔ F ∣ P
  algGen : Algebra.IsAlgebraic (adjoin ℂ (Set.range p)) J
  trX : Transcendental ℂ (p 0)
  trY : Transcendental ℂ (p 1)

attribute [instance] Sheet.field Sheet.alg Sheet.closed

namespace Sheet
variable {F : Poly} (m : Sheet F) {L : ℕ}

def Matches {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    (v : Vertex L → Ω) (z : Cuts.Edge L → Ω) : Prop :=
  ∃ ψ : Cuts.Edge L → m.J →ₐ[ℂ] Ω,
    (∀ e, ψ e (m.p 0) = v (Deform.first e)) ∧
    (∀ e, ψ e (m.p 1) = v (Deform.second e)) ∧ (∀ e, ψ e (m.p 2) = z e) ∧
    (∀ e e', Deform.first e = Deform.first e' → ∀ t : m.J,
      IsAlgebraic (adjoin ℂ {m.p 0}) t → ψ e t = ψ e' t) ∧
    (∀ e e', Deform.second e = Deform.second e' → ∀ t : m.J,
      IsAlgebraic (adjoin ℂ {m.p 1}) t → ψ e t = ψ e' t)

def Transfers (L : ℕ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (v : Vertex L → Ω) (z : Cuts.Edge L → Ω),
    AlgebraicIndependent ℂ v → m.Matches v z → Raw.MarkedGT v z
end Sheet
end ES
