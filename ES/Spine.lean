import ES.Statement
import ER.GenericField

noncomputable section
open MvPolynomial Filter
namespace ES

/-- A sequence of equations together with one field embedding representing
its geometric generic member. The embedding need not fix complex constants. -/
structure Spine (I : Type) where
  U : Ultrafilter I
  emb : ℂ →+* Germ (U : Filter I) ℂ
  c : ℂ → I → ℂ
  rep : ∀ a, emb a = Germ.ofFun (c a)
  F : Poly
  equation : I → Poly
  bound : ℕ
  degree : ∀ i, (equation i).totalDegree ≤ bound
  realizes : ∃ P : MvPolynomial (Fin 3) (I → ℂ),
    P.map (Germ.coeRingHom (U : Filter I)) = F.map emb ∧
    ∀ i, P.map (Pi.evalRingHom (fun _ : I => ℂ) i) = equation i

namespace Spine
open IntermediateField
variable {I : Type} (s : Spine I) {J : Type} [Field J] [Algebra ℂ J]

def Assignment (x : J) (T : Finset J) (r : ℕ)
    (slots : I → ℂ → Fin r → J → ℂ) : Prop :=
  ∀ {D : Type} (V : Ultrafilter D) (π : D → I),
    Tendsto π (V : Filter D) (s.U : Filter I) →
    ∀ g : J →+* Germ (V : Filter D) ℂ,
    (∀ a : ℂ, g (algebraMap ℂ J a) = Germ.ofFun (s.c a ∘ π)) →
    ∀ u : D → ℂ, g x = Germ.ofFun u →
    ∃ j : Fin r, ∀ t ∈ T, g t = Germ.ofFun (fun d => slots (π d) (u d) j t)
end Spine
end ES
