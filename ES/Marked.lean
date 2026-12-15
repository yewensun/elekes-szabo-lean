import ES.Raw
import ES.Transport
import ES.Compare
import ES.GenericEdge
noncomputable section
open MvPolynomial Filter IntermediateField
open UniformBombieriLang.BirationalTypes
namespace ES.Raw
variable {L : ℕ} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

abbrev Generated (v : Vertex L → Ω) (z : Cuts.Edge L → Ω) :=
  adjoin ℂ (Set.range v ∪ Set.range z)

def inside (v : Vertex L → Ω) (z : Cuts.Edge L → Ω) (i : Vertex L) : Generated v z :=
  ⟨v i, subset_adjoin _ _ (.inl (Set.mem_range_self i))⟩

def MarkedGT (v : Vertex L → Ω) (z : Cuts.Edge L → Ω) : Prop :=
  GeneralType (Deform.boundaryField ℂ (inside v z)) (Generated v z)

end ES.Raw
