import ES.Family
import ES.Pair
import ES.Statement

/-! The total space records parameters and boundary separately from the
coordinates being counted. Edge labels need not be part of the projection. -/
namespace ES
abbrev Vertex (L : ℕ) := Fin (L+2) × Bool
abbrev Pins := Bool × Bool

def pin {L : ℕ} (v : Vertex L → ℂ) (i : Pins) : ℂ :=
  v (if i.1 then Fin.last (L+1) else 0, i.2)

structure ChainModel (κ : Type) (L n : ℕ) where
  Y : Set ((κ ⊕ Pins) ⊕ Fin n → ℂ)
  slot : Vertex L → Fin n

namespace ChainModel
variable {κ : Type} {L n : ℕ} (m : ChainModel κ L n)

def family : Family (κ ⊕ Pins) (κ ⊕ Vertex L) n :=
  ⟨m.Y, Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ m.slot)⟩

def Realizes (c : κ → ℂ) (K : IntermediateField ℚ ℂ) (v : Vertex L → ℂ) : Prop :=
  ∃ x : Fin n → ℂ, x ∘ m.slot = v ∧ Sum.elim (Sum.elim c (pin v)) x ∈ m.Y ∧ ∀ i, x i ∈ K

end ChainModel
end ES
