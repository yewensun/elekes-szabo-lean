import ES.RegularGraph

/-! # Interior indeterminates with prescribed end layers -/

noncomputable section
namespace ES.Power

open Finset ES.Cuts MvPolynomial

variable {k : Type} [Field k] {L : ℕ}

def form (b : Vertex L → k) (x : Vertex L) : MvPolynomial (Fin (2 * L)) k :=
  if h : x ∈ boundary then MvPolynomial.C (b x)
  else MvPolynomial.X ((interior L).symm ⟨x, mem_compl.mpr h⟩)

@[simp] theorem form_boundary (b : Vertex L → k) (x : Vertex L) (hx : x ∈ boundary) :
    form b x = MvPolynomial.C (b x) := dite_eq_left hx

@[simp] theorem form_interior (b : Vertex L → k) (i : Fin (2 * L)) :
    form b (interior L i) = MvPolynomial.X i := by
  unfold form
  rw [dite_eq_right (mem_compl.mp (interior L i).property)]
  simp

end ES.Power
