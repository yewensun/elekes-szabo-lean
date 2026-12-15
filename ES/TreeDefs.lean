import Mathlib

/-! Definitions for the graphic rank and integer weight levels in Section 3. -/
namespace ES.Tree
open Finset
variable {E V : Type*}

/-- Single-edge increments of the rank, expressed using the closure relation. -/
structure IsRank [DecidableEq E] (r : Finset E → ℕ) : Prop where
  empty : r ∅ = 0
  step : ∀ J e, r (insert e J) = r J ∨ r (insert e J) = r J + 1
  closed : ∀ {I J}, I ⊆ J → ∀ e, r (insert e I) = r I → r (insert e J) = r J

variable [Fintype E]

def pos (a : E → ℤ) (j : ℕ) := univ.filter fun e => (j : ℤ) ≤ a e
def neg (a : E → ℤ) (j : ℕ) := univ.filter fun e => a e ≤ -(j : ℤ)
def rest (a : E → ℤ) (j : ℕ) := univ.filter fun e => -(j : ℤ) < a e

/-- Basic identifications defining connected components of the contracted graph. -/
def rel (u v : E → V) (boundary : Finset V) (J : Finset E) (x y : V) : Prop :=
  (x ∈ boundary ∧ y ∈ boundary) ∨ ∃ e ∈ J, u e = x ∧ v e = y

variable [Fintype V]

noncomputable def comps (u v : E → V) (boundary : Finset V) (J : Finset E) :
    Finset (Quot (rel u v boundary J)) := by
  classical
  exact univ.image (Quot.mk (rel u v boundary J))

noncomputable def rank (u v : E → V) (boundary : Finset V) (J : Finset E) : ℕ :=
  (comps u v boundary ∅).card - (comps u v boundary J).card

end ES.Tree
