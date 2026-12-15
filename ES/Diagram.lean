import ES.Template
import ES.Slots
import ES.Select

/-! Finite tests for the choice of lifts (§§5, 8).
A color specifies one choice of values for each of the two finite
lists of algebraic functions on the axes. -/
noncomputable section
open MvPolynomial Filter
namespace ES.Spine
variable {I D τ : Type} (s : Spine I) {V : Ultrafilter D} {π : D → I}

open IntermediateField
variable (m : Sheet s.F)
abbrev Request := Finset m.J × Finset ℂ

def onAxis (k : Fin 3) (t : Request s m) : Finset m.J := by
  classical
  exact t.1.filter (fun a => IsAlgebraic (adjoin ℂ {m.p k}) a)

theorem axis_mem (k : Fin 3) (t : Request s m) (a : m.J) :
    a ∈ s.onAxis m k t ↔ a ∈ t.1 ∧ IsAlgebraic (adjoin ℂ {m.p k}) a := by
  classical
  exact Finset.mem_filter

def EdgeTest (t : Request s m) (i : I) (x y z : ℂ) (u v : m.J → ℂ) : Prop :=
  ∃ f : m.J → ℂ, f (m.p 0) = x ∧ f (m.p 1) = y ∧ f (m.p 2) = z ∧
    (∀ a ∈ t.1, ∀ b ∈ t.1, f (a+b) = f a + f b ∧ f (a*b) = f a * f b) ∧
    (∀ a ∈ t.2, f (algebraMap ℂ m.J a) = s.c a i) ∧
    (∀ a ∈ s.onAxis m 0 t, f a = u a) ∧ (∀ a ∈ s.onAxis m 1 t, f a = v a)

