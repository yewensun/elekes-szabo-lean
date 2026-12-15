import ES.SheetModel
import ES.InertiaSheets
import ES.SheetColors

/-!
# Uniqueness of the generic marked component (§5)

The polynomial relations on the original vertices and edge marks do not
depend on the realization of a fixed sheet. The proof transports all edge
fields at once, using agreement on their shared algebraic axes.
-/

noncomputable section
namespace ES.Sheet
open IntermediateField MvPolynomial

variable {F : Poly} (m : Sheet F) {L : ℕ} {Ω Ω' : Type} [Field Ω] [Field Ω']
  [Algebra ℂ Ω] [Algebra ℂ Ω']

/-- The ideal of relations on the vertex and marked edge coordinates. -/
def ideal (v : Vertex L → Ω) (z : Cuts.Edge L → Ω) :
    Ideal (MvPolynomial (Vertex L ⊕ Cuts.Edge L) ℂ) :=
  RingHom.ker (aeval (Sum.elim v z) (R := ℂ))

theorem ideal_prime (v : Vertex L → Ω) (z : Cuts.Edge L → Ω) :
    (ideal v z).IsPrime := RingHom.ker_isPrime _

variable [IsAlgClosed Ω] [IsAlgClosed Ω']
  {v : Vertex L → Ω} {z : Cuts.Edge L → Ω} {v' : Vertex L → Ω'} {z' : Cuts.Edge L → Ω'}

theorem same_ideal (hi : Irreducible F) (ha : AllVariables F)
    (hv : AlgebraicIndependent ℂ v) (hv' : AlgebraicIndependent ℂ v')
    (hm : m.Matches v z) (hm' : m.Matches v' z')
    (P : MvPolynomial (Vertex L ⊕ Cuts.Edge L) ℂ) :
    aeval (Sum.elim v z) P = 0 ↔ aeval (Sum.elim v' z') P = 0 := by
  obtain ⟨ψ,hx,hy,hz,ax,ay⟩ := hm
  obtain ⟨ψ',hx',hy',hz',ax',ay'⟩ := hm'
  have : CharZero Ω := Algebra.charZero_of_charZero ℂ Ω
  have : CharZero Ω' := Algebra.charZero_of_charZero ℂ Ω'
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨M,g,gv,gt⟩ := Inertia.glue_sheets hv hv' Deform.simple_chain Deform.chain_covered
    (m.p 0) (m.p 1) (m.pair_algebraic hi ha) ψ ψ' hx hy hx' hy' ax ay ax' ay'
  have both (i : Vertex L ⊕ Cuts.Edge L) :
      ∃ t : M, M.val t = Sum.elim v z i ∧ g t = Sum.elim v' z' i := by
    cases i with
    | inl i => exact ⟨⟨_,(gv i).choose⟩,rfl,(gv i).choose_spec⟩
    | inr e =>
      obtain ⟨he,hge⟩ := gt e (m.p 2)
      exact ⟨⟨_,he⟩,hz e,hge.trans (hz' e)⟩
  choose u hu hu' using both
  rw [← funext hu, ← funext hu', ← comp_aeval_apply, ← comp_aeval_apply,
    map_eq_zero_iff M.val M.val.injective, map_eq_zero_iff g g.injective]

/-- Both configurations determine the same prime ideal. -/
theorem same_prime (hi : Irreducible F) (ha : AllVariables F)
    (hv : AlgebraicIndependent ℂ v) (hv' : AlgebraicIndependent ℂ v')
    (hm : m.Matches v z) (hm' : m.Matches v' z') :
    ideal v z = ideal v' z' ∧ (ideal v z).IsPrime := by
  refine ⟨?_,ideal_prime v z⟩
  ext P
  exact m.same_ideal hi ha hv hv' hm hm' P

end ES.Sheet
