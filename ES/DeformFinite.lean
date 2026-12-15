import ES.Template
import ES.DeformPlace

/-! # Finiteness over generic vertex coordinates -/

noncomputable section
namespace ES.Sheet
open IntermediateField MvPolynomial ES.Raw
variable {F : Poly} {L : ℕ} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

theorem matches_eval (m : Sheet F) {v : Vertex L → Ω} {z : Cuts.Edge L → Ω}
    (hm : m.Matches v z) (e : Cuts.Edge L) :
    aeval ![v (Deform.first e),v (Deform.second e),z e] F = 0 := by
  obtain ⟨ψ,hx,hy,hz,_⟩ := hm
  have he := congrArg (ψ e) ((m.ker F).mpr (dvd_refl _))
  rw [comp_aeval_apply,map_zero] at he
  rw [← he]
  congr 2
  funext i
  fin_cases i <;> simp [hx,hy,hz]

theorem finite (m : Sheet F) [IsAlgClosed Ω] {v : Vertex L → Ω} {z : Cuts.Edge L → Ω}
    (hv : AllVariables F) (hi : AlgebraicIndependent ℂ v) (hm : m.Matches v z) :
    FiniteDimensional (adjoin ℂ (Set.range (inside v z))) (Generated v z) := by
  let K := Generated v z
  let a := inside v z
  let w : Cuts.Edge L → K := fun e => ⟨z e,subset_adjoin _ _ (.inr (Set.mem_range_self e))⟩
  let D := adjoin ℂ (Set.range a)
  have ha : AlgebraicIndependent ℂ a := AlgebraicIndependent.of_comp K.val hi
  have hw (e) : IsAlgebraic D (w e) := by
    let l := Deform.first e
    let r := Deform.second e
    have hne : l ≠ r := fun h => (show true ≠ false by decide) <|
      (Deform.first_side e).symm.trans ((congrArg Deform.side h).trans (Deform.second_side e))
    have hx : AlgebraicIndependent ℂ ![a l,a r] := by
      have hj : Function.Injective ![l,r] := by
        intro i j he
        fin_cases i <;> fin_cases j <;> simp [hne,hne.symm] at *
      have ht : a ∘ ![l,r] = ![a l,a r] := by funext i; fin_cases i <;> rfl
      rw [← ht]
      exact ha.comp _ hj
    have he : aeval ![a l,a r,w e] F = 0 := by
      apply (show Function.Injective K.val from K.val.injective)
      rw [comp_aeval_apply,map_zero]
      rw [← m.matches_eval hm e]
      congr 2
      funext i
      fin_cases i <;> rfl
    have hl : adjoin ℂ ({a l,a r} : Set K) ≤ D :=
      adjoin.mono _ _ _ (by rintro _ (rfl|rfl) <;> exact Set.mem_range_self _)
    exact (edge_alg hv _ _ _ hx he).ringHom_of_comp_eq (inclusion hl).toRingHom
      (RingHom.id K) (inclusion hl).injective rfl
  have hg : adjoin D (Set.range w) = ⊤ := by
    apply (restrictScalars_eq_top_iff (K := ℂ)).mp
    unfold D
    rw [adjoin_adjoin_left]
    apply lift_injective K
    rw [lift_adjoin, lift_top, Set.image_union, ← Set.range_comp, ← Set.range_comp]
    rfl
  have hfin : FiniteDimensional D (adjoin D (Set.range w)) := by
    apply finiteDimensional_adjoin
    rintro _ ⟨e,rfl⟩
    exact (hw e).isIntegral
  rw [hg] at hfin
  exact Module.Finite.of_surjective (topEquiv (F := D) (E := K)).toLinearMap topEquiv.surjective

end ES.Sheet

namespace ES.Deform
open IntermediateField UniformBombieriLang.BirationalTypes

/-- Each geometric generic component is represented by an embedding of the
generic function field K in a common overfield with the extended constants F.
Their compositum is the function field of that component. This conclusion
allows any extension of constants, including the algebraic closure. -/
theorem all_components (res : ER.RestrictGT)
    {B K F M : Type} [Field B] [CharZero B] [Field K] [Field F] [Field M]
    [Algebra B K] [Algebra B F] [Algebra B M] [Algebra F M] [IsScalarTower B F M]
    (h : GeneralType B K) (j : K →ₐ[B] M) (hg : adjoin F (Set.range j) = ⊤) :
    GeneralType F M := by
  apply res B F M K j h (fg_image j h.1 hg)
  rw [hg]
  constructor
  intro a
  exact isAlgebraic_algebraMap (⟨a,mem_top⟩ : (⊤ : IntermediateField F M))

end ES.Deform
