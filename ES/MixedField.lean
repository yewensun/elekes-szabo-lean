import ES.Mixed
import ES.RegularPoint
import ER.FormFrame

/-! # The surface function field and its two independent coordinates -/
noncomputable section
namespace ES
open MvPolynomial

variable {E : Type} [Field E] [Algebra ℂ E] {p : Fin 3 → E} {F : Poly}

theorem fieldModel_exists (hi : Irreducible F) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (q : Fin 3 → L), FieldModel F q := by
  let I := Ideal.span ({F} : Set Poly)
  have hI : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hi.prime
  let R := Poly ⧸ I
  let L := FractionRing R
  let ev := (IsScalarTower.toAlgHom ℂ R L).comp (Ideal.Quotient.mkₐ ℂ I)
  refine ⟨L, inferInstance, inferInstance, ev ∘ X, ?_, ?_⟩
  · intro P
    rw [← aeval_unique ev]
    change algebraMap R L (Ideal.Quotient.mk I P) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective R L),Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton
  · apply top_unique
    intro x _
    obtain ⟨a,b,_,he⟩ := IsFractionRing.div_surjective R x
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨Q,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [IntermediateField.mem_adjoin_range_iff,← aeval_unique ev]
    exact ⟨P,Q,he.symm⟩

theorem FieldModel.fg (hp : FieldModel F p) : (⊤ : IntermediateField ℂ E).FG := by
  rw [← hp.2]
  exact IntermediateField.fg_adjoin_of_finite (Set.finite_range _)


theorem FieldModel.rename (hp : FieldModel F p) (σ : Equiv.Perm (Fin 3)) :
    FieldModel (MvPolynomial.rename σ F) (p ∘ σ.symm) := by
  constructor
  · intro P
    rw [← aeval_rename,hp.1]
    constructor
    · rintro ⟨Q,h⟩
      have h' := congrArg (MvPolynomial.rename σ) h
      rw [rename_rename,map_mul,Equiv.self_comp_symm,rename_id,AlgHom.id_apply] at h'
      exact ⟨_,h'⟩
    · rintro ⟨Q,rfl⟩
      rw [map_mul,rename_rename,Equiv.symm_comp_self,rename_id,AlgHom.id_apply]
      exact dvd_mul_right _ _
  · rw [Set.range_comp, σ.symm.surjective.range_eq, Set.image_univ,hp.2]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem FieldModel.trdeg_le (hp : FieldModel F p) (hf : F ≠ 0) :
    Algebra.trdeg ℂ E ≤ Cardinal.mk (Fin 2) := by
  have h : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (Set.range p)) E := by
    constructor
    intro x
    exact isAlgebraic_algebraMap (⟨x,by rw [hp.2]; trivial⟩ :
      IntermediateField.adjoin ℂ (Set.range p))
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range p)) E :=
    .trans _ (IntermediateField.adjoin ℂ (Set.range p)) _
  rw [Cardinal.mk_fin,← Cardinal.lt_natCast_add_one_iff,← Nat.cast_succ,← Cardinal.mk_fin]
  by_contra! he
  have ht := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ p he
  exact hf (algebraicIndependent_iff.mp ht.1 F ((hp.1 _).mpr (dvd_refl _)))


theorem FieldModel.basis (hp : FieldModel F p) (hi : Irreducible F) (ha : AllVariables F) :
    IsTranscendenceBasis ℂ ![p 0,p 1] := by
  apply AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite _ (hp.trdeg_le hi.ne_zero)
  apply algebraicIndependent_iff.mpr
  intro P he
  let f : Fin 2 → Fin 3 := Fin.castSucc
  have hx : p ∘ f = ![p 0,p 1] := by funext i; fin_cases i <;> rfl
  rw [← hx,← aeval_rename,hp.1] at he
  by_contra hn
  have hn' : MvPolynomial.rename f P ≠ 0 :=
    (rename_injective f (Fin.castSucc_injective 2)).ne hn |>.trans_eq (map_zero _)
  have hv : 2 ∉ (MvPolynomial.rename f P).vars := by
    intro ht
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp (vars_rename f P ht)
    exact (show ∀ i, f i ≠ 2 from by decide) i he
  have hd := not_ne_iff.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr hv)
  have hf : F.degreeOf 2 ≠ 0 :=
    mem_vars_iff_degreeOf_ne_zero.mp (by
      by_contra h
      exact ha 2 (pderiv_eq_zero_of_notMem_vars h))
  obtain ⟨Q,hQ⟩ := he
  have hq : Q ≠ 0 := fun h => hn' (by rw [hQ,h,mul_zero])
  rw [hQ,degreeOf_mul_eq hi.ne_zero hq] at hd
  omega

end ES
