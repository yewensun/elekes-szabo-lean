import ES.Mixed

/-!
# A horizontal pole of an independent second coordinate

Normalize the affine line with parameter q⁻¹ over ℂ(x) in the given
two-dimensional function field. Lying over the origin gives a discrete
valuation at which the entire field ℂ(x) survives in the residue field.
-/
noncomputable section
namespace ES.Branch

open IntermediateField IsDedekindDomain
open scoped IntermediateField.algebraAdjoinAdjoin

variable {E : Type} [Field E] [Algebra ℂ E]

section
variable {R : Type} [CommRing R] [Algebra ℂ R] [Algebra R E] [IsScalarTower ℂ R E]
    [Algebra.EssFiniteType ℂ R] [IsDedekindDomain R]

private theorem localize_prime [IsFractionRing R E] (v : HeightOneSpectrum R) :
    ∃ O : ValuationSubring E, ∃ _ : IsDiscreteValuationRing O, ∃ _ : Algebra ℂ O,
      IsScalarTower ℂ O E ∧ Algebra.EssFiniteType ℂ O ∧
      (∀ x : R, algebraMap R E x ∈ O) ∧
      ∀ x ∈ v.asIdeal, algebraMap R E x ∈ O.nonunits := by
  let O := v.valuationSubringAtPrime E
  let _ : Algebra ℂ O := Algebra.compHom O (algebraMap ℂ R)
  have : IsScalarTower ℂ R O := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ht : IsScalarTower ℂ O E := IsScalarTower.of_algebraMap_eq fun c =>
    (IsScalarTower.algebraMap_apply ℂ R E c).trans
      (IsScalarTower.algebraMap_apply R O E _)
  have hf : Algebra.EssFiniteType R O := .of_isLocalization _ v.asIdeal.primeCompl
  have hm (x : R) : algebraMap R O x ∈ IsLocalRing.maximalIdeal O ↔ x ∈ v.asIdeal :=
    IsLocalization.AtPrime.to_map_mem_maximal_iff O v.asIdeal x
  have hn : ¬ IsField O := by
    intro he
    apply v.ne_bot
    apply eq_bot_iff.mpr
    intro x hx
    have h := (hm x).mpr hx
    rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp he,Ideal.mem_bot] at h
    exact Ideal.mem_bot.mpr ((IsFractionRing.injective R E)
      (by rw [IsScalarTower.algebraMap_apply R O E,h,map_zero,map_zero]))
  have hd : IsDiscreteValuationRing O :=
    ((IsDiscreteValuationRing.TFAE O hn).out 1 3).mpr (show IsDedekindDomain O by infer_instance)
  refine ⟨O, hd, inferInstance, ht, .comp _ R _, ?_, ?_⟩
  · intro x
    rw [IsScalarTower.algebraMap_apply R O E]
    exact (algebraMap R O x).property
  · intro x hx
    rw [IsScalarTower.algebraMap_apply R O E]
    exact ValuationSubring.coe_mem_nonunits_iff.mpr ((hm x).mpr hx)

private theorem pole_of_integral (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra K E] [IsScalarTower R K E] [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (t : R) (ht : Prime t) :
    ∃ O : ValuationSubring E, ∃ _ : IsDiscreteValuationRing O, ∃ _ : Algebra ℂ O,
      IsScalarTower ℂ O E ∧ Algebra.EssFiniteType ℂ O ∧
      (∀ x : R, algebraMap R E x ∈ O) ∧ algebraMap R E t ∈ O.nonunits := by
  let S := integralClosure R E
  have hS : IsDedekindDomain S := integralClosure.isDedekindDomain R K E
  have hfr : IsFractionRing S E := IsIntegralClosure.isFractionRing_of_finite_extension R K E S
  have hno : IsNoetherian R S := IsIntegralClosure.isNoetherian R K E S
  have hfin : Module.Finite R S := inferInstance
  let _ : Algebra ℂ S := Algebra.compHom S (algebraMap ℂ R)
  have : IsScalarTower ℂ R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hts : IsScalarTower ℂ S E := IsScalarTower.of_algebraMap_eq fun c =>
    (IsScalarTower.algebraMap_apply ℂ R E c).trans
      (IsScalarTower.algebraMap_apply R S E _)
  have hess : Algebra.EssFiniteType ℂ S := .comp _ R _
  have hi : Function.Injective (algebraMap R S) := by
    intro x y h
    apply IsFractionRing.injective R K
    apply (algebraMap K E).injective
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply R S E, IsScalarTower.algebraMap_apply R S E, h]
  let P := Ideal.span ({t} : Set R)
  have hp : P.IsPrime := Ideal.isPrime_span_singleton_of_prime ht
  have hker : RingHom.ker (algebraMap R S) ≤ P := by
    intro x hx
    rw [hi ((RingHom.mem_ker.mp hx).trans (map_zero _).symm)]
    exact zero_mem _
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain P hker
  have htQ : algebraMap R S t ∈ Q := by
    change t ∈ Q.under R
    rw [hQP]
    exact Ideal.subset_span rfl
  have hQ0 : Q ≠ ⊥ := by
    intro h
    rw [h,Ideal.mem_bot] at htQ
    exact ht.ne_zero (hi (htQ.trans (map_zero _).symm))
  obtain ⟨O,hd,hA,htow,hef,hmem,hnu⟩ := localize_prime (E := E) (⟨Q,hQ,hQ0⟩ : HeightOneSpectrum S)
  refine ⟨O, hd, hA, htow, hef, fun x => ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply R S E]
    exact hmem _
  · rw [IsScalarTower.algebraMap_apply R S E]
    exact hnu _ htQ
end

/-- A prime above the origin of the affine line over a finitely generated field. -/
private theorem pole_over (F : IntermediateField ℂ E)
    [Algebra.EssFiniteType ℂ F] (t : E) (ht : Transcendental F t)
    [FiniteDimensional (↥F)⟮t⟯ E] :
    ∃ O : ValuationSubring E, ∃ _ : IsDiscreteValuationRing O, ∃ _ : Algebra ℂ O,
      IsScalarTower ℂ O E ∧ Algebra.EssFiniteType ℂ O ∧
      (∀ x ∈ F, x ∈ O) ∧ t ∈ O.nonunits := by
  let R := Algebra.adjoin F ({t} : Set E)
  let e := Polynomial.algEquivOfTranscendental F t ht
  have hr : IsPrincipalIdealRing R := IsPrincipalIdealRing.of_surjective e e.surjective
  have hz : Prime (e Polynomial.X) := (MulEquiv.prime_iff e).mpr Polynomial.prime_X
  have hf : Algebra.FiniteType F R := .adjoin_of_finite (Set.finite_singleton t)
  let _ : Algebra ℂ R := Algebra.compHom R (algebraMap ℂ F)
  have : IsScalarTower ℂ F R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℂ R E := IsScalarTower.to₁₃₄ ℂ F R E
  have : Algebra.EssFiniteType ℂ R := .comp _ F _
  obtain ⟨O,hd,hA,htow,hef,hmem,hnu⟩ :=
    pole_of_integral (R := R) (E := E) (↥F)⟮t⟯ (e Polynomial.X) hz
  refine ⟨O,hd,hA,htow,hef,?_,?_⟩
  · exact fun x hx => hmem (algebraMap F R (⟨x,hx⟩ : F))
  · unfold e at hnu
    rw [Polynomial.algEquivOfTranscendental_apply_X] at hnu
    exact hnu

/-- In a two-dimensional function field, an independent pair has a divisor
on which the first coordinate varies and the second coordinate has a pole. -/
theorem pole_exists (x q : E) (fg : (⊤ : IntermediateField ℂ E).FG)
    (ht : IsTranscendenceBasis ℂ ![x,q]) :
    ∃ O : ValuationSubring E, ∃ _ : IsDiscreteValuationRing O, ∃ _ : Algebra ℂ O,
      IsScalarTower ℂ O E ∧ Algebra.EssFiniteType ℂ O ∧ Varies O x ∧ q ∉ O := by
  classical
  let F := ℂ⟮x⟯
  have hf : Algebra.EssFiniteType ℂ F :=
    IntermediateField.essFiniteType_iff.mpr ⟨{x}, by simp [F]⟩
  have hq : Transcendental F q := by
    apply IntermediateField.transcendental_adjoin_iff.mpr
    have h := ht.1.transcendental_adjoin (s := {(0 : Fin 2)}) (i := (1 : Fin 2)) (by decide)
    rw [Set.image_singleton] at h
    exact h
  have hi : Transcendental F q⁻¹ := fun h => hq (by simpa using h.inv)
  have he : (↥F)⟮q⁻¹⟯ = (↥F)⟮q⟯ := by
    apply le_antisymm
    · exact adjoin_simple_le_iff.mpr (inv_mem (mem_adjoin_simple_self _ _))
    · exact adjoin_simple_le_iff.mpr (by simpa only [inv_inv] using
        (inv_mem (mem_adjoin_simple_self (↥F) q⁻¹)))
  have hfinite : FiniteDimensional (↥F)⟮q⁻¹⟯ E := by
    rw [he]
    have h := ht.isAlgebraic_field
    rw [Matrix.range_cons_cons_empty, ← adjoin_simple_adjoin_simple] at h
    have ha : Algebra.IsAlgebraic (↥F)⟮q⟯ E := h
    have : Algebra.EssFiniteType ℂ E := fg_top_iff.mp fg
    have : Algebra.EssFiniteType F E := .of_comp ℂ _ _
    have : Algebra.EssFiniteType (↥F)⟮q⟯ E := .of_comp F _ _
    exact Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨O,hd,hA,htow,hef,hmem,hnu⟩ := pole_over F q⁻¹ hi
  have hx : x ∈ F := mem_adjoin_simple_self ℂ x
  refine ⟨O,hd,hA,htow,hef,⟨hmem _ hx, ?_⟩, (O.inv_mem_nonunits_iff.mp hnu).resolve_left hq.ne_zero⟩
  intro c
  rw [O.mem_nonunits_iff_or]
  have hn : x ≠ algebraMap ℂ E c := by
    intro h
    have ht' : Transcendental ℂ x := ht.1.transcendental 0
    exact ht' (h.symm ▸ isAlgebraic_algebraMap c)
  exact fun h => (h.resolve_left (sub_ne_zero.mpr hn))
    (hmem _ (inv_mem (sub_mem hx (F.algebraMap_mem c))))

end ES.Branch
