import ES.MixedField

/-!
# Mixed divisors are essentially of finite type (§6)

If x is nonconstant in the residue field and y is integral, then O
contains ℂ(x)[y]. Its normalization in E is Dedekind. The center of O on
this normalization is a nonzero prime and the corresponding localization
coincides with O.
-/
noncomputable section
namespace ES.Branch
open IntermediateField IsDedekindDomain IsLocalRing
open scoped IntermediateField.algebraAdjoinAdjoin
variable {E : Type} [Field E]

private theorem not_top (O : ValuationSubring E) [IsDiscreteValuationRing O] :
    O ≠ ⊤ := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  intro h
  have hall : ∀ z : E, z ∈ O := by rw [h]; exact fun _ => trivial
  have hinv := hall (π:E)⁻¹
  apply hπ.not_isUnit
  apply IsUnit.of_mul_eq_one (⟨_,hinv⟩ : O)
  apply Subtype.ext
  exact mul_inv_cancel₀ (show (π:E) ≠ 0 from fun h => hπ.ne_zero (Subtype.ext h))

private theorem identify_localization (S : Type) [CommRing S] [IsDedekindDomain S]
    [Algebra S E] [IsFractionRing S E] (O : ValuationSubring E)
    [IsDiscreteValuationRing O] (hmem : ∀ s : S, algebraMap S E s ∈ O) :
    ∃ v : HeightOneSpectrum S, v.valuationSubringAtPrime E = O := by
  let f := (algebraMap S E).codRestrict O hmem
  let P := Ideal.comap f (maximalIdeal O)
  have hinv (a b : S) (hb : b ∉ P) :
      algebraMap S E a / algebraMap S E b ∈ O := by
    rw [div_eq_mul_inv]
    apply O.mul_mem _ _ (hmem a)
    by_contra hn
    exact hb ((ValuationSubring.coe_mem_nonunits_iff (a := f b)).mp
      (O.mem_nonunits_iff_or.mpr (.inr hn)))
  have hP : P ≠ ⊥ := by
    intro he
    apply not_top O
    apply top_unique
    intro x _
    obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective S x
    rw [← hab]
    exact hinv a b (by rw [he,Ideal.mem_bot]; exact nonZeroDivisors.ne_zero hb)
  let v : HeightOneSpectrum S := ⟨P,inferInstance,hP⟩
  refine ⟨v, ValuationSubring.eq_of_le_of_ne_top _ ?_ (not_top O)⟩
  rintro x ⟨a,b,hb,rfl⟩
  simpa only [div_eq_mul_inv] using hinv a b hb

variable [Algebra ℂ E]
private theorem finite_on_normalization (R K : Type) [CommRing R] [Field K] [IsDedekindDomain R]
    [Algebra ℂ R] [Algebra R E] [IsScalarTower ℂ R E] [Algebra.EssFiniteType ℂ R]
    [Algebra R K] [IsFractionRing R K] [Algebra K E] [IsScalarTower R K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (O : ValuationSubring E) [IsDiscreteValuationRing O] (hm : ∀ x : R, algebraMap R E x ∈ O) :
    ∃ _ : Algebra ℂ O, IsScalarTower ℂ O E ∧ Algebra.EssFiniteType ℂ O := by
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
  have hmem (s : S) : algebraMap S E s ∈ O := by
    let _ : Algebra R O := ((algebraMap R E).codRestrict O hm).toAlgebra
    have : IsScalarTower R O E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hi : IsIntegral R (algebraMap S E s) := s.property
    have hiO : IsIntegral O (algebraMap S E s) := hi.tower_top
    obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hiO
    rw [← ha]
    exact a.property
  obtain ⟨v,hv⟩ := identify_localization S O hmem
  rw [← hv]
  let V := v.valuationSubringAtPrime E
  let _ : Algebra ℂ V := Algebra.compHom V (algebraMap ℂ S)
  have : IsScalarTower ℂ S V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ht : IsScalarTower ℂ V E := IsScalarTower.of_algebraMap_eq fun c =>
    (IsScalarTower.algebraMap_apply ℂ S E c).trans
      (IsScalarTower.algebraMap_apply S V E _)
  have hf : Algebra.EssFiniteType S V := .of_isLocalization _ v.asIdeal.primeCompl
  exact ⟨inferInstance,ht,.comp _ S _⟩

/-- The field of a coordinate with nonconstant residue is contained in O.
In particular, every nonzero polynomial in that coordinate is a unit. -/
theorem Varies.field_mem {O : ValuationSubring E} {x : E} (hx : Varies O x)
    (hk : ∀ c : ℂ, algebraMap ℂ E c ∈ O) : ∀ z ∈ ℂ⟮x⟯, z ∈ O := by
  let _ : Algebra ℂ O := ((algebraMap ℂ E).codRestrict O hk).toAlgebra
  have : IsScalarTower ℂ O E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let a : O := ⟨x,hx.1⟩
  have ht : Transcendental ℂ (residue O a) := by
    intro h
    let M := ℂ⟮residue O a⟯
    have : Algebra.IsAlgebraic ℂ M := IntermediateField.isAlgebraic_adjoin_simple h.isIntegral
    have hm : residue O a ∈ M := mem_adjoin_simple_self _ _
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic M] at hm
    obtain ⟨c,hc⟩ := hm
    apply hx.2 c
    change ↑(a - algebraMap ℂ O c) ∈ O.nonunits
    rw [ValuationSubring.coe_mem_nonunits_iff, ← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hc.symm
  have he (p : Polynomial ℂ) : Polynomial.aeval x p = (Polynomial.aeval a p : O) :=
    Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℂ O E) a p
  have hu (p : Polynomial ℂ) (hp : p ≠ 0) : Polynomial.aeval x p ∉ O.nonunits := by
    rw [he,ValuationSubring.coe_mem_nonunits_iff, ← residue_eq_zero_iff]
    intro h
    have heq : Polynomial.aeval (residue O a) p = residue O (Polynomial.aeval a p) :=
      Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℂ O (ResidueField O)) a p
    exact hp (transcendental_iff_injective.mp ht ((heq.trans h).trans (map_zero _).symm))
  intro z hz
  obtain ⟨p,q,rfl⟩ := (mem_adjoin_simple_iff ℂ _).mp hz
  by_cases hq : q = 0
  · simp [hq]
  rw [div_eq_mul_inv]
  refine O.mul_mem _ _ (by rw [he]; exact (Polynomial.aeval a p).property) ?_
  by_contra hn
  exact hu q hq (O.mem_nonunits_iff_or.mpr (.inr hn))

/-- An independent pair with the first coordinate nonconstant in the residue
field and the second coordinate integral already suffices. -/
theorem finite_of_basis (x y : E) (fg : (⊤ : IntermediateField ℂ E).FG)
    (ht : IsTranscendenceBasis ℂ ![x,y]) (O : ValuationSubring E)
    [IsDiscreteValuationRing O] (hk : ∀ c : ℂ, algebraMap ℂ E c ∈ O)
    (hx : Varies O x) (hy : y ∈ O) :
    ∃ _ : Algebra ℂ O, IsScalarTower ℂ O E ∧ Algebra.EssFiniteType ℂ O := by
  classical
  let F := ℂ⟮x⟯
  have hf : Algebra.EssFiniteType ℂ F :=
    IntermediateField.essFiniteType_iff.mpr ⟨{x}, by simp [F]⟩
  have hq : Transcendental F y := by
    apply IntermediateField.transcendental_adjoin_iff.mpr
    have h := ht.1.transcendental_adjoin (s := {(0 : Fin 2)}) (i := (1 : Fin 2)) (by decide)
    rw [Set.image_singleton] at h
    exact h
  have hfinite : FiniteDimensional (↥F)⟮y⟯ E := by
    have h := ht.isAlgebraic_field
    rw [Matrix.range_cons_cons_empty, ← adjoin_simple_adjoin_simple] at h
    have ha : Algebra.IsAlgebraic (↥F)⟮y⟯ E := h
    have : Algebra.EssFiniteType ℂ E := fg_top_iff.mp fg
    have : Algebra.EssFiniteType F E := .of_comp ℂ _ _
    have : Algebra.EssFiniteType (↥F)⟮y⟯ E := .of_comp F _ _
    exact Algebra.finite_of_essFiniteType_of_isAlgebraic
  let R := Algebra.adjoin F ({y} : Set E)
  let e := Polynomial.algEquivOfTranscendental F y hq
  have hr : IsPrincipalIdealRing R := IsPrincipalIdealRing.of_surjective e e.surjective
  have hf : Algebra.FiniteType F R := .adjoin_of_finite (Set.finite_singleton y)
  let _ : Algebra ℂ R := Algebra.compHom R (algebraMap ℂ F)
  have : IsScalarTower ℂ F R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℂ R E := IsScalarTower.to₁₃₄ ℂ F R E
  have : Algebra.EssFiniteType ℂ R := .comp _ F _
  apply finite_on_normalization R (↥F)⟮y⟯ O
  intro u
  change (u:E) ∈ O
  apply Algebra.adjoin_induction (p := fun z _ => z ∈ O) _ _ _ _ u.property
  · rintro _ (rfl : _ = y)
    exact hy
  · exact fun a => hx.field_mem hk _ a.property
  · exact fun x z _ _ => O.add_mem x z
  · exact fun x z _ _ => O.mul_mem x z

end ES.Branch

namespace ES

theorem FieldModel.placeFinite {E : Type} [Field E] [Algebra ℂ E] {p : Fin 3 → E} {F : Poly}
    (hp : FieldModel F p) (hi : Irreducible F) (ha : AllVariables F) (O : ValuationSubring E)
    [IsDiscreteValuationRing O] (hk : ∀ c : ℂ, algebraMap ℂ E c ∈ O)
    (hr : Branch.Ramified O (p 0) (p 1)) :
    ∃ _ : Algebra ℂ O, IsScalarTower ℂ O E ∧ Algebra.EssFiniteType ℂ O :=
  Branch.finite_of_basis _ _ hp.fg (hp.basis hi ha) O hk hr.1 hr.2.1.1

end ES
