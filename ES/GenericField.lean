import ES.Generic

/-!
# A fixed parameter field for a generic coefficient family

Adapted from ER.NF.ParameterField to the ternary coefficient space.

The function field of the coefficient locus is independent of the chosen
ultrafilter and of the selected point. Any ultrafilter tending to infinity
along the family realizes this field inside its ultrapower. A jointly
generic point remains algebraically independent over an algebraic closure
of that same fixed field.
-/

namespace ES.Generic

open Filter MvPolynomial ER.JointlyGeneric

noncomputable section

variable {d : ℕ} {F : ℕ → Poly}

/-- The prime ideal of polynomial relations on the family. -/
abbrev parameterIdeal (d : ℕ) (F : ℕ → Poly) :=
  vanishingIdeal ℂ (Set.range (coeffs d ∘ F))

/-- The residue field at the generic point of the parameter locus. -/
abbrev genericCoefficientField (hg : Dense d F) :=
  letI : (parameterIdeal d F).IsPrime := hg.1
  (parameterIdeal d F).ResidueField

instance genericCoefficientFieldCharZero (hg : Dense d F) :
    CharZero (genericCoefficientField hg) :=
  charZero_of_injective_algebraMap (algebraMap ℂ _).injective

/-- The generic coefficient tuple in the function field. -/
def genericCoefficients (hg : Dense d F) (a : Box d) :
    genericCoefficientField hg :=
  algebraMap (MvPolynomial (Box d) ℂ) _ (X a)

/-- A fixed algebraically closed parameter field, independent of the point
index type and of the ultrafilter. -/
abbrev geometricCoefficientField (hg : Dense d F) :=
  AlgebraicClosure (genericCoefficientField hg)

def geometricCoefficients (hg : Dense d F) (a : Box d) :
    geometricCoefficientField hg :=
  algebraMap (genericCoefficientField hg) _ (genericCoefficients hg a)

private def fieldLift {R L : Type} [CommRing R] [Algebra ℂ R] [Field L] [Algebra ℂ L]
    (I : Ideal R) [I.IsPrime] (f : R →ₐ[ℂ] L) (h : ∀ x, x ∈ I ↔ f x = 0) :
    I.ResidueField →ₐ[ℂ] L :=
  Ideal.ResidueField.liftₐ I f
    (fun x hx => RingHom.mem_ker.mpr ((h x).mp hx))
    (fun x hx => isUnit_iff_ne_zero.mpr (fun hz =>
      (Ideal.mem_primeCompl_iff.mp hx) ((h x).mpr hz)))

private theorem fieldLift_apply {R L : Type} [CommRing R] [Algebra ℂ R] [Field L] [Algebra ℂ L]
    (I : Ideal R) [I.IsPrime] (f : R →ₐ[ℂ] L) (h : ∀ x, x ∈ I ↔ f x = 0) (x : R) :
    fieldLift I f h (algebraMap R I.ResidueField x) = f x :=
  Ideal.ResidueField.liftₐ_algebraMap I f _ _ x

variable {σ : Type} {U : Ultrafilter (Index σ)}

private def parameterEvaluation (d : ℕ) (F : ℕ → Poly) (U : Ultrafilter (Index σ)) :
    MvPolynomial (Box d) ℂ →ₐ[ℂ] coefficientField (coeffs d ∘ F) U :=
  aeval fun a => ⟨params (coeffs d ∘ F) U a,
    IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self a)⟩

private theorem parameterEvaluation_val (d : ℕ) (F : ℕ → Poly)
    (U : Ultrafilter (Index σ)) :
    (coefficientField (coeffs d ∘ F) U).val.comp (parameterEvaluation d F U) =
      aeval (params (coeffs d ∘ F) U) := by
  ext a
  rw [AlgHom.comp_apply, parameterEvaluation, aeval_X, aeval_X]
  rfl

theorem mem_parameterIdeal_iff (P : MvPolynomial (Box d) ℂ) :
    P ∈ parameterIdeal d F ↔ ∀ i, eval (coeffs d (F i)) P = 0 := by
  simp only [parameterIdeal, mem_vanishingIdeal_iff, Set.forall_mem_range, aeval_eq_eval,
    Function.comp_apply]

private theorem parameterEvaluation_kernel (hg : Dense d F)
    (hU : Tendsto Prod.fst (U : Filter (Index σ)) atTop) (P : MvPolynomial (Box d) ℂ) :
    P ∈ parameterIdeal d F ↔ parameterEvaluation d F U P = 0 := by
  rw [mem_parameterIdeal_iff]
  change (∀ i, eval ((coeffs d ∘ F) i) P = 0) ↔ _
  rw [← eval_params_zero_iff (c := coeffs d ∘ F) hg.2 hU P,
    ← parameterEvaluation_val, AlgHom.comp_apply]
  exact map_eq_zero_iff _ (coefficientField (coeffs d ∘ F) U).val.injective

def genericToCoefficientField (hg : Dense d F)
    (hU : Tendsto Prod.fst (U : Filter (Index σ)) atTop) :
    genericCoefficientField hg →ₐ[ℂ] coefficientField (coeffs d ∘ F) U :=
  letI : (parameterIdeal d F).IsPrime := hg.1
  fieldLift (parameterIdeal d F) (parameterEvaluation d F U) (parameterEvaluation_kernel hg hU)

/-- Evaluation of rational functions in the parameter tuple at its germs. -/
def genericEmbedding (hg : Dense d F)
    (hU : Tendsto Prod.fst (U : Filter (Index σ)) atTop) :
    genericCoefficientField hg →ₐ[ℂ] Ultra U :=
  (coefficientField (coeffs d ∘ F) U).val.comp (genericToCoefficientField hg hU)

theorem genericEmbedding_algebraMap (hg : Dense d F)
    (hU : Tendsto Prod.fst (U : Filter (Index σ)) atTop) (P : MvPolynomial (Box d) ℂ) :
    genericEmbedding hg hU (algebraMap _ (genericCoefficientField hg) P) =
      aeval (params (coeffs d ∘ F) U) P := by
  let : (parameterIdeal d F).IsPrime := hg.1
  rw [genericEmbedding, AlgHom.comp_apply, genericToCoefficientField, fieldLift_apply,
    ← AlgHom.comp_apply, parameterEvaluation_val]

@[simp] theorem genericEmbedding_coefficients (hg : Dense d F)
    (hU : Tendsto Prod.fst (U : Filter (Index σ)) atTop) (a : Box d) :
    genericEmbedding hg hU (genericCoefficients hg a) = params (coeffs d ∘ F) U a := by
  rw [genericCoefficients, genericEmbedding_algebraMap, aeval_X]

private def extendToClosure {K L : Type} [Field K] [Field L] [IsAlgClosed L]
    [Algebra ℂ K] [Algebra ℂ L] (e : K →ₐ[ℂ] L) : AlgebraicClosure K →ₐ[ℂ] L :=
  letI := e.toRingHom.toAlgebra
  letI : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq (fun x => (e.commutes x).symm)
  (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] L).restrictScalars ℂ

private theorem extendToClosure_algebraMap {K L : Type} [Field K] [Field L] [IsAlgClosed L]
    [Algebra ℂ K] [Algebra ℂ L] (e : K →ₐ[ℂ] L) (x : K) :
    extendToClosure e (algebraMap K (AlgebraicClosure K) x) = e x := by
  let := e.toRingHom.toAlgebra
  exact (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] L).commutes x

/-- Choose an extension to an algebraic closure. The choice need not be
canonical, and the restriction to the generic field is prescribed. -/
def geometricEmbedding (hg : Dense d F)
    (hU : Tendsto Prod.fst (U : Filter (Index σ)) atTop) :
    geometricCoefficientField hg →ₐ[ℂ] Ultra U :=
  extendToClosure (genericEmbedding hg hU)

@[simp] theorem geometricEmbedding_algebraMap (hg : Dense d F)
    (hU : Tendsto Prod.fst (U : Filter (Index σ)) atTop) (x : genericCoefficientField hg) :
    geometricEmbedding hg hU (algebraMap _ (geometricCoefficientField hg) x) =
      genericEmbedding hg hU x :=
  extendToClosure_algebraMap _ _

@[simp] theorem geometricEmbedding_coefficients (hg : Dense d F)
    (hU : Tendsto Prod.fst (U : Filter (Index σ)) atTop) (a : Box d) :
    geometricEmbedding hg hU (geometricCoefficients hg a) = params (coeffs d ∘ F) U a := by
  rw [geometricCoefficients, geometricEmbedding_algebraMap, genericEmbedding_coefficients]

/-- Restrict algebraic independence to the fixed field using its factorization
through the intermediate field generated by the parameter germs. -/
theorem genericIndependent (hg : Dense d F)
    (h : ER.JointlyGeneric (coeffs d ∘ F) U) :
    letI := (genericEmbedding hg h.1).toRingHom.toAlgebra
    AlgebraicIndependent (genericCoefficientField hg) (point U) := by
  let := (genericEmbedding hg h.1).toRingHom.toAlgebra
  let := (genericToCoefficientField hg h.1).toRingHom.toAlgebra
  let : IsScalarTower (genericCoefficientField hg)
      (coefficientField (coeffs d ∘ F) U) (Ultra U) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact h.algebraicIndependent.restrictScalars (genericToCoefficientField hg h.1).injective

/-- Independence is preserved under this algebraic extension of scalars. -/
theorem geometricIndependent (hg : Dense d F)
    (h : ER.JointlyGeneric (coeffs d ∘ F) U) :
    letI := (geometricEmbedding hg h.1).toRingHom.toAlgebra
    AlgebraicIndependent (geometricCoefficientField hg) (point U) := by
  let := (genericEmbedding hg h.1).toRingHom.toAlgebra
  let := (geometricEmbedding hg h.1).toRingHom.toAlgebra
  let : IsScalarTower (genericCoefficientField hg) (geometricCoefficientField hg) (Ultra U) :=
    IsScalarTower.of_algebraMap_eq (fun x => (geometricEmbedding_algebraMap hg h.1 x).symm)
  exact (genericIndependent hg h).extendScalars (geometricCoefficientField hg)

theorem exponent_injective : Function.Injective (exponent (d := d)) := by
  intro a b h
  have he := Finsupp.equivFunOnFinite.symm.injective h
  exact funext fun j => Fin.ext (congrFun he j)

/-- Fill the finite box with the supplied coefficients. -/
def assemble {K : Type} [CommRing K] (c : Box d → K) : MvPolynomial (Fin 3) K :=
  ∑ a : Box d, monomial (exponent a) (c a)

theorem map_assemble {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) (c : Box d → K) : (assemble c).map f = assemble (f ∘ c) := by
  simp only [assemble, map_sum, map_monomial, Function.comp_apply]

theorem assemble_specialize {P : Poly} (hd : P.totalDegree ≤ d) : assemble (coeffs d P) = P := by
  unfold assemble coeffs
  rw [← Finset.sum_image (f := fun m => monomial m (P.coeff m)) exponent_injective.injOn]
  calc
    _ = ∑ m ∈ P.support, monomial m (P.coeff m) := by
      symm
      apply Finset.sum_subset (in_box hd)
      intro m _ hm
      simp [notMem_support_iff.mp hm]
    _ = P := P.as_sum.symm

theorem Tests.of_map {K L : Type} [Field K] [Field L] (f : K →+* L)
    {P : MvPolynomial (Fin 3) K} (h : Tests d (P.map f)) : Tests d P := by
  have hd (Q : MvPolynomial (Fin 3) K) : (Q.map f).totalDegree = Q.totalDegree := by
    unfold totalDegree
    rw [support_map_of_injective _ f.injective]
  have hu (Q : MvPolynomial (Fin 3) K) : IsUnit (Q.map f) ↔ IsUnit Q := by
    rw [isUnit_iff_totalDegree_of_isReduced, isUnit_iff_totalDegree_of_isReduced, hd,
      coeff_map, isUnit_iff_ne_zero, map_ne_zero, isUnit_iff_ne_zero]
  refine ⟨?_, ?_, (hd P).ge.trans h.2.2.1, ?_⟩
  · rw [irreducible_iff]
    refine ⟨fun h' => h.1.not_isUnit ((hu P).mpr h'), ?_⟩
    intro A B he
    rw [← hu A, ← hu B]
    exact h.1.isUnit_or_isUnit (by rw [he, map_mul])
  · intro i he
    exact h.2.1 i (by rw [pderiv_map, he, map_zero])
  · intro he
    apply h.2.2.2
    rw [curvature_map]
    exact map_dvd _ he

def polynomial (hg : Dense d F) : MvPolynomial (Fin 3) (geometricCoefficientField hg) :=
  assemble (geometricCoefficients hg)

theorem embedding_polynomial (hg : Dense d F) (hu : Tendsto Prod.fst (U : Filter (Index σ)) atTop) :
    (polynomial hg).map (geometricEmbedding hg hu).toRingHom = model d F U := by
  rw [polynomial, map_assemble]
  have he : (geometricEmbedding hg hu).toRingHom ∘ geometricCoefficients hg =
      params (coeffs d ∘ F) U := funext (geometricEmbedding_coefficients hg hu)
  rw [he, model, family, box, Finset.sum_image exponent_injective.injOn, map_sum]
  simp only [map_monomial]
  rfl

theorem tests_polynomial (hg : Dense d F) (h : ∀ i, Tests d (F i)) :
    Tests d (polynomial hg) := by
  let u : Ultrafilter (Index Unit) :=
    Ultrafilter.of (Filter.map (fun i : ℕ => (i, fun _ => (0:ℂ))) atTop)
  have ht : Tendsto Prod.fst (u : Filter (Index Unit)) atTop := by
    apply tendsto_atTop.mpr
    intro n
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    exact eventually_map.mpr (eventually_ge_atTop n)
  apply Tests.of_map (geometricEmbedding hg ht).toRingHom
  rw [embedding_polynomial]
  exact tests_model _ h

end
end ES.Generic
