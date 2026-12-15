import ES.GenericField
import ES.CurvatureCriterion

/-!
## A complex realization of the geometric generic surface

The coefficient field contains the constants and embeds in a countable-index
ultrapower of ℂ. It therefore has cardinality continuum. The classification of
uncountable algebraically closed fields realizes it as ℂ. This is an abstract
field isomorphism, with no requirement that it fix the original complex
constants. The comparison with germs uses the inverse isomorphism throughout.
-/

noncomputable section
namespace ES.Generic

open MvPolynomial Filter ER.JointlyGeneric
variable {d : ℕ} {F : ℕ → Poly}

open Cardinal in
theorem geometric_card (hg : Dense d F) : #(geometricCoefficientField hg) = #ℂ := by
  let u : Ultrafilter (Index Empty) :=
    Ultrafilter.of (Filter.map (fun i : ℕ => (i, fun _ => (0:ℂ))) atTop)
  have ht : Tendsto Prod.fst (u : Filter (Index Empty)) atTop := by
    apply tendsto_atTop.mpr
    intro n
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    exact eventually_map.mpr (eventually_ge_atTop n)
  refine le_antisymm ?_ (mk_le_of_injective (algebraMap ℂ (geometricCoefficientField hg)).injective)
  have hs : Function.Surjective (germHom u) := fun x =>
    Germ.inductionOn x fun f => ⟨f, rfl⟩
  calc
    _ ≤ #(Ultra u) := mk_le_of_injective (geometricEmbedding hg ht).injective
    _ ≤ #(Index Empty → ℂ) := mk_le_of_surjective hs
    _ = #ℂ := by
      unfold Index
      rw [← power_def, mk_prod, ← power_def, mk_empty, mk_nat, mk_complex]
      simp [continuum_power_aleph0]

open Cardinal in
def complexEquiv (hg : Dense d F) : geometricCoefficientField hg ≃+* ℂ :=
  (IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (by rw [geometric_card hg, mk_complex]; exact aleph0_lt_continuum)
    (Cardinal.eq.mp (geometric_card hg))).some

def complexPolynomial (hg : Dense d F) : Poly :=
  (polynomial hg).map (complexEquiv hg).toRingHom

private theorem inv_eq (hg : Dense d F) :
    (complexEquiv hg).symm.toRingHom.comp (complexEquiv hg).toRingHom = RingHom.id _ :=
  RingEquiv.symm_comp (complexEquiv hg)

theorem complexTests (hg : Dense d F) (ht : Tests d (polynomial hg)) :
    Tests d (complexPolynomial hg) := by
  apply Tests.of_map (complexEquiv hg).symm.toRingHom
  rw [complexPolynomial, MvPolynomial.map_map, inv_eq, MvPolynomial.map_id]
  exact ht

theorem complexSurface (hg : Dense d F) (ht : Tests d (polynomial hg)) :
    Surface d (complexPolynomial hg) := by
  obtain ⟨hir, hv, hd, hn⟩ := complexTests hg ht
  exact ⟨hir, hv, hd, fun h => hn ((groupType_iff_dvd_traceCurvature hir hv).mp h)⟩

variable {σ : Type} {U : Ultrafilter (Index σ)}

def complexEmbedding (hg : Dense d F)
    (hU : Tendsto Prod.fst (U : Filter (Index σ)) atTop) : ℂ →+* Ultra U :=
  (geometricEmbedding hg hU).toRingHom.comp (complexEquiv hg).symm.toRingHom

theorem map_complex (hg : Dense d F) (hU : Tendsto Prod.fst (U : Filter (Index σ)) atTop) :
    (complexPolynomial hg).map (complexEmbedding hg hU) = model d F U := by
  rw [complexPolynomial, complexEmbedding, MvPolynomial.map_map, RingHom.comp_assoc,
    inv_eq, RingHom.comp_id, embedding_polynomial]

private theorem independent_comp {K L : Type} [Field K] [Field L]
    (f : K →+* L) (g : ℂ →+* K) {p : σ → L}
    (hi : letI := f.toAlgebra; AlgebraicIndependent K p) :
    letI := (f.comp g).toAlgebra
    AlgebraicIndependent ℂ p := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (f.comp g).toAlgebra
  let : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hi.restrictScalars g.injective

theorem complexIndependent (hg : Dense d F)
    (hU : ER.JointlyGeneric (coeffs d ∘ F) U) :
    letI := (complexEmbedding hg hU.1).toAlgebra
    AlgebraicIndependent ℂ (point U) := by
  exact independent_comp (geometricEmbedding hg hU.1).toRingHom
    (complexEquiv hg).symm.toRingHom (geometricIndependent hg hU)

/-- Compare the chosen complex realization with the original sequence after
a fixed permutation of axes and evaluation on moving triples. -/
theorem eval_complex_rename (hg : Dense d F)
    (hU : Tendsto Prod.fst (U : Filter (Index σ)) atTop)
    (hd : ∀ i, (F i).totalDegree ≤ d) (e : Equiv.Perm (Fin 3))
    (x : Fin 3 → Index σ → ℂ) :
    eval₂ (complexEmbedding hg hU) (germHom U ∘ x) (rename e (complexPolynomial hg)) =
      germHom U (fun t => eval (fun j => x j t) (rename e (F t.1))) := by
  rw [← eval_map, map_rename, map_complex, model, ← map_rename, ← map_eval]
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun t => ?_
  change specialize t (eval x (rename e (family σ d F))) = _
  rw [map_eval, map_rename, family_specialize hd]
  rfl

end ES.Generic
