import ES.MixedRatio
import ES.CurveBound

/-! # A separating parameter on the residue curve -/

noncomputable section
namespace ES.Branch
open MvPolynomial IsLocalRing

variable {E : Type} [Field E] [Algebra ℂ E] {O : ValuationSubring E}
    [IsDiscreteValuationRing O] [Algebra ℂ O] [IsScalarTower ℂ O E]
    {x y : E}

private theorem const_mem (O : ValuationSubring E) [Algebra ℂ O]
    [IsScalarTower ℂ O E] (c : ℂ) : algebraMap ℂ E c ∈ O := by
  rw [IsScalarTower.algebraMap_apply ℂ O E]
  exact (algebraMap ℂ O c).property

omit [IsDiscreteValuationRing O] in
private theorem plane_mem (hx : x ∈ O) (hy : y ∈ O) (P : MvPolynomial (Fin 2) ℂ) :
    aeval ![x,y] P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact const_mem O a
  | add P Q hp hq => rw [map_add]; exact O.add_mem _ _ hp hq
  | mul_X P j hp =>
    rw [map_mul,aeval_X]
    apply O.mul_mem _ _ hp
    fin_cases j
    · exact hx
    · exact hy

omit [IsDiscreteValuationRing O] in
theorem transcendental_residue (x : O) (hx : Varies O (x:E)) :
    Transcendental ℂ (residue O x) := by
  intro h
  let M := IntermediateField.adjoin ℂ ({residue O x} : Set (ResidueField O))
  have : Algebra.IsAlgebraic ℂ M := IntermediateField.isAlgebraic_adjoin_simple h.isIntegral
  have hm : residue O x ∈ M := IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic M] at hm
  obtain ⟨c,hc⟩ := hm
  apply hx.2 c
  rw [O.mem_nonunits_iff, IsScalarTower.algebraMap_apply ℂ O E]
  apply (O.valuation_lt_one_iff (x - algebraMap ℂ O c)).mp
  rw [← residue_eq_zero_iff,map_sub,sub_eq_zero]
  exact hc.symm


private theorem relation (hdeg : Algebra.trdeg ℂ E ≤ Cardinal.mk (Fin 2))
    (hx : x ∈ O) (hy : y ∈ O) :
    ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧ O.valuation (aeval ![x,y] P) < 1 := by
  by_contra! h
  have hu (P : MvPolynomial (Fin 2) ℂ) (hn : P ≠ 0) : O.valuation (aeval ![x,y] P) = 1 :=
    le_antisymm ((O.valuation_le_one_iff _).mpr (plane_mem hx hy P)) (h P hn)
  have hi : AlgebraicIndependent ℂ ![x,y] := by
    refine algebraicIndependent_iff.mpr ?_
    intro P hp
    by_contra hn
    have := hu P hn
    simp [hp] at this
  have hb := hi.isTranscendenceBasis_of_trdeg_le_of_finite hdeg
  let A := IntermediateField.adjoin ℂ (Set.range ![x,y])
  have hm (a : A) : algebraMap A E a ∈ O := by
    change (a : E) ∈ O
    obtain ⟨P,Q,e⟩ := (IntermediateField.mem_adjoin_range_iff ℂ ![x,y] a).mp a.property
    rw [e]
    by_cases hq : Q = 0
    · simp [hq]
    rw [← O.valuation_le_one_iff,O.valuation.map_div,hu Q hq,div_one]
    exact (O.valuation_le_one_iff _).mpr (plane_mem hx hy P)
  let : Algebra A O := ((algebraMap A E).codRestrict O hm).toAlgebra
  have : IsScalarTower A O E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsAlgebraic A E := hb.isAlgebraic_field
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hi : IsIntegral O (π:E)⁻¹ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := A) (π:E)⁻¹).isIntegral.tower_top
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  apply hπ.not_isUnit
  apply IsUnit.of_mul_eq_one a
  apply Subtype.ext
  change (π:E) * algebraMap O E a = 1
  rw [ha,mul_inv_cancel₀ (show (π:E) ≠ 0 from fun h => hπ.ne_zero (Subtype.ext h))]


omit [IsDiscreteValuationRing O] in
private theorem involves_second (hx : Varies O x) (P : MvPolynomial (Fin 2) ℂ)
    (hn : P ≠ 0) (hp : O.valuation (aeval ![x,y] P) < 1) : 1 ∈ P.vars := by
  by_contra h
  let f : Unit → Fin 2 := fun _ => 0
  have hf : (P.vars : Set (Fin 2)) ⊆ Set.range f := by
    intro i hi
    fin_cases i
    · exact ⟨(),rfl⟩
    · exact (h hi).elim
  obtain ⟨Q,rfl⟩ := exists_rename_eq_of_vars_subset_range P f
    (Function.injective_of_subsingleton _) hf
  rw [aeval_rename] at hp
  let a : O := ⟨x,hx.1⟩
  let φ : MvPolynomial Unit ℂ →ₐ[ℂ] E :=
    (IsScalarTower.toAlgHom ℂ O E).comp (aeval (fun _ : Unit => a))
  have hφ : φ = aeval (![x,y] ∘ f) := by
    ext i
    simp [φ,f,a]
  rw [← hφ] at hp
  have hm := (O.valuation_lt_one_iff (aeval (fun _ : Unit => a) Q)).mpr hp
  let ψ : MvPolynomial Unit ℂ →ₐ[ℂ] (ResidueField O) :=
    (IsScalarTower.toAlgHom ℂ O (ResidueField O)).comp (aeval (fun _ : Unit => a))
  have hψ : ψ = aeval (fun _ : Unit => residue O a) := by
    ext i
    simp [ψ]
  have he : ψ Q = 0 := (residue_eq_zero_iff _).mpr hm
  rw [hψ] at he
  have hi : AlgebraicIndependent ℂ (fun _ : Unit => residue O a) :=
    algebraicIndependent_unique_type_iff.mpr (transcendental_residue a hx)
  exact hn (by rw [algebraicIndependent_iff.mp hi Q he,map_zero])


private theorem derivative_degree (P : MvPolynomial (Fin 2) ℂ) (hi : 1 ∈ P.vars) :
    pderiv 1 P ≠ 0 ∧ (pderiv 1 P).degreeOf 1 < P.degreeOf 1 := by
  constructor
  · obtain ⟨d, hd, hdi⟩ := (mem_vars_iff_mem_support 1).mp hi
    have hle : Finsupp.single 1 1 ≤ d :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hdi))
    let m := d - Finsupp.single 1 1
    have hm : m + Finsupp.single 1 1 = d := tsub_add_cancel_of_le hle
    have hn : (m 1 : ℂ) + 1 ≠ 0 := by
      rw [← Nat.cast_succ,Nat.cast_ne_zero]; exact Nat.succ_ne_zero _
    have hcoeff : (pderiv 1 P).coeff m ≠ 0 := by
      rw [coeff_pderiv,hm]
      exact mul_ne_zero (mem_support_iff.mp hd) hn
    intro he
    exact hcoeff (by simp [he])
  · rw [degreeOf_lt_iff (Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hi))]
    intro m hm
    have h := mem_support_iff.mp hm
    rw [coeff_pderiv] at h
    have hu := le_degreeOf_of_mem_support 1 (mem_support_iff.mpr (left_ne_zero_of_mul h))
    simpa using hu

theorem curvePlace (O : ValuationSubring E) [IsDiscreteValuationRing O]
    [Algebra ℂ O] [IsScalarTower ℂ O E] [Algebra.EssFiniteType ℂ O]
    (hdeg : Algebra.trdeg ℂ E ≤ Cardinal.mk (Fin 2)) : CurvePlace O := by
  refine ⟨const_mem O, bounded_deriv O, ?_⟩
  intro a ha b hb
  classical
  let S (n : ℕ) := ∃ P : MvPolynomial (Fin 2) ℂ,
    P.degreeOf 1 = n ∧ P ≠ 0 ∧ O.valuation (aeval ![a,b] P) < 1
  have hs : ∃ n, S n := by
    obtain ⟨P,hn,hp⟩ := relation hdeg ha.1 hb
    exact ⟨_,P,rfl,hn,hp⟩
  obtain ⟨P,hd,hn,hp⟩ := Nat.find_spec hs
  refine ⟨P,hp,?_⟩
  obtain ⟨hq,he⟩ := derivative_degree P (involves_second ha P hn hp)
  have hle := (O.valuation_le_one_iff _).mpr (plane_mem ha.1 hb (pderiv 1 P))
  apply hle.eq_of_not_lt
  intro ht
  exact Nat.find_min hs (he.trans_eq hd) ⟨_,rfl,hq,ht⟩

end ES.Branch
