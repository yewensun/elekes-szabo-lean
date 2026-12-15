import ER.DescendGT
import ER.SeriesPlace

/-!
# Section 6. Dimension comparison and specialization of function fields

The arguments about lifting a transcendence basis through a place are adapted
from the companion formalization, ER/Deformation.lean and ER/GenericBoundary.lean.
The extension to the parameter field below only uses the original function
field, not a finite extension introduced to label the components.
-/
noncomputable section

namespace ES.Deform
open IntermediateField MvPolynomial UniformBombieriLang.BirationalTypes

variable {k K S : Type} [Field k] [Field K] [Field S]

section Place
variable [Algebra k K]
theorem trdeg_independent_adjoin {ι : Type} {x : ι → K} (hx : AlgebraicIndependent k x) :
    Algebra.trdeg k (adjoin k (Set.range x)) = Cardinal.mk ι := by
  let A := adjoin k (Set.range x)
  let y : ι → A := fun i => ⟨x i, subset_adjoin _ _ (Set.mem_range_self i)⟩
  have hy : AlgebraicIndependent k y := AlgebraicIndependent.of_comp A.val hx
  have hg : adjoin k (Set.range y) = ⊤ := by
    apply lift_injective A
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    rfl
  have hb : IsTranscendenceBasis k y := by
    apply isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
    refine ⟨hy, ⟨fun a => isAlgebraic_adjoin_iff.mp ?_⟩⟩
    rw [hg]
    exact isAlgebraic_algebraMap (⟨a,mem_top⟩ : (⊤ : IntermediateField k A))
  exact hb.cardinalMk_eq_trdeg.symm

theorem field_trdeg_add (k A M : Type) [Field k] [Field A] [Field M]
    [Algebra k A] [Algebra A M] [Algebra k M] [IsScalarTower k A M] :
    Algebra.trdeg k A + Algebra.trdeg A M = Algebra.trdeg k M :=
  trdeg_add_eq k A

theorem trdeg_adjoin_one {t : K} (ht : Transcendental k t) :
    Algebra.trdeg k (adjoin k ({t} : Set K)) = 1 := by
  have h := trdeg_independent_adjoin (algebraicIndependent_iff_transcendental.mpr ht)
  rw [show ![t] = (fun _ : Fin 1 => t) by funext i; fin_cases i; rfl,
    Set.range_const] at h
  simpa using h

/-- A pole of the inverse parameter precludes algebraicity over any
field of constants contained in the valuation ring. -/
theorem transcendental_of_pole {t : K} {O : ValuationSubring K}
    (hconst : ∀ c : k, algebraMap k K c ∈ O) (hn : t⁻¹ ∉ O) :
    Transcendental k t := by
  let : Algebra k O := ((algebraMap k K).codRestrict O hconst).toAlgebra
  have : IsScalarTower k O K := .of_algebraMap_eq (fun _ => rfl)
  intro ha
  have hi : IsIntegral O t⁻¹ := ha.inv.isIntegral.tower_top
  obtain ⟨a, he⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact hn (he ▸ a.property)

section Reduction
variable [Algebra k S] {O : ValuationSubring K}

/-- Lift independent residue coordinates. Every nonzero polynomial in
the lifts is a unit, so their entire field of fractions is in the ring. -/
theorem independent_of_reduction {ι : Type} {x : ι → K} {y : ι → S}
    (φ : O →+* S) (hloc : IsLocalHom φ)
    (hconst : ∀ c : k, ∃ h, φ ⟨algebraMap k K c,h⟩ = algebraMap k S c)
    (hx : ∀ i, ∃ h, φ ⟨x i,h⟩ = y i) (hy : AlgebraicIndependent k y) :
    AlgebraicIndependent k x ∧ ∀ a : adjoin k (Set.range x), (a : K) ∈ O := by
  choose hm hc using hconst
  choose hu he using hx
  let : Algebra k O := ((algebraMap k K).codRestrict O hm).toAlgebra
  let f : O →ₐ[k] S := { φ with commutes' := hc }
  let j : O →ₐ[k] K := { O.subtype with commutes' := fun _ => rfl }
  let u : ι → O := fun i => ⟨x i,hu i⟩
  have hr (P : MvPolynomial ι k) (hp : P ≠ 0) :
      O.valuation (aeval x P) = 1 := by
    have hn : φ (aeval u P) ≠ 0 := by
      change f (aeval u P) ≠ 0
      rw [comp_aeval_apply, show (fun i => f (u i)) = y from funext he]
      exact fun h => hp (algebraicIndependent_iff.mp hy P h)
    have hunit := isUnit_of_map_unit φ _ (isUnit_iff_ne_zero.mpr hn)
    have hij : j (aeval u P) = aeval x P := comp_aeval_apply u j P
    rw [← hij]
    exact (O.valuation_eq_one_iff _).mp hunit
  constructor
  · apply algebraicIndependent_iff.mpr
    intro P hP
    by_contra hn
    have hv := hr P hn
    rw [hP, map_zero] at hv
    exact zero_ne_one hv
  · intro a
    obtain ⟨P,Q,hq⟩ := (mem_adjoin_range_iff k x a).mp a.property
    rw [hq]
    by_cases hP : P = 0
    · rw [hP,map_zero,zero_div]
      exact O.zero_mem
    by_cases hQ : Q = 0
    · rw [hQ,map_zero,div_zero]
      exact O.zero_mem
    rw [← O.valuation_le_one_iff, O.valuation.map_div, hr P hP, hr Q hQ, div_one]

/-- The parameter contributes one further transcendence degree beyond
those in the residue field. -/
theorem place_trdeg_lower {t : K} (φ : O →+* S)
    (hsurj : Function.Surjective φ) (hloc : IsLocalHom φ)
    (hconst : ∀ c : k, ∃ h, φ ⟨algebraMap k K c,h⟩ = algebraMap k S c)
    (hnonunit : t⁻¹ ∉ O) :
    Algebra.trdeg k S + 1 ≤ Algebra.trdeg k K := by
  obtain ⟨ι,y,hy⟩ := exists_isTranscendenceBasis' k S
  choose u hu using fun i => hsurj (y i)
  let x : ι → K := fun i => u i
  have hx (i) : ∃ h, φ ⟨x i,h⟩ = y i := ⟨(u i).property,hu i⟩
  obtain ⟨hi, hm⟩ := independent_of_reduction φ hloc hconst hx hy.1
  let A := adjoin k (Set.range x)
  have ht : Transcendental A t := transcendental_of_pole hm hnonunit
  have hle : 1 ≤ Algebra.trdeg A K := by
    simpa using (algebraicIndependent_iff_transcendental.mpr ht).cardinalMk_le_trdeg
  have ha : Algebra.trdeg k A = Algebra.trdeg k S :=
    (trdeg_independent_adjoin hi).trans hy.cardinalMk_eq_trdeg
  rw [← field_trdeg_add k A K, ha]
  exact add_le_add le_rfl hle

end Reduction
private theorem trdeg_adjoin_le_one (k : Type) [Field k] [Algebra k K] (t : K) :
    Algebra.trdeg k (adjoin k ({t} : Set K)) ≤ 1 := by
  by_cases h : IsAlgebraic k t
  · have ha := isAlgebraic_adjoin_simple h.isIntegral
    rw [trdeg_eq_zero]
    exact zero_le_one
  exact (trdeg_adjoin_one h).le

theorem independent_of_adjoin_dim {ι : Type} [Finite ι] {x : ι → K}
    (hd : Cardinal.mk ι ≤ Algebra.trdeg k (adjoin k (Set.range x))) :
    AlgebraicIndependent k x := by
  let A := adjoin k (Set.range x)
  let u : ι → A := fun i => ⟨x i, subset_adjoin _ _ (Set.mem_range_self i)⟩
  have hg : adjoin k (Set.range u) = ⊤ := by
    apply lift_injective A
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    rfl
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range u)) A := by
    constructor
    intro a
    apply isAlgebraic_adjoin_iff.mp
    rw [hg]
    exact isAlgebraic_algebraMap (⟨a,mem_top⟩ : (⊤ : IntermediateField k A))
  have hi := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k u hd
  exact hi.1.map (f := A.val) A.val.injective.injOn

/-- Recovering a full independent list and its extra independent
parameter from a new list and the same parameter forces independence of
the new list. No regularity at parameter zero is required. -/
theorem independent_of_parameter {ι : Type} [Finite ι] {x y : ι → K} {t : K}
    (hy : AlgebraicIndependent k y) (ht : Transcendental (adjoin k (Set.range y)) t)
    (hinv : ∀ i, y i ∈ adjoin k (Set.range x ∪ {t})) :
    AlgebraicIndependent k x := by
  let A := adjoin k (Set.range x)
  let B := adjoin k (Set.range y)
  let U := adjoin A ({t} : Set K)
  let V := adjoin B ({t} : Set K)
  have hle : V.restrictScalars k ≤ U.restrictScalars k := by
    unfold V U A B
    rw [adjoin_adjoin_left, adjoin_adjoin_left]
    apply adjoin_le_iff.mpr
    rintro _ (⟨i,rfl⟩|h)
    · exact hinv i
    exact subset_adjoin k _ (.inr h)
  have hm : Algebra.trdeg k V ≤ Algebra.trdeg k U :=
    trdeg_le_of_injective (inclusion hle) (inclusion hle).injective
  rw [← field_trdeg_add k B V, ← field_trdeg_add k A U,
    trdeg_independent_adjoin hy, trdeg_adjoin_one ht] at hm
  apply independent_of_adjoin_dim
  exact Cardinal.add_one_le_add_one_iff.mp
    (hm.trans (add_le_add le_rfl (trdeg_adjoin_le_one A t)))

/-- Recover the normalized variables from a possibly meromorphic
coordinate transformation over the parameter field. -/
theorem independent_of_reduction_parameter [Algebra k S] {O : ValuationSubring K}
    {ι : Type} [Finite ι] {x y : ι → K} {w : ι → S} {t : K}
    (φ : O →+* S) (hloc : IsLocalHom φ)
    (hconst : ∀ c : k, ∃ h, φ ⟨algebraMap k K c,h⟩ = algebraMap k S c)
    (hy : ∀ i, ∃ h, φ ⟨y i,h⟩ = w i) (hw : AlgebraicIndependent k w)
    (hnonunit : t⁻¹ ∉ O) (hinv : ∀ i, y i ∈ adjoin k (Set.range x ∪ {t})) :
    AlgebraicIndependent k x := by
  obtain ⟨hi, hm⟩ := independent_of_reduction φ hloc hconst hy hw
  exact independent_of_parameter hi (transcendental_of_pole hm hnonunit) hinv


end Place
