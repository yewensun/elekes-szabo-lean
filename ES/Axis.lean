import ES.MixedResidue

/-!
## Agreement of lifts on an algebraic axis (§§5–6)

When the residue of the coordinate a is transcendental, the whole field
ℂ(a) lies in the valuation ring. Every algebraic element over this axis
is therefore integral there. The difference of two conjugates over the
axis is still algebraic, as is its inverse when nonzero. Thus the
difference cannot be a nonzero element of the maximal ideal. This avoids
the need to choose a particular separating polynomial.
-/

namespace ES.Axis
open IsLocalRing

variable {E J L : Type} [Field E] [Field J] [Field L]
    [Algebra ℂ E] [Algebra ℂ J] [Algebra ℂ L]
    [Algebra E J] [IsScalarTower ℂ E J]
    {O : ValuationSubring E} [Algebra ℂ O] [IsScalarTower ℂ O E]
    {R : ValuationSubring L} {a : E}

theorem axis_mem (ha : Branch.Varies O a) {x : E}
    (hx : x ∈ IntermediateField.adjoin ℂ {a}) : x ∈ O := by
  let u : O := ⟨a, ha.1⟩
  have h (P : Polynomial ℂ) : Polynomial.aeval a P = (Polynomial.aeval u P : E) :=
    Polynomial.aeval_algebraMap_apply E u P
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ x).mp hx
  by_cases hq : q = 0
  · simp [hq]
  have hn : O.valuation (Polynomial.aeval a q) = 1 := by
    rw [h]
    refine le_antisymm ((O.valuation_le_one_iff _).mpr (Polynomial.aeval u q).property) ?_
    by_contra! hh
    have hz := (residue_eq_zero_iff _).mpr ((O.valuation_lt_one_iff _).mpr hh)
    have hz' : Polynomial.aeval (residue O u) q = 0 := by
      exact (Polynomial.aeval_algebraMap_apply (ResidueField O) u q).trans hz
    exact hq ((transcendental_iff_injective.mp (Branch.transcendental_residue u ha))
      (hz'.trans (map_zero _).symm))
  rw [← O.valuation_le_one_iff, O.valuation.map_div, hn, div_one, O.valuation_le_one_iff, h]
  exact (Polynomial.aeval u p).property

theorem axis_lift (ha : Branch.Varies O a) (x : IntermediateField.adjoin ℂ {algebraMap E J a}) :
    ∃ o : O, algebraMap E J (o : E) = (x : J) := by
  obtain ⟨p, q, he⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (x : J)).mp x.property
  have hm := axis_mem ha ((IntermediateField.mem_adjoin_simple_iff ℂ _).mpr ⟨p,q,rfl⟩)
  refine ⟨⟨_, hm⟩, ?_⟩
  change algebraMap E J (Polynomial.aeval a p / Polynomial.aeval a q) = (x : J)
  rw [map_div₀, he, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_algebraMap_apply]

theorem axis_integral (ha : Branch.Varies O a) {d : J}
    (hd : IsAlgebraic (IntermediateField.adjoin ℂ {algebraMap E J a}) d) :
    IsIntegral O d := by
  let K := IntermediateField.adjoin ℂ {algebraMap E J a}
  choose f hf using axis_lift (J := J) ha
  have hinj : Function.Injective (algebraMap O J) :=
    (algebraMap E J).injective.comp (show Function.Injective (fun o : O => (o:E)) from Subtype.val_injective)
  have hmap (x : K) : algebraMap O J (f x) = algebraMap K J x := hf x
  let g : K →+* O := {
    toFun := f
    map_zero' := hinj (by rw [hmap, map_zero, map_zero])
    map_one' := hinj (by rw [hmap, map_one, map_one])
    map_add' := fun x y => hinj (by rw [map_add, hmap, map_add, hmap, hmap])
    map_mul' := fun x y => hinj (by rw [map_mul, hmap, map_mul, hmap, hmap])
  }
  let : Algebra K O := g.toAlgebra
  let : IsScalarTower K O J := IsScalarTower.of_algebraMap_eq fun x => (hmap x).symm
  exact hd.isIntegral.tower_top

omit [Algebra ℂ J] [Algebra ℂ L] in
private theorem subfield_agree {K : Type} [Field K] [Algebra K J] (f g : J →+* L)
    (he : ∀ x : K, f (algebraMap K J x) = g (algebraMap K J x))
    (hm : ∀ x : K, f (algebraMap K J x) ∈ R) {d : J} (hd : IsAlgebraic K d)
    (hr : f d - g d ∈ R.nonunits) : f d = g d := by
  let : Algebra K L := (f.comp (algebraMap K J)).toAlgebra
  let φ : J →ₐ[K] L := { f with commutes' := fun _ => rfl }
  let φ' : J →ₐ[K] L := { g with commutes' := fun x => (he x).symm }
  have ha : IsAlgebraic K (f d - g d) := (hd.algHom φ).sub (hd.algHom φ')
  let : Algebra K R := ((algebraMap K L).codRestrict R hm).toAlgebra
  let : IsScalarTower K R L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hi : IsIntegral R (f d - g d)⁻¹ := ha.inv.isIntegral.tower_top
  obtain ⟨x,hx⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have hm' : R.valuation (f d - g d)⁻¹ ≤ 1 := by
    rw [← hx, R.valuation_le_one_iff]
    exact x.property
  by_contra h
  have hu := (R.mem_nonunits_iff.mp hr)
  have hlt : R.valuation ((f d - g d) * (f d - g d)⁻¹) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right' hm').trans_lt hu
  rw [mul_inv_cancel₀ (sub_ne_zero.mpr h), map_one] at hlt
  exact lt_irrefl _ hlt

/-- Lifts with common residues coincide on every algebraic axis over a
shared coordinate whose residue is transcendental. -/
theorem agree (ha : Branch.Varies O a) {ψ ψ' : J →ₐ[ℂ] L}
    (hm : ∀ o : O, ψ (algebraMap E J (o:E)) ∈ R)
    (hr : ∀ d : J, IsIntegral O d → ψ d - ψ' d ∈ R.nonunits)
    (he : ψ (algebraMap E J a) = ψ' (algebraMap E J a)) (d : J)
    (hd : IsAlgebraic (IntermediateField.adjoin ℂ {algebraMap E J a}) d) :
    ψ d = ψ' d := by
  let K := IntermediateField.adjoin ℂ {algebraMap E J a}
  have eq : ψ.comp K.val = ψ'.comp K.val := by
    apply IntermediateField.algHom_ext_of_eq_adjoin ℂ rfl
    rintro x (rfl : x = algebraMap E J a)
    exact he
  apply subfield_agree ψ.toRingHom ψ'.toRingHom _ _ hd (hr d (axis_integral ha hd))
  · exact DFunLike.congr_fun eq
  · intro x
    obtain ⟨o, ho⟩ := axis_lift ha x
    change ψ (x:J) ∈ R
    rw [← ho]
    exact hm o

/-- The edge-indexed form, with α recording the shared endpoint of each edge. -/
theorem shared {I V : Type} (ha : Branch.Varies O a) (α : I → V) (x : V → L)
    (ψ : I → J →ₐ[ℂ] L) (hm : ∀ e (o : O), ψ e (algebraMap E J (o : E)) ∈ R)
    (hr : ∀ e e' (d : J), IsIntegral O d → ψ e d - ψ e' d ∈ R.nonunits)
    (he : ∀ e, ψ e (algebraMap E J a) = x (α e)) :
    ∀ e e', α e = α e' → ∀ d : J, IsAlgebraic (IntermediateField.adjoin ℂ {algebraMap E J a}) d →
      ψ e d = ψ e' d := by
  intro e e' h
  exact agree ha (hm e) (hr e e') (by rw [he, he, h])

end ES.Axis
