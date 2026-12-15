import ES.ValuedLiftConjugate

/-!
## Simultaneous extension with a prescribed common residue

Fix a valuation ring of the algebraic closure of the Laurent series field
dominating its power series ring. Extend each embedding to the algebraic
closure separately, then conjugate the extensions on the source to agree
on the residue of every integral element.
-/

namespace ES.ValuedLift
open IsLocalRing
noncomputable section

variable {I E L : Type} [Field E] [Field L] [Algebra ℂ E] [Algebra ℂ L]
    (O : ValuationSubring E) (R : ValuationSubring L)

private theorem extend [IsAlgClosed L] (j : E →ₐ[ℂ] L) :
    ∃ φ : AlgebraicClosure E →ₐ[ℂ] L, ∀ a : E, φ (algebraMap E _ a) = j a := by
  let : Algebra E L := j.toAlgebra
  let : IsScalarTower ℂ E L := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  let φ : AlgebraicClosure E →ₐ[E] L := IsAlgClosed.lift
  exact ⟨φ.restrictScalars ℂ,φ.commutes⟩

private theorem integral_mem (φ : AlgebraicClosure E →ₐ[ℂ] L)
    (hm : ∀ a : O, φ (algebraMap E _ a) ∈ R)
    (d : AlgebraicClosure E) (hd : IsIntegral O d) : φ d ∈ R := by
  let b := φ.toRingHom.comp (algebraMap O (AlgebraicClosure E))
  let f : O →+* R := b.codRestrict R.toSubring (fun a => hm a)
  have he : (algebraMap R L).comp f = φ.toRingHom.comp (algebraMap O _) := rfl
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hd.map_of_comp_eq f φ.toRingHom he)
  exact hy ▸ y.property

omit [Algebra ℂ L] in
private theorem same_residue {x y : R} :
    (x : L) - (y : L) ∈ R.nonunits ↔ residue R x = residue R y := by
  change ((x - y : R) : L) ∈ R.nonunits ↔ _
  rw [ValuationSubring.coe_mem_nonunits_iff, ← residue_eq_zero_iff, map_sub, sub_eq_zero]

private theorem common [IsAlgClosed L] [CharZero (ResidueField R)]
    (j : I → E →ₐ[ℂ] L)
    (hm : ∀ i (a : O), j i a ∈ R)
    (he : ∀ i i' (a : O), j i a - j i' a ∈ R.nonunits) :
    ∃ ψ : I → AlgebraicClosure E →ₐ[ℂ] L,
      (∀ i a, ψ i (algebraMap E _ a) = j i a) ∧
      (∀ i i' d, IsIntegral O d → ψ i d - ψ i' d ∈ R.nonunits) ∧
      (∀ i d, IsIntegral O d → ψ i d ∈ R) := by
  classical
  let : CharZero E := Algebra.charZero_of_charZero ℂ E
  choose φ hφ using fun i => extend (j i)
  have hm' (i : I) (a : O) : φ i (algebraMap E _ a) ∈ R := by rw [hφ]; exact hm i a
  let u (i : I) : B O →+* R :=
    ((φ i).toRingHom.comp (B O).val.toRingHom).codRestrict R.toSubring
      (fun x => integral_mem O R (φ i) (hm' i) x x.property)
  let f (i : I) := (residue R).comp (u i)
  have hf (i i' : I) : (f i).comp (algebraMap O (B O)) = (f i').comp (algebraMap O (B O)) := by
    apply RingHom.ext
    intro a
    apply (same_residue R (x := u i (algebraMap O (B O) a))
      (y := u i' (algebraMap O (B O) a))).mp
    change φ i (algebraMap E _ (a : E)) - φ i' (algebraMap E _ (a : E)) ∈ R.nonunits
    rw [hφ,hφ]
    exact he i i' a
  rcases isEmpty_or_nonempty I with hI | hI
  · exact ⟨φ,hφ,fun i => isEmptyElim i,fun i => isEmptyElim i⟩
  obtain ⟨i₀⟩ := hI
  choose σ hσ using fun i => conjugate O (f i) (f i₀) (hf i i₀)
  let ψ (i : I) := (φ i).comp ((σ i).toAlgHom.restrictScalars ℂ)
  have hψ (i : I) (a : E) : ψ i (algebraMap E _ a) = j i a := by
    change φ i (σ i (algebraMap E _ a)) = j i a
    rw [(σ i).commutes,hφ]
  refine ⟨ψ,hψ,?_,fun i => integral_mem O R _ (fun a => by rw [hψ]; exact hm i a)⟩
  intro i i' d hd
  let x : B O := ⟨d,hd⟩
  apply (same_residue R (x := u i (move O (σ i) x)) (y := u i' (move O (σ i') x))).mpr
  exact (hσ i x).trans (hσ i' x).symm

variable {k S : Type} [Field k] [Field S] [Algebra ℂ S] [Algebra k S]

/-- All edge embeddings can be extended into the same valued field so that
their reductions coincide on the entire integral closure. -/
theorem lift (j : I → E →ₐ[ℂ] LaurentSeries S) (α : O →+* k)
    (hj : ∀ i (a : O), ∃ p : PowerSeries S, j i (a : E) = (p : LaurentSeries S) ∧
      PowerSeries.constantCoeff p = algebraMap k S (α a)) :
    ∃ (V : ValuationSubring (AlgebraicClosure (LaurentSeries S)))
      (ψ : I → AlgebraicClosure E →ₐ[ℂ] AlgebraicClosure (LaurentSeries S)),
      (∀ e a, ψ e (algebraMap E _ a) = algebraMap (LaurentSeries S) _ (j e a)) ∧
      (∀ e e' d, IsIntegral O d → ψ e d - ψ e' d ∈ V.nonunits) ∧
      (∀ e d, IsIntegral O d → ψ e d ∈ V) ∧
      (∀ p : PowerSeries S, algebraMap (LaurentSeries S) _ (p : LaurentSeries S) ∈ V) := by
  let A := AlgebraicClosure (LaurentSeries S)
  let m : PowerSeries S →+* A :=
    (algebraMap (LaurentSeries S) A).comp (HahnSeries.ofPowerSeries ℤ S)
  obtain ⟨V, hm, hl⟩ := IsLocalRing.exists_factor_valuationRing m
  let t := m.codRestrict V.toSubring hm
  let r : S →+* ResidueField V := (residue V).comp (t.comp PowerSeries.C)
  let : CharZero S := Algebra.charZero_of_charZero ℂ S
  let : CharZero (ResidueField V) :=
    ⟨fun a b h => Nat.cast_injective (R := S) (r.injective (by simpa using h))⟩
  let l : LaurentSeries S →ₐ[ℂ] A :=
    { algebraMap (LaurentSeries S) A with commutes' := fun _ => rfl }
  let j' := fun i => l.comp (j i)
  have hm' (i : I) (a : O) : j' i a ∈ V := by
    obtain ⟨p,hp,_⟩ := hj i a
    change l (j i a) ∈ V
    rw [hp]
    exact hm p
  have he (i i' : I) (a : O) : j' i a - j' i' a ∈ V.nonunits := by
    obtain ⟨p,hp,hc⟩ := hj i a
    obtain ⟨q,hq,hd⟩ := hj i' a
    change l (j i a) - l (j i' a) ∈ V.nonunits
    rw [hp,hq]
    change m p - m q ∈ V.nonunits
    rw [← map_sub]
    change ((t (p - q) : V) : A) ∈ V.nonunits
    rw [ValuationSubring.coe_mem_nonunits_iff, mem_maximalIdeal]
    intro hu
    have hunit := hl.map_nonunit (p-q) hu
    rw [PowerSeries.isUnit_iff_constantCoeff,map_sub,hc,hd,sub_self] at hunit
    exact not_isUnit_zero hunit
  obtain ⟨ψ,hψ,hr,hi⟩ := common O V j' hm' he
  exact ⟨V,ψ,hψ,hr,hi,hm⟩

end
end ES.ValuedLift
