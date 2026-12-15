import ES.PlaceChart
import ES.PlaceFinite

/-! # Local data for specialization from mixed ramification (§6) -/

noncomputable section
namespace ES

open IsLocalRing

theorem FieldModel.place {E : Type} [Field E] [Algebra ℂ E] {F : Poly} {p : Fin 3 → E}
    (hp : FieldModel F p) (hi : Irreducible F) (ha : AllVariables F)
    (O : ValuationSubring E) [IsDiscreteValuationRing O] (hk : ∀ c : ℂ, algebraMap ℂ E c ∈ O)
    (hr : Branch.Ramified O (p 0) (p 1)) :
    ∃ (_ : Algebra ℂ O) (_ : IsScalarTower ℂ O E)
      (k : Type) (_ : Field k) (_ : Algebra ℂ k) (_ : IsAlgClosed k),
      Nonempty (Branch.Coordinates O k p) := by
  obtain ⟨alg,tower,fin⟩ := hp.placeFinite hi ha O hk hr
  let k := AlgebraicClosure (ResidueField O)
  let σ := (IsScalarTower.toAlgHom ℂ (ResidueField O) k).comp
    (IsScalarTower.toAlgHom ℂ O (ResidueField O))
  have hl : IsLocalHom σ := by
    constructor
    intro x hx
    apply isUnit_of_map_unit (residue O)
    apply isUnit_iff_ne_zero.mpr
    intro h
    apply hx.ne_zero
    change algebraMap (ResidueField O) k (residue O x) = 0
    rw [h,map_zero]
  exact ⟨alg,tower,k,inferInstance,inferInstance,inferInstance,
    Branch.coordinates (hp.trdeg_le hi.ne_zero) (hp.basis hi ha)
      (Branch.curvePlace O (hp.trdeg_le hi.ne_zero)) hr σ hl⟩

/-- At a mixed place, use one residue coordinate and a uniformizer to
obtain the chart data, even when the third coordinate has a pole. -/
theorem Mixed.place {F : Poly} (hm : Mixed F) (hi : Irreducible F) (ha : AllVariables F) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℂ E) (p : Fin 3 → E)
      (O : ValuationSubring E) (_ : IsDiscreteValuationRing O)
      (_ : Algebra ℂ O) (_ : IsScalarTower ℂ O E)
      (k : Type) (_ : Field k) (_ : Algebra ℂ k) (_ : IsAlgClosed k),
      FieldModel F p ∧ Nonempty (Branch.Coordinates O k p) := by
  obtain ⟨E,_,_,p,hp,O,_,hk,hr⟩ := hm
  obtain ⟨alg,tower,k,field,alg',closed,hc⟩ := hp.place hi ha O hk hr
  exact ⟨E,inferInstance,inferInstance,p,O,inferInstance,alg,tower,k,field,alg',closed,hp,hc⟩

end ES
