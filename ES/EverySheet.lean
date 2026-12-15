import ES.SheetTransfer

/-!
# Independence of the choice of sheet and geometric generic components (§§5–6)

The kernel of the coordinate evaluation fixes the function field with its
three distinguished generators. Its algebraic closures are isomorphic by an
isomorphism preserving those generators. Consequently the axis conditions
and the marked general type conclusion apply for any choice of sheet.
-/

noncomputable section
namespace ES

namespace Sheet

open IntermediateField MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin

variable {F : Poly} (m n : Sheet F)

/-- The coordinate ring map obtained by evaluation at the second generic
point extends to the fraction field of the first. -/
theorem function_field_embedding :
    ∃ j : adjoin ℂ (Set.range m.p) →ₐ[ℂ] n.J,
      ∀ i, j ⟨m.p i, subset_adjoin _ _ (Set.mem_range_self i)⟩ = n.p i := by
  let A := Algebra.adjoin ℂ (Set.range m.p)
  let f : Poly →ₐ[ℂ] A :=
    (aeval m.p).codRestrict A (fun P => by
      rw [show A = _ from Algebra.adjoin_range_eq_range_aeval ℂ m.p]
      exact ⟨P,rfl⟩)
  have hf : Function.Surjective f := by
    intro a
    have ha' := (Algebra.adjoin_range_eq_range_aeval ℂ m.p).le a.property
    obtain ⟨P,hP⟩ := ha'
    exact ⟨P,Subtype.ext hP⟩
  have hk : RingHom.ker f.toRingHom ≤ RingHom.ker (aeval n.p : Poly →ₐ[ℂ] n.J).toRingHom := by
    intro P hp
    exact ((m.ker P).trans (n.ker P).symm).mp
      (congrArg Subtype.val (show f P = 0 from hp))
  let g := AlgHom.liftOfSurjective f hf (aeval n.p) hk
  have hg (P : Poly) : g (f P) = aeval n.p P :=
    AlgHom.liftOfSurjective_apply _ _ _ _ _
  have hinj : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a he
    obtain ⟨P,rfl⟩ := hf a
    exact Subtype.ext (((n.ker P).trans (m.ker P).symm).mp ((hg P).symm.trans he))
  refine ⟨IsFractionRing.liftAlgHom hinj, fun i => ?_⟩
  have hv : (⟨m.p i, subset_adjoin _ _ (Set.mem_range_self i)⟩ : adjoin ℂ (Set.range m.p)) =
      algebraMap A (adjoin ℂ (Set.range m.p)) (f (X i)) := Subtype.ext (aeval_X m.p i).symm
  rw [hv,IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
  exact (hg _).trans (aeval_X n.p i)

/-- Isomorphism of the two algebraic closures respecting the distinguished
coordinates. There is no requirement to choose a canonical isomorphism. -/
theorem equiv_exists : ∃ e : m.J ≃ₐ[ℂ] n.J, ∀ i, e (m.p i) = n.p i := by
  obtain ⟨j,hj⟩ := function_field_embedding m n
  let K := adjoin ℂ (Set.range m.p)
  let : Algebra K n.J := j.toAlgebra
  have : IsScalarTower ℂ K n.J := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  have : Algebra.IsAlgebraic K m.J := m.algGen
  let e : m.J →ₐ[K] n.J := IsAlgClosed.lift
  let f := e.restrictScalars ℂ
  have he (i) : f (m.p i) = n.p i :=
    (e.commutes (⟨m.p i, subset_adjoin _ _ (Set.mem_range_self i)⟩ : K)).trans (hj i)
  have hs : Function.Surjective f := by
    intro z
    have h : IsAlgebraic (adjoin ℂ (f '' Set.range m.p)) z := by
      rw [← Set.range_comp, show f ∘ m.p = n.p from funext he]
      exact n.algGen.isAlgebraic z
    exact Inertia.alg_in_range f h
  exact ⟨AlgEquiv.ofBijective f ⟨f.injective,hs⟩,he⟩

variable {Ω : Type} [Field Ω] [Algebra ℂ Ω] {L : ℕ} {v : Vertex L → Ω} {z : Cuts.Edge L → Ω}

/-- Both axis agreement conditions survive a change of sheet. -/
theorem change_sheet (h : m.Matches v z) : n.Matches v z := by
  obtain ⟨e,he⟩ := equiv_exists n m
  obtain ⟨ψ,hx,hy,hz,ha,hb⟩ := h
  have axis (i : Fin 3) (t : n.J) (ht : IsAlgebraic (adjoin ℂ {n.p i}) t) :
      IsAlgebraic (adjoin ℂ {m.p i}) (e t) := by
    have h' := (Inertia.map_algebraic e.toAlgHom _ _).mpr ht
    rw [Set.image_singleton, AlgEquiv.coe_toAlgHom, he] at h'
    exact h'
  refine ⟨fun d => (ψ d).comp e.toAlgHom, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    exact (congrArg (ψ d) (he 0)).trans (hx d)
  · intro d
    exact (congrArg (ψ d) (he 1)).trans (hy d)
  · intro d
    exact (congrArg (ψ d) (he 2)).trans (hz d)
  · exact fun a b h t ht => ha a b h (e t) (axis 0 t ht)
  · exact fun a b h t ht => hb a b h (e t) (axis 1 t ht)

theorem matches_iff : m.Matches v z ↔ n.Matches v z :=
  ⟨change_sheet m n, change_sheet n m⟩

theorem transfers_iff : m.Transfers L ↔ n.Transfers L := by
  unfold Transfers
  simp_rw [matches_iff m n]

end Sheet

/-- General type holds uniformly for every sheet and every chain length. -/
theorem every_sheet_transfer (spec : ER.SpecialGT) (desc : ER.DescendGT)
    {F : Poly} (hi : Irreducible F) (ha : AllVariables F) (hm : Mixed F)
    (m : Sheet F) (L : ℕ) : m.Transfers L := by
  obtain ⟨E,_,_,p,hp,O,_,hk,hr⟩ := hm
  obtain ⟨_,_,k,_,_,_,⟨c⟩⟩ := hp.place hi ha O hk hr
  exact (Sheet.transfers_iff _ m).mp (hp.transfers hi ha hr c spec desc L)

open IntermediateField UniformBombieriLang.BirationalTypes

/-- Extend the field of the four marked endpoints arbitrarily. Any geometric
generic component, given by an embedding and the compositum condition, has
general type over the enlarged field of constants. -/
theorem every_sheet_components (spec : ER.SpecialGT) (desc : ER.DescendGT) (res : ER.RestrictGT)
    {F : Poly} (hi : Irreducible F) (ha : AllVariables F) (hm : Mixed F)
    (m : Sheet F) {L : ℕ} {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    {v : Vertex L → Ω} {z : Cuts.Edge L → Ω}
    (hv : AlgebraicIndependent ℂ v) (hmatch : m.Matches v z)
    {k M : Type} [Field k] [Field M]
    [Algebra (Deform.boundaryField ℂ (Raw.inside v z)) k]
    [Algebra (Deform.boundaryField ℂ (Raw.inside v z)) M]
    [Algebra k M] [IsScalarTower (Deform.boundaryField ℂ (Raw.inside v z)) k M]
    (j : Raw.Generated v z →ₐ[Deform.boundaryField ℂ (Raw.inside v z)] M)
    (hg : adjoin k (Set.range j) = ⊤) : GeneralType k M := by
  have : CharZero Ω := Algebra.charZero_of_charZero ℂ Ω
  have : CharZero (Deform.boundaryField ℂ (Raw.inside v z)) := by
    unfold Deform.boundaryField
    infer_instance
  exact Deform.all_components res (every_sheet_transfer spec desc hi ha hm m L Ω v z hv hmatch) j hg

end ES
