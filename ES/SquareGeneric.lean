import ES.SquareModel

/-!
# Generic general type for square differences

The image in all vertex coordinates is affine space. A generic projected
point therefore gives independent vertex coordinates. After adjoining
the four boundary entries, the remaining coordinates are still independent.
Complex multiplication by i reverses alternate edges in the function field,
leaving all the arithmetic coordinates of the model unchanged.
-/

noncomputable section
namespace ES.Square
open MvPolynomial IntermediateField
open ES.Cuts (left right Edge boundary)
open UniformBombieriLang.BirationalTypes

variable {L : ℕ}

theorem signed_generalType {k K : Type} [Field k] [Field K] [CharZero k] [Algebra k K]
    (i : k) (hs : i ^ 2 = -1) (u : Vertex L → K) (w : Edge L → K)
    (hb : ∀ x ∈ boundary, ∃ c : k, u x = algebraMap k K c)
    (hi : Set.InjOn u ↑(boundary (L := L)))
    (ha : AlgebraicIndependent k (Power.coords u))
    (hw : ∀ e, w e ^ 2 =
      if e.1.val % 2 = 0 then u (left e) - u (right e) else u (right e) - u (left e))
    (hg : adjoin k (Set.range u ∪ Set.range w) = ⊤) :
    GeneralType k K := by
  let a (e : Edge L) : k := if e.1.val % 2 = 0 then 1 else i
  let z (e : Edge L) : K := algebraMap k K (a e) * w e
  have hn : i ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0)] at hs
    exact neg_ne_zero.mpr one_ne_zero hs.symm
  apply Power.generalType u z (fun _ => 2) hb hi ha (fun _ => le_rfl)
  · intro e
    unfold z
    rw [mul_pow, ← map_pow,hw]
    by_cases he : e.1.val % 2 = 0
    · simp [a,he]
    · simp [a,he,hs]
  · apply top_unique
    rw [← hg]
    apply adjoin_le_iff.mpr
    let A := adjoin k (Set.range u ∪ Set.range z)
    rintro _ (⟨x,rfl⟩ | ⟨e,rfl⟩)
    · exact subset_adjoin _ _ (.inl ⟨x,rfl⟩)
    · have hz : z e ∈ A := subset_adjoin _ _ (.inr ⟨e,rfl⟩)
      have hz' := A.div_mem hz (A.algebraMap_mem (a e))
      have he : a e ≠ 0 := by unfold a; split <;> simp [hn]
      unfold z at hz'
      rwa [mul_div_cancel_left₀ _ ((map_ne_zero _).mpr he)] at hz'

theorem endVertex_mem (L : ℕ) (i : Pins) : endVertex L i ∈ boundary := by
  unfold endVertex
  split <;> simp [ES.Cuts.boundary]

theorem endVertex_exists {x : Vertex L} (hx : x ∈ boundary) : ∃ i, endVertex L i = x := by
  obtain ⟨j,b⟩ := x
  simp [ES.Cuts.boundary] at hx
  rcases hx with rfl | rfl
  · exact ⟨(false,b),rfl⟩
  · exact ⟨(true,b),rfl⟩

variable {E : Type} [Field E] [Algebra ℂ E]

omit [Algebra ℂ E] in
theorem boundary_range (s : Empty ⊕ Pins → E) (x : Fin (width L) → E)
    (h : equations (Sum.elim s x)) :
    Set.range s = (x ∘ vslot) '' ↑(boundary (L := L)) := by
  have he (i : Pins) : s (.inr i) = x (vslot (endVertex L i)) := h.1 i
  apply Set.Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    cases i with
    | inl j => exact j.elim
    | inr j => exact ⟨_,endVertex_mem _ j,(he j).symm⟩
  · rintro _ ⟨u,hu,rfl⟩
    obtain ⟨i,rfl⟩ := endVertex_exists hu
    exact ⟨_,he i⟩

theorem interior_independent (s : Empty ⊕ Pins → E) (x : Fin (width L) → E)
    (h : equations (Sum.elim s x)) (ha : AlgebraicIndependent ℂ (x ∘ vslot)) :
    AlgebraicIndependent (adjoin ℂ (Set.range s)) (Power.coords (x ∘ vslot)) := by
  rw [algebraicIndependent_adjoin_iff, boundary_range s x h]
  have hi := ((AlgebraicIndependent.iff_adjoin_image ↑(boundary (L := L))).mp ha).2
  let f : Fin (2 * L) → ↥(↑(boundary (L := L)) : Set (Vertex L))ᶜ :=
    fun i => ⟨Power.interior L i, Finset.mem_compl.mp (Power.interior L i).property⟩
  have hf : Function.Injective f := by
    intro i j h
    have hf := congrArg Subtype.val h
    exact (Power.interior L).injective (Subtype.ext hf)
  exact hi.comp f hf

theorem projected_independent (s : Empty ⊕ Pins → E) (x : Fin (width L) → E)
    (ht : ∀ P, (model L).family.Test P →
      aeval ((Sum.elim s x) ∘ (model L).family.proj) P ≠ 0) :
    AlgebraicIndependent ℂ (x ∘ vslot) := by
  let p := (Sum.elim s x) ∘ (model L).family.proj
  have hi : AlgebraicIndependent ℂ p := by
    apply algebraicIndependent_iff.mpr
    intro P hP
    apply MvPolynomial.funext
    intro y
    rw [map_zero]
    by_contra hn
    exact ht P ⟨y,by rw [model_image]; trivial,hn⟩ hP
  exact hi.comp Sum.inr Sum.inr_injective

theorem model_generic (L : ℕ) : (model L).family.GenericGT := by
  intro E _ _ s x hY ht
  have he := model_equations (L := L) (Sum.elim s x) hY
  have ha := projected_independent s x ht
  let T := adjoin ℂ (Set.range s)
  let K := adjoin T (Set.range x)
  let y (j : Fin (width L)) : K := ⟨x j,subset_adjoin _ _ ⟨j,rfl⟩⟩
  let u := y ∘ vslot
  let w := y ∘ eslot
  have hs : algebraMap ℂ T Complex.I ^ 2 = -1 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
  apply signed_generalType (algebraMap ℂ T Complex.I) hs u w
  · intro v hv
    have hmem : x (vslot v) ∈ T := by
      apply subset_adjoin
      rw [boundary_range s x he]
      exact ⟨v,hv,rfl⟩
    exact ⟨⟨x (vslot v),hmem⟩,rfl⟩
  · intro v _ v' _ h
    exact ha.injective (congrArg Subtype.val h)
  · exact AlgebraicIndependent.of_comp K.val (interior_independent s x he ha)
  · intro e
    apply K.val.injective
    rw [map_pow]
    have he' := he.2 e
    by_cases hh : e.1.val % 2 = 0
    · rw [ite_eq_left hh,map_sub]
      rw [ite_eq_left hh] at he'
      exact he'
    · rw [ite_eq_right hh,map_sub]
      rw [ite_eq_right hh] at he'
      exact he'
  · have hh : Set.range u ∪ Set.range w = Set.range y := by
      apply Set.Subset.antisymm
      · rintro _ (⟨v,rfl⟩ | ⟨e,rfl⟩)
        · exact ⟨vslot v,rfl⟩
        · exact ⟨eslot e,rfl⟩
      · rintro _ ⟨j,rfl⟩
        obtain ⟨v|e,rfl⟩ := (index L).surjective j
        · exact .inl ⟨v,rfl⟩
        · exact .inr ⟨e,rfl⟩
    rw [hh]
    apply lift_injective K
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    rfl

end ES.Square
