import ES.DeformField
import ES.DeformLift
import ES.RegularGraph

/-!
# Algebraic independence in the scaled family

Recover the original tuple rationally from the scaled one and the
parameter. The constant terms are independent and the parameter has
a pole after inversion, so the scaled coordinates are still independent.
-/

noncomputable section
namespace ES.Deform.Chart
open IntermediateField ER.SeriesPlace

variable {k₀ S V : Type} [Field k₀] [Field S] [Algebra k₀ S] [Finite V]

private theorem undo {F : Type} [Field F] [Algebra k₀ F] {t y : F}
    (A : IntermediateField k₀ F) (ht : t ∈ A) (ht' : t ≠ 0)
    (a b : k₀) (hb : b ≠ 0) (r : ℕ)
    (h : algebraMap k₀ F a + algebraMap k₀ F b * t ^ r * y ∈ A) :
    y ∈ A := by
  have hn := mul_ne_zero ((map_ne_zero (algebraMap k₀ F)).mpr hb) (pow_ne_zero r ht')
  have hm := A.div_mem (A.sub_mem h (A.algebraMap_mem a))
    (A.mul_mem (A.algebraMap_mem b) (pow_mem ht r))
  rwa [add_sub_cancel_left, mul_div_cancel_left₀ _ hn] at hm

theorem rescale_independent (d : Branch k₀) (side : V → Bool) (u : V → S)
    (hu : AlgebraicIndependent k₀ u) :
    AlgebraicIndependent k₀ (fun i => if side i then
      d.left ((PowerSeries.X : PowerSeries S) : LaurentSeries S)
        (algebraMap S (LaurentSeries S) (u i))
    else d.right ((PowerSeries.X : PowerSeries S) : LaurentSeries S)
      (algebraMap S (LaurentSeries S) (u i))) := by
  let F := LaurentSeries S
  let t : F := ((PowerSeries.X : PowerSeries S) : LaurentSeries S)
  let y := algebraMap S F ∘ u
  let x := fun i => if side i then d.left t (y i) else d.right t (y i)
  let j := AlgHom.id k₀ F
  have ht := specialize_parameter j (t := t) rfl
  have hy (i : V) : ∃ h, specialize j ⟨y i,h⟩ = u i := by
    have he : j (y i) = ((PowerSeries.C (u i) : PowerSeries S) : LaurentSeries S) := by
      change algebraMap S (LaurentSeries S) (u i) = _
      rw [HahnSeries.algebraMap_apply',PowerSeries.algebraMap_apply]; rfl
    simpa only [PowerSeries.constantCoeff_C] using specialize_of_eq j he
  apply independent_of_reduction_parameter (x := x) (specialize j) (by infer_instance)
    (specialize_constant j) hy hu ht.2.2
  let A := adjoin k₀ (Set.range x ∪ {t})
  have ht' : t ∈ A := subset_adjoin _ _ (.inr rfl)
  intro i
  have hx : x i ∈ A := subset_adjoin _ _ (.inl ⟨i,rfl⟩)
  unfold x at hx
  split at hx
  · exact undo A ht' ht.1 d.x₀ d.α d.α_ne d.r hx
  · exact undo A ht' ht.1 d.y₀ d.β d.β_ne d.r hx

open ES.Cuts ES.Power

theorem vertex_independent {k : Type} [Field k] [Algebra k₀ k] [Algebra k S]
    [IsScalarTower k₀ k S] {L : ℕ} (b : Vertex L → k)
    (hb : AlgebraicIndependent k₀ (fun i : ↥(boundary (L := L)) => b i))
    (u : Vertex L → S) (he : ∀ i ∈ boundary, u i = algebraMap k S (b i))
    (hi : AlgebraicIndependent k (coords u)) : AlgebraicIndependent k₀ u := by
  have hj := AlgebraicIndependent.sumElim_comp hb hi
  let f : Fin (2 * L) ⊕ ↥(boundary (L := L)) → Vertex L :=
    Sum.elim (fun i => interior L i) Subtype.val
  have hf : Function.Surjective f := by
    intro x
    by_cases h : x ∈ boundary
    · exact ⟨.inr ⟨x,h⟩,rfl⟩
    obtain ⟨i,rfl⟩ := interior_exists h
    exact ⟨.inl i,rfl⟩
  have hfu : u ∘ f = Sum.elim (coords u)
      (algebraMap k S ∘ fun i : ↥(boundary (L := L)) => b i) := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact he _ i.property
  rw [← hfu] at hj
  let g := Function.surjInv hf
  have hg : Function.RightInverse g f := Function.rightInverse_surjInv hf
  simpa only [Function.comp_assoc,hg.comp_eq_id,Function.comp_id] using hj.comp g hg.injective

end ES.Deform.Chart
