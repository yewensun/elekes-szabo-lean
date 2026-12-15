import Mathlib

/-!
# Recognizing a generic point by a finite projection (§7)

If a point specializes a generic tuple and its projected coordinates stay
independent, it cannot acquire any new polynomial equation. For a nonzero
function, an algebraic dependence gives a nonzero multiple that involves
only the projected coordinates. This argument needs no uniform degree bound.
-/

namespace ES
open MvPolynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

variable {E K : Type} [Field E] [Field K] [Algebra ℂ E] [Algebra ℂ K] {V : Type} {n : ℕ}

/-- Clearing denominators: a nonzero polynomial value divides a nonzero
polynomial value from the base in the coordinate ring. -/
theorem projection_multiple (ξ : Fin n → E) (proj : V → Fin n)
    (ha : ∀ j, IsAlgebraic (adjoin ℂ (Set.range (ξ ∘ proj))) (ξ j))
    (P : MvPolynomial (Fin n) ℂ) (hp : aeval ξ P ≠ 0) :
    ∃ Q : MvPolynomial (Fin n) ℂ, ∃ R : MvPolynomial V ℂ,
      aeval (ξ ∘ proj) R ≠ 0 ∧ aeval ξ (P*Q) = aeval (ξ ∘ proj) R := by
  let A := Algebra.adjoin ℂ (Set.range (ξ ∘ proj))
  let B := Algebra.adjoin ℂ (Set.range ξ)
  have hAB : A ≤ B := Algebra.adjoin_mono (Set.range_comp_subset_range _ _)
  have hs : IsAlgebraic A (aeval ξ P) := by
    clear hp
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C, IsScalarTower.algebraMap_apply ℂ A E]
      exact isAlgebraic_algebraMap _
    | add f g hf hg => rw [map_add]; exact hf.add hg
    | mul_X f i hf =>
      rw [map_mul,aeval_X]
      exact hf.mul (IntermediateField.isAlgebraic_adjoin_iff.mp (ha i))
  obtain ⟨t,ht,r,hr,htr⟩ := hs.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero hp)
  have ht' : t ∈ B := by
    apply Algebra.adjoin_induction (p := fun z _ => z ∈ B) _ _ _ _ ht
    · rintro _ (rfl : _ = aeval ξ P)
      rw [show B = _ from Algebra.adjoin_range_eq_range_aeval ℂ ξ]
      exact ⟨P,rfl⟩
    · exact fun a => hAB a.property
    · exact fun _ _ _ _ => B.add_mem
    · exact fun _ _ _ _ => B.mul_mem
  have hr' := (Algebra.adjoin_range_eq_range_aeval ℂ (ξ ∘ proj)).le r.property
  rw [show B = _ from Algebra.adjoin_range_eq_range_aeval ℂ ξ] at ht'
  obtain ⟨Q,hQ⟩ := ht'
  obtain ⟨R,hR⟩ := hr'
  refine ⟨Q,R,fun h => hr (Subtype.ext (hR.symm.trans h)), ?_⟩
  change aeval ξ Q = t at hQ
  change aeval (ξ ∘ proj) R = (r:E) at hR
  rw [map_mul,hQ,hR]
  exact htr

/-- Dominance over the base prevents the kernel of specialization growing. -/
theorem compare_equations (ξ : Fin n → E) (x : Fin n → K) (proj : V → Fin n)
    (h : ∀ P : MvPolynomial (Fin n) ℂ, aeval ξ P = 0 → aeval x P = 0)
    (hi : AlgebraicIndependent ℂ (x ∘ proj))
    (ha : ∀ j, IsAlgebraic (adjoin ℂ (Set.range (ξ ∘ proj))) (ξ j))
    (P : MvPolynomial (Fin n) ℂ) : aeval ξ P = 0 ↔ aeval x P = 0 := by
  refine ⟨h P, fun hx => ?_⟩
  by_contra hn
  obtain ⟨Q,R,hR,he⟩ := projection_multiple ξ proj ha P hn
  have hs := h (P * Q - MvPolynomial.rename proj R) (by rw [map_sub,aeval_rename,he,sub_self])
  rw [map_sub,map_mul,hx,zero_mul,aeval_rename,sub_eq_zero] at hs
  exact hR (by rw [algebraicIndependent_iff.mp hi R hs.symm,map_zero])

theorem compare_points (ξ : Fin n → E) (x : Fin n → K) (proj : V → Fin n)
    (h : ∀ P : MvPolynomial (Fin n) ℂ, aeval ξ P = 0 → aeval x P = 0)
    (hi : AlgebraicIndependent ℂ (x ∘ proj))
    (ha : ∀ j, IsAlgebraic (adjoin ℂ (Set.range (ξ ∘ proj))) (ξ j)) :
    ∃ j : (adjoin ℂ (Set.range x)) →ₐ[ℂ] E,
      ∀ i, j ⟨x i, subset_adjoin _ _ (Set.mem_range_self i)⟩ = ξ i := by
  let A := Algebra.adjoin ℂ (Set.range x)
  let f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A :=
    (aeval x).codRestrict A (fun P => by
      rw [show A = _ from Algebra.adjoin_range_eq_range_aeval ℂ x]
      exact ⟨P,rfl⟩)
  have hf : Function.Surjective f := by
    intro a
    have ha' := (Algebra.adjoin_range_eq_range_aeval ℂ x).le a.property
    obtain ⟨P,hP⟩ := ha'
    exact ⟨P,Subtype.ext hP⟩
  have hk : RingHom.ker f.toRingHom ≤ RingHom.ker (aeval ξ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] E).toRingHom := by
    intro P hp
    exact (compare_equations ξ x proj h hi ha P).mpr
      (congrArg Subtype.val (show f P = 0 from hp))
  let g := AlgHom.liftOfSurjective f hf (aeval ξ) hk
  have hg (P : MvPolynomial (Fin n) ℂ) : g (f P) = aeval ξ P :=
    AlgHom.liftOfSurjective_apply _ _ _ _ _
  have hinj : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a he
    obtain ⟨P,rfl⟩ := hf a
    exact Subtype.ext (h P ((hg P).symm.trans he))
  refine ⟨IsFractionRing.liftAlgHom hinj, fun i => ?_⟩
  have hv : (⟨x i, subset_adjoin _ _ (Set.mem_range_self i)⟩ : adjoin ℂ (Set.range x)) =
      algebraMap A (adjoin ℂ (Set.range x)) (f (X i)) := Subtype.ext (aeval_X x i).symm
  rw [hv,IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
  exact (hg _).trans (aeval_X ξ i)

end ES
