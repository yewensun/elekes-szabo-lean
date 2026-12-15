import ArithmeticReplay
-- Adapted from project-04/src/P/M68301.lean. See README.md.
set_option autoImplicit false

noncomputable section
namespace w803620.w142994
open IntermediateField Set MvPolynomial

section
variable {k Ω R S κ τ : Type} [Field k] [Field Ω] [Field R] [Field S] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Algebra k S]

variable {O : ValuationSubring R} (φ : O →+* S)

variable [CharZero k] (sj : Function.Surjective φ) (c : ∀ c : k, ∃ h, φ ⟨algebraMap k R c, h⟩ = algebraMap k S c)
include sj c

omit [CharZero k] in
theorem w218721 (lo : IsLocalHom φ) (tr : Algebra.trdeg k Ω = 1) {t : Ω} (ht : algebraMap Ω R t ∉ O) (w627172 : Algebra.trdeg k S = Algebra.trdeg Ω R) [Fintype κ] [DecidableEq κ]
    {w : κ → S} (w202979 : IsTranscendenceBasis k w) : ∃ (u : Unit → Ω) (y : κ → R), IsTranscendenceBasis k u ∧ w220459 k O (Sum.elim (algebraMap Ω R ∘ u) y) (.inl ()) := by
  choose w384715 hl using sj
  obtain ⟨y, rfl⟩ : ∃ y : κ → O, w = φ ∘ y := ⟨w384715 ∘ w, _root_.funext fun i => (hl _).symm⟩
  have a : 1 < O.valuation (algebraMap Ω R t) := not_le.1 fun l => ht ((O.valuation_le_one_iff _).1 l)
  have t1 : O.valuation (algebraMap Ω R t⁻¹) < 1 := by rw [map_inv₀, map_inv₀]; exact inv_lt_one_of_one_lt₀ a
  have i0 := v255836 φ c y (w860202 φ lo) w202979.1 ((map_ne_zero _).2 (inv_ne_zero fun z => ht (by rw [z, map_zero]; exact O.zero_mem))) t1
  have w674330 : AlgebraicIndependent k (Sum.elim (algebraMap Ω R ∘ fun _ : Unit => t⁻¹) (Subtype.val ∘ y)) := by
    have := i0.comp (Sum.elim (fun _ : Unit => none) some) (by rintro (_ | _) (_ | _) <;> simp)
    rwa [show _ ∘ _ = Sum.elim (algebraMap Ω R ∘ fun _ : Unit => t⁻¹) (Subtype.val ∘ y) from _root_.funext (Sum.rec (fun _ => rfl) fun _ => rfl)] at this
  refine ⟨fun _ => t⁻¹, Subtype.val ∘ y, (AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom k Ω R) (w674330.comp .inl Sum.inl_injective)).isTranscendenceBasis_of_trdeg_le_of_finite
    (by simp [tr]), w674330.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [← trdeg_add_eq k Ω, tr, ← w627172, ← w202979.cardinalMk_eq_trdeg]; simp), t1, fun P p0 p1 => ?_⟩
  obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range P .inr Sum.inr_injective (by
    rintro (_ | j) m
    exacts [absurd m p1, ⟨j, rfl⟩])
  rw [aeval_rename]
  exact v791575 φ c y (w860202 φ lo) w202979.1 fun z => p0 (by rw [z, map_zero])
end
theorem ext (sub : w803620.w456900) {k S : Type} [Field k] [CharZero k] [Field S] [Algebra k S] (F : IntermediateField k S) (g : GT.w909576 k S) : GT.w909576 F S :=
  sub k F S S (AlgHom.id k S) g (w844369 F g.1) ⟨fun x => isAlgebraic_algebraMap (⟨x, subset_adjoin _ _ ⟨x, rfl⟩⟩ : adjoin F (range (AlgHom.id k S)))⟩

end w803620.w142994
