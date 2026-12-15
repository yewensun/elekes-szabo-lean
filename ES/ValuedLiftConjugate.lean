import Mathlib

/-!
## Conjugacy of residue maps on the integral closure

A monic minimal polynomial over the valuation ring splits over its integral
closure in an algebraic closure of the fraction field. Consequently any one
integral element may be given a prescribed conjugate residue. Over a field
of characteristic zero a linear combination separates a finite list of such
conditions. Krull compactness then enforces them all at once.
-/

namespace ES.ValuedLift
open Polynomial
open scoped Pointwise
noncomputable section

variable {E : Type} [Field E] (O : ValuationSubring E)
abbrev B := integralClosure O (AlgebraicClosure E)

def move (σ : Gal(AlgebraicClosure E/E)) : B O →+* B O :=
  (σ.toRingHom.comp (B O).val.toRingHom).codRestrict (B O).toSubring
    (fun x => IsIntegral.map σ (show IsIntegral O (x : AlgebraicClosure E) from x.property))

theorem move_val (σ : Gal(AlgebraicClosure E/E)) (x : B O) :
    (move O σ x : AlgebraicClosure E) = σ x := rfl

variable {C : Type} [Field C]

private theorem splits_min (x : B O) :
    ((minpoly O x).map (algebraMap O (B O))).Splits := by
  let i := algebraMap (B O) (AlgebraicClosure E)
  have hi : Function.Injective i := Subtype.val_injective
  apply Polynomial.Splits.of_splits_map_of_injective hi (IsAlgClosed.splits _)
  intro a ha
  rw [map_map, show i.comp (algebraMap O (B O)) = algebraMap O (AlgebraicClosure E)
    from (IsScalarTower.algebraMap_eq _ _ _).symm] at ha
  have hint : IsIntegral O a := by
    refine ⟨minpoly O x, minpoly.monic (integralClosure.isIntegral _), ?_⟩
    rw [← eval_map]
    exact (mem_roots'.mp ha).2
  exact ⟨⟨a,hint⟩,rfl⟩

private theorem one_match [CharZero E] (f g : B O →+* C)
    (h : f.comp (algebraMap O (B O)) = g.comp (algebraMap O (B O))) (x : B O) :
    ∃ σ : Gal(AlgebraicClosure E/E), f (move O σ x) = g x := by
  let p := (minpoly O x).map (algebraMap O (B O))
  have hp : p.Monic := (minpoly.monic (integralClosure.isIntegral x)).map _
  have he : p.map f = p.map g := by unfold p; rw [map_map, h, ← map_map]
  have hm : g x ∈ (p.map f).roots := by
    rw [he,mem_roots (hp.map g).ne_zero, IsRoot, eval_map,eval₂_at_apply]
    have hx : eval x p = 0 := by
      unfold p
      rw [eval_map, ← aeval_def, minpoly.aeval]
    rw [hx,map_zero]
  rw [← hp.roots_map_of_card_eq_natDegree f (splits_iff_card_roots.mp (splits_min O x))] at hm
  obtain ⟨y, hy, hfy⟩ := Multiset.mem_map.mp hm
  have hy' : aeval y (minpoly O x) = 0 := by
    rw [aeval_def, ← eval_map]
    exact (mem_roots'.mp hy).2
  have he' : aeval (y : AlgebraicClosure E) (minpoly E (x : AlgebraicClosure E)) = 0 := by
    change aeval (algebraMap (B O) (AlgebraicClosure E) y)
      (minpoly E (algebraMap (B O) (AlgebraicClosure E) x)) = 0
    rw [minpoly.isIntegrallyClosed_eq_field_fractions E _ (integralClosure.isIntegral x),
      aeval_map_algebraMap, aeval_algebraMap_apply, hy', map_zero]
  obtain ⟨σ,hσ⟩ := (isConjRoot_of_aeval_eq_zero
    (Algebra.IsIntegral.isIntegral (R := E) _) he').symm.exists_algEquiv
  have eq : move O σ x = y := Subtype.ext hσ
  exact ⟨σ, by rw [eq,hfy]⟩

private theorem orbit_finite (x : B O) :
    (Set.range fun σ : Gal(AlgebraicClosure E/E) => move O σ x).Finite := by
  apply Set.Finite.of_injOn (f := fun y : B O => (y : AlgebraicClosure E)) _
    Subtype.val_injective.injOn ((minpoly E (x : AlgebraicClosure E)).rootSet_finite _)
  rintro _ ⟨σ,rfl⟩
  exact mem_rootSet.mpr ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),
    (isConjRoot_of_algEquiv _ σ).aeval_eq_zero⟩

private theorem closed_match (f g : B O →+* C) (x : B O) :
    IsClosed {σ : Gal(AlgebraicClosure E/E) | f (move O σ x) = g x} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro σ hσ
  have ho := (stabilizer_isOpen_of_isIntegral (K := E) (x : AlgebraicClosure E)).leftCoset σ
  refine ⟨_, ?_, ho, Set.mem_smul_set.mpr ⟨1,one_mem _,mul_one _⟩⟩
  intro τ hτ
  obtain ⟨ρ,hρ,rfl⟩ := Set.mem_smul_set.mp hτ
  have hr : ρ (x : AlgebraicClosure E) = x := MulAction.mem_stabilizer_iff.mp hρ
  have he : move O (σ • ρ) x = move O σ x := Subtype.ext (congrArg σ hr)
  change f (move O (σ • ρ) x) ≠ g x
  rw [he]
  exact hσ

variable [CharZero C]

/-- Avoid the finitely many slopes at which two different pairs of residue
values could give the same linear combination. -/
private theorem separate (f g : B O →+* C) (x y : B O) :
    ∃ t : B O, ∀ σ : Gal(AlgebraicClosure E/E), f (move O σ t) = g t →
      f (move O σ x) = g x ∧ f (move O σ y) = g y := by
  classical
  let slope := fun p : B O × B O => (g x - f p.1) / (f p.2 - g y)
  have hfin := ((orbit_finite O x).prod (orbit_finite O y)).image slope
  obtain ⟨n,hn⟩ := (hfin.preimage (Nat.cast_injective (R := C)).injOn).exists_notMem
  refine ⟨x + n * y, ?_⟩
  intro σ he
  simp only [map_add,map_mul,map_natCast] at he
  have hy : f (move O σ y) = g y := by
    by_contra h
    apply hn
    exact ⟨(move O σ x, move O σ y), ⟨⟨σ,rfl⟩,⟨σ,rfl⟩⟩,
      (div_eq_iff (sub_ne_zero.mpr h)).mpr (by linear_combination -he)⟩
  rw [hy] at he
  exact ⟨add_right_cancel he, hy⟩

private theorem detector (f g : B O →+* C) (s : Finset (B O)) :
    ∃ t : B O, ∀ σ : Gal(AlgebraicClosure E/E), f (move O σ t) = g t →
      ∀ x ∈ s, f (move O σ x) = g x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert x s _ ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨t,ht⟩ := separate O f g x y
    refine ⟨t,fun σ he => ?_⟩
    obtain ⟨hx,hy'⟩ := ht σ he
    intro a h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact hx
    · exact hy σ hy' a h

theorem conjugate [CharZero E] (f g : B O →+* C)
    (h : f.comp (algebraMap O (B O)) = g.comp (algebraMap O (B O))) :
    ∃ σ : Gal(AlgebraicClosure E/E), ∀ x : B O, f (move O σ x) = g x := by
  let t := fun x : B O => {σ : Gal(AlgebraicClosure E/E) | f (move O σ x) = g x}
  have hf (s : Finset (B O)) : (Set.univ ∩ ⋂ x ∈ s, t x).Nonempty := by
    obtain ⟨a,ha⟩ := detector O f g s
    obtain ⟨σ,hσ⟩ := one_match O f g h a
    exact ⟨σ,Set.mem_univ _,Set.mem_iInter₂.mpr (ha σ hσ)⟩
  obtain ⟨σ,_,hσ⟩ := isCompact_univ.inter_iInter_nonempty t (closed_match O f g) hf
  exact ⟨σ, Set.mem_iInter.mp hσ⟩

end
end ES.ValuedLift
