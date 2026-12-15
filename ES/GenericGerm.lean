import Mathlib

/-!
§8. Specialization of polynomial identities over a field of germs.
The lifting and finite support argument are adapted from ER.GenericPolynomial.
A hypothetical factorization lifts and specializes, and one of its factors
must specialize to a unit on a large set.
-/

noncomputable section
namespace ES.Generic
open Filter MvPolynomial

variable {I τ : Type}

abbrev FieldOf (U : Ultrafilter I) := Germ (U : Filter I) ℂ

/-- The projection to the quotient by equality on a large set. -/
noncomputable abbrev germHom (U : Ultrafilter I) : (I → ℂ) →+* FieldOf U :=
  Germ.coeRingHom (U : Filter I)

/-- Specialize all function coefficients at a single index. -/
abbrev specialize (t : I) : (I → ℂ) →+* ℂ :=
  Pi.evalRingHom (fun _ : I => ℂ) t

theorem lift_mvPolynomial (U : Ultrafilter I) (P : MvPolynomial τ (FieldOf U)) :
    ∃ Q : MvPolynomial τ (I → ℂ), MvPolynomial.map (germHom U) Q = P := by
  apply MvPolynomial.map_surjective
  intro x
  exact Germ.inductionOn x (fun f => ⟨f, rfl⟩)

/-- A polynomial identity with lifted coefficients holds on a large set of indices. -/
theorem eventually_map_eq (U : Ultrafilter I)
    {P Q : MvPolynomial τ (I → ℂ)}
    (h : MvPolynomial.map (germHom U) P = MvPolynomial.map (germHom U) Q) :
    ∀ᶠ t in (U : Filter I),
      MvPolynomial.map (specialize t) P = MvPolynomial.map (specialize t) Q := by
  classical
  have hev : ∀ᶠ t in (U : Filter I), ∀ m ∈ P.support ∪ Q.support,
      P.coeff m t = Q.coeff m t := by
    apply (eventually_all_finset _).mpr
    intro m _
    have he := congrArg (fun H : MvPolynomial τ (FieldOf U) => H.coeff m) h
    simp only [MvPolynomial.coeff_map] at he
    exact Germ.coe_eq.mp he
  filter_upwards [hev] with t ht
  apply MvPolynomial.ext
  intro m
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  by_cases hm : m ∈ P.support ∪ Q.support
  · exact ht m hm
  rw [Finset.mem_union, not_or] at hm
  rw [MvPolynomial.notMem_support_iff.mp hm.1, MvPolynomial.notMem_support_iff.mp hm.2]

theorem identity_iff (U : Ultrafilter I) (P Q : MvPolynomial τ (I → ℂ)) :
    P.map (germHom U) = Q.map (germHom U) ↔
      ∀ᶠ i in (U : Filter I), P.map (specialize i) = Q.map (specialize i) := by
  refine ⟨eventually_map_eq U, ?_⟩
  intro h
  apply MvPolynomial.ext
  intro m
  rw [coeff_map, coeff_map]
  apply Germ.coe_eq.mpr
  filter_upwards [h] with i hi
  change specialize i (P.coeff m) = specialize i (Q.coeff m)
  rw [← coeff_map, ← coeff_map, hi]

theorem unit_iff (U : Ultrafilter I) (P : MvPolynomial τ (I → ℂ)) :
    IsUnit (P.map (germHom U)) ↔ ∀ᶠ i in (U : Filter I), IsUnit (P.map (specialize i)) := by
  simp only [isUnit_iff_totalDegree_of_isReduced, totalDegree_eq_zero_iff_eq_C,
    coeff_map, isUnit_iff_ne_zero, ← map_C]
  rw [identity_iff, eventually_and]
  exact and_congr ((not_congr Germ.coe_eq).trans Ultrafilter.eventually_not.symm) Iff.rfl

theorem irreducible_of_eventually (U : Ultrafilter I) (P : MvPolynomial τ (I → ℂ))
    (h : ∀ᶠ i in (U : Filter I), Irreducible (P.map (specialize i))) :
    Irreducible (P.map (germHom U)) := by
  rw [irreducible_iff, unit_iff]
  refine ⟨fun he => ?_, ?_⟩
  · obtain ⟨i, hi, hu⟩ := (h.and he).exists
    exact hi.not_isUnit hu
  · intro A B hab
    obtain ⟨P₁, rfl⟩ := lift_mvPolynomial U A
    obtain ⟨P₂, rfl⟩ := lift_mvPolynomial U B
    rw [← map_mul, identity_iff] at hab
    rw [unit_iff, unit_iff, ← Ultrafilter.eventually_or]
    filter_upwards [h, hab] with i hi he
    rw [map_mul] at he
    exact hi.isUnit_or_isUnit he

theorem not_dvd_of_eventually (U : Ultrafilter I) (P Q : MvPolynomial τ (I → ℂ))
    (h : ∀ᶠ i in (U : Filter I), ¬ P.map (specialize i) ∣ Q.map (specialize i)) :
    ¬ P.map (germHom U) ∣ Q.map (germHom U) := by
  rintro ⟨R, hr⟩
  obtain ⟨T, rfl⟩ := lift_mvPolynomial U R
  rw [← map_mul, identity_iff] at hr
  obtain ⟨i, hi, he⟩ := (h.and hr).exists
  rw [map_mul] at he
  exact hi ⟨_, he⟩

theorem pderiv_ne_of_eventually (U : Ultrafilter I) (P : MvPolynomial τ (I → ℂ)) (j : τ)
    (h : ∀ᶠ i in (U : Filter I), pderiv j (P.map (specialize i)) ≠ 0) :
    pderiv j (P.map (germHom U)) ≠ 0 := by
  intro hz
  rw [pderiv_map, ← map_zero (MvPolynomial.map (germHom U)), identity_iff] at hz
  obtain ⟨i, hi, he⟩ := (h.and hz).exists
  exact hi (by rw [pderiv_map, he, map_zero])

end ES.Generic
