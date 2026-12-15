import ES.Statement

/-! The smooth locus where all three partial derivatives are nonzero is
nonempty by Hilbert's Nullstellensatz. -/

namespace ES
open MvPolynomial

theorem not_dvd_pderiv {F : Poly} (hi : Irreducible F) (ha : AllVariables F) (i : Fin 3) :
    ¬ F ∣ pderiv i F := by
  have hne : F.degreeOf i ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp <| by
    by_contra h
    exact ha i (pderiv_eq_zero_of_notMem_vars h)
  have hlt : (pderiv i F).degreeOf i < F.degreeOf i := by
    rw [degreeOf_lt_iff (Nat.pos_of_ne_zero hne)]
    intro m hm
    have h := mem_support_iff.mp hm
    rw [coeff_pderiv] at h
    have hu := le_degreeOf_of_mem_support i (mem_support_iff.mpr (left_ne_zero_of_mul h))
    simpa using hu
  rintro ⟨G, hg⟩
  have hng : G ≠ 0 := by
    intro h
    exact ha i (by rw [hg, h, mul_zero])
  rw [hg, degreeOf_mul_eq hi.ne_zero hng] at hlt
  omega

theorem point_avoiding {F Q : Poly} (hi : Irreducible F) (hn : ¬ F ∣ Q) :
    ∃ x y z, value F x y z = 0 ∧ value Q x y z ≠ 0 := by
  let I := Ideal.span ({F} : Set Poly)
  have hp : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hi.prime
  by_contra! h
  apply hn
  rw [← Ideal.mem_span_singleton]
  change Q ∈ I
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) I]
  apply mem_vanishingIdeal_iff.mpr
  intro p hP
  have hF := mem_zeroLocus_iff.mp hP F (Ideal.subset_span (Set.mem_singleton _))
  have he : p = ![p 0,p 1,p 2] := by funext i; fin_cases i <;> rfl
  rw [aeval_eq_eval, he] at hF ⊢
  exact h _ _ _ hF

theorem regular_point {F : Poly} (hi : Irreducible F) (ha : AllVariables F) :
    ∃ x y z, value F x y z = 0 ∧ value (pderiv 0 F * pderiv 1 F * pderiv 2 F) x y z ≠ 0 := by
  apply point_avoiding hi
  intro h
  rcases hi.prime.dvd_or_dvd h with h01 | h2
  · rcases hi.prime.dvd_or_dvd h01 with h0 | h1
    · exact not_dvd_pderiv hi ha 0 h0
    · exact not_dvd_pderiv hi ha 1 h1
  · exact not_dvd_pderiv hi ha 2 h2

end ES
