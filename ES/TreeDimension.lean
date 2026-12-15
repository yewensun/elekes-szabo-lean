import Mathlib

/-! # Dimension of the finite free coordinate ring in §3 -/
namespace ES.Power

/-- Strict chains of prime ideals descend by incomparability and lift by going up. -/
theorem dimension {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [IsDomain R] [IsDomain S] [Module.Finite R S] [Module.Free R S] :
    ringKrullDim S = ringKrullDim R := by
  let _ := Algebra.IsIntegral.of_finite R S
  apply le_antisymm
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
    intro I J h
    exact Ideal.IsIntegral.under_lt_under (R := R) (show I.asIdeal < J.asIdeal from h)
  · unfold ringKrullDim Order.krullDim
    apply iSup_le
    intro l
    have hker : RingHom.ker (algebraMap R S) ≤ l.head.asIdeal := by
      intro x hx
      have he := FaithfulSMul.algebraMap_injective R S
        ((RingHom.mem_ker.mp hx).trans (map_zero _).symm)
      rw [he]
      exact zero_mem _
    obtain ⟨P,hP,hp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain l.head.asIdeal hker
    let _ : P.LiesOver l.head.asIdeal := ⟨hp.symm⟩
    obtain ⟨L,hL,-⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    exact le_iSup_of_le L (by rw [hL])

theorem dimension_polynomial (k : Type) [Field k] (L : ℕ) (S : Type) [CommRing S] [IsDomain S]
    [Algebra (MvPolynomial (Fin (2*L)) k) S] [Module.Free (MvPolynomial (Fin (2*L)) k) S]
    [Module.Finite (MvPolynomial (Fin (2*L)) k) S] :
    ringKrullDim S = ↑(2*L) := by
  rw [dimension (R := MvPolynomial (Fin (2*L)) k),
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,
    Nat.card_fin,zero_add]

end ES.Power
