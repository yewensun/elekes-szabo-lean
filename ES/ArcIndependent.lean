import Mathlib

/-! # Generic arcs through a prescribed configuration

The coordinates are polynomials in the parameter. At parameter one they
are an independent tuple translated by the prescribed constants. -/

noncomputable section
namespace ES

open MvPolynomial

theorem arc_independent {ι Ω S : Type} [Field Ω] [Field S] [Algebra ℂ Ω]
    [Algebra Ω S] [Algebra ℂ S] [IsScalarTower ℂ Ω S]
    (v : ι → Ω) {u : ι → S} (hu : AlgebraicIndependent Ω u) :
    AlgebraicIndependent ℂ (fun i => PowerSeries.C (algebraMap Ω S (v i)) +
      PowerSeries.X * PowerSeries.C (u i)) := by
  have ht : AlgebraicIndependent Ω (fun i => C (v i) + X i : ι → MvPolynomial ι Ω) := by
    apply AlgebraicIndependent.of_comp (aeval fun i => X i - C (v i))
    simpa only [Function.comp_def, map_add, aeval_C, aeval_X, algebraMap_eq,
      add_sub_cancel] using algebraicIndependent_X ι Ω
  have h : AlgebraicIndependent Ω (fun i => algebraMap Ω S (v i) + u i) := by
    simpa only [map_add, aeval_C, aeval_X] using hu.aeval_of_algebraicIndependent ht
  let w : ι → Polynomial S := fun i =>
    Polynomial.C (algebraMap Ω S (v i)) + Polynomial.X * Polynomial.C (u i)
  have hw : AlgebraicIndependent ℂ w := by
    apply AlgebraicIndependent.of_comp
      ((Polynomial.aeval (1 : S) : Polynomial S →ₐ[S] S).restrictScalars ℂ)
    simpa [Function.comp_def, w] using
      h.restrictScalars (algebraMap ℂ Ω).injective
  let f : Polynomial S →ₐ[ℂ] PowerSeries S :=
    { Polynomial.coeToPowerSeries.ringHom with
      commutes' := fun r => by
        simp [Polynomial.algebraMap_apply, PowerSeries.algebraMap_apply] }
  have hf : Function.Injective f := Polynomial.coe_injective S
  have he (i : ι) : f (w i) = PowerSeries.C (algebraMap Ω S (v i)) +
      PowerSeries.X * PowerSeries.C (u i) := by
    change ((w i : Polynomial S) : PowerSeries S) = _
    simp only [w, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_C]
  simpa only [Function.comp_def, he] using hw.map' hf

end ES
