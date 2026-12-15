import Mathlib

/-!
# Uniqueness of Taylor lifts on a shared axis

The two maps agree on the rational function field of the axis. The
difference between the images of an algebraic element is thus algebraic
over that same field. If nonzero, it is a unit, contradicting the
vanishing of its constant coefficient.
-/

namespace ES

theorem axis_taylor {J S : Type} [Field J] [Field S] [Algebra ℂ J] [Algebra ℂ S]
    (f g : J →ₐ[ℂ] PowerSeries S) (x : J) (hx : f x = g x)
    (hc : ∀ t : J, IsAlgebraic (IntermediateField.adjoin ℂ {x}) t →
      PowerSeries.constantCoeff (f t) = PowerSeries.constantCoeff (g t))
    (t : J) (ht : IsAlgebraic (IntermediateField.adjoin ℂ {x}) t) : f t = g t := by
  let K := IntermediateField.adjoin ℂ {x}
  have he : f.comp K.val = g.comp K.val := by
    apply IntermediateField.algHom_ext_of_eq_adjoin ℂ rfl
    rintro z (rfl : z = x)
    exact hx
  let : Algebra K (PowerSeries S) := (f.comp K.val).toRingHom.toAlgebra
  let F : J →ₐ[K] PowerSeries S := { f.toRingHom with commutes' := fun _ => rfl }
  let G : J →ₐ[K] PowerSeries S :=
    { g.toRingHom with commutes' := fun r => DFunLike.congr_fun he.symm r }
  have ha : IsAlgebraic K (f t - g t) := (ht.algHom F).sub (ht.algHom G)
  by_contra hn
  have hu := (ha.isIntegral.isUnit (sub_ne_zero.mpr hn)).map PowerSeries.constantCoeff
  exact hu.ne_zero (by rw [map_sub, hc t ht, sub_self])

end ES
