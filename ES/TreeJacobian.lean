import Mathlib

/-! # Jacobian criterion on the open set of nonvanishing edge roots (§3) -/

noncomputable section
namespace ES.Power
open MvPolynomial
variable {E R K : Type*} [DecidableEq E] [CommRing R] [Field K]
  (ℓ : E → R) (r : E → ℕ) (f : R →+* K) (w : E → K)

/-- The edge equations live over the ring of interior coordinates, keeping
the boundary values fixed. Their Jacobian in the root variables alone has
the following diagonal form for every specialization of the coefficients. -/
theorem root_jacobian :
    (Matrix.of fun e d => eval₂Hom f w
      (pderiv d (X e ^ r e - C (ℓ e)))) =
      Matrix.diagonal (fun e => (r e : K) * (w e) ^ (r e - 1)) := by
  ext e d
  rw [Matrix.of_apply, Matrix.diagonal_apply, map_sub, pderiv_C, sub_zero,
    pderiv_pow, pderiv_X]
  by_cases h : e = d
  · subst d
    simp [eval₂Hom]
  · simp [h]

/-- Restricting to the root columns already gives independent rows. -/
theorem root_jacobian_independent [Fintype E] [CharZero K] (hr : ∀ e, 2 ≤ r e)
    (hw : ∀ e, w e ≠ 0) :
    LinearIndependent K (fun e d => eval₂Hom f w
      (pderiv d (X e ^ r e - C (ℓ e)))) := by
  let M := Matrix.of fun e d => eval₂Hom f w (pderiv d (X e ^ r e - C (ℓ e)))
  have h : M.det ≠ 0 := by
    unfold M
    rw [root_jacobian, Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro e _
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by have := hr e; omega))
      (pow_ne_zero _ (hw e))
  exact Matrix.linearIndependent_rows_of_det_ne_zero h

end ES.Power
