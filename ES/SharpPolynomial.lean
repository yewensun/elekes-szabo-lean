import Mathlib

/-!
# The sharpness example, algebraic part

We use the proposed polynomial itself. Substitution of the graph in the
third coordinate defines an involution, so irreducibility follows from
primality of a single coordinate.
-/

namespace ES.Sharp

noncomputable section

open MvPolynomial

def F : MvPolynomial (Fin 3) ℂ :=
  X 0 + (X 0 - X 1) ^ 2 - X 2

def f (x y : ℂ) : ℂ := x + (x - y)^2

@[simp] theorem eval_F (x y z : ℂ) :
    eval ![x,y,z] F = f x y - z := by
  simp [F, f]

theorem irreducible_F : Irreducible F := by
  let φ := aeval (![X 0, X 1, F] : Fin 3 → MvPolynomial (Fin 3) ℂ) (R := ℂ)
  have h : φ F = X 2 := by
    simp [φ, F]
  have hcomp : φ.comp φ = AlgHom.id ℂ _ := by
    ext i
    fin_cases i <;> simp [φ, F]
  let e := AlgEquiv.ofAlgHom φ φ hcomp hcomp
  exact Irreducible.of_map (f := e) (by change Irreducible (φ F); rw [h]; exact X_prime.irreducible)

theorem degree_F : F.totalDegree = 2 := by
  let p : MvPolynomial (Fin 3) ℂ := X 0 - X 1
  have hp : p.totalDegree ≠ 0 := by
    intro h
    have h0 := congrArg (pderiv (0 : Fin 3)) (totalDegree_eq_zero_iff_eq_C.mp h)
    simp [p] at h0
  have hp1 : p.totalDegree = 1 := by
    have h : p.totalDegree ≤ 1 := (totalDegree_sub _ _).trans (by simp)
    omega
  have hn : p ≠ 0 := fun h => hp (by rw [h, totalDegree_zero])
  have h2 : (p ^ 2).totalDegree = 2 := by
    rw [pow_two, totalDegree_mul_of_isDomain hn hn, hp1]
  have h3 : ((X 0 - X 2 : MvPolynomial (Fin 3) ℂ)).totalDegree < (p ^ 2).totalDegree :=
    lt_of_le_of_lt (totalDegree_sub _ _) (by simp [h2])
  rw [show F = X 0 - X 2 + p ^ 2 by unfold F p; ring,
    totalDegree_add_eq_right_of_totalDegree_lt h3, h2]

theorem partial_F (i : Fin 3) : pderiv i F ≠ 0 := by
  intro h
  have hv := congrArg (eval (![1,0,0] : Fin 3 → ℂ)) h
  fin_cases i <;> norm_num [F, pderiv_pow, Pi.single_apply] at hv

end

end ES.Sharp
