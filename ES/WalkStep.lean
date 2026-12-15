import ES.Pair

/-!
# Polynomial avoidance when exposing a pair

A partial walk is accompanied by a full assignment of coordinates where
the exceptional polynomial is nonzero. The still unobserved coordinates
need not lie in the graph. Freezing them gives a bivariate polynomial to
which the usual Schwartz–Zippel bound applies.
-/

namespace ES

open MvPolynomial Finset

/-- Schwartz–Zippel on a square written as a product of two finite sets. -/
theorem pair_zeros (U : Finset ℂ) {Q : MvPolynomial (Fin 2) ℂ} (hq : Q ≠ 0) :
    ((U ×ˢ U).filter (fun p => eval ![p.1,p.2] Q = 0)).card ≤ Q.totalDegree * U.card := by
  rcases U.eq_empty_or_nonempty with rfl | hu
  · simp
  have hp := Finset.card_pos.mpr hu
  have h := schwartz_zippel_totalDegree hq U
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  rw [sq, ← mul_assoc] at h
  have hc := le_of_mul_le_mul_right h (by positivity)
  refine (card_le_card_of_injOn (t := (Fintype.piFinset (fun _ : Fin 2 => U)).filter
    (fun f => eval f Q = 0)) (fun p : ℂ × ℂ => ![p.1,p.2]) ?_ ?_).trans ?_
  · intro p hmem
    obtain ⟨hm,he⟩ := mem_filter.mp hmem
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,he⟩
    intro i
    fin_cases i
    · exact hx
    · exact hy
  · intro p _ q _ he
    exact Prod.ext (congrFun he 0) (congrFun he 1)
  · exact_mod_cast hc

theorem linear_substitution_degree {ι κ : Type} (Q : MvPolynomial ι ℂ)
    (f : ι → MvPolynomial κ ℂ) (hf : ∀ i, (f i).totalDegree ≤ 1) :
    (aeval f Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hd))
  apply Finset.sum_le_sum
  intro i _
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (hf i)).trans (mul_one _).le)

variable {k : ℕ}

/-- If the other layers are frozen at a point outside the exceptional
hypersurface, at most D |U| pairs can take a walk back to the hypersurface. -/
theorem update_zeros {Q : MvPolynomial (Fin k × Bool) ℂ} {w : Fin k → ℂ × ℂ}
    (hw : eval (coords w) Q ≠ 0) (j : Fin k) (U : Finset ℂ) :
    ((U ×ˢ U).filter (fun p => eval (coords (Function.update w j p)) Q = 0)).card ≤
      Q.totalDegree * U.card := by
  let f : Fin k × Bool → MvPolynomial (Fin 2) ℂ :=
    fun ib => if ib.1 = j then X (if ib.2 then 1 else 0) else C (coords w ib)
  have hf : ∀ i, (f i).totalDegree ≤ 1 := by
    intro i
    dsimp [f]
    split <;> simp
  have he (p : ℂ × ℂ) :
      eval (coords (Function.update w j p)) Q = eval ![p.1,p.2] (aeval f Q) := by
    rw [aeval_eq_bind₁, ← aeval_eq_eval, ← aeval_eq_eval, aeval_bind₁]
    congr 2
    funext ⟨i,b⟩
    by_cases h : i = j <;> cases b <;> simp [f, coords, h, Function.update_of_ne]
  have hn : aeval f Q ≠ 0 := by
    intro hz
    have h := he (w j)
    rw [Function.update_eq_self, hz, map_zero] at h
    exact hw h
  simp_rw [he]
  exact (pair_zeros U hn).trans (Nat.mul_le_mul_right _ (linear_substitution_degree Q _ hf))

end ES
