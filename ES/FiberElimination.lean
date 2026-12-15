import Mathlib

/-!
A projection bound for the common zero set of two ternary polynomials.
Eliminate the first variable over the fraction field in the other two.
The Sylvester determinant lives over the polynomial ring, so its identity
can still be specialized when one or both leading coefficients vanish.
-/

namespace ES.Elimination

open MvPolynomial

theorem resultant_ne {R : Type} [CommRing R] [IsDomain R] [IsGCDMonoid R]
    {f g : Polynomial R} (hf : Irreducible f) (hn : f.natDegree ≠ 0) (hfg : ¬ f ∣ g) :
    f.resultant g ≠ 0 := by
  let K := FractionRing R
  have hp := hf.isPrimitive hn
  have hir : Irreducible (f.map (algebraMap R K)) :=
    hp.irreducible_iff_irreducible_map_fraction_map.mp hf
  have hc : IsCoprime (f.map (algebraMap R K)) (g.map (algebraMap R K)) :=
    hir.coprime_iff_not_dvd.mpr fun h => hfg (hp.dvd_of_fraction_map_dvd_fraction_map h)
  have h := Polynomial.resultant_ne_zero _ _ hc
  rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R K),
    Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R K),
    Polynomial.resultant_map_map] at h
  exact fun he => h (by rw [he, map_zero])

theorem det_degree {n d : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin 2) ℂ))
    (hM : ∀ i j, (M i j).totalDegree ≤ d) : M.det.totalDegree ≤ n * d := by
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  rw [← map_intCast (C : ℂ →+* MvPolynomial (Fin 2) ℂ)]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => hM (σ i) i)

theorem coeff_le {F : MvPolynomial (Fin 3) ℂ} {d : ℕ} (h : F.totalDegree ≤ d)
    (i : ℕ) : ((finSuccEquiv ℂ 2 F).coeff i).totalDegree ≤ d := by
  by_cases hi : (finSuccEquiv ℂ 2 F).coeff i = 0
  · simp [hi]
  exact (Nat.le_add_right _ i).trans ((totalDegree_coeff_finSuccEquiv_add_le F i hi).trans h)

private theorem resultant_degree {F G : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hf : F.totalDegree ≤ d) (hg : G.totalDegree ≤ d) :
    ((finSuccEquiv ℂ 2 F).resultant (finSuccEquiv ℂ 2 G)).totalDegree ≤ (d + d) * d := by
  apply le_trans (det_degree _ (d := d) ?_)
  · apply Nat.mul_le_mul_right
    simp only [natDegree_finSuccEquiv]
    exact Nat.add_le_add ((degreeOf_le_totalDegree F _).trans hf)
      ((degreeOf_le_totalDegree G _).trans hg)
  · intro i j
    induction j using Fin.addCases <;> simp only [Polynomial.sylvester, Matrix.of_apply,
      Fin.addCases_left, Fin.addCases_right] <;> split
    · exact coeff_le hg _
    · simp
    · exact coeff_le hf _
    · simp

/-- Project away X. The resultant cannot vanish identically by Gauss's lemma. -/
theorem eliminate {F G : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hir : Irreducible F) (hx : F.degreeOf 0 ≠ 0) (hfg : ¬ F ∣ G)
    (hf : F.totalDegree ≤ d) (hg : G.totalDegree ≤ d) :
    ∃ R : MvPolynomial (Fin 2) ℂ, R ≠ 0 ∧ R.totalDegree ≤ (d+d)*d ∧
      ∀ x y z, eval ![x,y,z] F = 0 → eval ![x,y,z] G = 0 → eval ![y,z] R = 0 := by
  let e := finSuccEquiv ℂ 2
  have hn : (e F).natDegree ≠ 0 := by rwa [natDegree_finSuccEquiv]
  have hnd : ¬ e F ∣ e G := by
    rintro ⟨p, hp⟩
    exact hfg ⟨e.symm p, e.injective (by rw [map_mul, e.apply_symm_apply, hp])⟩
  refine ⟨(e F).resultant (e G), resultant_ne (hir.map e) hn hnd, resultant_degree hf hg, ?_⟩
  intro x y z hF hG
  have hi : ![x,y,z] = Fin.cons x (![y,z] : Fin 2 → ℂ) := by
    funext i
    fin_cases i <;> rfl
  rw [hi, eval_eq_eval_mv_eval'] at hF hG
  obtain ⟨p, q, _, _, he⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    (e F) (e G) le_rfl le_rfl (Or.inl hn)
  have he' := congrArg (fun r => Polynomial.eval x (Polynomial.map (eval ![y,z]) r)) he
  change Polynomial.eval x (Polynomial.map (eval ![y,z]) (e F)) = 0 at hF
  change Polynomial.eval x (Polynomial.map (eval ![y,z]) (e G)) = 0 at hG
  simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, hF, hG, zero_mul, zero_add] using he'.symm

/-- Bound the number of first coordinates whose entire vertical line lies on R. -/
theorem line_count {R : MvPolynomial (Fin 2) ℂ} (hr : R ≠ 0)
    {S : Finset ℂ} (hS : ∀ y ∈ S, ∀ z : ℂ, eval ![y,z] R = 0) :
    S.card ≤ R.totalDegree := by
  have h : ∃ u, eval u R ≠ 0 := by
    by_contra! hc
    exact hr (MvPolynomial.funext fun x => by rw [hc x, map_zero])
  obtain ⟨u, hu⟩ := h
  let p := (finSuccEquiv ℂ 1 R).map (eval ![u 1])
  have he (y : ℂ) : eval ![y,u 1] R = Polynomial.eval y p := by
    have heq : ![y,u 1] = Fin.cons y (![u 1] : Fin 1 → ℂ) := by
      funext i
      fin_cases i <;> rfl
    rw [heq, eval_eq_eval_mv_eval']
  have hp : p ≠ 0 := by
    have h' : u = ![u 0,u 1] := by funext i; fin_cases i <;> rfl
    intro heq
    apply hu
    conv_lhs => arg 1; rw [h']
    rw [he, heq, Polynomial.eval_zero]
  refine (Polynomial.card_le_degree_of_subset_roots (p := p) ?_).trans ?_
  · intro y hy
    exact (Polynomial.mem_roots hp).mpr (show Polynomial.eval y p = 0 by
      rw [← he]; exact hS _ hy _)
  · refine Polynomial.natDegree_map_le.trans ?_
    rw [natDegree_finSuccEquiv]
    exact degreeOf_le_totalDegree _ _

end ES.Elimination
