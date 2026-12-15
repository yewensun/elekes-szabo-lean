import ES.Fiber

/-!
§§5,8. The single-edge open set over which the Z-coordinate has
exactly deg_Z(F) distinct geometric choices, with a uniform degree bound
for the excluded plane curve. Additional open conditions may be imposed
by multiplying the equation of this curve by another polynomial.
-/

noncomputable section
namespace ES.Fiber
open MvPolynomial

/-- Nonvanishing keeps both the leading coefficient and the discriminant nonzero. -/
def edgeOpen (F : Poly) : MvPolynomial (Fin 2) ℂ :=
  let f := inZ F
  rename Fin.revPerm (f.leadingCoeff * f.resultant f.derivative)

theorem inZ_degree (F : Poly) : (inZ F).natDegree = F.degreeOf 2 := by
  rw [inZ, natDegree_finSuccEquiv]
  exact degreeOf_rename_of_injective Fin.revPerm.injective (2 : Fin 3)

theorem edgeOpen_ne {F : Poly} (hir : Irreducible F) (hv : AllVariables F) : edgeOpen F ≠ 0 := by
  have hi : Irreducible (inZ F) := (hir.map (renameEquiv ℂ Fin.revPerm)).map (finSuccEquiv ℂ 2)
  have hn : (inZ F).natDegree ≠ 0 := (inZ_degree F).symm ▸ degree_ne hv 2
  have hnd : ¬ inZ F ∣ (inZ F).derivative := fun h =>
    (Polynomial.natDegree_derivative_lt hn).not_ge
      (Polynomial.natDegree_le_of_dvd h (Polynomial.derivative_ne_zero.mpr hn))
  have h := mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hi.ne_zero)
    (Elimination.resultant_ne hi hn hnd)
  simpa only [edgeOpen, map_zero] using
    (rename_injective _ (Fin.revPerm (n := 2)).injective).ne h

theorem edgeOpen_degree {F : Poly} {d : ℕ} (hd : F.totalDegree ≤ d) :
    (edgeOpen F).totalDegree ≤ d + (d+d)*d := by
  have hc (i : ℕ) : ((inZ F).coeff i).totalDegree ≤ d :=
    Elimination.coeff_le ((totalDegree_rename_le _ _).trans hd) i
  have hn : (inZ F).natDegree ≤ d :=
    (inZ_degree F).le.trans ((degreeOf_le_totalDegree _ _).trans hd)
  refine (totalDegree_rename_le _ _).trans ((totalDegree_mul _ _).trans
    (Nat.add_le_add (hc (inZ F).natDegree) ?_))
  apply le_trans (Elimination.det_degree _ (d := d) ?_)
  · exact Nat.mul_le_mul_right _ (Nat.add_le_add hn
      ((Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hn)))
  · intro i j
    induction j using Fin.addCases <;> simp only [Polynomial.sylvester, Matrix.of_apply,
      Fin.addCases_left, Fin.addCases_right] <;> split
    · rw [Polynomial.coeff_derivative, ← Nat.cast_succ,
        ← map_natCast (C : ℂ →+* MvPolynomial (Fin 2) ℂ)]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, add_zero]
      exact hc _
    · simp
    · exact hc _
    · simp

theorem slice_on_open {F : Poly} {x y : ℂ} (h : eval ![x,y] (edgeOpen F) ≠ 0) :
    (slice F x y).natDegree = F.degreeOf 2 ∧ (slice F x y).Separable := by
  have he : ![x,y] ∘ (Fin.revPerm : Equiv.Perm (Fin 2)) = ![y,x] := by
    funext i
    fin_cases i <;> rfl
  unfold edgeOpen at h
  dsimp only at h
  rw [eval_rename, he, map_mul, mul_ne_zero_iff] at h
  have hn := Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ h.1
  refine ⟨hn.trans (inZ_degree F), ?_⟩
  rw [Polynomial.separable_def]
  by_contra hnc
  have hne : slice F x y ≠ 0 := by
    intro hzero
    have heq := congrArg (fun p : Polynomial ℂ => p.coeff (inZ F).natDegree) hzero
    exact h.1 (by simpa only [slice, Polynomial.coeff_map, Polynomial.coeff_natDegree,
      Polynomial.coeff_zero] using heq)
  have hr := Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hne, hnc⟩
  unfold slice at hr
  rw [Polynomial.natDegree_derivative, hn, ← Polynomial.natDegree_derivative,
    Polynomial.derivative_map, Polynomial.resultant_map_map] at hr
  exact h.2 hr

/-- The sheet count on the open set is the full degree in Z. -/
theorem distinct_sheets {F : Poly} (hv : AllVariables F) {x y : ℂ}
    (h : eval ![x,y] (edgeOpen F) ≠ 0) :
    ∃ Z : Finset ℂ, Z.card = F.degreeOf 2 ∧ ∀ z, z ∈ Z ↔ value F x y z = 0 := by
  obtain ⟨hn, hs⟩ := slice_on_open h
  have he : slice F x y ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hn
    exact degree_ne hv 2 hn.symm
  refine ⟨(slice F x y).roots.toFinset, ?_, ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, hn]
  · intro z
    rw [Multiset.mem_toFinset, Polynomial.mem_roots he, Polynomial.IsRoot, slice_eval]

end ES.Fiber
