import ES.Fiber

/-!
## Projected pairs and the original incidence count (§8)

An orientation is allowed to depend on the surface. Relabelling the box
and polynomial together identifies solutions. The witness in the projected
estimate can lie anywhere in the common field. The exceptional vertical
fibers cost at most a linear term, absorbed uniformly for every N.
-/

namespace ES

open MvPolynomial Finset

def OrientedBound : Prop :=
  ∀ d h : ℕ, 0 < d → 0 < h → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ F : Poly, Surface d F → ∃ σ : Equiv.Perm (Fin 3),
    ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → Module.finrank ℚ K ≤ h →
    ∀ (N : ℕ) (A B : Finset ℂ), A.card ≤ N → B.card ≤ N → Within K A → Within K B →
      ((witnessed (rename σ F) K A B).card : ℝ) ≤ c * (N : ℝ) ^ (3/2 + ε)

theorem AllVariables.rename {F : Poly} (h : AllVariables F) (σ : Equiv.Perm (Fin 3)) :
    AllVariables (MvPolynomial.rename σ F) := by
  intro j
  obtain ⟨i, rfl⟩ := σ.surjective j
  rw [pderiv_rename σ.injective]
  exact (rename_injective _ σ.injective).ne (h i) |>.trans_eq (map_zero _)

/-- Inject the original triples into the box in the new order. -/
theorem incidences_rename_le (F : Poly) (σ : Equiv.Perm (Fin 3))
    (S : Fin 3 → Finset ℂ) :
    incidences F (S 0) (S 1) (S 2) ≤
      incidences (rename σ F) (S (σ.symm 0)) (S (σ.symm 1)) (S (σ.symm 2)) := by
  let v := fun p : ℂ × ℂ × ℂ => ![p.1,p.2.1,p.2.2]
  let f := fun p => (v p (σ.symm 0), v p (σ.symm 1), v p (σ.symm 2))
  have hinv (p : ℂ × ℂ × ℂ) : v (f p) ∘ σ = v p := by
    have : v (f p) = v p ∘ σ.symm := by funext i; fin_cases i <;> rfl
    rw [this]
    funext i
    simp
  unfold incidences
  apply card_le_card_of_injOn f
  · intro p hp
    obtain ⟨hp, hz⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    obtain ⟨hb, hc⟩ := mem_product.mp hb
    have hv (i : Fin 3) : v p i ∈ S i := by
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hv _, mem_product.mpr ⟨hv _, hv _⟩⟩, ?_⟩
    change eval (v (f p)) (rename σ F) = 0
    rw [eval_rename, hinv]
    exact hz
  · intro p _ q _ h
    have he : v p = v q := by rw [← hinv p, h, hinv]
    exact Prod.ext (congrFun he 0) (Prod.ext (congrFun he 1) (congrFun he 2))

theorem incidences_le_witnessed {F : Poly} {d N : ℕ} (hir : Irreducible F)
    (hv : AllVariables F) (hd : F.totalDegree ≤ d)
    {K : IntermediateField ℚ ℂ} {A B C : Finset ℂ} (hC : C.card ≤ N) (hc : Within K C) :
    incidences F A B C ≤ d * (witnessed F K A B).card + fiberCost d * N := by
  refine (incidences_le_pairs hir hv hd hC).trans ?_
  classical
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro p hp
  obtain ⟨hxy, z, hz, hsol⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hxy, z, hc z hz, hsol⟩

theorem numberField_of_oriented (h : OrientedBound) : NumberFieldES := by
  intro d l hd hl ε he
  obtain ⟨c, hc, hu⟩ := h d l hd hl ε he
  refine ⟨d * c + fiberCost d, by positivity, ?_⟩
  intro F hF K hK hk N A B C hA hB hC ha hb hc'
  obtain ⟨σ, hs⟩ := hu F hF
  let S : Fin 3 → Finset ℂ := ![A,B,C]
  have hsize (i : Fin 3) : (S i).card ≤ N := by
    fin_cases i
    · exact hA
    · exact hB
    · exact hC
  have hfield (i : Fin 3) : Within K (S i) := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc'
  have hi : Irreducible (rename σ F) := hF.1.map (renameEquiv ℂ σ)
  have hv := hF.2.1.rename σ
  have ht := (totalDegree_rename_le σ F).trans hF.2.2.1
  have hproj := (incidences_rename_le F σ S).trans
    (incidences_le_witnessed hi hv ht (hsize _) (hfield _))
  have hbnd := hs K hK hk N (S (σ.symm 0)) (S (σ.symm 1))
    (hsize _) (hsize _) (hfield _) (hfield _)
  have hlin : (N : ℝ) ≤ (N : ℝ)^(3/2 + ε) := by
    rcases N.eq_zero_or_pos with rfl | hn
    · simp only [Nat.cast_zero]; exact Real.zero_rpow_nonneg _
    · have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hn
      exact (Real.rpow_one _).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
  have hcast := Nat.cast_le (α := ℝ) |>.mpr hproj
  push_cast at hcast
  refine hcast.trans ?_
  rw [add_mul, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hbnd (by positivity))
    (mul_le_mul_of_nonneg_left hlin (by positivity))

theorem integer_of_numberField (h : NumberFieldES) : IntegerES := by
  intro d hd ε he
  obtain ⟨c, hc, hu⟩ := h d 1 hd one_pos ε he
  refine ⟨c, hc, ?_⟩
  intro F hF N A B C hA hB hC
  have hmem (S : Finset ℤ) : Within ⊥ (integers S) := by
    intro x hx
    obtain ⟨n, _, rfl⟩ := mem_image.mp hx
    exact IntermediateField.intCast_mem _ n
  exact hu F hF ⊥ inferInstance IntermediateField.finrank_bot.le N _ _ _
    (card_image_le.trans hA) (card_image_le.trans hB) (card_image_le.trans hC)
    (hmem A) (hmem B) (hmem C)

end ES
