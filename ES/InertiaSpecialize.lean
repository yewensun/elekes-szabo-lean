import Mathlib

/-!
# Specializing independent vertex coordinates to fresh constants

This gives a field-theoretic route to the independence in Section 5, over an
uncountable ground field. Work in an algebraically closed overfield. Given
a finite list of elements to fix, the list uses only a countable amount of
data over the prime field. A fresh constant can therefore replace each extra
transcendental vertex coordinate by an automorphism. The automorphism may
move constants that were not in the list.
-/

namespace ES.Inertia

open IntermediateField Cardinal

section Swap

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]

/-- Extend a permutation of a transcendence basis, keeping all coefficients fixed. -/
theorem permute_basis {M : Type} [Field M] [Algebra M Ω]
    {I : Type} {x : I → Ω} (h : IsTranscendenceBasis M x) (p : Equiv.Perm I) :
    ∃ σ : Ω ≃+* Ω, (∀ c, σ (algebraMap M Ω c) = algebraMap M Ω c) ∧
      ∀ i, σ (x i) = x (p i) := by
  let R := Algebra.adjoin M (Set.range x)
  let e : R ≃ₐ[M] R := h.1.aevalEquiv.symm.trans
    ((MvPolynomial.renameEquiv M p).trans h.1.aevalEquiv)
  let : IsAlgClosure R Ω := IsAlgClosed.isAlgClosure_of_transcendence_basis x h
  let σ := IsAlgClosure.equivOfEquiv Ω Ω e.toRingEquiv
  have he (r : R) : σ (algebraMap R Ω r) = algebraMap R Ω (e r) :=
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω e.toRingEquiv r
  refine ⟨σ, ?_, ?_⟩
  · intro c
    simpa only [e.commutes, ← IsScalarTower.algebraMap_apply] using he (algebraMap M R c)
  · intro i
    have hx (j : I) : algebraMap R Ω (h.1.aevalEquiv (MvPolynomial.X j)) = x j :=
      (h.1.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X _ _)
    have heq : e (h.1.aevalEquiv (MvPolynomial.X i)) = h.1.aevalEquiv (MvPolynomial.X (p i)) := by
      simp [e]
    exact (congrArg σ (hx i).symm).trans ((he _).trans
      ((congrArg (algebraMap R Ω) heq).trans (hx (p i))))

theorem swap_independent {M : Type} [Field M] [Algebra M Ω]
    {t c : Ω} (ht : Transcendental M t) (hc : Transcendental (adjoin M {t}) c) :
    ∃ σ : Ω ≃+* Ω, (∀ r, σ (algebraMap M Ω r) = algebraMap M Ω r) ∧ σ t = c := by
  classical
  have h : AlgebraicIndepOn M id ({t} : Set Ω) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have h' : AlgebraicIndepOn M id (insert c {t}) := h.insert (by
    rw [Set.image_id]
    exact transcendental_adjoin_iff.mp hc)
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_superset h'
  let a : s := ⟨t, hs (by simp)⟩
  let b : s := ⟨c, hs (by simp)⟩
  obtain ⟨σ, hfix, hσ⟩ := permute_basis hb (Equiv.swap a b)
  refine ⟨σ, hfix, ?_⟩
  simpa only [Equiv.swap_apply_left] using hσ a

end Swap

variable {Ω : Type} [Field Ω] [CharZero Ω]

omit [CharZero Ω] in
/-- The uncountable set `C` provides a fresh transcendental over a
countable subfield. -/
theorem fresh_constant (M : Type) [Field M] [Algebra M Ω] (hM : #M ≤ ℵ₀)
    {C : Set Ω} (hC : ¬C.Countable) :
    ∃ c ∈ C, Transcendental M c := by
  by_contra! h
  apply hC
  have hle : #(algebraicClosure M Ω) ≤ ℵ₀ :=
    (Algebra.IsAlgebraic.cardinalMk_le_max M _).trans (sup_le hM le_rfl)
  have hc : ((algebraicClosure M Ω : IntermediateField M Ω) : Set Ω).Countable :=
    mk_le_aleph0_iff.mp hle
  exact hc.mono fun x hx => mem_algebraicClosure_iff.mpr (not_not.mp (h x hx))

variable [IsAlgClosed Ω]

/-- Swap one transcendental variable for a fresh constant, fixing the
finite list `D`. -/
theorem specialize_one {C : Set Ω} (hC : ¬C.Countable) (D : Set Ω) (hD : D.Finite)
    (t : Ω) (ht : Transcendental (adjoin ℚ D) t) :
    ∃ σ : Ω ≃+* Ω, (∀ r ∈ D, σ r = r) ∧ σ t ∈ C := by
  let M := adjoin ℚ D
  have hm : #M ≤ ℵ₀ := (cardinalMk_adjoin_le ℚ D).trans
    (sup_le (sup_le (mk_le_aleph0_iff.mpr inferInstance)
      (mk_le_aleph0_iff.mpr hD.countable)) le_rfl)
  have hm' : #(adjoin M ({t} : Set Ω)) ≤ ℵ₀ := (cardinalMk_adjoin_le M _).trans
    (sup_le (sup_le hm (mk_le_aleph0_iff.mpr (Set.countable_singleton _))) le_rfl)
  obtain ⟨c, hc, hct⟩ := fresh_constant _ hm' hC
  obtain ⟨σ, hfix, htc⟩ := swap_independent ht hct
  exact ⟨σ, fun r hr => hfix ⟨r, subset_adjoin ℚ D hr⟩, htc.symm ▸ hc⟩

omit [IsAlgClosed Ω] in
theorem trans_of_subfield {M N : IntermediateField ℚ Ω} (hMN : M ≤ N)
    {t : Ω} (ht : Transcendental N t) : Transcendental M t := by
  let : Algebra M N := (inclusion hMN).toAlgebra
  let : IsScalarTower M N Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Transcendental.of_tower_top M ht

set_option maxHeartbeats 700000 in
/-- Specialize all remaining vertices while fixing any finite subset of
the field `K` of the distinguished edge. -/
theorem specialize_vertices (K : IntermediateField ℚ Ω) {C : Set Ω} (hC : ¬C.Countable)
    (hCK : C ⊆ K) (T : Set Ω) (hT : T.Finite) (hind : AlgebraicIndepOn K id T)
    (D : Set Ω) (hD : D.Finite) (hDK : D ⊆ K) :
    ∃ σ : Ω ≃+* Ω, (∀ r ∈ D, σ r = r) ∧ Set.MapsTo σ T C := by
  classical
  induction T, hT using Set.Finite.induction_on generalizing D with
  | empty => exact ⟨RingEquiv.refl _, fun _ _ => rfl, fun _ h => by cases h⟩
  | @insert t T ht hfin ih =>
    obtain ⟨hrest, ht'⟩ := (AlgebraicIndepOn.insert_iff ht).mp hind
    rw [Set.image_id] at ht'
    let M := adjoin ℚ (D ∪ T)
    let N := (adjoin K T).restrictScalars ℚ
    have hMN : M ≤ N := by
      apply adjoin_le_iff.mpr
      rintro r (hr | hr)
      · exact (adjoin K T).algebraMap_mem ⟨r, hDK hr⟩
      · exact subset_adjoin K T hr
    have htN : Transcendental (adjoin K T) t :=
      (transcendental_adjoin_iff (F := K) (s := T) (x := t)).mpr ht'
    have htM : Transcendental M t := trans_of_subfield hMN htN
    obtain ⟨σ, hσ, hc⟩ := specialize_one hC _ (hD.union hfin) t htM
    obtain ⟨τ, hτ, hτT⟩ := ih hrest (insert (σ t) D) (hD.insert _)
      (Set.insert_subset (hCK hc) hDK)
    refine ⟨σ.trans τ, fun r hr => ?_, ?_⟩
    · rw [RingEquiv.trans_apply, hσ r (.inl hr)]
      exact hτ r (Set.mem_insert_of_mem _ hr)
    · rintro r (rfl | hr)
      · rw [RingEquiv.trans_apply, hτ _ (Set.mem_insert _ _)]
        exact hc
      · rw [RingEquiv.trans_apply, hσ r (.inr hr)]
        exact hτT hr

end ES.Inertia
