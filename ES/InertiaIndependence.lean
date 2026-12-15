import ES.InertiaSpecialize

/-!
# Linear independence over the other edge fields

Let `K` be the algebraic closure of the field of one pair of vertices,
and `A` and `B` the algebraic closures of its two axes inside `K`.
For independent remaining vertices `T`, every other edge field is
contained in either `acl(A,T)` or `acl(B,T)`. The specialization below
shows that no new linear relations among elements of `K` arise on
passing from the compositum `AB` to `acl(A,T)acl(B,T)`.
-/

namespace ES.Inertia

open IntermediateField Filter Polynomial

variable {Ω : Type} [Field Ω] [CharZero Ω]

/-- Relative algebraic closure in the ambient field. -/
noncomputable def acl (A : IntermediateField ℚ Ω) : IntermediateField ℚ Ω :=
  (algebraicClosure A Ω).restrictScalars ℚ

theorem mem_acl {A : IntermediateField ℚ Ω} {x : Ω} :
    x ∈ acl A ↔ IsAlgebraic A x := mem_algebraicClosure_iff

/-- Adjoin the new vertex variables and then take relative algebraic closure. -/
noncomputable def withVertices (A : IntermediateField ℚ Ω) (T : Set Ω) :
    IntermediateField ℚ Ω := acl (adjoin ℚ ((A : Set Ω) ∪ T))

section Specialization

variable {D : Type*} (f : Filter D) (σ : D → Ω ≃+* Ω)

/-- Elements whose images eventually belong to `A` form a field. -/
def eventualField (A : IntermediateField ℚ Ω) : IntermediateField ℚ Ω where
  carrier := {x | ∀ᶠ d in f, σ d x ∈ A}
  mul_mem' := by
    intro x y hx hy
    filter_upwards [hx, hy] with d hx hy
    rw [map_mul]
    exact A.mul_mem hx hy
  add_mem' := by
    intro x y hx hy
    filter_upwards [hx, hy] with d hx hy
    rw [map_add]
    exact A.add_mem hx hy
  zero_mem' := Eventually.of_forall fun d => by rw [map_zero]; exact A.zero_mem
  one_mem' := Eventually.of_forall fun d => by rw [map_one]; exact A.one_mem
  inv_mem' := by
    intro x hx
    filter_upwards [hx] with d hx
    rw [map_inv₀]
    exact A.inv_mem hx
  algebraMap_mem' := fun c => Eventually.of_forall fun d => by
    simpa only [eq_ratCast, map_ratCast] using A.algebraMap_mem c

theorem eventualField_mono {A B : IntermediateField ℚ Ω} (h : A ≤ B) :
    eventualField f σ A ≤ eventualField f σ B :=
  fun _ hx => Eventually.mono hx fun _ hmem => h hmem

/-- A polynomial relation specializes to a nonzero relation as soon as all
its coefficients have specialized. Injectivity of the automorphism keeps
the polynomial nonzero. -/
theorem eventualField_acl {A L : IntermediateField ℚ Ω} [IsAlgClosed A]
    (hL : L ≤ eventualField f σ A) : acl L ≤ eventualField f σ A := by
  intro x hx
  obtain ⟨p, hp, hx⟩ := mem_acl.mp hx
  have coeffs : ∀ᶠ d in f, ∀ i ∈ p.support, σ d (p.coeff i) ∈ A :=
    (eventually_all_finset _).mpr fun i _ => hL (p.coeff i).property
  filter_upwards [coeffs] with d hd
  let g := (σ d).toRingHom.comp (algebraMap L Ω)
  have lifts : p.map g ∈ Polynomial.lifts (algebraMap A Ω) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    rw [coeff_map]
    by_cases hi : i ∈ p.support
    · exact ⟨⟨_, hd i hi⟩, rfl⟩
    · simp only [mem_support_iff, not_not] at hi
      exact ⟨0, by rw [hi, map_zero, map_zero]⟩
  obtain ⟨q, hq⟩ := lifts
  change q.map (algebraMap A Ω) = p.map g at hq
  have hq0 : q ≠ 0 := by
    intro heq
    have hne : p.map g ≠ 0 := (Polynomial.map_ne_zero_iff g.injective).mpr hp
    exact hne (by rw [← hq, heq, Polynomial.map_zero])
  have hroot : IsAlgebraic A (σ d x) := by
    refine ⟨q, hq0, ?_⟩
    rw [aeval_def, eval₂_eq_eval_map, hq, eval_map]
    change eval₂ ((σ d).toRingHom.comp (algebraMap L Ω)) ((σ d).toRingHom x) p = 0
    rw [← eval₂_map, eval₂_hom, eval_map, ← aeval_def, hx, map_zero]
  have hmem := mem_algebraicClosure_iff.mpr hroot
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure A Ω), IntermediateField.mem_bot] at hmem
  obtain ⟨a, ha⟩ := hmem
  rw [← ha]
  exact a.property

/-- Specializing a finite dependence works simultaneously for all
coefficients and all vectors involved. -/
theorem linearIndependent_of_eventual [f.NeBot] {A B : IntermediateField ℚ Ω}
    {ι : Type*} {v : ι → Ω} (hv : LinearIndependent A v)
    (hfix : ∀ i, ∀ᶠ d in f, σ d (v i) = v i) (hB : B ≤ eventualField f σ A) :
    LinearIndependent B v := by
  classical
  refine linearIndependent_iff'.mpr ?_
  intro s g hg
  have hf : ∀ᶠ d in f, ∀ i ∈ s, σ d (v i) = v i :=
    (eventually_all_finset _).mpr fun i _ => hfix i
  have hm : ∀ᶠ d in f, ∀ i ∈ s, σ d (g i) ∈ A :=
    (eventually_all_finset _).mpr fun i _ => hB (g i).property
  obtain ⟨d, hd, he⟩ := (hf.and hm).exists
  let a : ι → A := fun i => if h : i ∈ s then ⟨_, he i h⟩ else 0
  have ha (i) (hi : i ∈ s) : (a i : Ω) = σ d (g i) := by simp [a, hi]
  have hz : ∑ i ∈ s, a i • v i = 0 := by
    have hz' := congrArg (σ d) hg
    rw [map_sum, map_zero] at hz'
    refine Eq.trans (Finset.sum_congr rfl ?_) hz'
    intro i hi
    change (a i : Ω) * v i = σ d ((g i : Ω) * v i)
    rw [map_mul, hd i hi, ha i hi]
  intro i hi
  apply Subtype.ext
  apply (σ d).injective
  rw [← ha i hi, linearIndependent_iff'.mp hv s a hz i hi]
  exact (map_zero (σ d)).symm

end Specialization

/-- Specialization over an uncountable common ground field. -/
theorem edge_linearIndependent [IsAlgClosed Ω] {A B K : IntermediateField ℚ Ω}
    [IsAlgClosed A] [IsAlgClosed B] (hA : A ≤ K) (hB : B ≤ K)
    (hU : ¬((A ⊓ B : IntermediateField ℚ Ω) : Set Ω).Countable)
    {T : Set Ω} (hT : T.Finite) (hi : AlgebraicIndepOn K id T)
    {ι : Type*} {v : ι → Ω} (hvK : ∀ i, v i ∈ K)
    (hv : LinearIndependent ↥(A ⊔ B) v) :
    LinearIndependent ↥(withVertices A T ⊔ withVertices B T) v := by
  classical
  let C := ((A ⊓ B : IntermediateField ℚ Ω) : Set Ω)
  have hC : C ⊆ K := fun _ hx => hA hx.1
  have hs (D : Finset K) : ∃ σ : Ω ≃+* Ω,
      (∀ r ∈ D, σ (r : Ω) = r) ∧ Set.MapsTo σ T C := by
    obtain ⟨σ, hσ, hmap⟩ := specialize_vertices K hU hC T hT hi
      (Subtype.val '' (D : Set K)) (D.finite_toSet.image _) (by
        rintro _ ⟨x, _, rfl⟩
        exact x.property)
    exact ⟨σ, fun r hr => hσ _ ⟨r, hr, rfl⟩, hmap⟩
  choose σ hσ hmap using hs
  have hfix (r : Ω) (hr : r ∈ K) : ∀ᶠ d in atTop, σ d r = r := by
    let a : K := ⟨r,hr⟩
    filter_upwards [eventually_ge_atTop ({a} : Finset K)] with d hd
    exact hσ d a (hd (Finset.mem_singleton_self a))
  have hside (L : IntermediateField ℚ Ω) [IsAlgClosed L] (hl : L ≤ K)
      (hc : C ⊆ L) (hu : L ≤ A ⊔ B) :
      withVertices L T ≤ eventualField atTop σ (A ⊔ B) := by
    apply le_trans _ (eventualField_mono atTop σ hu)
    apply eventualField_acl
    apply adjoin_le_iff.mpr
    rintro x (hx | hx)
    · filter_upwards [hfix x (hl hx)] with d hd
      rwa [hd]
    · exact Eventually.of_forall fun d => hc (hmap d hx)
  exact linearIndependent_of_eventual atTop σ hv (fun i => hfix _ (hvK i))
    (sup_le (hside A hA (fun _ hx => hx.1) le_sup_left)
      (hside B hB (fun _ hx => hx.2) le_sup_right))

end ES.Inertia
