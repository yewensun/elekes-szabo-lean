import ES.Family
import ES.WalkStep

/-! The fixed exceptional locus in §7. A hypothetical dense union yields
an ultrafilter on marked bad subvarieties. General type of the generic
fiber then contradicts the specialization of failure of general type. -/
noncomputable section
namespace ES.Family
open Filter MvPolynomial IntermediateField
open UniformBombieriLang UniformBombieriLang.BirationalTypes
open UniformBombieriLang.DynamicalSetting UniformBombieriLang.UniformBounds.GeneralPosition
variable {ι ρ : Type} {n : ℕ} (f : Family ι ρ n)


theorem no_generic_bad (res : ER.RestrictGT) (lim : ER.LimitGT)
    (hg : f.GenericGT) {I : Type} (U : Ultrafilter I) (B : ℕ)
    (s : I → ι → ℂ) (x : I → Fin n → ℂ) (hb : ∀ i, f.Bad B (s i) (x i))
    (ht : ∀ P, f.Test P → ∀ᶠ i in (U : Filter I),
      eval ((Sum.elim (s i) (x i)) ∘ f.proj) P ≠ 0) : False := by
  choose Z hi hd hn hx using hb
  obtain ⟨E,_,_,ξ,hgen,hξ,hnot⟩ := lim U (B := B) Z
    (Eventually.of_forall fun i => ⟨⟨_,hi i⟩, hd i, hn i⟩)
  let alg : Algebra ℂ E := ((algebraMap (Ultra U) E).comp (algebraMap ℂ (Ultra U))).toAlgebra
  let tower : IsScalarTower ℂ (Ultra U) E := IsScalarTower.of_algebraMap_eq' rfl
  apply hnot
  refine @moving ι n res (Ultra U) E _ _ _ alg _ tower (lift U s) ξ hgen ?_
  apply hg
  · intro P hP
    rw [← @plug_eval ι n (Ultra U) E _ _ _ alg _ tower (lift U s) ξ, hξ]
    intro z hz
    apply (lift_plug U s z P).mpr
    filter_upwards [hz] with i hzi
    rw [← aeval_eq_eval]
    exact mem_vanishingIdeal_iff.mp hP _ (f.sub_fiber (hi i) hzi)
  · intro P hP he
    rw [← aeval_rename, ← @plug_eval ι n (Ultra U) E _ _ _ alg _ tower (lift U s) ξ, hξ] at he
    have hw := (lift_plug U s x _).mp (he x (Eventually.of_forall hx))
    obtain ⟨i,hz,hnz⟩ := (hw.and (ht P hP)).exists
    exact hnz (by rwa [eval_rename] at hz)

theorem test_iff (P : MvPolynomial ρ ℂ) :
    f.Test P ↔ P ∉ vanishingIdeal ℂ f.image := by
  simp only [Test, mem_vanishingIdeal_iff, aeval_eq_eval, not_forall, exists_prop]

/-- A single nonzero test excludes every bad marked point, simultaneously
over all parameters and over all subvarieties of the prescribed weight. -/
theorem exceptional (res : ER.RestrictGT) (lim : ER.LimitGT)
    (hp : (vanishingIdeal ℂ f.image).IsPrime) (hg : f.GenericGT) (B : ℕ) :
    ∃ P, f.Test P ∧ ∀ s x, f.Bad B s x →
      eval ((Sum.elim s x) ∘ f.proj) P = 0 := by
  classical
  by_contra! he
  let T := {P : MvPolynomial ρ ℂ // f.Test P}
  let R (t : Finset T) := ∏ P ∈ t, P.val
  have hr (t : Finset T) : f.Test (R t) := by
    rw [test_iff]
    intro h
    obtain ⟨p, -, hmem⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact (f.test_iff p.val).mp p.property hmem
  choose s x hb hx using fun t => he _ (hr t)
  apply f.no_generic_bad res lim hg (Ultrafilter.of (atTop : Filter (Finset T))) B s x hb
  intro P hP
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  let p : T := ⟨P,hP⟩
  filter_upwards [eventually_ge_atTop ({p} : Finset T)] with t ht
  have h := hx t
  unfold R at h
  rw [map_prod, Finset.prod_ne_zero_iff] at h
  exact h p (Finset.singleton_subset_iff.mp ht)

/-- Finite generation of the vanishing ideal gives a uniform bound on
the equations of the fibers, including non-reduced specializations. -/
theorem bounded [Finite ι] (hY : zeroLocus ℂ (vanishingIdeal ℂ f.Y) = f.Y) (h : ℕ) :
    ∃ b, h ≤ b ∧ ∀ s, CutOutInWeight b (f.fiber s) := by
  classical
  obtain ⟨t,ht⟩ := Ideal.fg_of_isNoetherianRing (vanishingIdeal ℂ f.Y)
  have eq : Ideal.span (↑t : Set (MvPolynomial (ι ⊕ Fin n) ℂ)) = vanishingIdeal ℂ f.Y := ht
  rw [← eq, zeroLocus_span] at hY
  refine ⟨max h (t.sup totalDegree), le_max_left _ _, fun s => ⟨plug s '' ↑t, ?_, ?_⟩⟩
  · rintro _ ⟨P,hP,rfl⟩
    refine (linear_substitution_degree P (Sum.elim (C ∘ s) X) ?_).trans
      ((Finset.le_sup (f := totalDegree) hP).trans (le_max_right _ _))
    rintro (i|j) <;> simp
  · ext x
    change Sum.elim s x ∈ f.Y ↔ _
    rw [← hY]
    simp only [Set.mem_ofPred_eq, Set.forall_mem_image, ← aeval_eq_eval, plug_eval]
    rfl

/-- Proposition 7.3 with an optional projection. Neither the number field nor
the fiber parameter enters the choice of the polynomial or of the bound. -/
theorem relative [Finite ι] (lang : Statement) (res : ER.RestrictGT) (lim : ER.LimitGT)
    (hY : zeroLocus ℂ (vanishingIdeal ℂ f.Y) = f.Y)
    (hp : (vanishingIdeal ℂ f.image).IsPrime) (hg : f.GenericGT) (h : ℕ) :
    ∃ P M, f.Test P ∧ ∀ (s : ι → ℂ) (K : IntermediateField ℚ ℂ),
      FiniteDimensional ℚ K → Module.finrank ℚ K ≤ h →
      ∀ W : Finset (Fin n → ℂ), (∀ x ∈ W, x ∈ f.fiber s ∧
        eval ((Sum.elim s x) ∘ f.proj) P ≠ 0 ∧ ∀ i, x i ∈ K) → W.card ≤ M := by
  obtain ⟨b,hb,hd⟩ := f.bounded hY (h+n+1)
  obtain ⟨P,hp',hP⟩ := f.exceptional res lim hp hg (ack 23 (b+1))
  refine ⟨P, ack 23 (b+1), hp', ?_⟩
  intro s K hf hk W hw
  apply lang_off_exception lang hf (hk.trans (show h ≤ b by omega)) (by omega)
    (by omega) (f.fiber s) {x | eval ((Sum.elim s x) ∘ f.proj) P = 0} (hd s) _ W hw
  intro Z hi hdeg hn
  by_cases hs : Z.Subsingleton
  · exact Or.inl hs
  right
  have hbad : ¬ ER.HasCoordinateForms Z :=
    fun hz => hn n (hz.dominates (Set.not_subsingleton_iff.mp hs))
  exact fun x hx => hP s x ⟨Z,hi,hdeg,hbad,hx⟩

end ES.Family
