import ES.Relative

/-!
# Arithmetic input and relative point bound (§7)

The input concerns individual complex affine loci, with a field constraint
on the coordinates alone. For a family the exceptional set is chosen once
in the total space, before the parameter and number field are chosen.
-/

noncomputable section
namespace ES
open MvPolynomial UniformBombieriLang
open UniformBombieriLang.DynamicalSetting
open UniformBombieriLang.UniformBounds.GeneralPosition

/-- The explicit specialization of the Lang covering assertion. -/
theorem arithmetic_input_explicit (lang : UniformPoints.PointBounds.Lang) (n d h : ℕ)
    (X : Set (Fin n → ℂ)) (hX : CutOutInWeight d X)
    (K : IntermediateField ℚ ℂ) (hf : FiniteDimensional ℚ K)
    (hk : Module.finrank ℚ K ≤ h) :
    let B := ack 23 (max 1 (max n (max d h)) + 1)
    ∃ C : Set (Set (Fin n → ℂ)), C.encard ≤ B ∧ points (K : Set ℂ) X ⊆ ⋃₀ C ∧
      ∀ Z ∈ C, Z ⊆ X ∧ Irred X Z ∧ CutOutInWeight B Z ∧
        (Z.Nontrivial → ¬ ER.HasCoordinateForms Z) := by
  let σ := max 1 (max n (max d h))
  let F := IntermediateField.adjoin ℚ (∅ : Set ℂ)
  have hFK : F ≤ K := IntermediateField.adjoin_le_iff.mpr (Set.empty_subset _)
  let L := IntermediateField.extendScalars hFK
  have hrank : Module.rank F L ≤ σ := by
    apply (Module.rank_top_le_rank_of_isScalarTower ℚ F L).trans
    change Module.rank ℚ K ≤ _
    rw [← Module.finrank_eq_rank]
    have hl : Module.finrank ℚ K ≤ σ := by unfold σ; omega
    exact_mod_cast hl
  have hempty : AlgebraicIndepOn ℚ id (∅ : Set ℂ) := algebraicIndependent_empty_type
  have hx : CutOutInWeight σ X := by
    obtain ⟨T,ht,he⟩ := hX
    exact ⟨T,fun p hp => (ht p hp).trans (by unfold σ; omega),he⟩
  obtain ⟨C,hC,hcov,hm⟩ := lang ℂ σ n (by unfold σ; omega) ∅ hempty L hrank X hx
  refine ⟨C,hC,?_,?_⟩
  · exact fun _ hy => hcov ⟨hy.1,fun i => (IntermediateField.mem_extendScalars hFK).mpr (hy.2 i)⟩
  intro Z hZ
  obtain ⟨hi,hd,hn⟩ := hm Z hZ
  refine ⟨?_,hi,hd,fun hnt hforms => hn n (hforms.dominates hnt)⟩
  obtain ⟨T,hT⟩ := hi.1
  rw [hT]
  exact fun _ hz => hz.1

/-- Arithmetic input 7.1. The number of irreducible pieces and the degree
of equations defining each are bounded by the same integer. -/
theorem arithmetic_input (lang : UniformBombieriLang.Statement) (n d h : ℕ) :
    ∃ B : ℕ, ∀ X : Set (Fin n → ℂ), CutOutInWeight d X →
      ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → Module.finrank ℚ K ≤ h →
      ∃ C : Set (Set (Fin n → ℂ)), C.encard ≤ B ∧ points (K : Set ℂ) X ⊆ ⋃₀ C ∧
        ∀ Z ∈ C, Z ⊆ X ∧ Irred X Z ∧ CutOutInWeight B Z ∧
          (Z.Nontrivial → ¬ ER.HasCoordinateForms Z) :=
  ⟨ack 23 (max 1 (max n (max d h)) + 1),arithmetic_input_explicit lang.2.1 n d h⟩

private theorem encard_of_finset_bound {α : Type} (A : Set α) (B : ℕ)
    (h : ∀ W : Finset α, (∀ x ∈ W, x ∈ A) → W.card ≤ B) : A.encard ≤ B := by
  by_contra! hn
  have hl : ↑(B+1 : ℕ) ≤ A.encard := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt hn
  obtain ⟨T,hT,he⟩ := Set.exists_subset_encard_eq hl
  have hf := Set.finite_of_encard_eq_coe he
  have hle := h hf.toFinset (fun _ hx => hT (hf.mem_toFinset.mp hx))
  rw [hf.encard_eq_coe_toFinset_card] at he
  have : hf.toFinset.card = B + 1 := by exact_mod_cast he
  omega

variable {ι : Type} {n : ℕ}

/-- The identity projection records every coefficient of the parameter
tuple and every coordinate of the selected affine point. -/
def totalFamily (Y : Set (ι ⊕ Fin n → ℂ)) : Family ι (ι ⊕ Fin n) n := ⟨Y,id⟩

@[simp] theorem totalFamily_image (Y : Set (ι ⊕ Fin n → ℂ)) :
    (totalFamily Y).image = Y := by
  simp [Family.image,totalFamily]

private theorem section_closed {Y : Set (ι ⊕ Fin n → ℂ)}
    (hY : zeroLocus ℂ (vanishingIdeal ℂ Y) = Y) (P : MvPolynomial (ι ⊕ Fin n) ℂ) :
    let E := {y ∈ Y | eval y P = 0}
    zeroLocus ℂ (vanishingIdeal ℂ E) = E := by
  intro E
  ext y
  rw [mem_zeroLocus_iff]
  constructor
  · intro hy
    constructor
    · rw [← hY,mem_zeroLocus_iff]
      exact fun Q hQ => hy Q (mem_vanishingIdeal_iff.mpr fun x hx =>
        mem_vanishingIdeal_iff.mp hQ x hx.1)
    · rw [← aeval_eq_eval]
      exact hy P (mem_vanishingIdeal_iff.mpr fun x hx => by rw [aeval_eq_eval]; exact hx.2)
  · exact fun hy Q hQ => mem_vanishingIdeal_iff.mp hQ y hy

/-- Proposition 7.3. The parameters may be restricted to any affine base
by the equations of the total space. Primality of the vanishing ideal
includes nonemptiness. The bound is on the entire set of points outside
one proper closed subset, uniformly over all fibers and number fields. -/
theorem relative_points [Finite ι] (lang : UniformBombieriLang.Statement)
    (res : ER.RestrictGT) (lim : ER.LimitGT)
    (Y : Set (ι ⊕ Fin n → ℂ)) (hY : zeroLocus ℂ (vanishingIdeal ℂ Y) = Y)
    (hp : (vanishingIdeal ℂ Y).IsPrime) (hg : (totalFamily Y).GenericGT) (h : ℕ) :
    ∃ (E : Set (ι ⊕ Fin n → ℂ)) (B : ℕ), E ⊂ Y ∧
      zeroLocus ℂ (vanishingIdeal ℂ E) = E ∧
      ∀ (s : ι → ℂ) (K : IntermediateField ℚ ℂ), FiniteDimensional ℚ K →
        Module.finrank ℚ K ≤ h →
        (points (K : Set ℂ) {x : Fin n → ℂ | Sum.elim s x ∈ Y} \
          {x | Sum.elim s x ∈ E}).encard ≤ B := by
  obtain ⟨P,B,hP,hB⟩ := (totalFamily Y).relative lang res lim hY (by simpa) hg h
  let E := {y ∈ Y | eval y P = 0}
  refine ⟨E,B,?_,section_closed hY P,?_⟩
  · obtain ⟨y,hy,hn⟩ := hP
    rw [totalFamily_image] at hy
    exact ⟨fun _ hx => hx.1,fun he => hn (he hy).2⟩
  intro s K hf hk
  apply encard_of_finset_bound
  intro W hw
  apply hB s K hf hk W
  intro x hx
  obtain ⟨⟨hy,hxk⟩,hne⟩ := hw x hx
  exact ⟨hy,fun hzero => hne ⟨hy,hzero⟩,hxk⟩

end ES
