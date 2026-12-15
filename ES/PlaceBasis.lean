import ES.MixedResidue
import ES.MixedField
import ES.DeformField

/-!
# Local derivations on a mixed divisor (§6)

A varying residue coordinate and a uniformizer form a separating
transcendence basis. The two dual derivations preserve the entire DVR.
-/

noncomputable section
namespace ES.Branch
open ER.DiscreteOrder IsLocalRing IntermediateField

variable {E : Type} [Field E] [Algebra ℂ E] {O : ValuationSubring E}
    [IsDiscreteValuationRing O] [Algebra ℂ O] [IsScalarTower ℂ O E]

omit [IsDiscreteValuationRing O] in
/-- A varying coordinate descends to a transcendental residue. The field it
generates is contained in the local ring. -/
theorem varying_field {y : O} (hy : Varies O (y:E)) :
    AlgebraicIndependent ℂ (fun _ : Unit => (y:E)) ∧
      ∀ a : adjoin ℂ (Set.range fun _ : Unit => (y:E)), (a:E) ∈ O := by
  have hfield : AlgebraicIndependent ℂ (fun _ : Unit => residue O y) :=
    algebraicIndependent_unique_type_iff.mpr (transcendental_residue y hy)
  apply ES.Deform.independent_of_reduction (residue O) (by infer_instance) _ _ hfield
  · intro c
    rw [IsScalarTower.algebraMap_apply ℂ O E,IsScalarTower.algebraMap_apply ℂ O (ResidueField O)]
    exact ⟨(algebraMap ℂ O c).property,rfl⟩
  · exact fun _ => ⟨y.property,rfl⟩

theorem local_basis {y W : O} (hdeg : Algebra.trdeg ℂ E ≤ Cardinal.mk (Fin 2))
    (hy : Varies O (y:E)) (hW : Irreducible W) :
    IsTranscendenceBasis ℂ ![(y:E),(W:E)] := by
  obtain ⟨h₁,h₂⟩ := varying_field hy
  have hn : (W:E)⁻¹ ∉ O := by
    rw [← w_pos_iff,w_inv,w_uniformizer O hW]
    decide
  let y' := fun _ : Unit => (y:E)
  have ht : Transcendental (adjoin ℂ (Set.range y')) (W:E) :=
    ES.Deform.transcendental_of_pole h₂ hn
  have hi : AlgebraicIndependent (Algebra.adjoin ℂ (Set.range y')) (fun _ : Unit => (W:E)) :=
    algebraicIndependent_adjoin_iff.mp (algebraicIndependent_unique_type_iff.mpr ht)
  let f : Fin 2 → Unit ⊕ Unit := ![.inr (), .inl ()]
  have hf : Function.Injective f := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp [f] at *
  have he : ![(y:E),(W:E)] = (Sum.elim (fun _ : Unit => (W:E)) y') ∘ f := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact ((h₁.sumElim hi).comp f hf).isTranscendenceBasis_of_trdeg_le_of_finite hdeg

omit [IsDiscreteValuationRing O] in
theorem restrict_derivation (D : Derivation ℂ E E) (hd : Regular O D) :
    ∃ d : Derivation ℂ O O, ∀ x : O, (d x : E) = D (x:E) := by
  let f : O →ₗ[ℂ] O := {
    toFun x := ⟨D (x:E), hd _ x.property⟩
    map_add' x y := Subtype.ext (D.map_add (x:E) (y:E))
    map_smul' c x := by
      apply Subtype.ext
      change D (algebraMap O E (c • x)) = algebraMap O E (c • (⟨D (x:E), hd _ x.property⟩ : O))
      rw [Algebra.smul_def, Algebra.smul_def,map_mul (algebraMap O E), map_mul (algebraMap O E),
        ← IsScalarTower.algebraMap_apply,D.leibniz,D.map_algebraMap,smul_zero,add_zero,smul_eq_mul]
      rfl }
  have hl (a b : O) : f (a * b) = a • f b + b • f a := by
    apply Subtype.ext
    change D ((a:E) * (b:E)) = (a:E) * D (b:E) + (b:E) * D (a:E)
    rw [D.leibniz,smul_eq_mul,smul_eq_mul]
  exact ⟨Derivation.mk' f hl,fun _ => rfl⟩

theorem local_dual {y W : O} (hdeg : Algebra.trdeg ℂ E ≤ Cardinal.mk (Fin 2))
    (hO : CurvePlace O) (hy : Varies O (y:E)) (hW : Irreducible W) :
    ∃ D U : Derivation ℂ E E, D (y:E) = 1 ∧ D (W:E) = 0 ∧
      U (y:E) = 0 ∧ U (W:E) = 1 ∧ Regular O D ∧ Regular O U ∧ Tangent O D := by
  have hb := local_basis hdeg hy hW
  obtain ⟨D,hD,_⟩ := ER.FormFrame.exists_derivation hb (![1,0] : Fin 2 → E)
  obtain ⟨U,hU,_⟩ := ER.FormFrame.exists_derivation hb (![0,1] : Fin 2 → E)
  have hd : D (y:E) = 1 := hD 0
  have hw : D (W:E) = 0 := hD 1
  have hu : U (y:E) = 0 := hU 0
  have hv : U (W:E) = 1 := hU 1
  have hn : w O (W:E) ≠ 0 := by rw [w_uniformizer O hW]; decide
  have hr := hO.regular (D := D) hy (by rw [hd]; exact O.one_mem) hn (by simp [hw])
  refine ⟨D,U,hd,hw,hu,hv,hr,hO.regular hy (by rw [hu]; exact O.zero_mem) hn ?_,?_⟩
  · rw [hv,one_div,w_inv,w_uniformizer O hW]
    decide
  · exact (hr.dichotomy hO).resolve_right (fun h => by simpa [hw] using h _ hn)

end ES.Branch
