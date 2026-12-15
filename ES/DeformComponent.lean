import ES.DeformChain

/-! # Section 6. Transfer for each component with the given chart -/
noncomputable section
namespace ES.Deform
open ES.Cuts IntermediateField UniformBombieriLang.BirationalTypes
variable {k K ι : Type} [Field k] [Field K] [Algebra k K] {L : ℕ}
    [Fintype ι] [DecidableEq ι] {d : Branch k}

/-- The dimension over the four pinned coordinates is at most the number
of interior coordinates, for any generically finite model. -/
theorem relative_finite (k : Type) [Field k] [Algebra k K] (x : Vertex L → K)
    (h : FiniteDimensional (adjoin k (Set.range x)) K) :
    (⊤ : IntermediateField (boundaryField k x) K).FG ∧
    Algebra.trdeg (boundaryField k x) K ≤ ↑(2 * L) := by
  let B := boundaryField k x
  let D := adjoin B (Set.range (ES.Power.coords x))
  have he : D.restrictScalars k = adjoin k (Set.range x) := by
    unfold D B boundaryField
    rw [adjoin_adjoin_left]
    congr 1
    ext a
    constructor
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨i,rfl⟩
      · exact ⟨ES.Power.interior L i,rfl⟩
    · rintro ⟨i,rfl⟩
      by_cases hi : i ∈ boundary
      · exact .inl ⟨⟨i,hi⟩,rfl⟩
      obtain ⟨j,rfl⟩ := ES.Power.interior_exists hi
      exact .inr ⟨j,rfl⟩
  have : FiniteDimensional D K := by
    change FiniteDimensional (D.restrictScalars k) K
    rw [he]
    exact h
  have : Algebra.EssFiniteType B D := essFiniteType_iff.mpr
    (fg_adjoin_of_finite (Set.finite_range _))
  constructor
  · exact fg_top_iff.mpr (Algebra.EssFiniteType.comp B D K)
  · have : Algebra.IsAlgebraic (Algebra.adjoin B (Set.range (ES.Power.coords x))) K :=
      isAlgebraic_adjoin_iff_top.mp (inferInstance : Algebra.IsAlgebraic D K)
    have hu := (Algebra.IsAlgebraic.trdeg_le_cardinalMk B
      (Set.range (ES.Power.coords x))).trans Cardinal.mk_range_le
    simpa using hu

theorem pins_exist (k : Type) [Field k] (L : ℕ) :
    ∃ (T : Type) (_ : Field T) (_ : Algebra k T) (_ : IsAlgClosed T) (b : Vertex L → T),
      AlgebraicIndependent k (fun i : ↥(boundary (L := L)) => b i) := by
  let A := MvPolynomial (Vertex L) k
  let F := FractionRing A
  let T := AlgebraicClosure F
  let φ : A →ₐ[k] T :=
    (IsScalarTower.toAlgHom k F T).comp (IsScalarTower.toAlgHom k A F)
  have hφ : Function.Injective φ :=
    (algebraMap F T).injective.comp (IsFractionRing.injective A F)
  let b : Vertex L → T := φ ∘ MvPolynomial.X
  have hb : AlgebraicIndependent k b :=
    (IsTranscendenceBasis.mvPolynomial _ _).1.map hφ.injOn
  exact ⟨T,inferInstance,inferInstance,inferInstance,b,hb.comp _ Subtype.val_injective⟩

/-- The boundary values may be taken in the algebraic closure of the
function field of freely chosen variables. -/
theorem Chart.transfer [CharZero k] (spec : ER.SpecialGT) (desc : ER.DescendGT)
    (c : Chart d ι) (x : Vertex L → K) (W : Edge L → K) (hc : c.OnComponent x W)
    (hf : FiniteDimensional (adjoin k (Set.range x)) K) :
    GeneralType (boundaryField k x) K := by
  obtain ⟨T,_,_,_,b,hb⟩ := pins_exist k L
  obtain ⟨hfg,hd⟩ := relative_finite k x hf
  exact Chart.transfer_with_pins spec desc c b hb x W hc hfg hd

end ES.Deform
