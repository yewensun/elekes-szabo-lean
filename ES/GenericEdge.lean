import ES.Statement
import ES.FiberElimination

/-! # Embedding the generic single-edge field into a configuration (§§5,8)

The independent endpoint coordinates preclude any extra polynomial relation
at a chosen root. This is a resultant argument over the plane polynomial
ring. Passing to the residue field of the principal ideal then gives a
simultaneous embedding of the coordinates, extended over algebraic sheets.
-/

noncomputable section
namespace ES
open MvPolynomial IntermediateField

variable {J E : Type} [Field J] [Field E] [Algebra ℂ J] [Algebra ℂ E]
    {F : Poly} {p : Fin 3 → J}

theorem edge_alg (hv : AllVariables F) (x y z : E)
    (hxy : AlgebraicIndependent ℂ ![x,y]) (he : aeval ![x,y,z] F = 0) :
    IsAlgebraic (adjoin ℂ ({x,y} : Set E)) z := by
  by_contra hn
  have ht : Transcendental (adjoin ℂ (Set.range ![x,y])) z := by
    rw [Matrix.range_cons_cons_empty]
    exact hn
  have hz : AlgebraicIndependent (Algebra.adjoin ℂ (Set.range ![x,y])) (fun _ : Unit => z) :=
    algebraicIndependent_adjoin_iff.mp (algebraicIndependent_unique_type_iff.mpr ht)
  let f : Fin 3 → Unit ⊕ Fin 2 := ![.inr 0,.inr 1,.inl ()]
  have hf : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [f] at *
  have hs : ![x,y,z] = Sum.elim (fun _ : Unit => z) ![x,y] ∘ f := by
    funext i; fin_cases i <;> rfl
  rw [hs] at he
  have h0 := algebraicIndependent_iff.mp ((hxy.sumElim hz).comp f hf) F he
  exact hv 2 (by rw [h0,map_zero])

private theorem aeval_rotate (x y z : E) (P : Poly) :
    aeval ![z,x,y] P =
    Polynomial.eval z (Polynomial.map (aeval ![x,y]).toRingHom (finSuccEquiv ℂ 2 P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add P Q hp hq => simp [hp,hq]
  | mul_X P i hp =>
    rw [map_mul,map_mul,Polynomial.map_mul,Polynomial.eval_mul,hp]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [finSuccEquiv_X_zero]
    · rw [finSuccEquiv_X_succ,Polynomial.map_C,Polynomial.eval_C,aeval_X]
      fin_cases j <;> simp


theorem edge_kernel (hi : Irreducible F) (hv : AllVariables F) (x y z : E)
    (hxy : AlgebraicIndependent ℂ ![x,y]) (he : aeval ![x,y,z] F = 0) (P : Poly) :
    aeval ![x,y,z] P = 0 ↔ F ∣ P := by
  refine ⟨?_,fun ⟨Q,h⟩ => by rw [h,map_mul,he,zero_mul]⟩
  intro hp
  by_contra hnd
  let σ := (Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)
  let e := (renameEquiv ℂ σ).trans (finSuccEquiv ℂ 2)
  have eσ : ![z,x,y] ∘ σ = ![x,y,z] := by funext i; fin_cases i <;> rfl
  have hn : (e F).natDegree ≠ 0 := by
    change (finSuccEquiv ℂ 2 (rename σ F)).natDegree ≠ 0
    rw [natDegree_finSuccEquiv,show (0 : Fin 3) = σ 2 by decide,
      degreeOf_rename_of_injective σ.injective]
    apply mem_vars_iff_degreeOf_ne_zero.mp
    by_contra h
    exact hv 2 (pderiv_eq_zero_of_notMem_vars h)
  have hd : ¬e F ∣ e P := by
    rintro ⟨a,ha⟩
    exact hnd ⟨e.symm a,e.injective (by rw [map_mul,e.apply_symm_apply,ha])⟩
  let φ := (aeval ![x,y] (R := ℂ)).toRingHom
  have hz (Q : Poly) (hQ : aeval ![x,y,z] Q = 0) :
      Polynomial.eval z ((e Q).map φ) = 0 := by
    rw [← eσ,← aeval_rename,aeval_rotate] at hQ
    exact hQ
  obtain ⟨a,b,_,_,h⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    (e F) (e P) le_rfl le_rfl (Or.inl hn)
  apply Elimination.resultant_ne (hi.map e) hn hd
  apply algebraicIndependent_iff.mp hxy
  have h' := congrArg (fun r => Polynomial.eval z (Polynomial.map φ r)) h
  change φ ((e F).resultant (e P)) = 0
  simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,hz F he,hz P hp,zero_mul,zero_add] using h'.symm


private theorem kernelEmbedding {ι : Type} (I : Ideal (MvPolynomial ι ℂ)) [I.IsPrime]
    (q : ι → E) (h : ∀ P, aeval q P = 0 ↔ P ∈ I) :
    ∃ g : I.ResidueField →ₐ[ℂ] E,
      ∀ P : MvPolynomial ι ℂ, g (algebraMap _ I.ResidueField P) = aeval q P := by
  refine ⟨Ideal.ResidueField.liftₐ I (aeval q)
    (fun P hP => RingHom.mem_ker.mpr ((h P).mpr hP))
    (fun P hP => isUnit_iff_ne_zero.mpr (fun hz =>
      (Ideal.mem_primeCompl_iff.mp hP) ((h P).mp hz))),?_⟩
  exact Ideal.ResidueField.liftₐ_algebraMap I (aeval q) _ _

/-- Two generic tuples of the same prime ideal determine an embedding
of the generated field. This embedding is extended to any algebraic
extension of its source when the target is algebraically closed. -/
theorem embed_of_same_kernel [IsAlgClosed E] {ι : Type} (r : ι → J) (s : ι → E)
    (h : ∀ P : MvPolynomial ι ℂ, aeval r P = 0 ↔ aeval s P = 0)
    (hj : Algebra.IsAlgebraic (adjoin ℂ (Set.range r)) J) :
    ∃ g : J →ₐ[ℂ] E, ∀ i, g (r i) = s i := by
  let I := RingHom.ker (aeval r (R := ℂ))
  have hi : I.IsPrime := RingHom.ker_isPrime _
  let L := adjoin ℂ (Set.range r)
  let t : ι → L := fun i => ⟨r i,subset_adjoin _ _ (Set.mem_range_self i)⟩
  have ht (P : MvPolynomial ι ℂ) : L.val.toRingHom (aeval t P) = aeval r P := comp_aeval_apply t L.val P
  obtain ⟨f,hf⟩ := kernelEmbedding I t (fun P => by
    rw [← map_eq_zero_iff _ L.val.injective,ht]
    exact RingHom.mem_ker.symm)
  obtain ⟨g,hg⟩ := kernelEmbedding I s (fun P => (h P).symm.trans RingHom.mem_ker.symm)
  have hsurj : Function.Surjective f := by
    intro a
    obtain ⟨P,Q,ha⟩ := (mem_adjoin_range_iff ℂ r a).mp a.property
    refine ⟨algebraMap _ I.ResidueField P / algebraMap _ I.ResidueField Q,?_⟩
    apply L.val.injective
    rw [map_div₀,hf,hf,map_div₀,ht,ht]
    exact ha.symm
  let e := AlgEquiv.ofBijective f ⟨f.injective,hsurj⟩
  let j := g.comp e.symm.toAlgHom
  let := j.toRingHom.toAlgebra
  have : IsScalarTower ℂ L E := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  let G : J →ₐ[L] E := IsAlgClosed.lift
  refine ⟨G.restrictScalars ℂ,fun i => ?_⟩
  have ht' : e (algebraMap _ I.ResidueField (X i)) = t i := (hf _).trans (aeval_X t _)
  change G (algebraMap L J (t i)) = s i
  rw [G.commutes]
  change g (e.symm (t i)) = s i
  rw [← ht',e.symm_apply_apply,hg,aeval_X]


/-- A root over generic endpoints realizes the prescribed edge field. -/
theorem embed_edge [IsAlgClosed E] (hi : Irreducible F) (hv : AllVariables F)
    (hp : ∀ P : Poly, aeval p P = 0 ↔ F ∣ P)
    (hj : Algebra.IsAlgebraic (adjoin ℂ (Set.range p)) J)
    (x y z : E) (hxy : AlgebraicIndependent ℂ ![x,y]) (he : aeval ![x,y,z] F = 0) :
    ∃ g : J →ₐ[ℂ] E, g (p 0) = x ∧ g (p 1) = y ∧ g (p 2) = z := by
  obtain ⟨g,hg⟩ := embed_of_same_kernel p ![x,y,z]
    (fun P => (hp P).trans (edge_kernel hi hv x y z hxy he P).symm) hj
  exact ⟨g,hg 0,hg 1,hg 2⟩

end ES
