import ES.Template

/-!
# Root colors on a generic sheet (§5)

For a fixed pair of independent coordinate functions the possible third
coordinates form a finite set of at most deg_z F elements. Any one of
these roots defines a sheet on the very same algebraic closure.
-/

noncomputable section
namespace ES.Sheet
open MvPolynomial IntermediateField

variable {F : Poly} (m : Sheet F)

abbrev Roots := {t : m.J // aeval ![m.p 0,m.p 1,t] F = 0}

theorem pair_independent (hi : Irreducible F) (ha : AllVariables F) :
    AlgebraicIndependent ℂ ![m.p 0,m.p 1] := by
  apply algebraicIndependent_iff.mpr
  intro P he
  let f : Fin 2 → Fin 3 := Fin.castSucc
  have hx : m.p ∘ f = ![m.p 0,m.p 1] := by funext i; fin_cases i <;> rfl
  rw [← hx,← aeval_rename,m.ker] at he
  by_contra hn
  have hn' : rename f P ≠ 0 :=
    (rename_injective f (Fin.castSucc_injective 2)).ne hn |>.trans_eq (map_zero _)
  have hv : 2 ∉ (rename f P).vars := by
    intro ht
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp (vars_rename f P ht)
    exact (show ∀ i, f i ≠ 2 from by decide) i he
  have hd := not_ne_iff.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr hv)
  have hf : F.degreeOf 2 ≠ 0 :=
    mem_vars_iff_degreeOf_ne_zero.mp (by
      by_contra h
      exact ha 2 (pderiv_eq_zero_of_notMem_vars h))
  obtain ⟨Q,hQ⟩ := he
  have hq : Q ≠ 0 := fun h => hn' (by rw [hQ,h,mul_zero])
  rw [hQ,degreeOf_mul_eq hi.ne_zero hq] at hd
  omega

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem pair_algebraic (hi : Irreducible F) (ha : AllVariables F) :
    Algebra.IsAlgebraic (adjoin ℂ {m.p 0,m.p 1}) m.J := by
  have : Algebra.IsAlgebraic (adjoin ℂ (Set.range m.p)) m.J := m.algGen
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range m.p)) m.J :=
    .trans _ (adjoin ℂ (Set.range m.p)) _
  have hd : Algebra.trdeg ℂ m.J ≤ Cardinal.mk (Fin 2) := by
    rw [Cardinal.mk_fin,← Cardinal.lt_natCast_add_one_iff,← Nat.cast_succ,← Cardinal.mk_fin]
    by_contra! he
    have ht := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ m.p he
    exact hi.ne_zero (algebraicIndependent_iff.mp ht.1 F ((m.ker _).mpr (dvd_refl _)))
  have hb := ((m.pair_independent hi ha).isTranscendenceBasis_of_trdeg_le_of_finite hd).isAlgebraic_field
  rwa [Matrix.range_cons_cons_empty] at hb

def color (hi : Irreducible F) (ha : AllVariables F) (t : m.Roots) : Sheet F where
  J := m.J
  p := ![m.p 0,m.p 1,t.val]
  ker := edge_kernel hi ha _ _ _ (m.pair_independent hi ha) t.property
  algGen := by
    have h : adjoin ℂ {m.p 0,m.p 1} ≤ adjoin ℂ (Set.range ![m.p 0,m.p 1,t.val]) := by
      apply adjoin.mono
      rintro _ (rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    constructor
    intro x
    exact ((m.pair_algebraic hi ha).isAlgebraic x).ringHom_of_comp_eq (inclusion h).toRingHom
      (RingHom.id m.J) (inclusion h).injective rfl
  trX := m.trX
  trY := m.trY

def original : m.Roots := by
  refine ⟨m.p 2, ?_⟩
  rw [show ![m.p 0,m.p 1,m.p 2] = m.p by funext i; fin_cases i <;> rfl]
  exact (m.ker _).mpr (dvd_refl F)

private theorem rotate (x y z : m.J) (P : Poly) :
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

theorem roots_embed (hi : Irreducible F) (ha : AllVariables F) :
    Nonempty (m.Roots ↪ Fin (F.degreeOf 2)) := by
  classical
  let σ := (Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)
  let e := (renameEquiv ℂ σ).trans (finSuccEquiv ℂ 2)
  let φ := (aeval ![m.p 0,m.p 1] (R := ℂ)).toRingHom
  let Q := (e F).map φ
  have hφ : Function.Injective φ := m.pair_independent hi ha
  have he : e F ≠ 0 := e.injective.ne hi.ne_zero |>.trans_eq (map_zero _)
  have hne : Q ≠ 0 := (Polynomial.map_injective φ hφ).ne he |>.trans_eq (Polynomial.map_zero φ)
  have hd : Q.natDegree ≤ F.degreeOf 2 := by
    refine Polynomial.natDegree_map_le.trans ?_
    change (finSuccEquiv ℂ 2 (rename σ F)).natDegree ≤ _
    rw [natDegree_finSuccEquiv,show (0 : Fin 3) = σ 2 by decide,
      degreeOf_rename_of_injective σ.injective]
  have hm (t : m.Roots) : t.val ∈ Q.roots.toFinset := by
    rw [Multiset.mem_toFinset,Polynomial.mem_roots hne,Polynomial.IsRoot]
    have he := t.property
    have hs : ![t.val,m.p 0,m.p 1] ∘ σ = ![m.p 0,m.p 1,t.val] := by
      funext i; fin_cases i <;> rfl
    rw [← hs,← aeval_rename,rotate] at he
    exact he
  have hc : Fintype.card Q.roots.toFinset ≤ Fintype.card (Fin (F.degreeOf 2)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact Q.roots.toFinset_card_le.trans ((Polynomial.card_roots' Q).trans hd)
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨⟨fun t => ι ⟨t.val,hm t⟩,fun _ _ h => Subtype.ext (congrArg (fun y : Q.roots.toFinset => y.val) (ι.injective h))⟩⟩

theorem roots_finite (hi : Irreducible F) (ha : AllVariables F) : Finite m.Roots := by
  obtain ⟨ι⟩ := m.roots_embed hi ha
  exact Finite.of_injective ι ι.injective

theorem roots_card_le (hi : Irreducible F) (ha : AllVariables F) :
    Nat.card m.Roots ≤ F.degreeOf 2 := by
  obtain ⟨ι⟩ := m.roots_embed hi ha
  simpa using Nat.card_le_card_of_injective ι ι.injective

end ES.Sheet
