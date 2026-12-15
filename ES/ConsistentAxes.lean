import ES.Template
import ES.InertiaSheets

/-!
## Consistent lifts of the two axes (§5)

Fix a sheet of the surface function field. Over an independent pair of
coordinates we may prescribe the embeddings of both algebraic axis fields.
Their linear disjointness holds on the source and target. The glued map
extends to the whole algebraic closure of the surface function field.
-/

namespace ES.Sheet
open IntermediateField MvPolynomial ES.Inertia

variable {F : Poly} (m : Sheet F) (hi : Irreducible F) (ha : AllVariables F)

include hi ha in
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem axes_basis : IsTranscendenceBasis ℂ ![m.p 0, m.p 1] := by
  have ht : Algebra.trdeg ℂ m.J ≤ Cardinal.mk (Fin 2) := by
    have : Algebra.IsAlgebraic (adjoin ℂ (Set.range m.p)) m.J := m.algGen
    have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range m.p)) m.J :=
      .trans _ (adjoin ℂ (Set.range m.p)) _
    rw [Cardinal.mk_fin, ← Cardinal.lt_natCast_add_one_iff, ← Nat.cast_succ, ← Cardinal.mk_fin]
    by_contra! he
    have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ m.p he
    exact hi.ne_zero (algebraicIndependent_iff.mp hb.1 F ((m.ker _).mpr (dvd_refl _)))
  apply AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite _ ht
  apply algebraicIndependent_iff.mpr
  intro P he
  let f : Fin 2 → Fin 3 := Fin.castSucc
  have hx : m.p ∘ f = ![m.p 0, m.p 1] := by funext i; fin_cases i <;> rfl
  rw [← hx, ← aeval_rename, m.ker] at he
  by_contra hn
  have hn' : MvPolynomial.rename f P ≠ 0 :=
    (rename_injective f (Fin.castSucc_injective 2)).ne hn |>.trans_eq (map_zero _)
  have hv : 2 ∉ (MvPolynomial.rename f P).vars := by
    intro h
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp (vars_rename f P h)
    exact (show ∀ i, f i ≠ 2 from by decide) i he
  have hd := not_ne_iff.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr hv)
  have hf : F.degreeOf 2 ≠ 0 :=
    mem_vars_iff_degreeOf_ne_zero.mp (by
      by_contra h
      exact ha 2 (pderiv_eq_zero_of_notMem_vars h))
  obtain ⟨Q, hQ⟩ := he
  have hq : Q ≠ 0 := fun h => hn' (by rw [hQ, h, mul_zero])
  rw [hQ, degreeOf_mul_eq hi.ne_zero hq] at hd
  omega

variable {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]

private theorem extend_axes {K : IntermediateField ℂ m.J}
    (φ : K →ₐ[ℂ] Ω) (h : Algebra.IsAlgebraic K m.J) :
    ∃ ψ : m.J →ₐ[ℂ] Ω, ∀ z : K, ψ z = φ z := by
  let : Algebra K Ω := φ.toAlgebra
  let : IsScalarTower ℂ K Ω := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  let ψ : m.J →ₐ[K] Ω := IsAlgClosed.lift
  exact ⟨ψ.restrictScalars ℂ, ψ.commutes⟩

omit [IsAlgClosed Ω] in
private theorem axis_range (u : Fin 2 → m.J) (v : Fin 2 → Ω)
    (i : Fin 2) (f : m.J →ₐ[ℂ] Ω) (hf : f (u i) = v i) :
    (f.comp (patch ℂ u {i}).val).fieldRange ≤ patch ℂ v {i} := by
  rintro _ ⟨⟨z,hz⟩,rfl⟩
  rw [mem_patch, Set.image_singleton] at hz ⊢
  have hd := (map_algebraic f _ _).mpr hz
  rw [Set.image_singleton,hf] at hd
  exact hd

include hi ha in
set_option maxHeartbeats 600000 in
theorem glue_at_pair (x y : Ω) (h : AlgebraicIndependent ℂ ![x,y])
    (f g : m.J →ₐ[ℂ] Ω) (hx : f (m.p 0) = x) (hy : g (m.p 1) = y) :
    ∃ ψ : m.J →ₐ[ℂ] Ω, ψ (m.p 0) = x ∧ ψ (m.p 1) = y ∧
      (∀ t : m.J, IsAlgebraic (adjoin ℂ {m.p 0}) t → ψ t = f t) ∧
      (∀ t : m.J, IsAlgebraic (adjoin ℂ {m.p 1}) t → ψ t = g t) := by
  let u := ![m.p 0, m.p 1]
  let v := ![x,y]
  let A := patch ℂ u {0}
  let B := patch ℂ u {1}
  let : CharZero Ω := Algebra.charZero_of_charZero ℂ Ω
  let : CharZero m.J := Algebra.charZero_of_charZero ℂ m.J
  let : Uncountable ℂ := Complex.ofReal_injective.uncountable
  have hd : Disjoint ({0} : Set (Fin 2)) {1} := by simp
  have hb := m.axes_basis hi ha
  obtain ⟨φ, hf, hg⟩ := glue (f.comp A.val) (g.comp B.val)
    (axes_disjoint hb.1 hd) ((axes_disjoint h hd).of_le
      (m.axis_range u v 0 f hx) (m.axis_range u v 1 g hy))
  have hl : adjoin ℂ (Set.range u) ≤ A ⊔ B := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact (show A ≤ A ⊔ B from le_sup_left) (val_mem_patch ℂ u (i := 0) rfl)
    · exact (show B ≤ A ⊔ B from le_sup_right) (val_mem_patch ℂ u (i := 1) rfl)
  obtain ⟨ψ,hψ⟩ := m.extend_axes φ ⟨fun t => alg_mono hl (hb.isAlgebraic_field.isAlgebraic t)⟩
  have ha' (t : m.J) (ht : t ∈ A) : ψ t = f t :=
    (hψ ⟨t, (show A ≤ A ⊔ B from le_sup_left) ht⟩).trans (hf ⟨t,ht⟩)
  have hb' (t : m.J) (ht : t ∈ B) : ψ t = g t :=
    (hψ ⟨t, (show B ≤ A ⊔ B from le_sup_right) ht⟩).trans (hg ⟨t,ht⟩)
  refine ⟨ψ, (ha' _ (val_mem_patch ℂ u (i := 0) rfl)).trans hx,
    (hb' _ (val_mem_patch ℂ u (i := 1) rfl)).trans hy, ?_, ?_⟩
  · intro t ht
    apply ha'
    rw [mem_patch, Set.image_singleton]
    exact ht
  · intro t ht
    apply hb'
    rw [mem_patch, Set.image_singleton]
    exact ht


include hi ha in
/-- An arbitrary lift of a generic pair. -/
theorem lift_at_pair (x y : Ω) (h : AlgebraicIndependent ℂ ![x,y]) :
    ∃ ψ : m.J →ₐ[ℂ] Ω, ψ (m.p 0) = x ∧ ψ (m.p 1) = y := by
  let u := ![m.p 0, m.p 1]
  let v := ![x,y]
  have hb := m.axes_basis hi ha
  let e := hb.1.aevalEquivField.symm.trans h.aevalEquivField
  let φ := (adjoin ℂ (Set.range v)).val.comp e.toAlgHom
  obtain ⟨ψ,hψ⟩ := m.extend_axes φ hb.isAlgebraic_field
  have he (i : Fin 2) : ψ (u i) = v i := by
    let z := algebraMap (MvPolynomial (Fin 2) ℂ) (FractionRing (MvPolynomial (Fin 2) ℂ)) (X i)
    have eu : (hb.1.aevalEquivField z : m.J) = u i :=
      (hb.1.aevalEquivField_algebraMap_apply_coe (X i)).trans (aeval_X _ _)
    rw [← eu, hψ]
    change (h.aevalEquivField (hb.1.aevalEquivField.symm (hb.1.aevalEquivField z)) : Ω) = v i
    rw [AlgEquiv.symm_apply_apply]
    exact (h.aevalEquivField_algebraMap_apply_coe (X i)).trans (aeval_X _ _)
  exact ⟨ψ, he 0, he 1⟩

include hi ha in
/-- A simultaneous lift of every independent pair. Choose one partner for
each possible vertex and keep the resulting map on its algebraic axis. -/
theorem consistent_axes (Ω : Type) [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω] :
    ∃ ψ : (x y : Ω) → AlgebraicIndependent ℂ ![x,y] → (m.J →ₐ[ℂ] Ω),
      (∀ x y h, ψ x y h (m.p 0) = x) ∧
      (∀ x y h, ψ x y h (m.p 1) = y) ∧
      (∀ x y x' y' h h', x = x' → ∀ t : m.J, IsAlgebraic (adjoin ℂ {m.p 0}) t →
        ψ x y h t = ψ x' y' h' t) ∧
      (∀ x y x' y' h h', y = y' → ∀ t : m.J, IsAlgebraic (adjoin ℂ {m.p 1}) t →
        ψ x y h t = ψ x' y' h' t) := by
  have left (x : Ω) (ex : ∃ y : Ω, AlgebraicIndependent ℂ ![x,y]) :
      ∃ f : m.J →ₐ[ℂ] Ω, f (m.p 0) = x := by
    obtain ⟨y,h⟩ := ex
    obtain ⟨f,hf,_⟩ := m.lift_at_pair hi ha x y h
    exact ⟨f,hf⟩
  have right (y : Ω) (ex : ∃ x : Ω, AlgebraicIndependent ℂ ![x,y]) :
      ∃ g : m.J →ₐ[ℂ] Ω, g (m.p 1) = y := by
    obtain ⟨x,h⟩ := ex
    obtain ⟨g,_,hg⟩ := m.lift_at_pair hi ha x y h
    exact ⟨g,hg⟩
  choose f hf using left
  choose g hg using right
  choose ψ hψ using fun x y h => m.glue_at_pair hi ha x y h
    (f x ⟨y,h⟩) (g y ⟨x,h⟩) (hf _ _) (hg _ _)
  refine ⟨ψ, fun x y h => (hψ x y h).1, fun x y h => (hψ x y h).2.1, ?_, ?_⟩
  · rintro x y _ y' h h' rfl t ht
    exact ((hψ x y h).2.2.1 t ht).trans ((hψ x y' h').2.2.1 t ht).symm
  · rintro x y x' _ h h' rfl t ht
    exact ((hψ x y h).2.2.2 t ht).trans ((hψ x' y h').2.2.2 t ht).symm

end ES.Sheet
