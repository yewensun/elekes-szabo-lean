import ES.DeformComponent

/-! # Direct transfer using a ramification valuation and Taylor homomorphisms -/

noncomputable section
namespace ES.Deform
open ES.Cuts IntermediateField UniformBombieriLang.BirationalTypes
variable {k₀ k K E S : Type} [Field k₀] [Field k] [Field K] [Field E] [Field S]
    [Algebra ℂ k₀] [Algebra ℂ E] [Algebra ℂ K] {L : ℕ}

/-- The Taylor expansion on a single edge, for each choice of a nonzero root. -/
def TaylorLift (O : ValuationSubring E) [Algebra ℂ O] (σ : O →ₐ[ℂ] k₀)
    (x y W : O) (d : Branch k₀) : Prop :=
  ∀ (S : Type) [Field S] [Algebra k₀ S] [Algebra ℂ S] [IsScalarTower ℂ k₀ S]
    (u v z : S), z ^ d.r = u - v → z ≠ 0 →
    ∃ (f : O →ₐ[ℂ] PowerSeries S) (w : PowerSeries S),
      (∀ a, PowerSeries.constantCoeff (f a) = algebraMap k₀ S (σ a)) ∧
      f x = d.left PowerSeries.X (PowerSeries.C u) ∧
      f y = d.right PowerSeries.X (PowerSeries.C v) ∧
      f W = PowerSeries.X * w ∧ PowerSeries.constantCoeff w = z

/-- The single-edge embeddings agree on the chosen component, with the
same residue at each edge. This is the compatibility needed from Section 5. -/
def Compatible (O : ValuationSubring E) [Algebra ℂ O] (σ : O →ₐ[ℂ] k₀)
    (x y W : O) (v : Vertex L → K) (w : Edge L → K) : Prop :=
  ∀ (S : Type) [Field S] [Algebra k₀ S] [Algebra ℂ S] [IsScalarTower ℂ k₀ S]
    (v' : Vertex L → LaurentSeries S) (f : Edge L → E →ₐ[ℂ] LaurentSeries S),
    AlgebraicIndependent ℂ v' →
    (∀ e a, ∃ p : PowerSeries S, f e (a : O) = p ∧
      PowerSeries.constantCoeff p = algebraMap k₀ S (σ a)) →
    (∀ e, f e x = v' (first e)) → (∀ e, f e y = v' (second e)) →
    ∃ j : K →ₐ[ℂ] LaurentSeries S, (∀ i, j (v i) = v' i) ∧ ∀ e, j (w e) = f e W

theorem extend_arc (O : ValuationSubring E) [IsDiscreteValuationRing O]
    [Algebra ℂ O] [IsScalarTower ℂ O E] (W : O) (hW : Irreducible W)
    [Algebra ℂ S] (f : O →ₐ[ℂ] PowerSeries S) (hne : f W ≠ 0) :
    ∃ g : E →ₐ[ℂ] LaurentSeries S, ∀ a : O, g a = f a := by
  let i : PowerSeries S →ₐ[ℂ] LaurentSeries S :=
    { HahnSeries.ofPowerSeries ℤ S with commutes' := fun _ => rfl }
  have hi : Function.Injective i := HahnSeries.ofPowerSeries_injective
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro a ha
    by_contra hn
    obtain ⟨m,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn hW
    rw [map_mul,map_pow] at ha
    exact mul_ne_zero ((u.isUnit.map f).ne_zero) (pow_ne_zero _ hne) ha
  have hg : Function.Injective (i.comp f) := hi.comp hf
  exact ⟨IsFractionRing.liftAlgHom hg, fun a =>
    IsFractionRing.lift_algebraMap (K := E) (g := (i.comp f).toRingHom) hg a⟩

section Direct
variable [Algebra k₀ k] [Algebra k S] [Algebra k₀ S] [IsScalarTower k₀ k S]
    [Algebra ℂ S] [IsScalarTower ℂ k₀ S]

omit [Algebra ℂ k₀] [Algebra ℂ S] [IsScalarTower ℂ k₀ S] in
private theorem base_scalar (a : k₀) :
    algebraMap k₀ (LaurentSeries S) a = algebraMap k (LaurentSeries S) (algebraMap k₀ k a) := by
  simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
    IsScalarTower.algebraMap_apply k₀ k S]

omit [Algebra ℂ S] in
private theorem coe_scalar (a : k) :
    algebraMap S (LaurentSeries S) (algebraMap k S a) = algebraMap k (LaurentSeries S) a := by
  simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply]

theorem pins_mem (d : Branch k₀) (x : Vertex L → K) (u : Vertex L → S)
    (hu : ∀ i ∈ boundary, ∃ b : k, u i = algebraMap k S b)
    (j : K →ₐ[ℂ] LaurentSeries S) (hj : ∀ i, j (x i) = scaled d u i)
    (b : boundaryField ℂ x) :
    j (algebraMap (boundaryField ℂ x) K b) ∈ adjoin k ({parameter S} : Set (LaurentSeries S)) := by
  let F := adjoin k ({parameter S} : Set (LaurentSeries S))
  have ht : parameter S ∈ F := mem_adjoin_simple_self _ _
  have hF (a : k₀) : algebraMap k₀ (LaurentSeries S) a ∈ F := by
    rw [base_scalar (k := k)]
    exact F.algebraMap_mem _
  suffices h : ∀ z ∈ boundaryField ℂ x, j z ∈ F from h b b.property
  intro z hz
  unfold boundaryField at hz
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    obtain ⟨a,ha⟩ := hu _ i.property
    rw [hj, scaled_eq, ha, coe_scalar]
    split <;> exact F.add_mem (hF _) (F.mul_mem (F.mul_mem (hF _) (pow_mem ht _)) (F.algebraMap_mem _))
  | algebraMap a =>
    rw [j.commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      IsScalarTower.algebraMap_apply ℂ k₀ S]
    simpa only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply] using hF (algebraMap ℂ k₀ a)
  | add a b _ _ ha hb => rw [map_add]; exact F.add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact F.mul_mem ha hb
  | inv a _ ha => rw [map_inv₀]; exact F.inv_mem ha

omit [Algebra ℂ k₀] [IsScalarTower ℂ k₀ S] in
theorem unscale (d : Branch k₀) (x : Vertex L → K) (u : Vertex L → S)
    (j : K →ₐ[ℂ] LaurentSeries S) (hj : ∀ i, j (x i) = scaled d u i)
    (i : Vertex L) :
    ((PowerSeries.C (u i) : PowerSeries S) : LaurentSeries S) ∈ total k j.toRingHom := by
  let F := total k j.toRingHom
  have ht : parameter S ∈ F := subset_adjoin k _ (.inr rfl)
  have hn : parameter S ≠ 0 := (ER.SeriesPlace.specialize_parameter
    (AlgHom.id k (LaurentSeries S)) (t := parameter S) rfl).1
  have hF (a : k₀) : algebraMap k₀ (LaurentSeries S) a ∈ F := by
    rw [base_scalar (k := k)]
    exact F.algebraMap_mem _
  have hv : j (x i) ∈ F := subset_adjoin k _ (.inl ⟨x i,rfl⟩)
  rw [hj, scaled_eq] at hv
  have h (a b : k₀) (hb : b ≠ 0)
      (hm : algebraMap k₀ (LaurentSeries S) a +
        algebraMap k₀ (LaurentSeries S) b * parameter S ^ d.r *
          algebraMap S (LaurentSeries S) (u i) ∈ F) :
      algebraMap S (LaurentSeries S) (u i) ∈ F := by
    have he := F.div_mem (F.sub_mem hm (hF a)) (F.mul_mem (hF b) (pow_mem ht d.r))
    have hn' := mul_ne_zero ((map_ne_zero (algebraMap k₀ (LaurentSeries S))).mpr hb)
      (pow_ne_zero d.r hn)
    rwa [add_sub_cancel_left, mul_div_cancel_left₀ _ hn'] at he
  change algebraMap S (LaurentSeries S) (u i) ∈ F
  split at hv
  · exact h d.x₀ d.α d.α_ne hv
  · exact h d.y₀ d.β d.β_ne hv


omit [Algebra k₀ k] [Algebra k S] [IsScalarTower k₀ k S] in
theorem independent_scaled (d : Branch k₀) (u : Vertex L → S)
    (hu : AlgebraicIndependent k₀ u) :
    AlgebraicIndependent ℂ (fun i => (scaled d u i : LaurentSeries S)) := by
  apply AlgebraicIndependent.of_ringHom_of_comp_eq (algebraMap ℂ k₀)
    (RingHom.id (LaurentSeries S)) _ (algebraMap ℂ k₀).injective
  · ext a
    simp only [RingHom.comp_apply, HahnSeries.algebraMap_apply',
      PowerSeries.algebraMap_apply, IsScalarTower.algebraMap_apply ℂ k₀ S]
    rfl
  · change AlgebraicIndependent k₀ (fun i => (scaled d u i : LaurentSeries S))
    simp_rw [scaled_eq]
    exact Chart.rescale_independent d side u hu

omit [Algebra k₀ k] [Algebra k S] [IsScalarTower k₀ k S] in
theorem direct_embedding (O : ValuationSubring E) [IsDiscreteValuationRing O]
    [Algebra ℂ O] [IsScalarTower ℂ O E] (σ : O →ₐ[ℂ] k₀) (x y W : O)
    (hW : Irreducible W) (d : Branch k₀) (hl : TaylorLift O σ x y W d)
    (v : Vertex L → K) (w : Edge L → K) (hc : Compatible O σ x y W v w)
    (u : Vertex L → S) (z : Edge L → S) (hu : AlgebraicIndependent k₀ u)
    (hz : ∀ e, z e ^ d.r = u (first e) - u (second e)) (hn : ∀ e, z e ≠ 0) :
    ∃ (j : K →ₐ[ℂ] LaurentSeries S) (r : Edge L → PowerSeries S),
      (∀ i, j (v i) = scaled d u i) ∧ (∀ e, j (w e) = parameter S * (r e : LaurentSeries S)) ∧
      ∀ e, PowerSeries.constantCoeff (r e) = z e := by
  choose f r hres hx hy hroot hr using fun e => hl S _ _ _ (hz e) (hn e)
  have hne (e) : f e W ≠ 0 := by
    rw [hroot]
    refine mul_ne_zero PowerSeries.X_ne_zero (fun h => hn e ?_)
    rw [← hr, h, map_zero]
  choose g hg using fun e => extend_arc O W hW (f e) (hne e)
  obtain ⟨j,hj,hw⟩ := hc S _ g (independent_scaled d u hu)
    (fun e a => ⟨f e a, hg e a, hres e a⟩)
    (fun e => by rw [hg,hx,scaled,first_side,ite_eq_left rfl])
    (fun e => by rw [hg,hy,scaled,second_side,ite_eq_right (by decide)])
  refine ⟨j,r,hj,?_,hr⟩
  intro e
  rw [hw,hg,hroot,map_mul]
  rfl
end Direct

/-- Direct version of Proposition 6.1, using the Taylor arcs on the
valuation ring of the chosen ramification divisor. -/
theorem direct (spec : ER.SpecialGT) (desc : ER.DescendGT)
    (O : ValuationSubring E) [IsDiscreteValuationRing O]
    [Algebra ℂ O] [IsScalarTower ℂ O E] (σ : O →ₐ[ℂ] k₀) (x y W : O)
    (hW : Irreducible W) (d : Branch k₀) (hl : TaylorLift O σ x y W d)
    (v : Vertex L → K) (w : Edge L → K) (hc : Compatible O σ x y W v w)
    (hf : FiniteDimensional (adjoin ℂ (Set.range v)) K) :
    GeneralType (boundaryField ℂ v) K := by
  obtain ⟨k,_,_,_,b,hb⟩ := pins_exist k₀ L
  obtain ⟨hfg,hd⟩ := relative_finite ℂ v hf
  have : CharZero k₀ := Algebra.charZero_of_charZero ℂ k₀
  have : CharZero k := Algebra.charZero_of_charZero k₀ k
  have : CharZero K := Algebra.charZero_of_charZero ℂ K
  have : CharZero (boundaryField ℂ v) := by unfold boundaryField; infer_instance
  have hi : Set.InjOn b ↑(boundary (L := L)) := by
    intro i hi j hj he
    exact congrArg Subtype.val (hb.injective (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) he)
  obtain ⟨M,_,_,u,z,he,ha,hz,hn,hg,hgt⟩ :=
    ES.Power.exists_generalType k b hi (fun _ => d.r) (fun _ => d.ram)
  let : Algebra k₀ M := (algebraMap k M).comp (algebraMap k₀ k) |>.toAlgebra
  have : IsScalarTower k₀ k M := .of_algebraMap_eq (fun _ => rfl)
  let : Algebra ℂ M := (algebraMap k₀ M).comp (algebraMap ℂ k₀) |>.toAlgebra
  have : IsScalarTower ℂ k₀ M := .of_algebraMap_eq (fun _ => rfl)
  have hu (i) (hi : i ∈ boundary) : ∃ a : k, u i = algebraMap k M a := ⟨b i,he i hi⟩
  have hdim : Algebra.trdeg k M = ↑(2*L) := by
    have h := ES.Power.transcendence hu ha (r := fun _ => d.r) (fun _ => d.ram) hz hg
    simpa using h.cardinalMk_eq_trdeg.symm
  obtain ⟨q,hq,hq',hgen⟩ := orient d.ram hz hn hg
  obtain ⟨j,r,hj,hw,hr⟩ := direct_embedding O σ x y W hW d hl v w hc u q
    (Chart.vertex_independent b hb u he ha) hq hq'
  let p := Sum.elim (fun i => PowerSeries.C (u i)) r
  apply transfer_series spec desc j.toRingHom (pins_mem d v u hu j hj) hfg
    (hd.trans hdim.ge) p _ _ hgt
  · rintro (i|e)
    · exact unscale d v u j hj i
    · let F := total k j.toRingHom
      have ht : parameter M ∈ F := subset_adjoin k _ (.inr rfl)
      have ht' : parameter M ≠ 0 := (ER.SeriesPlace.specialize_parameter
        (AlgHom.id k (LaurentSeries M)) (t := parameter M) rfl).1
      have h : j (w e) ∈ F := subset_adjoin k _ (.inl ⟨w e,rfl⟩)
      rw [hw] at h
      exact (mul_div_cancel_left₀ (r e : LaurentSeries M) ht') ▸ F.div_mem h ht
  · have h : (fun i => PowerSeries.constantCoeff (p i)) = Sum.elim u q := by
      funext i
      cases i with
      | inl i => exact PowerSeries.constantCoeff_C _
      | inr e => exact hr e
    rw [h, Set.Sum.elim_range]
    exact hgen

end ES.Deform
