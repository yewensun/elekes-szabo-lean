import ES.InertiaEdges

/-! # Passage from consistent lifts of a single sheet to a full configuration -/

namespace ES.Inertia

open IntermediateField

variable {k J Ω L V E : Type} [Field k] [Field J] [Field Ω] [Field L]
    [Algebra k J] [Algebra k Ω] [Algebra k L]

/-- Transport algebraicity along an embedding of the sheet field. -/
theorem map_algebraic (f : J →ₐ[k] Ω) (s : Set J) (t : J) :
    IsAlgebraic (adjoin k (f '' s)) (f t) ↔ IsAlgebraic (adjoin k s) t := by
  rw [← adjoin_map k s f]
  exact isAlgebraic_ringHom_iff_of_comp_eq ((adjoin k s).equivMap f).toRingEquiv
    f.toRingHom f.injective rfl

/-- Every element algebraic over the image belongs to the image. -/
theorem alg_in_range [IsAlgClosed J] (f : J →ₐ[k] Ω) {s : Set J} {z : Ω}
    (h : IsAlgebraic (adjoin k (f '' s)) z) : z ∈ f.fieldRange := by
  have hle : adjoin k (f '' s) ≤ f.fieldRange :=
    adjoin_le_iff.mpr (by rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩)
  have : IsAlgClosed f.fieldRange :=
    IsAlgClosed.of_ringEquiv J _ (AlgEquiv.ofInjectiveField f).toRingEquiv
  have hz := mem_algebraicClosure_iff.mpr (alg_mono hle h)
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure f.fieldRange Ω), mem_bot] at hz
  obtain ⟨a,ha⟩ := hz
  rw [← ha]
  exact a.property

theorem axis_preimage [IsAlgClosed J] {x : V → Ω} {i : V}
    (f : J →ₐ[k] Ω) {A : J} (ha : f A = x i) {z : Ω} (hz : z ∈ patch k x {i}) :
    ∃ t : J, IsAlgebraic (adjoin k {A}) t ∧ f t = z := by
  have ht : IsAlgebraic (adjoin k (f '' {A})) z := by
    rw [Set.image_singleton,ha,← Set.image_singleton]
    exact mem_patch.mp hz
  obtain ⟨t,rfl⟩ := alg_in_range f ht
  exact ⟨t, (map_algebraic f _ _).mp ht, rfl⟩

theorem sheet_image [IsAlgClosed J] {x : V → Ω} {i j : V} (f : J →ₐ[k] Ω)
    {A B : J} (ha : f A = x i) (hb : f B = x j)
    (h : Algebra.IsAlgebraic (adjoin k {A,B}) J) :
    patch k x {i,j} = f.fieldRange := by
  have he : x '' {i,j} = f '' {A,B} := by simp [ha,hb]
  ext z
  rw [mem_patch,he]
  refine ⟨alg_in_range f, ?_⟩
  rintro ⟨t,rfl⟩
  exact (map_algebraic f _ _).mpr (h.isAlgebraic t)

theorem sheet_map [IsAlgClosed J] {x : V → Ω} {i j : V}
    (f : J →ₐ[k] Ω) (g : J →ₐ[k] L)
    {A B : J} (ha : f A = x i) (hb : f B = x j)
    (h : Algebra.IsAlgebraic (adjoin k {A,B}) J) :
    ∃ F : patch k x {i,j} →ₐ[k] L, ∀ t, ∃ ht : f t ∈ patch k x {i,j}, F ⟨_,ht⟩ = g t := by
  rw [sheet_image f ha hb h]
  let e := AlgEquiv.ofInjectiveField f
  refine ⟨g.comp e.symm.toAlgHom, fun t => ⟨⟨t,rfl⟩,?_⟩⟩
  exact congrArg g (e.symm_apply_apply t)

/-- Consistency on the common axis field follows from consistency on the
elements of the two copies of the single-sheet field that lie over this axis. -/
theorem axis_agree [IsAlgClosed J] {x : V → Ω} {i : V}
    {f g : J →ₐ[k] Ω} {f' g' : J →ₐ[k] L} {A : J}
    {U W : IntermediateField k Ω} {F : U →ₐ[k] L} {G : W →ₐ[k] L}
    (hf : f A = x i)
    (hF : ∀ t, ∃ ht : f t ∈ U, F ⟨_,ht⟩ = f' t)
    (hG : ∀ t, ∃ ht : g t ∈ W, G ⟨_,ht⟩ = g' t)
    (hc : ∀ t, IsAlgebraic (adjoin k {A}) t → f t = g t)
    (hc' : ∀ t, IsAlgebraic (adjoin k {A}) t → f' t = g' t) :
    Agree (patch k x {i}) F G := by
  intro z hz hU hW
  obtain ⟨t, ht, rfl⟩ := axis_preimage f hf hz
  obtain ⟨hg, heq⟩ := hG t
  have eq : (⟨f t,hW⟩ : W) = ⟨g t,hg⟩ := Subtype.ext (hc t ht)
  exact ((hF t).choose_spec.trans (hc' t ht)).trans
    ((congrArg G eq).trans heq).symm

theorem axis_image [IsAlgClosed J] {x : V → Ω} {y : V → L} {i : V}
    {f : J →ₐ[k] Ω} {g : J →ₐ[k] L} {A : J}
    {U : IntermediateField k Ω} {F : U →ₐ[k] L}
    (hf : f A = x i) (hg : g A = y i)
    (hF : ∀ t, ∃ ht : f t ∈ U, F ⟨_,ht⟩ = g t)
    (hU : patch k x {i} ≤ U) :
    (F.comp (inclusion hU)).fieldRange ≤ patch k y {i} := by
  rintro _ ⟨⟨z,hz⟩,rfl⟩
  obtain ⟨t, ht, rfl⟩ := axis_preimage f hf hz
  have h := (map_algebraic g _ _).mpr ht
  rw [Set.image_singleton,hg] at h
  rw [mem_patch, Set.image_singleton]
  exact (hF t).choose_spec.symm ▸ h

variable [IsAlgClosed J]

theorem select_axes {x : V → Ω} {y : V → L} {a b : E → V} (h : Simple a b)
    (covered : ∀ i, ∃ e, a e = i ∨ b e = i) (A B : J)
    (ψ : E → J →ₐ[k] Ω) (ψ' : E → J →ₐ[k] L)
    (ha : ∀ e, ψ e A = x (a e)) (hb : ∀ e, ψ e B = x (b e))
    (ha' : ∀ e, ψ' e A = y (a e)) (hb' : ∀ e, ψ' e B = y (b e))
    (ca : ∀ e e', a e = a e' → ∀ t : J, IsAlgebraic (adjoin k {A}) t → ψ e t = ψ e' t)
    (cb : ∀ e e', b e = b e' → ∀ t : J, IsAlgebraic (adjoin k {B}) t → ψ e t = ψ e' t)
    (ca' : ∀ e e', a e = a e' → ∀ t : J, IsAlgebraic (adjoin k {A}) t → ψ' e t = ψ' e' t)
    (cb' : ∀ e e', b e = b e' → ∀ t : J, IsAlgebraic (adjoin k {B}) t → ψ' e t = ψ' e' t)
    (g : ∀ e, patch k x {a e,b e} →ₐ[k] L)
    (hg : ∀ e t, ∃ ht : ψ e t ∈ patch k x {a e,b e}, g e ⟨_,ht⟩ = ψ' e t)
    (i : V) :
    ∃ f : patch k x {i} →ₐ[k] L, f.fieldRange ≤ patch k y {i} ∧
      ∀ e, a e = i ∨ b e = i → Agree (patch k x {i}) (g e) f := by
  obtain ⟨e,rfl|rfl⟩ := covered i
  · have hl : patch k x {a e} ≤ patch k x {a e,b e} := patch_mono k x (by simp)
    refine ⟨(g e).comp (inclusion hl), axis_image (ha e) (ha' e) (hg e) hl, ?_⟩
    rintro d (hd|hd)
    · have he := axis_agree (ha e) (hg e) (hg d) (ca e d hd.symm) (ca' e d hd.symm)
      exact fun z hz h₁ h₂ => (he z hz (hl h₂) h₁).symm
    · exact (h.sides e d hd.symm).elim
  · have hl : patch k x {b e} ≤ patch k x {a e,b e} := patch_mono k x (by simp)
    refine ⟨(g e).comp (inclusion hl), axis_image (hb e) (hb' e) (hg e) hl, ?_⟩
    rintro d (hd|hd)
    · exact (h.sides d e hd).elim
    · have he := axis_agree (hb e) (hg e) (hg d) (cb e d hd.symm) (cb' e d hd.symm)
      exact fun z hz h₁ h₂ => (he z hz (hl h₂) h₁).symm


/-- A family of sheet embeddings on a generic configuration is completely
determined up to field isomorphism by its two axis compatibilities. -/
theorem glue_sheets [CharZero k] [CharZero Ω] [CharZero L] [IsAlgClosed k]
    [Uncountable k] [IsAlgClosed Ω] [IsAlgClosed L] [Finite V] [Finite E]
    {x : V → Ω} {y : V → L} (hx : AlgebraicIndependent k x)
    (hy : AlgebraicIndependent k y) {a b : E → V} (h : Simple a b)
    (covered : ∀ i, ∃ e, a e = i ∨ b e = i) (A B : J)
    (hJ : Algebra.IsAlgebraic (adjoin k {A,B}) J)
    (ψ : E → J →ₐ[k] Ω) (ψ' : E → J →ₐ[k] L)
    (ha : ∀ e, ψ e A = x (a e)) (hb : ∀ e, ψ e B = x (b e))
    (ha' : ∀ e, ψ' e A = y (a e)) (hb' : ∀ e, ψ' e B = y (b e))
    (ca : ∀ e e', a e = a e' → ∀ t : J, IsAlgebraic (adjoin k {A}) t → ψ e t = ψ e' t)
    (cb : ∀ e e', b e = b e' → ∀ t : J, IsAlgebraic (adjoin k {B}) t → ψ e t = ψ e' t)
    (ca' : ∀ e e', a e = a e' → ∀ t : J, IsAlgebraic (adjoin k {A}) t → ψ' e t = ψ' e' t)
    (cb' : ∀ e e', b e = b e' → ∀ t : J, IsAlgebraic (adjoin k {B}) t → ψ' e t = ψ' e' t)
    : ∃ (M : IntermediateField k Ω) (φ : M →ₐ[k] L),
      (∀ i, ∃ hi : x i ∈ M, φ ⟨_, hi⟩ = y i) ∧
      (∀ e t, ∃ ht : ψ e t ∈ M, φ ⟨_, ht⟩ = ψ' e t) := by
  choose g hg using fun e => sheet_map (ψ e) (ψ' e) (ha e) (hb e) hJ
  choose f hf hfg using select_axes h covered A B ψ ψ' ha hb ha' hb' ca cb ca' cb' g hg
  obtain ⟨M,φ,_,hφ,_⟩ := glue_edges hx hy h f hf g (fun e => hfg _ e (.inl rfl))
    (fun e => hfg _ e (.inr rfl)) Set.univ
  have ht (e : E) (t : J) : ∃ ht : ψ e t ∈ M, φ ⟨_,ht⟩ = ψ' e t := by
    obtain ⟨hu,hu'⟩ := hg e t
    obtain ⟨hle,he⟩ := hφ e (Set.mem_univ e)
    exact ⟨hle hu, (he _ hu (hle hu) hu).trans hu'⟩
  refine ⟨M,φ,?_,ht⟩
  intro i
  obtain ⟨e, rfl | rfl⟩ := covered i
  · rw [← ha e, ← ha' e]
    exact ht e A
  · rw [← hb e, ← hb' e]
    exact ht e B

end ES.Inertia
