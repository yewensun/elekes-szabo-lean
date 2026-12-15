import ES.InertiaGraph
import ES.InertiaGlue

namespace ES.Inertia

open IntermediateField
variable {k Ω L V : Type} [Field k] [Field Ω] [Field L]
  [Algebra k Ω] [Algebra k L] [CharZero k] [CharZero Ω] [CharZero L]
  [IsAlgClosed k] [Uncountable k] [IsAlgClosed Ω] [IsAlgClosed L]

set_option maxHeartbeats 600000 in
/-- Disjoint vertex sets give linearly disjoint algebraic closures. -/
theorem axes_disjoint [Finite V] {x : V → Ω} (hx : AlgebraicIndependent k x)
    {s t : Set V} (h : Disjoint s t) :
    (patch k x s).LinearDisjoint (patch k x t) := by
  let A : IntermediateField k Ω := ⊥
  let B := A.restrictScalars ℚ
  let K := patch k x s
  let T := x '' t
  let P := withVertices B T
  have hBP : (patch k x t).restrictScalars ℚ ≤ P :=
    patch_le_withVertices A x (fun i hi => .inr ⟨i,hi,rfl⟩)
  have hBK : B ≤ K.restrictScalars ℚ := show A ≤ K from bot_le
  have : IsAlgClosed B := IsAlgClosed.of_ringEquiv k _ (botEquiv k Ω).symm.toRingEquiv
  let b := Module.Free.chooseBasis k K
  have hli := b.linearIndependent.map' K.val.toLinearMap (LinearMap.ker_eq_bot.mpr K.val.injective)
  have hli' : LinearIndependent ↥(B ⊔ B) (K.val ∘ b) := by
    rw [sup_idem]
    exact hli.map_of_surjective_injective (botEquiv k Ω).symm (AddMonoidHom.id Ω)
      (botEquiv k Ω).symm.surjective (fun _ h => h)
      (fun _ _ => by rw [Algebra.smul_def]; rfl)
  have hT : AlgebraicIndepOn (K.restrictScalars ℚ) id T := disjoint_coords hx h
  have hl : LinearIndependent P (K.val ∘ b) := by
    have hl' := edge_linearIndependent (A := B) (B := B) (K := K.restrictScalars ℚ)
      hBK hBK (big_inter A A) (Set.toFinite _) hT (fun a => (b a).property) hli'
    rw [sup_idem] at hl'
    exact hl'
  exact LinearDisjoint.of_basis_left b (shrink_li hBP hl)


/- The image of the compositum is bounded by the two images. -/
omit [CharZero k] [CharZero Ω] [CharZero L] [IsAlgClosed k] [Uncountable k]
    [IsAlgClosed Ω] [IsAlgClosed L] in
theorem range_sup_le {A B : IntermediateField k Ω} {M : IntermediateField k L}
    (f : A →ₐ[k] L) (g : B →ₐ[k] L) (φ : (A ⊔ B : IntermediateField k Ω) →ₐ[k] L)
    (hf : Agree A φ f) (hg : Agree B φ g)
    (ha : f.fieldRange ≤ M) (hb : g.fieldRange ≤ M) :
    φ.fieldRange ≤ M := by
  let N := IntermediateField.lift (M.comap φ)
  have hN : A ⊔ B ≤ N := by
    refine sup_le ?_ ?_
    · intro x hx
      have hx' : x ∈ A ⊔ B := (show A ≤ _ from le_sup_left) hx
      exact ⟨⟨x,hx'⟩, ha ⟨⟨x,hx⟩,(hf x hx hx' hx).symm⟩, rfl⟩
    · intro x hx
      have hx' : x ∈ A ⊔ B := (show B ≤ _ from le_sup_right) hx
      exact ⟨⟨x,hx'⟩, hb ⟨⟨x,hx⟩,(hg x hx hx' hx).symm⟩, rfl⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy,he⟩ := hN x.property
  exact (Subtype.ext he : y = x) ▸ (show φ y ∈ M from hy)

/-- Compositum of the selected one-vertex fields. -/
noncomputable def axes (k : Type) [Field k] [Algebra k Ω] (x : V → Ω)
    (s : Set V) : IntermediateField k Ω := ⨆ i ∈ s, patch k x {i}

omit [CharZero Ω] [IsAlgClosed Ω] in
theorem axes_le (k : Type) [Field k] [Algebra k Ω] (x : V → Ω) (s : Set V) :
    axes k x s ≤ patch k x s :=
  iSup_le fun _ => iSup_le fun hi => patch_mono k x (Set.singleton_subset_iff.mpr hi)

omit [CharZero Ω] [IsAlgClosed Ω] in
theorem le_axes (k : Type) [Field k] [Algebra k Ω] (x : V → Ω)
    {s : Set V} {i : V} (hi : i ∈ s) : patch k x {i} ≤ axes k x s :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

set_option maxHeartbeats 500000 in
/-- Glue any collection of compatible one-vertex embeddings. -/
theorem glue_axes [Finite V] {x : V → Ω} {y : V → L}
    (hx : AlgebraicIndependent k x) (hy : AlgebraicIndependent k y)
    (f : ∀ i, patch k x {i} →ₐ[k] L)
    (hf : ∀ i, (f i).fieldRange ≤ patch k y {i}) (s : Set V) :
    ∃ φ : axes k x s →ₐ[k] L, (∀ i ∈ s, Agree (patch k x {i}) φ (f i)) ∧
      φ.fieldRange ≤ axes k y s := by
  classical
  induction s, Set.toFinite s using Set.Finite.induction_on with
  | empty =>
    have he : axes k x ∅ = ⊥ := by simp [axes]
    rw [he]
    exact ⟨(Algebra.ofId k L).comp (botEquiv k Ω).toAlgHom, fun _ h => h.elim,
      fun _ h => by obtain ⟨x,rfl⟩ := h; exact (axes k y ∅).algebraMap_mem ((botEquiv k Ω) x)⟩
  | @insert i s hi _ ih =>
    obtain ⟨φ,hφ,hm⟩ := ih
    have h : Disjoint ({i} : Set V) s := Set.disjoint_singleton_left.mpr hi
    have hd := (axes_disjoint hx h).of_le_right (axes_le k x s)
    have hd' := (axes_disjoint hy h).of_le (hf i) (hm.trans (axes_le k y s))
    obtain ⟨ψ,hψ,hψ'⟩ := glue (f i) φ hd hd'
    have h₁ : Agree (patch k x {i}) ψ (f i) := fun a ha _ _ => hψ ⟨a,ha⟩
    have h₂ : Agree (axes k x s) ψ φ := fun a ha _ _ => hψ' ⟨a,ha⟩
    have hs (x : V → Ω) : axes k x (insert i s) = patch k x {i} ⊔ axes k x s := by
      simp [axes, iSup_or, iSup_sup_eq]
    rw [hs]
    refine ⟨ψ, ?_, range_sup_le _ _ ψ h₁ h₂ ((hf i).trans (le_axes k y (Set.mem_insert _ _))) ?_⟩
    · rintro j (rfl | hj)
      · exact h₁
      intro a ha hb hc
      exact (h₂ _ (le_axes k x hj ha) hb (le_axes k x hj ha)).trans (hφ _ hj _ ha (le_axes k x hj ha) hc)
    · exact hm.trans (iSup_le fun j => iSup_le fun hj => le_axes k y (Set.mem_insert_of_mem i hj))

end ES.Inertia
