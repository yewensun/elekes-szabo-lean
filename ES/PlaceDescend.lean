import Mathlib

/-!
# Descent of a glued embedding to the original coordinate field (§5–6)

Given a homomorphism in larger ambient fields, it suffices to know its
action on generators of the source. No algebraicity or closure condition
on the auxiliary ambient fields is needed.
-/

noncomputable section
namespace ES.Inertia
open IntermediateField
variable {k K L Ω Λ I V E : Type} [Field k] [Field K] [Field L]
    [Field Ω] [Field Λ] [Algebra k K] [Algebra k L] [Algebra k Ω] [Algebra k Λ]

/-- Descend along arbitrary coefficient-field embeddings. -/
theorem descend_hom (i : K →ₐ[k] Ω) (j : L →ₐ[k] Λ)
    (u : I → K) (v : I → L) (hg : adjoin k (Set.range u) = ⊤)
    (M : IntermediateField k Ω) (φ : M →ₐ[k] Λ)
    (hu : ∀ a, i (u a) ∈ M) (hφ : ∀ a, φ ⟨_,hu a⟩ = j (v a)) :
    ∃ ψ : K →ₐ[k] L, ∀ a, ψ (u a) = v a := by
  have hi : ⊤ ≤ M.comap i := by
    rw [← hg]
    apply adjoin_le_iff.mpr
    rintro _ ⟨a,rfl⟩
    exact hu a
  let i' : K →ₐ[k] M :=
    { i.toRingHom.codRestrict M (fun x => hi (mem_top (x := x))) with
      commutes' := fun c => Subtype.ext (i.commutes c) }
  let g := φ.comp i'
  have hj : ⊤ ≤ j.fieldRange.comap g := by
    rw [← hg]
    apply adjoin_le_iff.mpr
    rintro _ ⟨a,rfl⟩
    exact ⟨v a,(hφ a).symm⟩
  let g' : K →ₐ[k] j.fieldRange :=
    { g.toRingHom.codRestrict j.fieldRange (fun x => hj (mem_top (x := x))) with
      commutes' := fun c => Subtype.ext (g.commutes c) }
  let e := AlgEquiv.ofInjectiveField j
  refine ⟨e.symm.toAlgHom.comp g',fun a => ?_⟩
  change e.symm (g' (u a)) = v a
  apply e.injective
  exact (e.apply_symm_apply (g' (u a))).trans (Subtype.ext (hφ a))

theorem descend_edges (i : K →ₐ[k] Ω) (j : L →ₐ[k] Λ)
    (x : V → K) (z : E → K) (y : V → L) (w : E → L)
    (hg : adjoin k (Set.range x ∪ Set.range z) = ⊤)
    (M : IntermediateField k Ω) (φ : M →ₐ[k] Λ)
    (hx : ∀ a, i (x a) ∈ M) (hz : ∀ e, i (z e) ∈ M)
    (hφ : ∀ a, φ ⟨_,hx a⟩ = j (y a)) (hψ : ∀ e, φ ⟨_,hz e⟩ = j (w e)) :
    ∃ ψ : K →ₐ[k] L, (∀ a, ψ (x a) = y a) ∧ ∀ e, ψ (z e) = w e := by
  rw [← Set.Sum.elim_range] at hg
  have h (a : V ⊕ E) : i (Sum.elim x z a) ∈ M := Sum.rec hx hz a
  obtain ⟨ψ,hψ'⟩ := descend_hom i j (Sum.elim x z) (Sum.elim y w) hg M φ h
    (fun a => by cases a with | inl b => exact hφ b | inr e => exact hψ e)
  exact ⟨ψ, fun a => hψ' (.inl a), fun e => hψ' (.inr e)⟩


variable [Algebra K Ω] [Algebra L Λ]

/-- Specialization to ambient extensions of the coordinate and image fields. -/
theorem descend_adjoin (k : Type) [Field k] [Algebra k K] [Algebra k L]
    [Algebra k Ω] [Algebra k Λ] [IsScalarTower k K Ω] [IsScalarTower k L Λ]
    (x : V → K) (y : V → L) (z : E → K) (w : E → L)
    (hg : adjoin k (Set.range x ∪ Set.range z) = ⊤)
    (h : ∃ ψ : adjoin k (Set.range (algebraMap K Ω ∘ x) ∪ Set.range (algebraMap K Ω ∘ z)) →ₐ[k] Λ,
      (∀ i, ψ ⟨algebraMap K Ω (x i),subset_adjoin k _ (.inl ⟨i,rfl⟩)⟩ = algebraMap L Λ (y i)) ∧
      ∀ e, ψ ⟨algebraMap K Ω (z e),subset_adjoin k _ (.inr ⟨e,rfl⟩)⟩ = algebraMap L Λ (w e)) :
    ∃ ψ : K →ₐ[k] L, (∀ i, ψ (x i) = y i) ∧ ∀ e, ψ (z e) = w e := by
  obtain ⟨ψ,hx,hz⟩ := h
  exact descend_edges (IsScalarTower.toAlgHom k K Ω) (IsScalarTower.toAlgHom k L Λ)
    x z y w hg _ ψ (fun i => subset_adjoin k _ (.inl ⟨i,rfl⟩))
      (fun e => subset_adjoin k _ (.inr ⟨e,rfl⟩)) hx hz

end ES.Inertia

