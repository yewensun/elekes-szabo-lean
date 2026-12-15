import ES.InertiaAxis

/-! # Simultaneous embeddings for consistent choices of sheets -/

namespace ES.Inertia

open IntermediateField
variable {k Ω L V E : Type} [Field k] [Field Ω] [Field L]
  [Algebra k Ω] [Algebra k L]

/-- A simple bipartite graph. -/
structure Simple (a b : E → V) : Prop where
  sides : ∀ e f, a e ≠ b f
  inj : ∀ e f, a e = a f → b e = b f → e = f

theorem Simple.omits {a b : E → V} (h : Simple a b) {e f : E} (hne : e ≠ f) :
    ({a f,b f} : Set V) ⊆ {a e}ᶜ ∨ ({a f,b f} : Set V) ⊆ {b e}ᶜ := by
  by_cases he : a e = a f
  · right
    have hn : b e ≠ b f := fun hb => hne (h.inj e f he hb)
    rintro v (rfl | rfl)
    · exact h.sides f e
    · exact hn.symm
  · left
    rintro v (rfl | rfl)
    · exact Ne.symm he
    · exact (h.sides e f).symm

theorem axes_le_compl (k : Type) [Field k] [Algebra k Ω] (x : V → Ω)
    {i j : V} (hne : i ≠ j) :
    axes k x Set.univ ≤ patch k x {i}ᶜ ⊔ patch k x {j}ᶜ := by
  apply iSup_le
  intro v
  apply iSup_le
  intro _
  by_cases hv : v = i
  · subst v
    exact le_sup_of_le_right (patch_mono k x (Set.singleton_subset_iff.mpr hne))
  · exact le_sup_of_le_left (patch_mono k x (Set.singleton_subset_iff.mpr hv))

variable [CharZero k] [CharZero Ω] [CharZero L]
  [IsAlgClosed k] [Uncountable k] [IsAlgClosed Ω] [IsAlgClosed L]

set_option maxHeartbeats 900000 in
/-- All edge maps can be realized by a single homomorphism. The omitted
edges in the induction remain linearly disjoint over their two axes. -/
theorem glue_edges [Finite V] [Finite E] {x : V → Ω} {y : V → L}
    (hx : AlgebraicIndependent k x) (hy : AlgebraicIndependent k y)
    {a b : E → V} (h : Simple a b) (f : ∀ i, patch k x {i} →ₐ[k] L)
    (hf : ∀ i, (f i).fieldRange ≤ patch k y {i})
    (g : ∀ e, patch k x {a e,b e} →ₐ[k] L)
    (hga : ∀ e, Agree (patch k x {a e}) (g e) (f (a e)))
    (hgb : ∀ e, Agree (patch k x {b e}) (g e) (f (b e))) (s : Set E) :
    ∃ (M : IntermediateField k Ω) (ψ : M →ₐ[k] L),
      (∀ i, patch k x {i} ≤ M ∧ Agree (patch k x {i}) ψ (f i)) ∧
      (∀ e ∈ s, patch k x {a e,b e} ≤ M ∧ Agree (patch k x {a e,b e}) ψ (g e)) ∧
      (∀ e ∉ s, M ≤ patch k x {a e}ᶜ ⊔ patch k x {b e}ᶜ) := by
  classical
  induction s, Set.toFinite s using Set.Finite.induction_on with
  | empty =>
    obtain ⟨ψ,hψ,_⟩ := glue_axes hx hy f hf Set.univ
    exact ⟨_, ψ, fun i => ⟨le_axes k x (Set.mem_univ i),hψ i (Set.mem_univ i)⟩,
      fun _ h => h.elim, fun e _ => axes_le_compl k x (h.sides e e)⟩
  | @insert e s he _ ih =>
    obtain ⟨M,ψ,hm,hs,ho⟩ := ih
    let K := patch k x {a e,b e}
    let D := patch k x {a e} ⊔ patch k x {b e}
    have hM : D ≤ M := sup_le (hm _).1 (hm _).1
    have hK : D ≤ K := sup_le (patch_mono k x (by simp)) (patch_mono k x (by simp))
    have hc : Agree D (g e) ψ := by
      apply agree_sup hK hM
      · exact fun u hu hk hm' => (hga e u hu hk hu).trans ((hm _).2 u hu hm' hu).symm
      · exact fun u hu hk hm' => (hgb e u hu hk hu).trans ((hm _).2 u hu hm' hu).symm
    have hd := one_edge_disjoint hx _ _ M hM (ho e he) hK
    obtain ⟨φ,hφ,hψ⟩ := glue_relative (g e) ψ hK hM hc hd (patch_alg k x _ _)
    refine ⟨_, φ, ?_, ?_, ?_⟩
    · intro i
      refine ⟨le_sup_of_le_right (hm i).1, ?_⟩
      exact fun u hu h₁ h₂ => (hψ u ((hm i).1 hu) h₁ ((hm i).1 hu)).trans
        ((hm i).2 u hu ((hm i).1 hu) h₂)
    · rintro r (rfl | hr)
      · exact ⟨le_sup_left,hφ⟩
      obtain ⟨hl,heq⟩ := hs r hr
      exact ⟨le_sup_of_le_right hl, fun u hu h₁ h₂ =>
        (hψ u (hl hu) h₁ (hl hu)).trans (heq u hu (hl hu) h₂)⟩
    · intro r hr
      rw [Set.mem_insert_iff, not_or] at hr
      refine sup_le ?_ (ho r hr.2)
      rcases h.omits hr.1 with h₁ | h₂
      · exact le_sup_of_le_left (patch_mono k x h₁)
      · exact le_sup_of_le_right (patch_mono k x h₂)

end ES.Inertia
