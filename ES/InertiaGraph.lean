import ES.InertiaIndependence

/-!
# Fields of vertices and edges of a simple graph

All vertex and edge closures are taken in a single algebraically closed field Ω.
The proof works for any simple graph, with no condition on its cycles.
-/

namespace ES.Inertia

open IntermediateField

variable {k Ω V : Type} [Field k] [Field Ω] [Algebra k Ω]

/-- The relative algebraic closure of the coordinate field of a vertex set. -/
noncomputable def patch (k : Type) [Field k] [Algebra k Ω] (x : V → Ω) (s : Set V) :
    IntermediateField k Ω := (algebraicClosure (adjoin k (x '' s)) Ω).restrictScalars k

theorem mem_patch {x : V → Ω} {s : Set V} {z : Ω} :
    z ∈ patch k x s ↔ IsAlgebraic (adjoin k (x '' s)) z := mem_algebraicClosure_iff

theorem val_mem_patch (k : Type) [Field k] [Algebra k Ω] (x : V → Ω)
    {s : Set V} {i : V} (hi : i ∈ s) : x i ∈ patch k x s :=
  mem_patch.mpr (isAlgebraic_algebraMap (⟨x i, subset_adjoin k _ ⟨i,hi,rfl⟩⟩ :
    adjoin k (x '' s)))

theorem alg_mono {M N : IntermediateField k Ω} (h : M ≤ N) {z : Ω}
    (hz : IsAlgebraic M z) : IsAlgebraic N z :=
  hz.ringHom_of_comp_eq (inclusion h).toRingHom (RingHom.id Ω) (inclusion h).injective rfl

theorem patch_mono (k : Type) [Field k] [Algebra k Ω] (x : V → Ω)
    {s t : Set V} (h : s ⊆ t) : patch k x s ≤ patch k x t :=
  fun _ hz => mem_patch.mpr (alg_mono (adjoin.mono k _ _ (Set.image_mono h)) (mem_patch.mp hz))

theorem patch_alg (k : Type) [Field k] [Algebra k Ω] (x : V → Ω)
    (i j : V) (z : Ω) (hz : z ∈ patch k x {i,j}) :
    IsAlgebraic ↥(patch k x {i} ⊔ patch k x {j}) z := by
  apply alg_mono _ (mem_patch.mp hz)
  apply adjoin_le_iff.mpr
  rintro _ ⟨u, (rfl|rfl), rfl⟩
  · exact (show patch k x {u} ≤ patch k x {u} ⊔ patch k x {j} from le_sup_left)
      (val_mem_patch k x rfl)
  · exact (show patch k x {u} ≤ patch k x {i} ⊔ patch k x {u} from le_sup_right)
      (val_mem_patch k x rfl)

theorem disjoint_coords {x : V → Ω} (hx : AlgebraicIndependent k x)
    {s t : Set V} (h : Disjoint s t) :
    AlgebraicIndepOn (patch k x s) id (x '' t) := by
  have hi := algebraicIndependent_adjoin_iff.mpr (hx.adjoin_of_disjoint h)
  exact (hi.extendScalars (algebraicClosure (adjoin k (x '' s)) Ω)).image

theorem shrink_li {A B : IntermediateField k Ω} (h : A ≤ B) {I : Type}
    {v : I → Ω} (hv : LinearIndependent B v) : LinearIndependent A v := by
  rw [linearIndependent_iff'] at hv ⊢
  intro s g hg i hi
  apply (inclusion h).injective
  rw [map_zero]
  exact hv s (inclusion h ∘ g) hg i hi

variable [CharZero k] [CharZero Ω]

set_option maxHeartbeats 600000 in
theorem patch_le_withVertices (K : IntermediateField k Ω) (x : V → Ω) {s : Set V}
    {T : Set Ω} (hs : ∀ i ∈ s, x i ∈ K ∨ x i ∈ T) :
    (patch k x s).restrictScalars ℚ ≤ withVertices (K.restrictScalars ℚ) T := by
  let M := adjoin ℚ ((K : Set Ω) ∪ T)
  have h : (adjoin k (x '' s)).restrictScalars ℚ ≤ M := by
    exact (adjoin_subset_adjoin_iff k).mpr (And.intro (by
      rintro _ ⟨c,rfl⟩
      exact subset_adjoin ℚ ((K : Set Ω) ∪ T) (.inl (K.algebraMap_mem c))) (by
      rintro _ ⟨i,hi,rfl⟩
      exact subset_adjoin ℚ ((K : Set Ω) ∪ T) (hs i hi)))
  intro z hz
  have hhz : IsAlgebraic (adjoin k (x '' s)) z := (mem_patch (k := k) (x := x) (s := s)).mp hz
  exact (mem_acl (A := M)).mpr (alg_mono h hhz)

variable [Uncountable k] [IsAlgClosed Ω]

omit [IsAlgClosed Ω] in
theorem big_inter (A B : IntermediateField k Ω) :
    ¬((A.restrictScalars ℚ ⊓ B.restrictScalars ℚ : IntermediateField ℚ Ω) : Set Ω).Countable := by
  intro h
  let M := (A.restrictScalars ℚ ⊓ B.restrictScalars ℚ : IntermediateField ℚ Ω)
  let f : k → M := fun c => ⟨_, A.algebraMap_mem c, B.algebraMap_mem c⟩
  have : Countable M := h
  exact not_countable (α := k) (Function.Injective.countable
    (f := f) fun _ _ e => (algebraMap k Ω).injective (congrArg Subtype.val e))

omit [CharZero Ω] in
theorem patch_closed (k : Type) [Field k] [Algebra k Ω] (x : V → Ω) (s : Set V) :
    IsAlgClosed (patch k x s) :=
  IsAlgClosure.isAlgClosed (adjoin k (x '' s)) (K := algebraicClosure (adjoin k (x '' s)) Ω)

set_option maxHeartbeats 700000 in
/-- Linear disjointness of one edge field over the compositum of its
axis fields from any collection of other edges and vertices. -/
theorem one_edge_disjoint [Finite V] {x : V → Ω} (hx : AlgebraicIndependent k x)
    (i j : V) (M : IntermediateField k Ω)
    (hM : patch k x {i} ⊔ patch k x {j} ≤ M)
    (hother : M ≤ patch k x {i}ᶜ ⊔ patch k x {j}ᶜ)
    (hK : patch k x {i} ⊔ patch k x {j} ≤ patch k x {i,j}) :
    (extendScalars hK).LinearDisjoint (extendScalars hM) := by
  let A := patch k x {i}
  let B := patch k x {j}
  let K := patch k x {i,j}
  let D := A ⊔ B
  let T := x '' ({i,j} : Set V)ᶜ
  let P := withVertices (A.restrictScalars ℚ) T ⊔ withVertices (B.restrictScalars ℚ) T
  have hMP : M.restrictScalars ℚ ≤ P := by
    have h₁ : (patch k x {i}ᶜ).restrictScalars ℚ ≤ withVertices (B.restrictScalars ℚ) T := by
      refine patch_le_withVertices B x ?_
      intro a ha
      by_cases h : a = j
      · subst a
        exact .inl (val_mem_patch k x rfl)
      · exact .inr ⟨a, fun ha' => ha'.elim (fun h => ha h) h, rfl⟩
    have h₂ : (patch k x {j}ᶜ).restrictScalars ℚ ≤ withVertices (A.restrictScalars ℚ) T := by
      refine patch_le_withVertices A x ?_
      intro a ha
      by_cases h : a = i
      · subst a
        exact .inl (val_mem_patch k x rfl)
      · exact .inr ⟨a, fun ha' => ha'.elim h (fun h => ha h), rfl⟩
    refine le_trans (show M.restrictScalars ℚ ≤
      (patch k x {i}ᶜ ⊔ patch k x {j}ᶜ).restrictScalars ℚ from hother) ?_
    rw [← restrictScalars_sup]
    exact sup_le (le_trans h₁ le_sup_right) (le_trans h₂ le_sup_left)
  have : IsAlgClosed (A.restrictScalars ℚ) := patch_closed k x {i}
  have : IsAlgClosed (B.restrictScalars ℚ) := patch_closed k x {j}
  have hAK : A ≤ K := le_trans le_sup_left hK
  have hBK : B ≤ K := le_trans le_sup_right hK
  let N := extendScalars hK
  have : Module.Free D N := Module.Free.of_divisionRing _ _
  let b := Module.Free.chooseBasis D N
  have hli := b.linearIndependent.map' N.val.toLinearMap
    (LinearMap.ker_eq_bot.mpr N.val.injective)
  have hli' : LinearIndependent ↥(A.restrictScalars ℚ ⊔ B.restrictScalars ℚ)
      (N.val ∘ b) := by
    rw [restrictScalars_sup]
    exact hli
  have hT : AlgebraicIndepOn (K.restrictScalars ℚ) id T :=
    disjoint_coords hx disjoint_compl_right
  have hl : LinearIndependent P (N.val ∘ b) :=
    edge_linearIndependent (A := A.restrictScalars ℚ) (B := B.restrictScalars ℚ)
      hAK hBK (big_inter A B) (Set.toFinite _) hT (fun a => (b a).property) hli'
  apply LinearDisjoint.of_basis_left b
  exact shrink_li hMP hl

end ES.Inertia
