import ES.TreeDefs

/-!
# Rank after identifying the boundary
Adding one edge identifies at most two former components. The rank increment
is zero exactly when its endpoints were already in the same component.
-/
namespace ES.Tree
open Finset
variable {E V : Type*} [Fintype V] (u v : E → V) (boundary : Finset V)

@[simp] theorem mk_mem_comps (J : Finset E) (x : V) :
    Quot.mk (rel u v boundary J) x ∈ comps u v boundary J := by
  classical
  exact mem_image_of_mem _ (mem_univ x)

theorem empty_comps_card (h : boundary.Nonempty) :
    (comps u v boundary ∅).card = Fintype.card V + 1 - boundary.card := by
  classical
  obtain ⟨z,hz⟩ := h
  let q := Quot.mk (rel u v boundary ∅)
  let f : V → V := fun x => if x ∈ boundary then z else x
  have hf : ∀ x y, rel u v boundary ∅ x y → f x = f y := by
    rintro x y (⟨hx, hy⟩ | ⟨_,he,_⟩)
    · simp [f,hx,hy]
    · exact (notMem_empty _ he).elim
  have hi : Set.InjOn q ↑(boundaryᶜ) := by
    intro x hx y hy hxy
    have h : f x = f y := congrArg (Quot.lift f hf) hxy
    simp only [mem_coe, mem_compl] at hx hy
    simpa [f,hx,hy] using h
  have hn : q z ∉ boundaryᶜ.image q := by
    intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    have h : f x = f z := congrArg (Quot.lift f hf) he
    have hnx := mem_compl.mp hx
    have h' : x = z := by simpa [f,hnx,hz] using h
    exact hnx (h'.symm ▸ hz)
  have heq : comps u v boundary ∅ = insert (q z) (boundaryᶜ.image q) := by
    ext a
    induction a using Quot.inductionOn with
    | _ x =>
      refine iff_of_true (mk_mem_comps _ _ _ _ _) ?_
      by_cases hx : x ∈ boundary
      · exact mem_insert.mpr (.inl (Quot.sound (.inl ⟨hx, hz⟩)))
      · exact mem_insert.mpr (.inr (mem_image_of_mem q (mem_compl.mpr hx)))
  rw [heq, card_insert_of_notMem hn, card_image_of_injOn hi, card_compl]
  have := card_le_univ boundary
  omega

variable {I J : Finset E}

omit [Fintype V] in
theorem rel_mono (h : I ⊆ J) {x y : V} (he : rel u v boundary I x y) :
    rel u v boundary J x y := by
  rcases he with hxy | ⟨e,he,hx,hy⟩
  · exact .inl hxy
  · exact .inr ⟨e,h he,hx,hy⟩

omit [Fintype V] in
theorem connected_mono (h : I ⊆ J) {x y : V}
    (he : Quot.mk (rel u v boundary I) x = Quot.mk _ y) :
    Quot.mk (rel u v boundary J) x = Quot.mk _ y :=
  congrArg (Quot.map id (fun _ _ => rel_mono u v boundary h)) he

private theorem proj_image (h : I ⊆ J) :
    ∃ f : Quot (rel u v boundary I) → Quot (rel u v boundary J),
      (∀ x, f (Quot.mk _ x) = Quot.mk _ x) ∧
      (by classical exact (comps u v boundary I).image f) = comps u v boundary J := by
  classical
  refine ⟨Quot.map id (fun _ _ => rel_mono u v boundary h), fun _ => rfl, ?_⟩
  unfold comps
  rw [image_image]
  rfl

theorem comps_card_antitone (h : I ⊆ J) :
    (comps u v boundary J).card ≤ (comps u v boundary I).card := by
  classical
  obtain ⟨f,-,hf⟩ := proj_image u v boundary h
  rw [← hf]
  exact card_image_le

variable [DecidableEq E]

omit [Fintype V] in
private theorem merge (J : Finset E) (e : E)
    (g : Quot (rel u v boundary J) → Quot (rel u v boundary J))
    (h : g (Quot.mk _ (u e)) = g (Quot.mk _ (v e))) :
    ∃ f : Quot (rel u v boundary (insert e J)) → Quot (rel u v boundary J),
      ∀ x, f (Quot.mk _ x) = g (Quot.mk _ x) := by
  refine ⟨Quot.lift (fun x => g (Quot.mk _ x)) ?_, fun _ => rfl⟩
  rintro x y (hxy | ⟨d,hd,rfl,rfl⟩)
  · exact congrArg g (Quot.sound (.inl hxy))
  · rcases mem_insert.mp hd with rfl | hd
    · exact h
    · exact congrArg g (Quot.sound (.inr ⟨d,hd,rfl,rfl⟩))

private theorem card_lower (J : Finset E) (e : E) :
    (comps u v boundary J).card ≤ (comps u v boundary (insert e J)).card + 1 := by
  classical
  let q := Quot.mk (rel u v boundary J)
  let g := fun x => if x = q (u e) then q (v e) else x
  obtain ⟨f,hf⟩ := merge u v boundary J e g (by simp [g,q])
  have hsub : comps u v boundary J ⊆
      insert (q (u e)) ((comps u v boundary (insert e J)).image f) := by
    intro c _
    induction c using Quot.inductionOn with
    | _ x =>
      by_cases h : q x = q (u e)
      · exact mem_insert.mpr (.inl h)
      · exact mem_insert.mpr (.inr (mem_image.mpr ⟨_, mk_mem_comps _ _ _ _ x,
          (hf x).trans (ite_eq_right h)⟩))
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))

theorem rank_insert_eq_iff (J : Finset E) (e : E) :
    rank u v boundary (insert e J) = rank u v boundary J ↔
      Quot.mk (rel u v boundary J) (u e) = Quot.mk _ (v e) := by
  classical
  have hsub : J ⊆ insert e J := subset_insert _ _
  have hc := comps_card_antitone u v boundary hsub
  have hz := comps_card_antitone u v boundary (empty_subset J)
  unfold rank
  constructor
  · intro h
    obtain ⟨f,hf,hf'⟩ := proj_image u v boundary hsub
    have heq : ((comps u v boundary J).image f).card = (comps u v boundary J).card := by
      rw [hf']
      omega
    refine card_image_iff.mp heq (mk_mem_comps _ _ _ _ _) (mk_mem_comps _ _ _ _ _) ?_
    rw [hf,hf]
    exact Quot.sound (.inr ⟨e,mem_insert_self _ _,rfl,rfl⟩)
  · intro h
    obtain ⟨f,hf⟩ := merge u v boundary J e id h
    have hsub' : comps u v boundary J ⊆ (comps u v boundary (insert e J)).image f := by
      intro c _
      induction c using Quot.inductionOn with
      | _ x => exact mem_image.mpr ⟨_,mk_mem_comps _ _ _ _ x,hf x⟩
    have := (card_le_card hsub').trans card_image_le
    omega

theorem graphic_isRank : IsRank (rank u v boundary) where
  empty := Nat.sub_self _
  step J e := by
    have h₁ := comps_card_antitone u v boundary (subset_insert e J)
    have h₂ := card_lower u v boundary J e
    unfold rank
    omega
  closed h e he :=
    (rank_insert_eq_iff u v boundary _ _).mpr
      (connected_mono u v boundary h ((rank_insert_eq_iff u v boundary _ _).mp he))

end ES.Tree
