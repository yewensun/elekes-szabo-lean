import ES.Cuts
import ES.TreeRank

/-! # Threshold rank inequalities for the chain (§3)

At positive levels a coloring distinguishing the four boundary values lets us split
the root class. At negative levels we sum the sizes of the cuts of the components.
-/
namespace ES.Cuts
open Finset ES.Tree

variable {L : ℕ}

theorem rank_formula (T : Finset (Edge L)) :
    rank left right boundary T = 2 * L + 1 - (comps left right boundary T).card := by
  rw [rank, empty_comps_card _ _ _ boundary_nonempty, card_boundary, card_vertex]
  omega

theorem comps_nonempty (T : Finset (Edge L)) :
    (comps left right boundary T).Nonempty :=
  ⟨_, mk_mem_comps _ _ _ _ (0,false)⟩

theorem rank_le (T : Finset (Edge L)) : rank left right boundary T ≤ 2 * L := by
  rw [rank_formula]
  have := card_pos.mpr (comps_nonempty T)
  omega

theorem const_of_rank {T : Finset (Edge L)} (hr : rank left right boundary T = 2 * L)
    {C : Type*} (f : Vertex L → C) (hb : ∀ x ∈ boundary, ∀ y ∈ boundary, f x = f y)
    (he : ∀ e ∈ T, f (left e) = f (right e)) (x y : Vertex L) : f x = f y := by
  have hl : (comps left right boundary T).card ≤ 1 := by
    by_cases hL : L = 0
    · have := comps_card_antitone left right boundary (empty_subset T)
      rw [empty_comps_card _ _ _ boundary_nonempty, card_boundary, card_vertex] at this
      omega
    rw [rank_formula] at hr
    omega
  have hf : ∀ a b, rel left right boundary T a b → f a = f b := by
    rintro a b (⟨ha,hb'⟩ | ⟨e,hn,rfl,rfl⟩)
    · exact hb _ ha _ hb'
    · exact he _ hn
  exact congrArg (Quot.lift f hf)
    (card_le_one.mp hl _ (mk_mem_comps _ _ _ _ x) _ (mk_mem_comps _ _ _ _ y))

/-- If there is more than one color, each color cuts at least four edges,
including the color of the boundary. -/
private theorem cut_color {C : Type*} [DecidableEq C] (f : Vertex L → C)
    (hb : ∀ x ∈ boundary, ∀ y ∈ boundary, f x = f y) (hf : 1 < (univ.image f).card)
    (c : C) (hc : c ∈ univ.image f) :
    4 ≤ (cut (univ.filter fun x => f x = c)).card := by
  let S := univ.filter fun x => f x = c
  by_cases h : Disjoint S boundary
  · obtain ⟨x,hx,hfx⟩ := mem_image.mp hc
    exact cut_bound S h ⟨x,mem_filter.mpr ⟨hx,hfx⟩⟩
  obtain ⟨x,hx,hxb⟩ := not_disjoint_iff.mp h
  have hc' : Disjoint Sᶜ boundary := by
    apply disjoint_left.mpr
    intro y hy hyb
    exact mem_compl.mp hy (mem_filter.mpr
      ⟨mem_univ _,(hb y hyb x hxb).trans (mem_filter.mp hx).2⟩)
  have hne : Sᶜ.Nonempty := by
    by_contra hne
    have hconst : ∀ y, f y = c := by
      intro y
      by_contra h'
      exact hne ⟨y,mem_compl.mpr fun hm => h' (mem_filter.mp hm).2⟩
    apply hf.not_ge
    apply card_le_one.mpr
    intro a ha b hb'
    obtain ⟨u,-,rfl⟩ := mem_image.mp ha
    obtain ⟨v,-,rfl⟩ := mem_image.mp hb'
    exact (hconst u).trans (hconst v).symm
  rw [← cut_compl]
  exact cut_bound _ hc' hne

/-- The number of deleted edges dominates twice the number of components
as soon as there is more than one component. -/
theorem deleted_edges (T : Finset (Edge L))
    (ht : 1 < (comps left right boundary T).card) :
    2 * (comps left right boundary T).card ≤ Tᶜ.card := by
  classical
  let f := Quot.mk (rel left right boundary T)
  let A := univ.image f
  let B := Tᶜ
  let U := fun c => B.filter fun e => f (left e) = c
  let V := fun c => B.filter fun e => f (right e) = c
  have hb : ∀ x ∈ boundary, ∀ y ∈ boundary, f x = f y :=
    fun _ hx _ hy => Quot.sound (.inl ⟨hx,hy⟩)
  have hcut : ∀ c ∈ A, 4 ≤ (U c).card + (V c).card := by
    intro c hc
    refine (cut_color f hb ht c hc).trans ((card_le_card ?_).trans (card_union_le (U c) (V c)))
    intro e he
    have heT : e ∈ B := by
      apply mem_compl.mpr
      intro he'
      have heq : f (left e) = f (right e) := Quot.sound (.inr ⟨e,he',rfl,rfl⟩)
      simp only [cut,mem_filter,mem_univ,true_and,heq] at he
      tauto
    simp only [cut, mem_filter, mem_univ, true_and] at he
    exact mem_union.mpr (he.imp (fun h => mem_filter.mpr ⟨heT,h.1⟩)
      (fun h => mem_filter.mpr ⟨heT,h.2⟩))
  have hsum := sum_le_sum hcut
  have hU : (∑ c ∈ A, (U c).card) = B.card := by
    unfold U
    rw [sum_card_fiberwise_eq_card_filter B A (fun e => f (left e)),
      filter_true_of_mem fun _ _ => mem_image_of_mem f (mem_univ _)]
  have hV : (∑ c ∈ A, (V c).card) = B.card := by
    unfold V
    rw [sum_card_fiberwise_eq_card_filter B A (fun e => f (right e)),
      filter_true_of_mem fun _ _ => mem_image_of_mem f (mem_univ _)]
  rw [sum_add_distrib, hU, hV, sum_const, smul_eq_mul] at hsum
  change 2 * A.card ≤ B.card
  omega

theorem rank_univ : rank left right boundary (univ : Finset (Edge L)) = 2 * L := by
  rw [rank_formula]
  have h : (comps left right boundary (univ : Finset (Edge L))).card ≤ 1 := by
    by_contra! h
    have := deleted_edges univ h
    rw [compl_univ, card_empty] at this
    omega
  have := card_pos.mpr (comps_nonempty (univ : Finset (Edge L)))
  omega

theorem negative_bound (T : Finset (Edge L)) (ht : rank left right boundary T < 2 * L) :
    2 * (2 * L - rank left right boundary T) + 2 ≤ Tᶜ.card := by
  rw [rank_formula] at ht ⊢
  have := deleted_edges T (by omega)
  omega

theorem hneg (a : Edge L → ℤ) (j : ℕ) (_hj : 0 < j)
    (h : rank left right boundary (rest a j) < rank left right boundary (univ : Finset (Edge L))) :
    2 * (rank left right boundary (univ : Finset (Edge L)) - rank left right boundary (rest a j)) + 2 ≤
      (neg a j).card := by
  rw [rank_univ] at h ⊢
  have heq : neg a j = (rest a j)ᶜ := by ext; simp [neg, rest]
  rw [heq]
  exact negative_bound _ h

/-- Each class contributes at most twice its size minus two and the
inequality is strict for every class containing an edge. -/
private theorem monochromatic_bound {T : Finset (Edge L)} (ht : T.Nonempty)
    {C : Type*} [DecidableEq C] (f : Vertex L → C)
    (he : ∀ e ∈ T, f (left e) = f (right e)) :
    T.card + 2 * (univ.image f).card < 2 * Fintype.card (Vertex L) := by
  let A := univ.image f
  let U := fun c => T.filter fun e => f (left e) = c
  let V := fun c => univ.filter fun x => f x = c
  have hsmall : ∀ c, (U c).Nonempty → (U c).card + 2 < 2 * (V c).card := by
    intro c hc
    have hsub : U c ⊆ inside (V c) := by
      intro e he'
      obtain ⟨ht,hc'⟩ := mem_filter.mp he'
      exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hc'⟩,
        mem_filter.mpr ⟨mem_univ _, (he _ ht).symm.trans hc'⟩⟩
    obtain ⟨e,he'⟩ := hc
    obtain ⟨hl,hr⟩ := (mem_filter.mp (hsub he')).2
    have h₂ : 2 ≤ (V c).card := by
      have hne := left_ne_right e
      have hh : ¬ (V c).card ≤ 1 := fun h => hne (card_le_one.mp h _ hl _ hr)
      omega
    have := sparse _ h₂
    have := card_le_card hsub
    omega
  have hle : ∀ c ∈ A, (U c).card + 2 ≤ 2 * (V c).card := by
    intro c hc
    by_cases hu : (U c).Nonempty
    · exact (hsmall c hu).le
    obtain ⟨x,hx,hfx⟩ := mem_image.mp hc
    have := card_pos.mpr (show (V c).Nonempty from ⟨x,mem_filter.mpr ⟨hx,hfx⟩⟩)
    have := mt card_pos.mp hu
    omega
  obtain ⟨e,hen⟩ := ht
  have hlt := sum_lt_sum hle ⟨f (left e),mem_image_of_mem _ (mem_univ _),
    hsmall _ ⟨e,mem_filter.mpr ⟨hen,rfl⟩⟩⟩
  have hU : (∑ c ∈ A, (U c).card) = T.card := by
    unfold U
    rw [sum_card_fiberwise_eq_card_filter T A (fun e => f (left e)),
      filter_true_of_mem fun _ _ => mem_image_of_mem f (mem_univ _)]
  have hV : (∑ c ∈ A, (V c).card) = Fintype.card (Vertex L) := by
    unfold V
    rw [sum_card_fiberwise_eq_card_filter univ A f,
      filter_true_of_mem fun _ _ => mem_image_of_mem f (mem_univ _), card_univ]
  rw [sum_add_distrib, hU, sum_const, smul_eq_mul, Nat.mul_comm _ 2, ← mul_sum, hV] at hlt
  exact hlt

/-- Distinguishing the four original boundary vertices increases the component
count by at least three, even if the coloring also splits some other classes. -/
private theorem split_root {C D : Type*} [DecidableEq C] [DecidableEq D]
    (q : Vertex L → C) (col : Vertex L → D)
    (hq : ∀ x ∈ boundary, ∀ y ∈ boundary, q x = q y)
    (hb : Set.InjOn col ↑(boundary (L := L))) :
    (univ.image q).card + 3 ≤ (univ.image (fun x => (q x, col x))).card := by
  obtain ⟨z,hz⟩ := boundary_nonempty (L := L)
  let f := fun x => (q x,col x)
  let A := univ.image f
  let B := (boundary (L := L)).image f
  have hAB : B ⊆ A := image_subset_image (subset_univ _)
  have hB : B.card = 4 := by
    have hf : Set.InjOn f ↑(boundary (L := L)) := fun x hx y hy h => hb hx hy (congrArg Prod.snd h)
    exact (card_image_of_injOn hf).trans card_boundary
  have hsub : (univ.image q).erase (q z) ⊆ (A \ B).image Prod.fst := by
    intro c hc
    obtain ⟨hne,hc⟩ := mem_erase.mp hc
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    refine mem_image.mpr ⟨f x, mem_sdiff.mpr ⟨mem_image_of_mem f hx, ?_⟩, rfl⟩
    intro h
    obtain ⟨y,hy,hyx⟩ := mem_image.mp h
    exact hne ((congrArg Prod.fst hyx.symm).trans (hq _ hy _ hz))
  have hle := (card_le_card hsub).trans card_image_le
  rw [card_sdiff_of_subset hAB, card_erase_of_mem (mem_image_of_mem _ (mem_univ _))] at hle
  have := card_le_card hAB
  change (univ.image q).card + 3 ≤ A.card
  omega

/-- A threshold graph that never connects distinct boundary vertices is strictly sparse
relative to its rank after those boundary vertices are identified. -/
theorem positive_bound {T : Finset (Edge L)} (ht : T.Nonempty) {C : Type*}
    (col : Vertex L → C) (hb : Set.InjOn col ↑(boundary (L := L)))
    (he : ∀ e ∈ T, col (left e) = col (right e)) :
    T.card < 2 * rank left right boundary T := by
  classical
  let q := Quot.mk (rel left right boundary T)
  have hq : ∀ x ∈ boundary, ∀ y ∈ boundary, q x = q y :=
    fun _ hx _ hy => Quot.sound (.inl ⟨hx,hy⟩)
  have hs := split_root q col hq hb
  have hm := monochromatic_bound ht (fun x => (q x,col x))
    (fun e hen => Prod.ext (Quot.sound (.inr ⟨e,hen,rfl,rfl⟩)) (he e hen))
  rw [card_vertex] at hm
  rw [rank_formula]
  change T.card < 2 * (2 * L + 1 - (univ.image q).card)
  omega

end ES.Cuts
