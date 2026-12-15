import Mathlib

/-! # Edge bounds for the chain of rectangles (§3)

The endpoints remain distinct here. They will be identified only in the rank calculation.
-/

namespace ES.Cuts

open Finset

abbrev Vertex (L : ℕ) := Fin (L+2) × Bool
abbrev Edge (L : ℕ) := Fin (L+1) × Bool × Bool

variable {L : ℕ}

def left (e : Edge L) : Vertex L := (e.1.castSucc, e.2.1)
def right (e : Edge L) : Vertex L := (e.1.succ, e.2.2)
def boundary : Finset (Vertex L) := ({0, Fin.last (L+1)} : Finset (Fin (L+2))) ×ˢ univ

@[simp] theorem card_boundary : (boundary (L := L)).card = 4 := by
  have hn : (0 : Fin (L+2)) ≠ Fin.last (L+1) := by
    intro h
    have := congrArg Fin.val h
    simp at this
  simp [boundary, hn]

theorem boundary_nonempty : (boundary (L := L)).Nonempty :=
  card_pos.mp (by rw [card_boundary]; decide)

@[simp] theorem card_vertex : Fintype.card (Vertex L) = 2 * L + 4 := by
  simp [Vertex]; omega

@[simp] theorem card_edge : Fintype.card (Edge L) = 4 * (L + 1) := by
  simp [Edge]; omega

theorem left_lt_right (e : Edge L) : (left e).1 < (right e).1 := by
  simp [left, right, Fin.lt_def]

theorem left_ne_right (e : Edge L) : left e ≠ right e :=
  fun h => (left_lt_right e).ne (congrArg Prod.fst h)

/-- The induced edges on an arbitrary vertex set. -/
def inside (S : Finset (Vertex L)) : Finset (Edge L) :=
  univ.filter fun e => left e ∈ S ∧ right e ∈ S

/-- The cut of a vertex set in the original chain. -/
def cut (S : Finset (Vertex L)) : Finset (Edge L) :=
  univ.filter fun e => (left e ∈ S ∧ right e ∉ S) ∨ (left e ∉ S ∧ right e ∈ S)

private theorem edge_ext {e f : Edge L}
    (h : left e = left f) (k : right e = right f) : e = f := by
  simp only [left, right, Prod.mk.injEq, Fin.castSucc_inj, Fin.succ_inj] at h k
  exact Prod.ext h.1 (Prod.ext h.2 k.2)

/-- Order the vertices by layer. The first two have at most one incoming edge between
them. Recording the right endpoint and the left label costs two slots per later vertex. -/
theorem sparse (S : Finset (Vertex L)) (hs : 2 ≤ S.card) :
    (inside S).card + 3 ≤ 2 * S.card := by
  obtain ⟨a, ha, hma⟩ := exists_min_image S Prod.fst (card_pos.mp (by omega))
  have hcard := card_erase_of_mem ha
  obtain ⟨b, hb, hmb⟩ := exists_min_image (S.erase a) Prod.fst (card_pos.mp (by omega))
  have hcard' := card_erase_of_mem hb
  have he : ∀ e ∈ inside S, right e ∈ S.erase a := by
    intro e h
    obtain ⟨hl,hr⟩ := (mem_filter.mp h).2
    refine mem_erase.mpr ⟨?_,hr⟩
    exact fun eq => (not_lt_of_ge (hma _ hl)) (eq ▸ left_lt_right e)
  have hsmall : ((inside S).filter fun e => right e = b).card ≤ 1 := by
    have hl : ∀ e ∈ inside S, right e = b → left e = a := by
      intro e hen heq
      by_contra hne
      have hm := hmb _ (mem_erase.mpr ⟨hne, (mem_filter.mp hen).2.1⟩)
      exact (not_lt_of_ge hm) (heq ▸ left_lt_right e)
    apply card_le_one.mpr
    intro e hen f hfn
    obtain ⟨he₀,he₁⟩ := mem_filter.mp hen
    obtain ⟨hf₀,hf₁⟩ := mem_filter.mp hfn
    exact edge_ext ((hl _ he₀ he₁).trans (hl _ hf₀ hf₁).symm) (he₁.trans hf₁.symm)
  have hbig : ((inside S).filter fun e => ¬right e = b).card ≤
      (((S.erase a).erase b) ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn (fun e => (right e, e.2.1))
    · intro e hen
      obtain ⟨he₀,he₁⟩ := mem_filter.mp hen
      exact mem_product.mpr ⟨mem_erase.mpr ⟨he₁,he _ he₀⟩, mem_univ _⟩
    · intro e _ f _ h
      simp only [right, Prod.mk.injEq, Fin.succ_inj] at h
      exact Prod.ext h.1.1 (Prod.ext h.2 h.1.2)
  rw [card_product, card_univ, Fintype.card_bool] at hbig
  have hpart := card_filter_add_card_filter_not (s := inside S) (fun e => right e = b)
  omega

private theorem two_left (x : Vertex L) (hx : x ∉ boundary) :
    (univ.filter (fun e : Edge L => left e = x)).card = 2 := by
  obtain ⟨⟨i,hi⟩,a⟩ := x
  have hi' : i < L + 1 := by
    by_contra h
    have heq : (⟨i,hi⟩ : Fin (L + 2)) = Fin.last (L+1) := Fin.ext (by simp; omega)
    exact hx (by simp [boundary,heq])
  let j : Fin (L+1) := ⟨i,hi'⟩
  refine card_eq_two.mpr ⟨(j,a,false), (j,a,true), by simp, ?_⟩
  change univ.filter (fun e : Edge L => left e = (j.castSucc,a)) = _
  ext ⟨k,b,c⟩
  cases c <;> simp [left]

private theorem two_right (x : Vertex L) (hx : x ∉ boundary) :
    (univ.filter (fun e : Edge L => right e = x)).card = 2 := by
  obtain ⟨⟨i,hi⟩,a⟩ := x
  cases i with
  | zero => exact (hx (by simp [boundary])).elim
  | succ i =>
    let j : Fin (L+1) := ⟨i, by omega⟩
    refine card_eq_two.mpr ⟨(j,false,a), (j,true,a), by simp, ?_⟩
    change univ.filter (fun e : Edge L => right e = (j.succ,a)) = _
    ext ⟨k,b,c⟩
    cases b <;> simp [right]

theorem degree_count (S : Finset (Vertex L)) (hint : Disjoint S boundary) :
    (cut S).card + 2 * (inside S).card = 4 * S.card := by
  have hl : (univ.filter (fun e : Edge L => left e ∈ S)).card = S.card * 2 := by
    rw [← sum_card_fiberwise_eq_card_filter]
    exact (sum_congr rfl fun x hx => two_left x (disjoint_left.mp hint hx)).trans (by simp)
  have hr : (univ.filter (fun e : Edge L => right e ∈ S)).card = S.card * 2 := by
    rw [← sum_card_fiberwise_eq_card_filter]
    exact (sum_congr rfl fun x hx => two_right x (disjoint_left.mp hint hx)).trans (by simp)
  have hcount : (cut S).card + 2 * (inside S).card =
      (univ.filter (fun e : Edge L => left e ∈ S)).card +
      (univ.filter (fun e : Edge L => right e ∈ S)).card := by
    simp only [cut, inside, card_filter, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases h : left e ∈ S <;> by_cases k : right e ∈ S <;> simp [h,k]
  omega

theorem cut_bound (S : Finset (Vertex L)) (hint : Disjoint S boundary)
    (hs : S.Nonempty) : 4 ≤ (cut S).card := by
  have h := degree_count S hint
  have hpos := card_pos.mpr hs
  by_cases h₂ : 2 ≤ S.card
  · have := sparse S h₂
    omega
  have hzero : inside S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hl,hr⟩ := (mem_filter.mp he).2
    exact left_ne_right e (card_le_one.mp (by omega : S.card ≤ 1) _ hl _ hr)
  rw [hzero, card_empty] at h
  omega

theorem cut_bound_many (S : Finset (Vertex L)) (hint : Disjoint S boundary)
    (hs : 2 ≤ S.card) : 6 ≤ (cut S).card := by
  have := degree_count S hint
  have := sparse S hs
  omega

theorem cut_compl (S : Finset (Vertex L)) : cut Sᶜ = cut S := by
  ext e
  simp [cut, or_comm]

end ES.Cuts
