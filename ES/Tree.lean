import ES.TreeRank
import ES.TreeKruskal

/-!
# Integer weights on a maximum spanning tree
Each level separating a vertex from the root contributes at least two.
This controls the entire pole order, so the bicanonical argument can
absorb one factor of an interior coordinate without taking tensor powers.
-/
namespace ES.Tree
open Finset
variable {E : Type*}

private theorem count_levels (w : ℤ) (M : ℕ) (h : w ≤ M) :
    (∑ k ∈ range M, if ((k+1 : ℕ) : ℤ) ≤ w then (1 : ℤ) else 0) = (w.toNat : ℤ) := by
  have heq : ((range M).filter fun k => ((k+1 : ℕ) : ℤ) ≤ w) = range w.toNat := by
    ext
    simp only [mem_filter,mem_range]
    omega
  rw [sum_boole,heq,card_range]

theorem weights_by_levels (a : E → ℤ) (M : ℕ) (h : ∀ e, (a e).natAbs ≤ M) (S : Finset E) :
    (∑ e ∈ S, a e) = ∑ k ∈ range M,
      (((S.filter fun e => ((k+1 : ℕ) : ℤ) ≤ a e).card : ℤ) -
        ((S.filter fun e => a e ≤ -((k+1 : ℕ) : ℤ)).card : ℤ)) := by
  simp only [← sum_boole, ← sum_sub_distrib]
  rw [sum_comm (s := range M)]
  apply sum_congr rfl
  intro e _
  rw [sum_sub_distrib,count_levels _ _ (by have := h e; omega)]
  have hneg : (∑ k ∈ range M, if a e ≤ -((k+1 : ℕ) : ℤ) then (1 : ℤ) else 0) =
      ((-a e).toNat : ℤ) := by
    rw [← count_levels (-a e) M (by have := h e; omega)]
    apply sum_congr rfl
    intro k _
    split_ifs <;> omega
  rw [hneg]
  omega

variable [Fintype E] {r : Finset E → ℕ}

def level (r : Finset E → ℕ) (a : E → ℤ) (j : ℕ) : ℤ :=
  2 * (r (pos a j) : ℤ) - (pos a j).card +
    ((neg a j).card : ℤ) - 2 * ((r univ : ℤ) - r (rest a j))

theorem tree_formula (a : E → ℤ) (M : ℕ) (h : ∀ e, (a e).natAbs ≤ M)
    {T : Finset E} (ht : T.card = r univ)
    (hthr : ∀ j : ℤ, (T.filter fun e => j ≤ a e).card = r (univ.filter fun e => j ≤ a e)) :
    2 * (∑ e ∈ T, a e) - ∑ e, a e = ∑ k ∈ range M, level r a (k+1) := by
  rw [weights_by_levels a M h T, weights_by_levels a M h univ, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  let j := k+1
  have hrest (S : Finset E) : (S.filter fun e => 1 - (j : ℤ) ≤ a e) =
      (S.filter fun e => -(j : ℤ) < a e) := by
    apply filter_congr
    intro e _
    omega
  have he := hthr (1 - (j : ℤ))
  rw [hrest,hrest] at he
  have hboth := card_filter_add_card_filter_not (s := T) (fun e => a e ≤ -(j : ℤ))
  simp only [not_le,he,ht] at hboth
  rw [hthr]
  unfold level pos neg rest
  dsimp only [j] at hboth
  omega

private theorem bound_level (a : E → ℤ)
    (hpos : ∀ j : ℕ, 0 < j → (pos a j).Nonempty → (pos a j).card < 2 * r (pos a j))
    (hneg : ∀ j : ℕ, 0 < j → r (rest a j) < r univ →
      2 * (r univ - r (rest a j)) + 2 ≤ (neg a j).card)
    (j : ℕ) (hj : 0 < j) :
    0 ≤ level r a j ∧ ((pos a j).Nonempty → 1 ≤ level r a j) ∧
      (r (rest a j) < r univ → 2 ≤ level r a j) := by
  specialize hpos j hj
  specialize hneg j hj
  unfold level
  rw [← card_pos] at hpos ⊢
  omega

variable [DecidableEq E]

/-- Kruskal's tree with the lower bound needed for the bicanonical form.
Here `p` is the largest pole depth, or zero if there is no pole. -/
theorem exists_tree (a : E → ℤ) (p : ℕ) (hr : IsRank r)
    (hpos : ∀ j : ℕ, 0 < j → (pos a j).Nonempty → (pos a j).card < 2 * r (pos a j))
    (hneg : ∀ j : ℕ, 0 < j → r (rest a j) < r univ →
      2 * (r univ - r (rest a j)) + 2 ≤ (neg a j).card)
    (hp : ∀ j : ℕ, 0 < j → j ≤ p → r (rest a j) < r univ)
    (hgap : ∀ e, a e ≠ 1 ∧ a e ≠ -1) (hb : ∀ e, -(p:ℤ) ≤ a e) (hp1 : p ≠ 1) :
    ∃ T : Finset E, T.card = r univ ∧ r T = r univ ∧
      ((∃ e, a e ≠ 0) → 2 + (p:ℤ) ≤ 2 * (∑ e ∈ T, a e) - ∑ e, a e) := by
  obtain ⟨T, -, ht, hf, hthr⟩ := kruskal hr a univ
  refine ⟨T, ht, hf, ?_⟩
  rintro ⟨e,he⟩
  let M := 2 + p + ∑ x, (a x).natAbs
  have hM : ∀ x, (a x).natAbs ≤ M := by
    intro x
    exact (single_le_sum (f := fun x => (a x).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_univ x)).trans (Nat.le_add_left _ _)
  rw [tree_formula a M hM ht hthr]
  have hlev (k : ℕ) := bound_level a hpos hneg (k+1) (by omega)
  have hsum (m : ℕ) (hm : m ≤ M) (c : ℤ)
      (hc : ∀ k, k < m → c ≤ level r a (k+1)) :
      (m : ℤ) * c ≤ ∑ k ∈ range M, level r a (k+1) := by
    calc
      _ = ∑ _k ∈ range m, c := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ range m, level r a (k+1) := sum_le_sum fun k hk => hc k (mem_range.mp hk)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun k _ _ => (hlev k).1)
  by_cases hz : p = 0
  · have h := hsum 2 (by unfold M; omega) 1 (by
      intro k hk
      apply (hlev k).2.1
      have := hgap e
      have := hb e
      exact ⟨e,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩)
    omega
  · have h := hsum p (by unfold M; omega) 2
      (fun k hk => (hlev k).2.2 (hp _ (by omega) hk))
    omega


omit [Fintype E] in
/-- A subset of an independent set has at least as much rank as cardinality. -/
theorem IsRank.independent_subset (hr : IsRank r) {I S : Finset E}
    (hi : I ⊆ S) (hs : S.card = r S) : I.card ≤ r I := by
  have h (U : Finset E) : r (U ∪ I) ≤ U.card + r I := by
    induction U using Finset.induction_on with
    | empty => simp
    | insert e U he ih =>
      rw [insert_union,card_insert_of_notMem he]
      have := hr.step (U ∪ I) e
      omega
  have h' := h (S \ I)
  rw [sdiff_union_of_subset hi,card_sdiff_of_subset hi] at h'
  have := card_le_card hi
  omega

/-- In particular, with signed weights the simultaneous threshold equalities
give a maximum-weight basis. -/
theorem maximal_weight (hr : IsRank r) (a : E → ℤ)
    {T S : Finset E} (ht : T.card = r univ)
    (hthr : ∀ j : ℤ, (T.filter fun e => j ≤ a e).card = r (univ.filter fun e => j ≤ a e))
    (hs : S.card = r univ) (hs' : r S = r univ) :
    (∑ e ∈ S, a e) ≤ ∑ e ∈ T, a e := by
  have hle (j : ℤ) :
      (S.filter fun e => j ≤ a e).card ≤ (T.filter fun e => j ≤ a e).card := by
    rw [hthr]
    apply (hr.independent_subset (filter_subset _ S) (hs.trans hs'.symm)).trans
    exact hr.mono (filter_subset_filter _ (subset_univ _))
  let M := ∑ x, (a x).natAbs
  have hM : ∀ x, (a x).natAbs ≤ M :=
    fun x => single_le_sum (f := fun x => (a x).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ x)
  rw [weights_by_levels a M hM S,weights_by_levels a M hM T]
  apply sum_le_sum
  intro k _
  have hpos := hle ((k+1 : ℕ) : ℤ)
  have hneg := hle (1 - ((k+1 : ℕ) : ℤ))
  have hrest (U : Finset E) : (U.filter fun e => 1 - ((k+1 : ℕ) : ℤ) ≤ a e) =
      (U.filter fun e => -((k+1 : ℕ) : ℤ) < a e) := by
    apply filter_congr
    intro e _
    omega
  rw [hrest,hrest] at hneg
  have hS := card_filter_add_card_filter_not (s := S) (fun e => a e ≤ -((k+1 : ℕ) : ℤ))
  have hT := card_filter_add_card_filter_not (s := T) (fun e => a e ≤ -((k+1 : ℕ) : ℤ))
  simp only [not_le] at hS hT
  omega

end ES.Tree
