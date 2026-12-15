import ES.TreeDefs

/-!
# Greedy bases
Process the minimum-weight edge last. If adding it increases the rank,
it also increases the rank of the previously selected independent set.
Thus the selected set has maximal rank simultaneously at every threshold.
-/
namespace ES.Tree
open Finset
variable {E : Type*} [DecidableEq E] {r : Finset E → ℕ}

theorem IsRank.mono (hr : IsRank r) : Monotone r := by
  intro I J h
  have hl : ∀ S : Finset E, r I ≤ r (S ∪ I) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert e S _ ih =>
      rw [insert_union]
      have := hr.step (S ∪ I) e
      omega
  simpa [union_eq_left.mpr h] using hl J

/-- The simultaneous threshold equalities characterizing Kruskal's choice. -/
theorem kruskal (hr : IsRank r) (a : E → ℤ) (S : Finset E) :
    ∃ T ⊆ S, T.card = r S ∧ r T = r S ∧
      ∀ j : ℤ, (T.filter fun e => j ≤ a e).card = r (S.filter fun e => j ≤ a e) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · subst S
      exact ⟨∅, by simp [hr.empty]⟩
    obtain ⟨e, he, hmin⟩ := S.exists_min_image a h
    let J := S.erase e
    have hJ : J ⊆ S := erase_subset _ _
    have hS : insert e J = S := insert_erase he
    obtain ⟨T,hT,hcard,hfull,hthr⟩ := ih J (erase_ssubset he)
    have ht : T ⊆ S := hT.trans hJ
    have hfilter : ∀ j : ℤ, a e < j →
        (S.filter fun x => j ≤ a x) = (J.filter fun x => j ≤ a x) := by
      intro j hj
      conv => lhs; rw [← hS]
      simp only [filter_insert, not_le.mpr hj, ite_false]
    have base : ∀ U ⊆ S, U.card = r S →
        ∀ j : ℤ, j ≤ a e → (U.filter fun x => j ≤ a x).card = r (S.filter fun x => j ≤ a x) := by
      intro U hU hcard j hj
      have hall : ∀ x ∈ S, j ≤ a x := fun x hx => hj.trans (hmin x hx)
      rw [filter_eq_self.mpr (fun x hx => hall x (hU hx)),filter_eq_self.mpr hall,hcard]
    rcases hr.step J e with h | h
    · rw [hS] at h
      refine ⟨T,ht,hcard.trans h.symm,hfull.trans h.symm,fun j => ?_⟩
      rcases le_or_gt j (a e) with hj | hj
      · exact base T ht (hcard.trans h.symm) j hj
      · rw [hfilter j hj, hthr]
    · have hstep : r (insert e T) = r T + 1 := by
        rcases hr.step T e with h' | h'
        · have := hr.closed hT e h'
          omega
        · exact h'
      have heT : e ∉ T := fun heT => notMem_erase _ _ (hT heT)
      have hU : insert e T ⊆ S := insert_subset he ht
      rw [hS] at h
      have hcard' : (insert e T).card = r S := by rw [card_insert_of_notMem heT, hcard, h]
      refine ⟨insert e T,hU,hcard',by omega,fun j => ?_⟩
      rcases le_or_gt j (a e) with hj | hj
      · exact base _ hU hcard' j hj
      · rw [hfilter j hj, filter_insert, ite_eq_right (not_le.mpr hj), hthr]

end ES.Tree
