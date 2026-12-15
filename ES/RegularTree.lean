import ES.RegularOrder
import ES.Tree

/-!
# General type of the field of power equations (§3)

The determinant of the tree coordinates relates the logarithmic wedge to
the bicanonical coefficient. The tree inequality is used for all orders,
including arbitrarily large negative ones, separately in each valuation.
-/

noncomputable section
namespace ES.Power
open Finset ES.Cuts ES.Tree ER.DiscreteOrder ER.LogFrame
open UniformBombieriLang.BirationalTypes

variable {k K : Type} [Field k] [Field K] [Algebra k K] {L : ℕ}
variable {u : Vertex L → K} {z : Edge L → K} {r : Edge L → ℕ}

/-- The bicanonical form and every coordinate multiple are regular. -/
theorem bicanonical
    (hb : ∀ x ∈ boundary, ∃ c : k, u x = algebraMap k K c)
    (hi : Set.InjOn u ↑(boundary (L := L)))
    (ha : AlgebraicIndependent k (coords u))
    (hr : ∀ e, 2 ≤ r e) (hz : ∀ e, z e ^ r e = u (left e) - u (right e))
    {δ : Fin (2 * L) → Derivation k K K} (hδ : jacobian δ (coords u) = 1)
    {b : K} (hb' : b = 1 ∨ ∃ i, b = coords u i) :
    Regular δ 2 (theta (diff u) * b) := by
  have hne (e : Edge L) : diff u e ≠ 0 :=
    sub_ne_zero.mpr (fun h => left_ne_right e (inj_vertices hb hi ha h))
  apply (regular_iff δ _ _).mpr
  intro O hO hk
  have hw (x) (hx : x ∈ boundary) : w O (u x) = 0 := by
    obtain ⟨c,hc⟩ := hb x hx
    rw [hc,w_const O hk]
  have hbnd (p : ℕ) (he : ∀ e, -(p:ℤ) ≤ order O (diff u e)) : w O b ≤ p := by
    rcases hb' with rfl | ⟨i,rfl⟩
    · rw [w_one]; omega
    · exact pole_bound O hw p he (interior L i)
  by_cases hzero : ∀ e, order O (diff u e) = 0
  · have he (e : Edge L) : -((0 : ℕ) : ℤ) ≤ order O (diff u e) := by simp [hzero]
    apply regular_integral O hδ _ hne hzero
    · exact (w_nonpos_iff O b).mp (by simpa using hbnd 0 he)
    · intro i
      exact (w_nonpos_iff O _).mp (by simpa [coords] using pole_bound O hw 0 he (interior L i))
  push Not at hzero
  have hgap := order_gap O hr hz
  obtain ⟨p,hp1,hp,hj⟩ := pole_depth O hgap
  obtain ⟨T,hcard,hrank,hcost⟩ :=
    exists_tree (order O ∘ diff u) p (graphic_isRank left right boundary)
      (positive_orders O hk hb hi) (hneg _)
      (fun j hj' hje => rank_drop O hw j hj' (hj j hj' hje)) hgap hp hp1
  rw [rank_univ] at hcard hrank
  let t : Fin (2 * L) ≃ ↥T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hcard])).symm
  have hc : Joined T := fun f => const_of_rank hrank f
  apply regular_frame O hk δ (fun i => diff u (t i)) (fun i => hne (t i))
    (tree_jacobian hc t hb hδ) hne
  have hs : (∑ i, order O (diff u (t i))) = ∑ e ∈ T, order O (diff u e) :=
    (t.sum_comp (fun e => order O (diff u e))).trans (sum_coe_sort T (order O ∘ diff u))
  rw [hs]
  exact (add_le_add_right (hbnd p hp) _).trans (hcost hzero)

/-- Proposition 3.1 for the function field of every dominant component.
All data required by the arithmetic input, including the transcendence
basis and the dual derivations, are constructed in the proof. -/
theorem generalType [CharZero k] (u : Vertex L → K) (z : Edge L → K) (r : Edge L → ℕ)
    (hb : ∀ x ∈ boundary, ∃ c : k, u x = algebraMap k K c)
    (hi : Set.InjOn u ↑(boundary (L := L)))
    (ha : AlgebraicIndependent k (coords u))
    (hr : ∀ e, 2 ≤ r e) (hz : ∀ e, z e ^ r e = u (left e) - u (right e))
    (hg : IntermediateField.adjoin k (Set.range u ∪ Set.range z) = ⊤) :
    GeneralType k K := by
  have ht := transcendence hb ha hr hz hg
  obtain ⟨δ,hδ⟩ := exists_dual ht
  have hf : (⊤ : IntermediateField k K).FG := by
    rw [← hg]
    exact IntermediateField.fg_adjoin_of_finite
      ((Set.finite_range u).union (Set.finite_range z))
  refine ⟨hf, 2 * L, coords u, δ, 2, theta (diff u), ht, hδ, by decide, ?_, ?_, ?_⟩
  · exact theta_ne_zero fun e =>
      sub_ne_zero.mpr (fun h => left_ne_right e (inj_vertices hb hi ha h))
  · simpa only [mul_one] using bicanonical hb hi ha hr hz hδ (b := 1) (Or.inl rfl)
  · exact fun i => bicanonical hb hi ha hr hz hδ (Or.inr ⟨i,rfl⟩)

end ES.Power
