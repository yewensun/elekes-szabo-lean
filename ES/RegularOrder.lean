import ES.RegularGraph
import ES.CutsRank

/-!
# Verification of the Kruskal hypotheses in every DVR

Positive levels cannot connect two boundary vertices even before the
boundary contraction. At a pole of depth p the rank drops at *every*
negative level from 1 to p. This quantitative form of the calculation
will clear the coordinate poles without passing to a high tensor power.
-/

noncomputable section
namespace ES.Power
open Finset ES.Cuts ES.Tree ER.DiscreteOrder

variable {k K : Type} [Field k] [Field K] [Algebra k K] {L : ℕ}
variable (O : ValuationSubring K) [IsDiscreteValuationRing O] {u : Vertex L → K}

/-- Vertices joined at positive levels have equal images modulo the maximal ideal. -/
theorem positive_orders (hk : ∀ c : k, algebraMap k K c ∈ O)
    (hb : ∀ x ∈ boundary, ∃ c : k, u x = algebraMap k K c)
    (hi : Set.InjOn u ↑(boundary (L := L))) (j : ℕ) (hj : 0 < j)
    (ht : (pos (order O ∘ diff u) j).Nonempty) :
    (pos (order O ∘ diff u) j).card <
      2 * rank left right boundary (pos (order O ∘ diff u) j) := by
  let f (x : Vertex L) : Set K := {y | O.valuation (u x - y) < 1}
  apply positive_bound ht f
  · intro x hx y hy h
    apply hi hx hy
    by_contra hxy
    have hne := sub_ne_zero.mpr hxy
    have hw : w O (u x - u y) = 0 := by
      obtain ⟨a,ha⟩ := hb x hx
      obtain ⟨b,hb'⟩ := hb y hy
      rw [ha,hb',← map_sub,w_const O hk]
    have hmem : u y ∈ f x := by
      rw [h]
      change O.valuation (u y - u y) < 1
      simp
    exact ((w_eq_zero_iff O hne).mp hw).not_lt hmem
  · intro e he
    have ht' : (j : ℤ) ≤ -w O (diff u e) := (mem_filter.mp he).2
    have hn : diff u e ≠ 0 := by
      intro h
      rw [h,w_zero] at ht'
      omega
    have hw : O.valuation (u (left e) - u (right e)) < 1 := by
      have h : w O (diff u e) < w O 1 := by rw [w_one]; omega
      simpa only [diff, map_one] using (w_lt_iff O hn one_ne_zero).mp h
    ext y
    change O.valuation (u (left e) - y) < 1 ↔ O.valuation (u (right e) - y) < 1
    constructor
    · intro h
      simpa only [sub_sub_sub_cancel_left] using O.valuation.map_sub_lt h hw
    · intro h
      simpa only [sub_add_sub_cancel] using O.valuation.map_add_lt hw h

private theorem eq_low {x y : K} {j : ℕ} (hj : 0 < j) (he : w O (x-y) < j) :
    w O x < j ↔ w O y < j := by
  constructor
  · intro hx
    by_cases hy : y = 0
    · rw [hy,w_zero]; omega
    have h := w_le_max_sub O hy x
    rw [← neg_sub x y,w_neg] at h
    omega
  · intro hy
    by_cases hx : x = 0
    · rw [hx,w_zero]; omega
    have h := w_le_max_sub O hx y
    omega

/-- If all vertices reach the root along retained edges, no coordinate can
have a pole of depth at least j. -/
theorem low_of_joined (hw : ∀ x ∈ boundary, w O (u x) = 0) {j : ℕ} (hj : 0 < j)
    {T : Finset (Edge L)} (hT : Joined T) (he : ∀ e ∈ T, w O (diff u e) < j)
    (x : Vertex L) : w O (u x) < j := by
  let f := fun y => w O (u y) < j
  have hfb (y : Vertex L) (hy : y ∈ boundary) : f y := by
    unfold f; rw [hw y hy]; omega
  have hfe (e : Edge L) (h : e ∈ T) : f (left e) = f (right e) :=
    propext (eq_low O hj (he _ h))
  obtain ⟨a,ha⟩ := boundary_nonempty (L := L)
  exact (hT f (fun y hy z hz => propext (iff_of_true (hfb y hy) (hfb z hz))) hfe a x).mp (hfb a ha)

/-- The maximum pole depth of an edge bounds all the coordinate poles. -/
theorem pole_bound (hw : ∀ x ∈ boundary, w O (u x) = 0) (p : ℕ)
    (he : ∀ e, -(p:ℤ) ≤ order O (diff u e)) (x : Vertex L) :
    w O (u x) ≤ p := by
  have hj : Joined (univ : Finset (Edge L)) :=
    fun f => const_of_rank rank_univ f
  have h := low_of_joined O hw (Nat.succ_pos p) hj (fun e _ => by
    have h := he e; unfold order at h; omega) x
  omega

theorem rank_drop (hw : ∀ x ∈ boundary, w O (u x) = 0)
    (j : ℕ) (hj : 0 < j) (hp : ∃ e, j ≤ w O (diff u e)) :
    rank left right boundary (rest (order O ∘ diff u) j) <
      rank left right boundary (univ : Finset (Edge L)) := by
  rw [rank_univ]
  apply lt_of_le_of_ne (rank_le _)
  intro h
  have hc : Joined (rest (order O ∘ diff u) j) :=
    fun f => const_of_rank h f
  have hl := low_of_joined O hw hj hc (fun e he => by
    have h' : -(j:ℤ) < -w O (diff u e) := (mem_filter.mp he).2
    omega)
  obtain ⟨e,he⟩ := hp
  have hn : diff u e ≠ 0 := by
    intro h0
    rw [h0,w_zero] at he
    omega
  exact he.not_gt ((w_sub_le O hn).trans_lt (max_lt (hl _) (hl _)))

theorem order_gap {z : Edge L → K} {r : Edge L → ℕ} (hr : ∀ e, 2 ≤ r e)
    (hz : ∀ e, z e ^ r e = u (left e) - u (right e)) (e : Edge L) :
    order O (diff u e) ≠ 1 ∧ order O (diff u e) ≠ -1 := by
  rw [order, diff, ← hz, w_pow]
  have h : (2 : ℤ) ≤ r e := by exact_mod_cast hr e
  rcases lt_trichotomy (w O (z e)) 0 with h' | h' | h'
  · have := mul_le_mul_of_nonneg_left (show w O (z e) ≤ -1 by omega)
      (Int.natCast_nonneg (r e))
    omega
  · rw [h',mul_zero]
    decide
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ w O (z e) by omega)
      (Int.natCast_nonneg (r e))
    omega

theorem pole_depth (hgap : ∀ e, order O (diff u e) ≠ 1 ∧ order O (diff u e) ≠ -1) :
    ∃ p : ℕ, p ≠ 1 ∧ (∀ e, -(p:ℤ) ≤ order O (diff u e)) ∧
      (∀ j : ℕ, 0 < j → j ≤ p → ∃ e, j ≤ w O (diff u e)) := by
  obtain ⟨e,_,he⟩ := exists_max_image univ (fun e => w O (diff u e)) univ_nonempty
  refine ⟨(w O (diff u e)).toNat,?_,?_,?_⟩
  · have h := (hgap e).2
    unfold order at h
    omega
  · intro i
    have h := he i (mem_univ _)
    unfold order
    omega
  · intro j hj hj'
    exact ⟨e,by omega⟩

end ES.Power
