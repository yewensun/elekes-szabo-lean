import ES.Capture
import ES.Counting

/-!
# Counting witnessed pairs after coloring (§8)

The exceptional curve is tested on the square of the union of the two
sets. We bound the union of the color classes by a sum, so disjointness
of the classes is unnecessary.
-/

namespace ES

open Finset MvPolynomial

private theorem captured_card {F : Poly} {K : IntermediateField ℚ ℂ}
    {A B : Finset ℂ} {D N r : ℕ} {Δ : MvPolynomial (Fin 2) ℂ}
    (hA : A.card ≤ N) (hB : B.card ≤ N) (hne : Δ ≠ 0) (hdeg : Δ.totalDegree ≤ D)
    (G : Fin r → Finset (ℂ × ℂ))
    (cover : ∀ p ∈ witnessed F K A B, eval ![p.1,p.2] Δ ≠ 0 → ∃ i, p ∈ G i) :
    (witnessed F K A B).card ≤ D * (2*N) + ∑ i, (G i).card := by
  classical
  let U := A ∪ B
  let Z := (U ×ˢ U).filter (fun p => eval ![p.1,p.2] Δ = 0)
  have hu : U.card ≤ 2*N := (card_union_le A B).trans (by omega)
  have hz : Z.card ≤ D * (2*N) := (pair_zeros U hne).trans (Nat.mul_le_mul hdeg hu)
  have hsub : witnessed F K A B ⊆ Z ∪ univ.biUnion G := by
    intro p hp
    by_cases h : eval ![p.1,p.2] Δ = 0
    · obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hp).1
      exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_union_left B ha, mem_union_right A hb⟩,h⟩))
    · obtain ⟨i,hi⟩ := cover p hp h
      exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add hz card_biUnion_le))

/-- The constants are chosen before the polynomial, field and vertex sets. -/
theorem estimate_of_captured {ε : ℝ} (he : 0 < ε) {L : ℕ}
    (hL : 4 ≤ ε * ((L+2 : ℕ) : ℝ)) (h D M r : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ F, Captured F h L D M r → PairEstimate F h ε c := by
  obtain ⟨c,hc,hgraph⟩ := graph_bound_at he hL D M
  refine ⟨1 + D * (2 : ℝ) + r * c, by positivity, ?_⟩
  intro F hcap K hfin hrank N A B hA hB ha hb
  obtain ⟨Δ,hne,hdeg,hcover⟩ := hcap
  obtain ⟨G,cover,hG⟩ := hcover K hfin hrank A B ha hb
  have bound := captured_card hA hB hne hdeg G cover
  have hsum : ∑ i, ((G i).card : ℝ) ≤ r * (c * (N : ℝ)^(3/2+ε)) := by
    calc
      _ ≤ ∑ _ : Fin r, c * (N : ℝ)^(3/2+ε) := by
        apply sum_le_sum
        intro i _
        obtain ⟨hsub,Q,hQ,hD,ht⟩ := hG i
        exact hgraph N A B (G i) Q hA hB hsub hQ hD ht
      _ = _ := by simp
  have hlin : (N : ℝ) ≤ (N : ℝ)^(3/2+ε) := by
    by_cases hn : N = 0
    · rw [hn, Nat.cast_zero]
      positivity
    have hp : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hp (by linarith))
  calc
    _ ≤ D * (2 * (N : ℝ)) + ∑ i, ((G i).card : ℝ) := by exact_mod_cast bound
    _ ≤ D * (2 * (N : ℝ)^(3/2+ε)) + r * (c * (N : ℝ)^(3/2+ε)) :=
      add_le_add (by gcongr) hsum
    _ ≤ _ := by
      have : 0 ≤ (N : ℝ)^(3/2+ε) := by positivity
      linarith

end ES
