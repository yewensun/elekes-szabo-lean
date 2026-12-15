import Mathlib

/-!
# Finite probability laws with a recoverable first choice

Keeping a finite support lets us evaluate arbitrary events and retain a bound
for the mass of every single walk.
-/

namespace ES.Walk

open Finset
open scoped Classical
noncomputable section

structure Law (α : Type) where
  supp : Finset α
  mass : α → ℝ
  nonneg : ∀ x ∈ supp, 0 ≤ mass x
  total : ∑ x ∈ supp, mass x = 1

namespace Law

variable {α β : Type}

def prob (μ : Law α) (P : α → Prop) : ℝ := ∑ x ∈ μ.supp with P x, μ.mass x

theorem prob_le_one (μ : Law α) (P : α → Prop) : μ.prob P ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x hx _ => μ.nonneg x hx)).trans
    μ.total.le

def pure (x : α) : Law α := ⟨{x}, fun _ => 1, fun _ _ => zero_le_one, by simp⟩

instance [Inhabited α] : Inhabited (Law α) := ⟨pure default⟩

theorem pure_prob_zero {x : α} {P : α → Prop} (h : ¬ P x) : (pure x).prob P = 0 := by
  simp [prob, pure, h]

variable (V : Finset β) (hV : 0 < V.card) (key : α → β) (μ : β → Law α)
  (hk : ∀ q ∈ V, ∀ x ∈ (μ q).supp, key x = q)

include hk in
private theorem disjoint : (V : Set β).PairwiseDisjoint (fun q => (μ q).supp) := by
  intro q hq q' hq' hne
  exact Finset.disjoint_left.mpr fun x hx hx' => hne ((hk q hq x hx).symm.trans (hk q' hq' x hx'))

/-- Draw q uniformly from V, then draw x according to μ q. The key of x
recovers the branch q, so each outcome belongs to just one branch. -/
def mix (V : Finset β) (hV : 0 < V.card) (key : α → β) (μ : β → Law α)
    (hk : ∀ q ∈ V, ∀ x ∈ (μ q).supp, key x = q) : Law α where
  supp := V.biUnion fun q => (μ q).supp
  mass := fun x => (μ (key x)).mass x / V.card
  nonneg := by
    intro x hx
    obtain ⟨q,hq,hxq⟩ := mem_biUnion.mp hx
    rw [hk q hq x hxq]
    exact div_nonneg ((μ q).nonneg _ hxq) (by positivity)
  total := by
    rw [← Finset.sum_div, sum_biUnion (disjoint V key μ hk)]
    have he (q : β) (hq : q ∈ V) : ∑ x ∈ (μ q).supp, (μ (key x)).mass x = 1 := by
      refine (sum_congr rfl ?_).trans (μ q).total
      intro x hx
      rw [hk q hq x hx]
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul, mul_one, div_self (by positivity)]

theorem mix_mem {x : α} (hx : x ∈ (mix V hV key μ hk).supp) :
    ∃ q ∈ V, x ∈ (μ q).supp := mem_biUnion.mp hx

theorem mix_prob (P : α → Prop) :
    (mix V hV key μ hk).prob P = (∑ q ∈ V, (μ q).prob P) / V.card := by
  simp only [prob, mix, sum_filter]
  rw [sum_biUnion (disjoint V key μ hk), sum_div]
  refine sum_congr rfl ?_
  intro q hq
  rw [sum_div]
  refine sum_congr rfl ?_
  intro x hx
  rw [hk q hq x hx]
  split <;> simp

/-- A finite law gives a probability mass function on the whole type. -/
def pmf (ν : Law α) : PMF α :=
  PMF.ofFinset (fun x => if x ∈ ν.supp then ENNReal.ofReal (ν.mass x) else 0) ν.supp
    (by
      rw [sum_congr rfl (fun x hx => ite_eq_left hx), ← ENNReal.ofReal_sum_of_nonneg ν.nonneg,
        ν.total, ENNReal.ofReal_one])
    (fun x hx => ite_eq_right hx)

theorem pmf_support (ν : Law α) : ν.pmf.support ⊆ (ν.supp : Set α) := by
  intro x hx
  by_contra hn
  exact hx (show ν.pmf x = 0 by simp [pmf, show x ∉ ν.supp from hn])

theorem pmf_prob (ν : Law α) (P : α → Prop) :
    ν.pmf.toOuterMeasure {x | P x} = ENNReal.ofReal (ν.prob P) := by
  have eq : {x | P x} ∩ ν.pmf.support = (ν.supp.filter P : Set α) ∩ ν.pmf.support := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_coe, mem_filter]
    exact ⟨fun h => ⟨⟨ν.pmf_support h.2,h.1⟩,h.2⟩, fun h => ⟨h.1.2,h.2⟩⟩
  rw [ν.pmf.toOuterMeasure_apply_eq_of_inter_support_eq eq,
    PMF.toOuterMeasure_apply_finset, prob,
    ENNReal.ofReal_sum_of_nonneg (fun x hx => ν.nonneg x (mem_filter.mp hx).1)]
  refine sum_congr rfl ?_
  intro x hx
  simp [pmf, (mem_filter.mp hx).1]

end Law
end
end ES.Walk
