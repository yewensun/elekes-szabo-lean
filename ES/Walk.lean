import ES.WalkStep

/-!
# Branching outside the exceptional hypersurface

We keep every next pair that leaves a nonzero value of Q when the
unexposed coordinates are frozen at their current values. This deterministic
construction needs no independence assumption on the successive squares.
-/

namespace ES

open Finset MvPolynomial

namespace Walk

variable {A B : Finset ℂ} {G : Finset (ℂ × ℂ)} {T k : ℕ}

def Rich (A B : Finset ℂ) (G : Finset (ℂ × ℂ)) (T : ℕ)
    (S : Bool → Finset (ℂ × ℂ)) : Prop :=
  ∀ b p, p ∈ S b → ∃ U : Finset ℂ, T ≤ U.card ∧ U ⊆ (if b then A else B) ∧
    ∃ V : Finset (ℂ × ℂ), V ⊆ U ×ˢ U ∧ U.card^2 ≤ 8 * V.card ∧
      ∀ q ∈ V, q ∈ S (!b) ∧ Step G b p q

/-- The first n pairs form a chain, with p the most recently visited pair.
At n = 0 only the external starting pair has been visited. -/
def Prefix (A B : Finset ℂ) (G : Finset (ℂ × ℂ)) (n : ℕ) (p : ℂ × ℂ)
    (w : Fin k → ℂ × ℂ) : Prop :=
  (∀ i : Fin k, i.val < n →
    w i ∈ (if i.val % 2 = 0 then A else B) ×ˢ (if i.val % 2 = 0 then A else B)) ∧
  (∀ i j : Fin k, i.val + 1 = j.val → j.val < n →
    Step G (decide (j.val % 2 = 0)) (w i) (w j)) ∧
  (∀ i : Fin k, i.val + 1 = n → w i = p)

variable {S : Bool → Finset (ℂ × ℂ)} {n : ℕ} {p q : ℂ × ℂ}
  {w : Fin k → ℂ × ℂ} {Q : MvPolynomial (Fin k × Bool) ℂ}

theorem Prefix.succ (pre : Prefix A B G n p w) (hn : n < k)
    {U : Finset ℂ} (hu : U ⊆ (if decide (n % 2 = 0) then A else B))
    (hq : q ∈ U ×ˢ U) (edge : Step G (decide (n % 2 = 0)) p q) :
    Prefix A B G (n+1) q (Function.update w ⟨n,hn⟩ q) := by
  let j : Fin k := ⟨n,hn⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    by_cases e : i = j
    · subst i
      rw [Function.update_self]
      simp only [decide_eq_true_eq] at hu
      exact mem_product.mpr ⟨hu (mem_product.mp hq).1, hu (mem_product.mp hq).2⟩
    · rw [Function.update_of_ne e]
      exact pre.1 i (by simp only [j, Fin.ext_iff] at e; omega)
  · intro a b hab hb
    rw [Function.update_of_ne (show a ≠ j by simp [j, Fin.ext_iff]; omega)]
    by_cases e : b = j
    · subst b
      rw [Function.update_self, pre.2.2 a hab]
      exact edge
    · rw [Function.update_of_ne e]
      exact pre.2.1 a b hab (by simp only [j, Fin.ext_iff] at e; omega)
  · intro i hi
    have e : i = j := Fin.ext (Nat.succ.inj hi)
    subst i
    exact Function.update_self _ _ _

theorem Prefix.chain (pre : Prefix A B G k p w) : Chain A B G w :=
  ⟨fun i => pre.1 i i.isLt, fun i j hij => pre.2.1 i j hij j.isLt⟩

theorem parity (n : ℕ) : (!decide (n % 2 = 0)) = decide ((n+1) % 2 = 0) := by
  rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private theorem good_choices (hw : eval (coords w) Q ≠ 0) (j : Fin k)
    (ht : 16 * (Q.totalDegree + 1) ≤ T) {U : Finset ℂ} {V : Finset (ℂ × ℂ)}
    (hU : T ≤ U.card) (hV : V ⊆ U ×ˢ U) (hd : U.card ^ 2 ≤ 8 * V.card) :
    ∃ C : Finset (ℂ × ℂ), T ≤ C.card ∧ C ⊆ V ∧
      ∀ q ∈ C, eval (coords (Function.update w j q)) Q ≠ 0 := by
  let bad := fun q => eval (coords (Function.update w j q)) Q = 0
  refine ⟨V.filter fun q => ¬ bad q, ?_, filter_subset _ _, fun q hq => (mem_filter.mp hq).2⟩
  have hb := (card_le_card (filter_subset_filter bad hV)).trans (update_zeros hw j U)
  have hc := card_filter_add_card_filter_not (s := V) bad
  have hm := Nat.mul_le_mul_right U.card (ht.trans hU)
  rw [sq] at hd
  nlinarith

def Extends (n : ℕ) (w u : Fin k → ℂ × ℂ) : Prop :=
  ∀ i : Fin k, i.val < n → u i = w i

private theorem grow (rich : Rich A B G T S) (ht : 16 * (Q.totalDegree + 1) ≤ T)
    (r : ℕ) (hn : n+r = k) (hp : p ∈ S (decide (n % 2 = 0)))
    (pre : Prefix A B G n p w) (hw : eval (coords w) Q ≠ 0) :
    ∃ W : Finset (Fin k → ℂ × ℂ), T^r ≤ W.card ∧
      ∀ u ∈ W, Extends n w u ∧ Chain A B G u ∧ eval (coords u) Q ≠ 0 := by
  classical
  induction r generalizing n p w with
  | zero =>
    simp only [Nat.add_zero] at hn
    subst n
    exact ⟨{w}, by simp, by simpa using
      (show Extends k w w ∧ Chain A B G w ∧ eval (coords w) Q ≠ 0 from
        ⟨fun _ _ => rfl, pre.chain, hw⟩)⟩
  | succ r ih =>
    have hnk : n < k := by omega
    let j : Fin k := ⟨n,hnk⟩
    obtain ⟨U, hU, hu, V, hV, hd, he⟩ := rich _ p hp
    obtain ⟨C, hc, sub, good⟩ := good_choices hw j ht hU hV hd
    have next (q : ℂ × ℂ) (hq : q ∈ C) :
        ∃ W : Finset (Fin k → ℂ × ℂ), T^r ≤ W.card ∧
          ∀ u ∈ W, u j = q ∧ Extends n w u ∧ Chain A B G u ∧ eval (coords u) Q ≠ 0 := by
      obtain ⟨hs,edge⟩ := he q (sub hq)
      rw [parity] at hs
      obtain ⟨W,hcard,hW⟩ := ih (n := n+1) (by omega) hs
        (pre.succ hnk hu (hV (sub hq)) edge) (good q hq)
      refine ⟨W,hcard,?_⟩
      intro u h
      obtain ⟨hu',hc',hQ⟩ := hW u h
      refine ⟨(hu' j (Nat.lt_succ_self n)).trans (Function.update_self _ _ _), ?_, hc', hQ⟩
      intro i hi
      exact (hu' i (by omega)).trans (Function.update_of_ne
        (show i ≠ j by exact fun h => (Nat.ne_of_lt hi) (congrArg Fin.val h)) _ _)
    choose! W hcard hW using next
    have hdis : (C : Set (ℂ × ℂ)).PairwiseDisjoint W := by
      intro x hx y hy hne
      exact Finset.disjoint_left.mpr fun u hu hv =>
        hne (((hW x hx u hu).1).symm.trans (hW y hy u hv).1)
    refine ⟨C.biUnion W, ?_, ?_⟩
    · rw [card_biUnion hdis, pow_succ']
      calc
        _ ≤ C.card * T ^ r := Nat.mul_le_mul_right _ hc
        _ = ∑ _q ∈ C, T ^ r := by simp
        _ ≤ _ := Finset.sum_le_sum hcard
    · intro u hu'
      obtain ⟨q,hq,h⟩ := mem_biUnion.mp hu'
      exact (hW q hq u h).2

end Walk

/-- Section 2, the deterministic multiplicity estimate used in the final counting argument. -/
theorem many_walks {A B : Finset ℂ} {G : Finset (ℂ × ℂ)} {T : ℕ} (k : ℕ)
    (Q : MvPolynomial (Fin k × Bool) ℂ) (hQ : Q ≠ 0) (ht : 16*(Q.totalDegree+1) ≤ T)
    (core : ∃ S : Bool → Finset (ℂ × ℂ), (S true).Nonempty ∧
      ∀ b p, p ∈ S b → ∃ U : Finset ℂ, T ≤ U.card ∧ U ⊆ (if b then A else B) ∧
        ∃ V : Finset (ℂ × ℂ), V ⊆ U ×ˢ U ∧ U.card^2 ≤ 8 * V.card ∧
          ∀ q ∈ V, q ∈ S (!b) ∧ Step G b p q) :
    ∃ W : Finset (Fin k → ℂ × ℂ), T^k ≤ W.card ∧
      ∀ w ∈ W, Chain A B G w ∧ eval (coords w) Q ≠ 0 := by
  obtain ⟨S, ⟨p,hp⟩, rich⟩ := core
  have exists_point : ∃ v, eval v Q ≠ 0 := by
    by_contra! h
    exact hQ (MvPolynomial.funext fun v => by rw [h v, map_zero])
  obtain ⟨v,hv⟩ := exists_point
  let w := fun i : Fin k => (v (i,false), v (i,true))
  have heq : coords w = v := by
    funext ⟨i,b⟩
    cases b <;> rfl
  have pre : Walk.Prefix A B G 0 p w := by
    simp [Walk.Prefix]
  obtain ⟨W,hw,hgood⟩ := Walk.grow rich ht k (Nat.zero_add k) hp pre (by rw [heq]; exact hv)
  exact ⟨W,hw,fun u h => (hgood u h).2⟩

end ES
