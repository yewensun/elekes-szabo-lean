import ES.Square
import ES.SquareGeneric
import ES.Boundary
import ES.Counting

/-!
## Square differences via the power equations

No orientation, coloring or transfer hypothesis is required for this example.
All original edge labels lie in the field itself. Auxiliary scalars for
reversing edges occur only in the geometric generic fiber.
-/

namespace ES.Square

open MvPolynomial
open ES.Cuts (left right)

variable {L : ℕ} {K : IntermediateField ℚ ℂ} {A B : Finset ℂ}

private theorem label {a b : ℂ} (hab : (a,b) ∈ witnessed F K A B) :
    ∃ t ∈ K, t^2 = a - b := by
  classical
  obtain ⟨_,t,ht,he⟩ := Finset.mem_filter.mp hab
  change value F a b t = 0 at he
  rw [value_F] at he
  exact ⟨t,ht,by linear_combination he⟩

private theorem coord_mem (w : Fin (L+2) → ℂ × ℂ) (i : Fin (L+2)) (b : Bool) :
    coords w (i,b) ∈ ({(w i).1,(w i).2} : Finset ℂ) := by
  cases b <;> simp [coords]

theorem realizes (c : Empty → ℂ) (ha : Within K A) (hb : Within K B)
    (w : Fin (L+2) → ℂ × ℂ) (hw : Chain A B (witnessed F K A B) w) :
    (model L).Realizes c K (coords w) := by
  apply model_realizes
  · rintro ⟨i,b⟩
    have hs : Within K (if i.val % 2 = 0 then A else B) := by split <;> assumption
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (hw.1 i)
    cases b
    · exact hs _ h₁
    · exact hs _ h₂
  · intro e
    have step := hw.2 e.1.castSucc e.1.succ rfl
      _ (coord_mem w _ e.2.1) _ (coord_mem w _ e.2.2)
    by_cases h : e.1.val % 2 = 0
    · have hn : (e.1.succ).val % 2 ≠ 0 := by simp; omega
      rw [ite_eq_left h]
      apply label (A := A) (B := B)
      simpa only [hn, decide_false, Bool.false_eq_true, ↓reduceIte, left, right] using step
    · have hn : (e.1.succ).val % 2 = 0 := by simp; omega
      rw [ite_eq_right h]
      apply label (A := A) (B := B)
      simpa only [hn, decide_true, ↓reduceIte, left, right] using step

private theorem spec_ne {P : MvPolynomial (Empty ⊕ Vertex L) ℂ}
    (h : (model L).family.Test P) (c : Empty → ℂ) :
    ChainModel.spec c P ≠ 0 := by
  obtain ⟨v, _, hv⟩ := h
  have eq : Sum.elim c (v ∘ Sum.inr) = v := by
    funext i
    cases i with
    | inl j => cases j
    | inr j => rfl
  intro he
  apply hv
  rw [← eq, ← ChainModel.specialized_eval]
  change eval _ (ChainModel.spec c P) = 0
  rw [he,map_zero]

theorem pairBound (lang : UniformBombieriLang.Statement) (res : ER.RestrictGT)
    (lim : ER.LimitGT) : PairBound F := by
  classical
  intro h _ ε he
  obtain ⟨L, _, estimate⟩ := graph_bound he
  have good : (model L).Good := ⟨model_closed L, model_prime L, model_generic L⟩
  obtain ⟨P, M, ht, hthin⟩ := (model L).thin lang res lim good h
  let c : Empty → ℂ := Empty.elim
  obtain ⟨C, hC, bound⟩ := estimate P.totalDegree M
  refine ⟨C, hC, ?_⟩
  intro K hf hk N A B hA hB ha hb
  exact bound N A B (witnessed F K A B) (ChainModel.spec c P) hA hB
    (Finset.filter_subset _ _) (spec_ne ht c) (ChainModel.spec_degree c P)
    (hthin c K hf hk A B _ (realizes c ha hb))

end ES.Square
