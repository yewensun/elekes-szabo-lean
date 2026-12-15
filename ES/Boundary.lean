import ES.Relative
import ES.Model

/-! Applying the fixed exceptional polynomial to chains (§8).
Only original coordinates, including edge labels, enter the arithmetic bound. -/
noncomputable section
namespace ES
open MvPolynomial Filter
variable {κ : Type} {L n : ℕ}

theorem eq_of_coords {w v : Fin (L+2) → ℂ × ℂ} (he : coords w = coords v) : w = v := by
  funext i
  exact Prod.ext (congrFun he (i,false)) (congrFun he (i,true))

theorem pin_eq {w v : Fin (L+2) → ℂ × ℂ} (h : ends w = ends v) :
    pin (coords w) = pin (coords v) := by
  have hl : w 0 = v 0 := congrArg Prod.fst h
  have hr : w (Fin.last (L+1)) = v (Fin.last (L+1)) := congrArg Prod.snd h
  funext j
  rcases j with ⟨b,a⟩
  cases b <;> simp [pin, coords, hl,hr]

namespace ChainModel
variable (m : ChainModel κ L n)

def Good : Prop :=
  zeroLocus ℂ (vanishingIdeal ℂ m.Y) = m.Y ∧
  (vanishingIdeal ℂ m.family.image).IsPrime ∧ m.family.GenericGT

theorem project {x : Fin n → ℂ} {v : Vertex L → ℂ} (hx : x ∘ m.slot = v)
    (c : κ → ℂ) (p : Pins → ℂ) :
    Sum.elim (Sum.elim c p) x ∘ m.family.proj = Sum.elim c v := by
  funext j
  cases j with
  | inl => rfl
  | inr i => exact congrFun hx i

theorem specialized_eval (c : κ → ℂ) (v : Vertex L → ℂ) (P : MvPolynomial (κ ⊕ Vertex L) ℂ) :
    eval v (aeval (Sum.elim (C ∘ c) X : κ ⊕ Vertex L → MvPolynomial (Vertex L) ℂ) P) =
    eval (Sum.elim c v) P := by
  rw [← aeval_eq_eval, comp_aeval_apply, ← aeval_eq_eval]
  congr 2
  funext i
  cases i <;> simp

def spec (c : κ → ℂ) : MvPolynomial (κ ⊕ Vertex L) ℂ →ₐ[ℂ] MvPolynomial (Vertex L) ℂ :=
  aeval (Sum.elim (C ∘ c) X)

theorem spec_degree (c : κ → ℂ) (P : MvPolynomial (κ ⊕ Vertex L) ℂ) :
    (spec c P).totalDegree ≤ P.totalDegree := by
  refine linear_substitution_degree P _ ?_
  rintro (i|j) <;> simp

/-- Counting points over one parameter and four pinned coordinates bounds the
number of walks over that boundary. One label tuple per walk suffices. -/
theorem thin [Finite κ] (lang : UniformBombieriLang.Statement) (res : ER.RestrictGT)
    (lim : ER.LimitGT) (hg : m.Good) (h : ℕ) :
    ∃ P M, m.family.Test P ∧
    ∀ (c : κ → ℂ) (K : IntermediateField ℚ ℂ), FiniteDimensional ℚ K →
      Module.finrank ℚ K ≤ h → ∀ A B G,
      (∀ w : Fin (L+2) → ℂ × ℂ, Chain A B G w → m.Realizes c K (coords w)) →
      Thin A B G (spec c P) M := by
  obtain ⟨P,M,hp,hM⟩ := m.family.relative lang res lim hg.1 hg.2.1 hg.2.2 h
  refine ⟨P,M,hp,?_⟩
  intro c K hf hk A B G hr W hW hb
  rcases W.eq_empty_or_nonempty with rfl | ⟨w₀,h₀⟩
  · simp
  choose! x hx hy hz using fun w hw => hr w (hW w hw).1
  have hi : Set.InjOn x ↑W := by
    intro v hv w hw he
    apply eq_of_coords
    rw [← hx v hv, ← hx w hw, he]
  rw [← Finset.card_image_of_injOn hi]
  apply hM (Sum.elim c (pin (coords w₀))) K hf hk
  intro y h
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
  refine ⟨?_,?_,hz w hw⟩
  · rw [pin_eq (hb w₀ h₀ w hw)]
    exact hy w hw
  · rw [project m (hx w hw), ← specialized_eval]
    exact (hW w hw).2

end ChainModel
end ES
