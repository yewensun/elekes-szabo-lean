import ES.Model
import ES.DeformChain

/-!
# Finite colors from choices of endpoint lifts (§§5, 8)

A color names one index for each endpoint side. A monochromatic chain
therefore admits consistent lifts even at repeated vertices. Only the
original vertex and edge coordinates are required to be in the field.
-/

namespace ES

open Finset MvPolynomial

variable {K : IntermediateField ℚ ℂ} {A B : Finset ℂ} {G : Finset (ℂ × ℂ)}

theorem coordsWithin {k : ℕ} {w : Fin k → ℂ × ℂ}
    (hA : Within K A) (hB : Within K B) (hw : Chain A B G w) :
    ∀ v, coords w v ∈ K := by
  intro v
  let U := if v.1.val % 2 = 0 then A else B
  have hU : Within K U := by unfold U; split <;> assumption
  apply hU
  have h := mem_product.mp (hw.1 v.1)
  unfold coords
  split
  · exact h.2
  · exact h.1

private theorem entry_mem {k : ℕ} (w : Fin k → ℂ × ℂ) (v : Fin k × Bool) :
    coords w v ∈ ({(w v.1).1, (w v.1).2} : Finset ℂ) := by
  unfold coords
  split <;> simp

/-- Translate the parity convention of the walk into the oriented edges
used in the deformation. -/
theorem Chain.edge {L : ℕ} {w : Fin (L+2) → ℂ × ℂ}
    (hw : Chain A B G w) (e : Cuts.Edge L) :
    (coords w (Deform.first e), coords w (Deform.second e)) ∈ G := by
  have h := hw.2 (Cuts.left e).1 (Cuts.right e).1 rfl
    _ (entry_mem w (Cuts.left e)) _ (entry_mem w (Cuts.right e))
  have hodd : decide ((Cuts.right e).1.val % 2 = 0) = !Deform.side (Cuts.left e) := by
    unfold Deform.side
    rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    simp only [Cuts.left, Cuts.right, Fin.val_castSucc, Fin.val_succ]
    omega
  rw [hodd] at h
  unfold Deform.first Deform.second
  cases hside : Deform.side (Cuts.left e) <;> simpa [hside] using h

theorem pack {α β : Type} (R : ℂ → ℂ → ℂ → (α → ℂ) → (β → ℂ) → Prop)
    (F : Poly) (K : IntermediateField ℚ ℂ) (A B : Finset ℂ)
    (Δ : MvPolynomial (Fin 2) ℂ) (r s L : ℕ)
    (ua : ℂ → Fin r → α → ℂ) (vb : ℂ → Fin s → β → ℂ)
    (h : ∀ x y z : ℂ, eval ![x,y] Δ ≠ 0 → value F x y z = 0 →
      ∃ i j, R x y z (ua x i) (vb y j)) :
    ∃ G : Fin (r*s) → Finset (ℂ × ℂ),
      (∀ p ∈ witnessed F K A B, eval ![p.1,p.2] Δ ≠ 0 → ∃ i, p ∈ G i) ∧
      ∀ i, G i ⊆ A ×ˢ B ∧
        ∀ w : Fin (L+2) → ℂ × ℂ, Chain A B (G i) w →
          ∃ (z : Cuts.Edge L → ℂ) (a : Vertex L → α → ℂ) (b : Vertex L → β → ℂ),
            (∀ e, z e ∈ K) ∧ ∀ e,
              R (coords w (Deform.first e)) (coords w (Deform.second e)) (z e)
                (a (Deform.first e)) (b (Deform.second e)) := by
  classical
  let ix : Fin (r*s) → Fin r × Fin s := finProdFinEquiv.symm
  let G := fun i : Fin (r*s) => (A ×ˢ B).filter fun p =>
    eval ![p.1,p.2] Δ ≠ 0 ∧ ∃ z ∈ K, value F p.1 p.2 z = 0 ∧
      R p.1 p.2 z (ua p.1 (ix i).1) (vb p.2 (ix i).2)
  refine ⟨G, ?_, ?_⟩
  · intro p hp hΔ
    obtain ⟨hab,z,hz,he⟩ := mem_filter.mp hp
    obtain ⟨i,j,hr⟩ := h p.1 p.2 z hΔ he
    refine ⟨finProdFinEquiv (i,j), mem_filter.mpr ⟨hab,hΔ,z,hz,he,?_⟩⟩
    simpa only [ix, Equiv.symm_apply_apply] using hr
  · intro i
    refine ⟨filter_subset _ _, ?_⟩
    intro w hw
    let a := fun t => ua (coords w t) (ix i).1
    let b := fun t => vb (coords w t) (ix i).2
    have each (e : Cuts.Edge L) : ∃ z ∈ K,
        R (coords w (Deform.first e)) (coords w (Deform.second e)) z
          (a (Deform.first e)) (b (Deform.second e)) := by
      obtain ⟨_,_,z,hz,_,hr⟩ := mem_filter.mp (hw.edge e)
      exact ⟨z,hz,hr⟩
    choose z hz hr using each
    exact ⟨z,a,b,hz,hr⟩

end ES
