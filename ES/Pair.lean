import Mathlib

namespace ES

/-- The side bit is true for a step from the right side to the left side. -/
def Step (G : Finset (ℂ × ℂ)) (b : Bool) (p q : ℂ × ℂ) : Prop :=
  ∀ x ∈ ({p.1,p.2} : Finset ℂ), ∀ y ∈ ({q.1,q.2} : Finset ℂ),
    (if b then (y,x) else (x,y)) ∈ G

end ES

namespace ES
variable {k : ℕ}

def coords (w : Fin k → ℂ × ℂ) (ij : Fin k × Bool) : ℂ :=
  if ij.2 then (w ij.1).2 else (w ij.1).1

def Chain (A B : Finset ℂ) (G : Finset (ℂ × ℂ)) (w : Fin k → ℂ × ℂ) : Prop :=
  (∀ i, w i ∈ (if i.val % 2 = 0 then A else B) ×ˢ (if i.val % 2 = 0 then A else B)) ∧
    (∀ i j : Fin k, i.val + 1 = j.val → Step G (decide (j.val % 2 = 0)) (w i) (w j))
end ES

namespace ES

def ends {L : ℕ} (w : Fin (L+2) → ℂ × ℂ) := (w 0, w (Fin.last (L+1)))

def Thin {L : ℕ} (A B : Finset ℂ) (G : Finset (ℂ × ℂ))
    (Q : MvPolynomial (Fin (L+2) × Bool) ℂ) (M : ℕ) : Prop :=
  ∀ W : Finset (Fin (L+2) → ℂ × ℂ),
    (∀ w ∈ W, Chain A B G w ∧ MvPolynomial.eval (coords w) Q ≠ 0) →
    (∀ w ∈ W, ∀ v ∈ W, ends w = ends v) → W.card ≤ M
end ES
