import ES.Statement
import ES.Pair

namespace ES
def PairEstimate (F : Poly) (h : ℕ) (ε c : ℝ) : Prop :=
  ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → Module.finrank ℚ K ≤ h →
  ∀ (N : ℕ) (A B : Finset ℂ), A.card ≤ N → B.card ≤ N → Within K A → Within K B →
    ((witnessed F K A B).card : ℝ) ≤ c * (N : ℝ) ^ (3/2 + ε)

def Captured (F : Poly) (h L D M r : ℕ) : Prop :=
  ∃ Δ : MvPolynomial (Fin 2) ℂ, Δ ≠ 0 ∧ Δ.totalDegree ≤ D ∧
    ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → Module.finrank ℚ K ≤ h →
    ∀ A B : Finset ℂ, Within K A → Within K B → ∃ G : Fin r → Finset (ℂ × ℂ),
      (∀ p ∈ witnessed F K A B, MvPolynomial.eval ![p.1,p.2] Δ ≠ 0 → ∃ i, p ∈ G i) ∧
      ∀ i, G i ⊆ A ×ˢ B ∧ ∃ Q : MvPolynomial (Fin (L+2) × Bool) ℂ,
        Q ≠ 0 ∧ Q.totalDegree ≤ D ∧ Thin A B (G i) Q M
end ES
