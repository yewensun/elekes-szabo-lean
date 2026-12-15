import ES.GenericSurface
import ES.Permute
import ES.ColorCount

/-!
§8. Uniformity in the whole surface. The remaining family hypothesis only
needs to supply a common bound along an unbounded set of indices in each
generic family. Neither the bound nor the orientation need be specified
before that family is selected.
-/

namespace ES.Generic
open Filter MvPolynomial

def CaptureInput : Prop :=
  ∀ d h L : ℕ, 0 < d → 0 < h → 1 ≤ L →
    ∀ F : ℕ → Poly, (∀ i, (F i).totalDegree ≤ d) →
    ∀ hg : Dense d F, Tests d (polynomial hg) →
      ∃ D M r : ℕ, ∃ᶠ i in atTop, ∃ σ : Equiv.Perm (Fin 3),
        Captured (rename σ (F i)) h L D M r

theorem oriented_of_capture (hyp : CaptureInput) : OrientedBound := by
  intro d h hd hh ε he
  obtain ⟨k, hk⟩ := exists_nat_ge (4 / ε)
  have hl : 4 ≤ ε * (((k+1)+2 : ℕ) : ℝ) := by
    rw [mul_comm, ← div_le_iff₀ he]
    exact hk.trans (Nat.cast_le.mpr (by omega))
  change ∃ c : ℝ, 0 < c ∧ ∀ F : Poly, Surface d F → ∃ σ : Equiv.Perm (Fin 3),
    PairEstimate (rename σ F) h ε c
  by_contra! hfail
  have ex (n : ℕ) : ∃ F : Poly, Surface d F ∧ ∀ σ : Equiv.Perm (Fin 3),
      ¬ PairEstimate (rename σ F) h ε (n+1) := hfail _ (by positivity)
  choose F hf hbad using ex
  obtain ⟨φ, hφ, hg, ht⟩ := extract_surface hf
  obtain ⟨D, M, r, hcap⟩ :=
    hyp d h (k+1) hd hh (by omega) (F ∘ φ) (fun i => (hf (φ i)).2.2.1) hg ht
  obtain ⟨c, _, hc⟩ := estimate_of_captured he hl h D M r
  obtain ⟨n, hn⟩ := exists_nat_ge c
  obtain ⟨i, ⟨σ, hi⟩, hni⟩ := (hcap.and_eventually (eventually_ge_atTop n)).exists
  apply hbad (φ i) σ
  intro K hK hdeg N A B hA hB ha hb
  have hle : c ≤ (φ i : ℝ) + 1 := by
    have hnat : (n : ℝ) ≤ φ i := Nat.cast_le.mpr (hni.trans (hφ.id_le i))
    linarith
  exact (hc _ hi K hK hdeg N A B hA hB ha hb).trans
    (mul_le_mul_of_nonneg_right hle (by positivity))

theorem numberField_of_capture (hyp : CaptureInput) : NumberFieldES :=
  numberField_of_oriented (oriented_of_capture hyp)

theorem integer_of_capture (hyp : CaptureInput) : IntegerES :=
  integer_of_numberField (numberField_of_capture hyp)

end ES.Generic
