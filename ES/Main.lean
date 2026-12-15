import ES.GenericReduction
import ES.Families
import ES.UniformChain
import ES.SheetTransfer
import ES.MixedGlobal

/-!
# Elekes–Szabó over bounded-degree number fields and over the integers

The arithmetic statement and four function-field theorems are arguments here.
The file external/Complete.lean supplies the replayed proof and the four
compiled geometric results.
-/
noncomputable section
namespace ES
open Filter MvPolynomial

structure Inputs : Prop where
  lang : UniformBombieriLang.Statement
  restrict : ER.RestrictGT
  limit : ER.LimitGT
  special : ER.SpecialGT
  descend : ER.DescendGT

namespace Inputs

variable (u : Inputs)
include u

theorem capture_mixed {I : Type} (s : Spine I)
    (hi : Irreducible s.F) (ha : AllVariables s.F) (hm : Mixed s.F)
    (h L : ℕ) (hl : 1 ≤ L) :
    ∃ D M r : ℕ, ∀ᶠ i in (s.U : Filter I), Captured (s.equation i) h L D M r := by
  obtain ⟨m,hg⟩ := sheet_transfer u.special u.descend hi ha hm L hl
  exact s.capture m u.lang u.restrict u.limit hi ha hg h

/-- A uniform bound along every generic coefficient family. -/
theorem uniform : Generic.CaptureInput := by
  intro d h L _ _ hl F hd hg ht
  obtain ⟨hi,ha,_,hn⟩ := Generic.complexSurface hg ht
  obtain ⟨σ,hm⟩ := mixed_of_non_group hi ha hn
  obtain ⟨s,hs,he,hq⟩ := Generic.spanning hg hd σ
  obtain ⟨D,M,r,hcap⟩ := u.capture_mixed s
    (he.symm ▸ (hi.map (renameEquiv ℂ σ) : Irreducible (rename σ (Generic.complexPolynomial hg))))
    (he.symm ▸ ha.rename σ) (he.symm ▸ hm) h L hl
  refine ⟨D,M,r,?_⟩
  intro hf
  obtain ⟨i,hc,hn⟩ := (hcap.and (hs.eventually hf)).exists
  exact hn ⟨σ, hq i ▸ hc⟩

theorem numberField : NumberFieldES := Generic.numberField_of_capture u.uniform

theorem integer : IntegerES := integer_of_numberField u.numberField

/-- For the fixed projection there is no bound on the size of a witness set. -/
theorem unrestricted {F : Poly} (hi : Irreducible F) (ha : AllVariables F)
    (hm : Mixed F) : PairBound F := by
  intro h _ ε he
  obtain ⟨k,hk⟩ := exists_nat_ge (4 / ε)
  have hl : 4 ≤ ε * (((k+1)+2 : ℕ) : ℝ) := by
    rw [mul_comm, ← div_le_iff₀ he]
    exact hk.trans (Nat.cast_le.mpr (by omega))
  obtain ⟨D,M,r,hcap⟩ := u.capture_mixed (constantSpine F) hi ha hm h (k+1) (by omega)
  obtain ⟨c,hc,hb⟩ := estimate_of_captured he hl h D M r
  obtain ⟨i,hi'⟩ := hcap.exists
  exact ⟨c,hc,hb F hi'⟩

end Inputs
end ES
