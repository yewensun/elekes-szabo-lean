import ES.Mixed

/-!
# Bounded poles of derivations on a local model

For a DVR essentially of finite type, a bound on the derivatives of any
finite system of algebra generators persists after inverting units.
-/

open ER.DiscreteOrder
namespace ES.Branch

theorem bounded_deriv {E : Type} [Field E] [Algebra ℂ E]
    (O : ValuationSubring E) [IsDiscreteValuationRing O]
    [Algebra ℂ O] [IsScalarTower ℂ O E] [Algebra.EssFiniteType ℂ O]
    (D : Derivation ℂ E E) : ∃ b : ℤ, ∀ a ∈ O, w O (D a) ≤ b := by
  obtain ⟨s, hs⟩ := (Algebra.essFiniteType_iff ℂ O).mp inferInstance
  let b := ∑ x ∈ s, |w O (D (x : E))|
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hadd {x y : E} (hx : w O x ≤ b) (hy : w O y ≤ b) : w O (x+y) ≤ b := by
    by_cases h : x + y = 0
    · rwa [h, w_zero]
    exact (w_add_le O h).trans (max_le hx hy)
  have hmul (x : O) {y : E} (hy : w O y ≤ b) : w O ((x : E) * y) ≤ b := by
    by_cases h : (x : E) * y = 0
    · rwa [h, w_zero]
    rw [w_mul O (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
    exact add_le_of_nonpos_of_le ((w_nonpos_iff O _).mpr x.property) hy
  have hadj (x : O) (hx : x ∈ Algebra.adjoin ℂ (s : Set O)) :
      w O (D (x : E)) ≤ b := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      exact (le_abs_self _).trans (Finset.single_le_sum
        (f := fun t : O => |w O (D (t : E))|) (fun _ _ => abs_nonneg _) hx)
    | algebraMap c =>
      change w O (D (algebraMap O E (algebraMap ℂ O c))) ≤ b
      rwa [← IsScalarTower.algebraMap_apply, D.map_algebraMap, w_zero]
    | add x y _ _ h₁ h₂ =>
      change w O (D ((x : E) + y)) ≤ b
      rw [map_add]
      exact hadd h₁ h₂
    | mul x y _ _ h₁ h₂ =>
      change w O (D ((x : E) * y)) ≤ b
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      exact hadd (hmul x h₂) (hmul y h₁)
  refine ⟨b, ?_⟩
  intro a ha
  let x : O := ⟨a,ha⟩
  obtain ⟨t, ht, hu, hxt⟩ := hs x
  have h : w O ((t : E) * D a) ≤ b := by
    have he : (t : E) * D a = D ((x*t : O) : E) + -((x : E) * D (t : E)) := by
      change (t : E) * D a = D (a * (t : E)) + -(a * D (t : E))
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      abel
    rw [he]
    exact hadd (hadj _ hxt) (by rw [w_neg]; exact hmul x (hadj _ ht))
  by_cases hda : D a = 0
  · rwa [hda, w_zero]
  obtain ⟨u,rfl⟩ := hu
  have ht0 : ((u : O) : E) ≠ 0 := fun h => u.ne_zero (Subtype.ext h)
  rwa [w_mul O ht0 hda, w_unit, zero_add] at h

end ES.Branch
