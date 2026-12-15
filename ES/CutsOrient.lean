import ES.CutsPower

/-! # The power cover with arbitrary orientations

Reversing an edge negates the branch polynomial. Rescaling the corresponding
root by a constant whose power is −1 restores the original equation. This
allows, for instance, orientation by parity in the specialization of §6.
-/

noncomputable section
namespace ES.Power

open ES.Cuts ES.Radicals MvPolynomial Finset
open UniformBombieriLang.BirationalTypes

variable {k : Type} [Field k] {L : ℕ} {b : Vertex L → k} {r : Edge L → ℕ}

def oriented (b : Vertex L → k) (rev : Edge L → Bool) (e : Edge L) :=
  if rev e then form b (right e) - form b (left e)
  else form b (left e) - form b (right e)

theorem oriented_eq (b : Vertex L → k) (rev : Edge L → Bool) (e : Edge L) :
    oriented b rev e = if rev e then -branch b e else branch b e := by
  simp [oriented, branch]

theorem oriented_power_cover [IsAlgClosed k] [CharZero k] (rev : Edge L → Bool)
    (hL : 0 < L) (hb : Set.InjOn b ↑(boundary (L := L))) (hr : ∀ e, 2 ≤ r e) :
    let S := Cover (oriented b rev) r
    ∃ (_ : IsDomain S) (_ : Module.Free (Base k L) S),
      Module.Finite (Base k L) S ∧
      Module.finrank (Base k L) S = (∏ e, r e) ∧
      fractionDegree (Base k L) S = (∏ e, r e) ∧
      ringKrullDim S = ↑(2 * L) ∧
      GeneralType k (FractionRing S) ∧
      ∀ (f : Base k L →+* k) (w : Edge L → k), (∀ e, w e ≠ 0) →
        LinearIndependent k (fun e d => eval₂Hom f w
          (pderiv d (X e ^ r e - C (oriented b rev e)))) := by
  have hp (e) : Prime (oriented b rev e) := by
    rw [oriented_eq]
    split
    · exact (branch_prime b hL e).neg
    · exact branch_prime b hL e
  have hd (i j) (hij : i ≠ j) : ¬ oriented b rev i ∣ oriented b rev j := by
    rw [oriented_eq, oriented_eq]
    split <;> split <;> simpa using branch_nodvd b hL hb i j hij
  have hpos (e) : 0 < r e := by have := hr e; omega
  obtain ⟨hD,hfr,hfi,hdeg⟩ := finite_free_domain k hp hd hpos
  refine ⟨hD,hfr,hfi,hdeg,(fractionDegree_eq _ _).trans hdeg,dimension_polynomial k L _,
    ?_, fun f w hw => root_jacobian_independent _ r f w hr hw⟩
  choose c hc using fun e =>
    IsAlgClosed.exists_pow_nat_eq (if rev e then (-1 : k) else 1) (hpos e)
  apply scaled_generalType _ c _ _ hb hr
  · intro e h
    have he := hc e
    rw [h,zero_pow (hpos e).ne'] at he
    split at he <;> simp at he
  · intro e
    rw [← map_pow, hc, oriented_eq]
    split <;> simp

end ES.Power
