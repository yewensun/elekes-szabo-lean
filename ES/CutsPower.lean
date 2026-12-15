import ES.TreeDimension
import ES.CutsCover
import ES.TreeBranch
import ES.RegularTree

/-! # Proposition 3.1 for the affine power cover and its fraction field -/

noncomputable section
namespace ES.Power

open ES.Cuts ES.Radicals MvPolynomial Finset
open UniformBombieriLang.BirationalTypes

variable {k : Type} [Field k] {L : ℕ} {b : Vertex L → k} {r : Edge L → ℕ}

abbrev Base (k : Type) [Field k] (L : ℕ) := MvPolynomial (Fin (2 * L)) k
abbrev CoordinateRing (b : Vertex L → k) (r : Edge L → ℕ) :=
  Cover (branch b) r

theorem integral_cover [IsAlgClosed k] [CharZero k] (hL : 0 < L)
    (hb : Set.InjOn b ↑(boundary (L := L))) (hr : ∀ e, 2 ≤ r e) :
    IsDomain (CoordinateRing b r) ∧ Module.Free (Base k L) (CoordinateRing b r) ∧
    Module.Finite (Base k L) (CoordinateRing b r) ∧
    Module.finrank (Base k L) (CoordinateRing b r) = ∏ e, r e :=
  finite_free_domain k (branch_prime b hL) (branch_nodvd b hL hb)
    (fun e => by have := hr e; omega)

section Fraction

theorem generated_fraction (P : Edge L → Base k L) (b : Vertex L → k) (r : Edge L → ℕ)
    [IsDomain (Cover P r)] :
    let S := Cover P r
    let K := FractionRing S
    let u := fun x => algebraMap (Base k L) K (form b x)
    let z := fun e => algebraMap S K (root P r e)
    IntermediateField.adjoin k (Set.range u ∪ Set.range z) = ⊤ := by
  intro S K u z
  let A := IntermediateField.adjoin k (Set.range u ∪ Set.range z)
  have hm (p : Base k L) : algebraMap (Base k L) K p ∈ A := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
      exact A.algebraMap_mem _
    | add _ _ hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X _ i hp =>
      rw [map_mul]
      apply mul_mem hp
      apply IntermediateField.subset_adjoin
      exact .inl ⟨(interior L i).val, by simp only [u,form_interior]⟩
  have hs (y : S) : algebraMap S K y ∈ A := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective (I := relations P r) y
    induction p using MvPolynomial.induction_on with
    | C a =>
      change algebraMap S K (algebraMap (Base k L) S a) ∈ A
      rw [← IsScalarTower.algebraMap_apply]
      exact hm _
    | add _ _ hp hq => rw [map_add,map_add]; exact add_mem hp hq
    | mul_X _ i hp =>
      rw [map_mul,map_mul]
      exact mul_mem hp (IntermediateField.subset_adjoin k _ (.inr ⟨i,rfl⟩))
  apply top_unique
  intro a _
  obtain ⟨x,y,-,rfl⟩ := IsFractionRing.div_surjective S a
  exact A.div_mem (hs _) (hs _)

theorem scaled_generalType [CharZero k] (P : Edge L → Base k L) (c : Edge L → k)
    [IsDomain (Cover P r)]
    (hc₀ : ∀ e, c e ≠ 0) (hP : ∀ e, C (c e) ^ r e * P e = branch b e)
    (hb : Set.InjOn b ↑(boundary (L := L))) (hr : ∀ e, 2 ≤ r e)
    [Module.Free (Base k L) (Cover P r)] :
    GeneralType k (FractionRing (Cover P r)) := by
  let R := Base k L
  let S := Cover P r
  let K := FractionRing S
  let u := fun x => algebraMap R K (form b x)
  let z₀ := fun e => algebraMap S K (root P r e)
  let z := fun e => algebraMap k K (c e) * z₀ e
  have hg : IntermediateField.adjoin k (Set.range u ∪ Set.range z) = ⊤ := by
    let A := IntermediateField.adjoin k (Set.range u ∪ Set.range z)
    apply top_unique
    rw [← show IntermediateField.adjoin k (Set.range u ∪ Set.range z₀) = ⊤
      from generated_fraction P b r]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (h | ⟨e,rfl⟩)
    · exact IntermediateField.subset_adjoin k _ (.inl h)
    have hz : z e ∈ A := IntermediateField.subset_adjoin k _ (.inr ⟨e,rfl⟩)
    have h := A.div_mem hz (A.algebraMap_mem (c e))
    rw [show z e = _ from (rfl : z e = algebraMap k K (c e) * z₀ e),
      mul_div_cancel_left₀ _ ((map_ne_zero _).mpr (hc₀ e))] at h
    exact h
  have hc (x : Vertex L) (hx : x ∈ boundary) : u x = algebraMap k K (b x) := by
    unfold u
    rw [form_boundary b x hx, C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
  apply generalType u z r (fun x hx => ⟨b x,hc x hx⟩) _ _ hr _ hg
  · intro x hx y hy he
    rw [hc x hx,hc y hy] at he
    exact hb hx hy ((algebraMap k K).injective he)
  · let φ := IsScalarTower.toAlgHom k R K
    have hφ : Function.Injective φ := by
      change Function.Injective (algebraMap R K)
      rw [IsScalarTower.algebraMap_eq R S K]
      exact (IsFractionRing.injective S K).comp (FaithfulSMul.algebraMap_injective R S)
    have heq : coords u = φ ∘ MvPolynomial.X := by
      funext i
      simp only [coords,u,form_interior,Function.comp_apply]
      rfl
    rw [heq]
    exact (IsTranscendenceBasis.mvPolynomial _ _).1.map hφ.injOn
  · intro e
    unfold z z₀ u
    rw [mul_pow, ← map_pow (algebraMap S K), root_pow,
      ← IsScalarTower.algebraMap_apply R S K, IsScalarTower.algebraMap_apply k R K,
      ← map_pow, ← map_mul, ← C_eq_algebraMap, hP, branch, map_sub]

theorem fraction_generalType [CharZero k]
    (hb : Set.InjOn b ↑(boundary (L := L))) (hr : ∀ e, 2 ≤ r e)
    [IsDomain (CoordinateRing b r)] [Module.Free (Base k L) (CoordinateRing b r)] :
    GeneralType k (FractionRing (CoordinateRing b r)) := by
  refine scaled_generalType (branch b) (fun _ => 1) (fun _ => one_ne_zero) ?_ hb hr
  intro e
  simp

end Fraction

section Degree

attribute [local instance] FractionRing.liftAlgebra
variable (R S : Type) [CommRing R] [CommRing S] [IsDomain S]
  [Algebra R S] [Module.Free R S]

/-- Degree of the extension of fraction fields of a free algebra. -/
def fractionDegree :=
  Module.finrank (FractionRing R) (FractionRing S)

theorem fractionDegree_eq [Module.Finite R S] : fractionDegree R S = Module.finrank R S := by
  have := Algebra.IsIntegral.of_finite R S
  exact IsFractionRing.finrank_eq R (FractionRing R) S (FractionRing S)

end Degree

/-- The field degree calculation for the finite free extension. -/
theorem field_degree [IsAlgClosed k] [CharZero k] (hL : 0 < L)
    (hb : Set.InjOn b ↑(boundary (L := L))) (hr : ∀ e, 2 ≤ r e)
    [IsDomain (CoordinateRing b r)] [Module.Free (Base k L) (CoordinateRing b r)] :
    fractionDegree (Base k L) (CoordinateRing b r) =
      ∏ e, r e := by
  have hf := (integral_cover hL hb hr).2.2.1
  rw [fractionDegree_eq]
  exact (integral_cover hL hb hr).2.2.2

/-- Proposition 3.1 in the birational convention of the arithmetic input.
The general type witness belongs to the fraction field of the displayed
quotient ring, whose defining ideal has been proved prime. -/
theorem power_cover [IsAlgClosed k] [CharZero k] (hL : 0 < L)
    (hb : Set.InjOn b ↑(boundary (L := L))) (hr : ∀ e, 2 ≤ r e) :
    ∃ _ : IsDomain (CoordinateRing b r),
      Module.Free (Base k L) (CoordinateRing b r) ∧
      Module.Finite (Base k L) (CoordinateRing b r) ∧
      Module.finrank (Base k L) (CoordinateRing b r) = (∏ e, r e) ∧
      ringKrullDim (CoordinateRing b r) = ↑(2 * L) ∧
      GeneralType k (FractionRing (CoordinateRing b r)) ∧
      ∀ (f : Base k L →+* k) (w : Edge L → k), (∀ e, w e ≠ 0) →
        LinearIndependent k (fun e d => eval₂Hom f w
          (pderiv d (X e ^ r e - C (branch b e)))) := by
  obtain ⟨hD,hfr,hfi,hdeg⟩ := integral_cover hL hb hr
  exact ⟨hD,hfr,hfi,hdeg, dimension_polynomial k L _,
    fraction_generalType hb hr, fun f w hw => root_jacobian_independent _ r f w hr hw⟩

end ES.Power
