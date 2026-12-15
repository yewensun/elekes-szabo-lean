import ER.DiscreteOrder
import ER.LogFrame
import ES.TreeDefs

/-!
# The bicanonical form of §3

Use the order convention of the paper, the negative of the pole weight
`ER.DiscreteOrder.w`. The local Jacobian bound is proved for an arbitrary
DVR, including those whose centers are at infinity. The logarithmic
determinant lemma gives a single pole for the whole wedge.

The construction of dual derivations is adapted from ER/FormFrame.lean in
the companion Elekes–Rónyai formalization.
-/

noncomputable section
namespace ES.Power

open MvPolynomial KaehlerDifferential
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero k]
variable {ι : Type} {z : ι → K}

/-- The differentials of a transcendence basis form a basis of the
Kähler differential module, even for an infinite algebraic extension. -/
theorem exists_differential_basis (hz : IsTranscendenceBasis k z) :
    ∃ b : Module.Basis ι K Ω[K⁄k], ∀ i, b i = D k K (z i) := by
  let R := MvPolynomial ι k
  let A := Algebra.adjoin k (Set.range z)
  let F := IntermediateField.adjoin k (Set.range z)
  let e : R ≃ₐ[k] A := hz.1.aevalEquiv
  let _ : Algebra R F := ((algebraMap A F).comp e.toRingEquiv.toRingHom).toAlgebra
  let _ : Algebra R K := (aeval z : R →ₐ[k] K).toAlgebra
  have hRK : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq
    (fun x => ((aeval z : R →ₐ[k] K).commutes x).symm)
  have hRFK : IsScalarTower R F K := .of_algebraMap_eq' rfl
  have hfrac : IsFractionRing R F :=
    IsFractionRing.of_ringEquiv_left e.toRingEquiv (fun _ => rfl)
  have halg : Algebra.IsAlgebraic F K := hz.isAlgebraic_field
  have hloc : Algebra.FormallyEtale R F := .of_isLocalization (nonZeroDivisors R)
  have hsep : Algebra.FormallyEtale F K := .of_isSeparable F K
  have het : Algebra.FormallyEtale R K := .comp R F K
  let g := tensorKaehlerEquivOfFormallyEtale k R K
  refine ⟨((mvPolynomialBasis k ι).baseChange K).map g, ?_⟩
  intro i
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, mvPolynomialBasis_apply]
  apply g.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  have hx : algebraMap R K (X i) = z i := aeval_X z i
  rw [← hx]
  exact (tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k R K (X i)).symm

theorem derivation_ext (hz : IsTranscendenceBasis k z) {M : Type}
    [AddCommGroup M] [Module k M] [Module K M] [IsScalarTower k K M]
    {δ ε : Derivation k K M} (h : ∀ i, δ (z i) = ε (z i)) :
    δ = ε := by
  obtain ⟨b, hb⟩ := exists_differential_basis hz
  have heq : δ.liftKaehlerDifferential = ε.liftKaehlerDifferential := by
    apply b.ext
    intro i
    rw [hb, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, h]
  exact δ.liftKaehlerDifferential_comp.symm.trans
    ((congrArg (fun f : Ω[K⁄k] →ₗ[K] M => f.compDer (D k K)) heq).trans
      ε.liftKaehlerDifferential_comp)

theorem exists_derivation (hz : IsTranscendenceBasis k z) {M : Type}
    [AddCommGroup M] [Module k M] [Module K M] [IsScalarTower k K M]
    (f : ι → M) : ∃! δ : Derivation k K M, ∀ i, δ (z i) = f i := by
  obtain ⟨b, hb⟩ := exists_differential_basis hz
  have hδ : ∀ i, ((b.constr K f).compDer (D k K)) (z i) = f i := by
    intro i
    change b.constr K f (D k K (z i)) = f i
    rw [← hb, Module.Basis.constr_basis]
  exact ⟨_, hδ, fun _ h => derivation_ext hz (fun i => (h i).trans (hδ i).symm)⟩

open UniformBombieriLang.BirationalTypes

section Finite

variable {n : ℕ} {x y : Fin n → K} {δ ε : Fin n → Derivation k K K}

noncomputable abbrev jacobian (δ : Fin n → Derivation k K K) (x : Fin n → K) :
    Matrix (Fin n) (Fin n) K := Matrix.of fun i j => δ i (x j)

theorem exists_dual (hx : IsTranscendenceBasis k x) :
    ∃ δ : Fin n → Derivation k K K, jacobian δ x = 1 := by
  have h (i : Fin n) := (exists_derivation hx
    ((1 : Matrix (Fin n) (Fin n) K) i)).exists
  choose δ hδ using h
  exact ⟨δ, Matrix.ext hδ⟩

end Finite

open ER.DiscreteOrder ER.LogFrame Finset
variable {n : ℕ} {E : Type*} [Fintype E]

/-- The coefficient of the rational bicanonical form. -/
def theta (ℓ : E → K) := (∏ e, ℓ e)⁻¹

theorem theta_ne_zero {ℓ : E → K} (hne : ∀ e, ℓ e ≠ 0) :
    theta ℓ ≠ 0 :=
  inv_ne_zero (prod_ne_zero_iff.mpr (fun e _ => hne e))

variable (O : ValuationSubring K) [IsDiscreteValuationRing O]

def order (a : K) : ℤ := -w O a

theorem theta_weight {ℓ : E → K} (hne : ∀ e, ℓ e ≠ 0) :
    w O (theta ℓ) = ∑ e, order O (ℓ e) := by
  rw [theta, w_inv, w_prod O _ _ (fun e _ => hne e)]
  simp [order]

omit [CharZero k] in
theorem logDet_factor (δ : Fin n → Derivation k K K) (x : Fin n → K) :
    logDet δ x = (∏ i, x i)⁻¹ * (jacobian δ x).det := by
  have eq : (Matrix.of fun i j => δ i (x j) / x j) =
      Matrix.of fun i j => (x j)⁻¹ * jacobian δ x i j := by
    ext i j
    simp [jacobian, div_eq_mul_inv, mul_comm]
  rw [logDet, eq, Matrix.det_mul_row, prod_inv_distrib]

omit [CharZero k] in
/-- The order bound in (3.2), in the form needed to test regularity.
The change of variables only needs a nonzero constant determinant. -/
theorem regular_frame (hk : ∀ c : k, algebraMap k K c ∈ O)
    (δ : Fin n → Derivation k K K) (x : Fin n → K)
    (hx : ∀ j, x j ≠ 0)
    (hc : ∃ c : k, c ≠ 0 ∧ (jacobian δ x).det = algebraMap k K c)
    {ℓ : E → K} (hne : ∀ e, ℓ e ≠ 0) {b : K}
    (hb : 2 + w O b ≤ 2 * ∑ j, order O (x j) - ∑ e, order O (ℓ e)) :
    LocalRegular O δ 2 (theta ℓ * b) := by
  by_cases hb0 : b = 0
  · rw [hb0, mul_zero]
    apply LocalRegular.zero
  obtain ⟨c,hc,hd⟩ := hc
  have hc' : algebraMap k K c ≠ 0 := (map_ne_zero _).mpr hc
  have hp : (∏ i, x i) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hx i)
  have hf : logDet δ x ≠ 0 := by
    rw [logDet_factor, hd]
    exact mul_ne_zero (inv_ne_zero hp) hc'
  have hw : w O (logDet δ x) = ∑ i, order O (x i) := by
    rw [logDet_factor, hd, w_mul O (inv_ne_zero hp) hc', w_const O hk,
      add_zero, w_inv, w_prod O _ _ (fun i _ => hx i)]
    simp [order]
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let g := theta ℓ * b / logDet δ x ^ 2
  have hθ := theta_ne_zero hne
  have hg : g ≠ 0 := div_ne_zero (mul_ne_zero hθ hb0) (pow_ne_zero _ hf)
  have hgπ : g / (π : K)^2 ∈ O := by
    rw [div_uniformizer_pow_mem_iff O hg hπ]
    unfold g
    rw [w_div O (mul_ne_zero hθ hb0) (pow_ne_zero _ hf), w_mul O hθ hb0,
      theta_weight O hne, w_pow, hw]
    norm_num
    omega
  have h := weighted_log O δ x hx hπ hgπ
  unfold g at h
  rwa [div_mul_cancel₀ _ (pow_ne_zero _ hf)] at h

omit [CharZero k] in
/-- When there are no edge zeros or poles, use the original coordinates. -/
theorem regular_integral {δ : Fin n → Derivation k K K} {y : Fin n → K}
    (hδ : jacobian δ y = 1) (hy : ∀ i, y i ∈ O)
    {ℓ : E → K} (hne : ∀ e, ℓ e ≠ 0) (hℓ : ∀ e, order O (ℓ e) = 0)
    {b : K} (hb : b ∈ O) : LocalRegular O δ 2 (theta ℓ * b) := by
  have hθ : theta ℓ ∈ O := by
    rw [← w_nonpos_iff, theta_weight O hne, sum_eq_zero (fun e _ => hℓ e)]
  refine ⟨⟨_,mul_mem hθ hb⟩, (fun i => ⟨y i, hy i⟩), ?_⟩
  change _ = theta ℓ * b * (jacobian δ y).det ^ 2
  simp [hδ]

end ES.Power
