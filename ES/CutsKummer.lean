import Mathlib

/-!
# Independence of the roots in §3

Instead of adjoining one ramified root at a time, use the Galois characters of the
root monomials. Their ratios are distinguished by the multiplicities of the branch
polynomials in the base ring.
-/

noncomputable section
namespace ES.Radicals

open Finset

section Characters

variable (k F : Type*) {K : Type*} [Field k] [IsAlgClosed k] [Field F] [Field K]
    [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K]
    [IsGalois F K]

include k in
private theorem ratio_fixed {m : ℕ} (hm : 0 < m) {x : K} (hx : x ≠ 0)
    (hx' : x ^ m ∈ (⊥ : IntermediateField F K)) (σ τ : K ≃ₐ[F] K) :
    σ (τ x / x) = τ x / x := by
  have hpow : (τ x / x) ^ m = 1 := by
    rw [div_pow, ← map_pow, (InfiniteGalois.mem_bot_iff_fixed _).mp hx' τ,
      div_self (pow_ne_zero _ hx)]
  have halg : τ x / x ∈ algebraicClosure k K := by
    rw [mem_algebraicClosure_iff]
    apply IsAlgebraic.of_pow hm
    rw [hpow]
    exact isAlgebraic_one
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k K), IntermediateField.mem_bot] at halg
  obtain ⟨a,ha⟩ := halg
  rw [← ha, IsScalarTower.algebraMap_apply k F K, σ.commutes]

include k in
theorem independent_of_ratios {I : Type*} {m : ℕ} (hm : 0 < m)
    {x : I → K} (hx : ∀ i, x i ≠ 0)
    (hx' : ∀ i, x i ^ m ∈ (⊥ : IntermediateField F K))
    (hsep : ∀ i j, x i / x j ∈ (⊥ : IntermediateField F K) → i = j) :
    LinearIndependent F x := by
  let χ : I → (K ≃ₐ[F] K) →* K := fun i => {
    toFun := fun σ => σ (x i) / x i
    map_one' := div_self (hx i)
    map_mul' := by
      intro σ τ
      change σ (τ (x i)) / x i = (σ (x i) / x i) * (τ (x i) / x i)
      rw [← ratio_fixed k F hm (hx i) (hx' i) σ τ, map_div₀]
      have hs := (map_ne_zero σ).mpr (hx i)
      have hi := hx i
      field_simp }
  have hinj : Function.Injective χ := by
    intro i j hij
    apply hsep
    refine (InfiniteGalois.mem_bot_iff_fixed _).mpr ?_
    intro σ
    have h : σ (x i) / x i = σ (x j) / x j := DFunLike.congr_fun hij σ
    rw [map_div₀]
    exact (div_eq_div_iff ((map_ne_zero σ).mpr (hx j)) (hx j)).mpr (by
        rw [mul_comm (x i)]
        exact (div_eq_div_iff (hx i) (hx j)).mp h)
  have hi := (linearIndependent_monoidHom (K ≃ₐ[F] K) K).comp χ hinj
  apply linearIndependent_iff'.mpr
  intro s g h i hi'
  have hzero : ∑ j ∈ s, (g j • x j) • ((χ j) : (K ≃ₐ[F] K) → K) = 0 := by
    funext σ
    have h' := congrArg σ h
    simp only [map_sum,map_zero,map_smul] at h'
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
    refine (sum_congr rfl ?_).trans h'
    intro j _
    change (g j • x j) * (σ (x j) / x j) = g j • σ (x j)
    rw [smul_mul_assoc, mul_div_cancel₀ _ (hx j)]
  have h₀ := linearIndependent_iff'.mp hi s (fun j => g j • x j) hzero i hi'
  exact (smul_eq_zero.mp h₀).resolve_right (hx i)

end Characters

section Radicals

variable {E : Type*} [Fintype E]
    {R : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R]
    {P : E → R} {r : E → ℕ}

/-- Standard reduced monomials of the power equations. -/
def word {A : Type*} [CommMonoid A] (r : E → ℕ) (z : E → A)
    (s : ∀ e, Fin (r e)) : A := ∏ e, z e ^ (s e).val

private def weight (r : E → ℕ) (s : ∀ e, Fin (r e)) (e : E) :=
  ((∏ i, r i) / r e) * (s e).val

private theorem weight_lt (hr : ∀ i, 0 < r i) (s : ∀ e, Fin (r e)) (e : E) :
    weight r s e < ∏ i, r i := by
  have hd : r e ∣ ∏ i, r i := dvd_prod_of_mem _ (mem_univ _)
  have hm : 0 < ∏ i, r i := prod_pos fun i _ => hr i
  have hpos : 0 < (∏ i, r i) / r e := Nat.div_pos (Nat.le_of_dvd hm hd) (hr e)
  exact (Nat.mul_lt_mul_of_pos_left (s e).isLt hpos).trans_eq (Nat.div_mul_cancel hd)

omit [WfDvdMonoid R] in
private theorem multiplicity_prod (hp : ∀ i, Prime (P i))
    (hd : ∀ i j, i ≠ j → ¬ P i ∣ P j) (s : E → ℕ) (i : E) :
    emultiplicity (P i) (∏ j, P j ^ s j) = ↑(s i) := by
  classical
  rw [emultiplicity_prod (hp i), sum_eq_single i, emultiplicity_pow_self_of_prime (hp i)]
  · intro j _ hji
    rw [emultiplicity_pow (hp i), emultiplicity_eq_zero.mpr (hd i j hji.symm), mul_zero]
  · simp

private theorem weight_inj (hp : ∀ i, Prime (P i)) (hd : ∀ i j, i ≠ j → ¬ P i ∣ P j)
    (hr : ∀ i, 0 < r i) (s t : ∀ e, Fin (r e)) {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : (∏ j, P j ^ weight r s j) * b ^ (∏ i, r i) =
      a ^ (∏ i, r i) * (∏ j, P j ^ weight r t j)) : s = t := by
  funext i
  have hi := congrArg (emultiplicity (P i)) h
  rw [emultiplicity_mul (hp i), emultiplicity_mul (hp i), multiplicity_prod hp hd,
    multiplicity_prod hp hd, emultiplicity_pow (hp i), emultiplicity_pow (hp i),
    (FiniteMultiplicity.of_prime_left (hp i) ha).emultiplicity_eq_multiplicity,
    (FiniteMultiplicity.of_prime_left (hp i) hb).emultiplicity_eq_multiplicity] at hi
  have heq : weight r s i + (∏ j, r j) * multiplicity (P i) b =
      (∏ j, r j) * multiplicity (P i) a + weight r t i := by exact_mod_cast hi
  have hh := congrArg (fun d => d % (∏ j, r j)) heq
  simp only [Nat.add_mul_mod_self_left, Nat.mul_add_mod,
    Nat.mod_eq_of_lt (weight_lt hr s i), Nat.mod_eq_of_lt (weight_lt hr t i)] at hh
  have hm : 0 < ∏ j, r j := prod_pos fun j _ => hr j
  apply Fin.ext
  exact Nat.eq_of_mul_eq_mul_left
    (Nat.div_pos (Nat.le_of_dvd hm (dvd_prod_of_mem r (mem_univ i))) (hr i)) hh

variable (k F : Type*) {K : Type*} [Field k] [IsAlgClosed k] [Field F] [Field K]
    [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K]
    [IsGalois F K] [Algebra R F] [IsFractionRing R F] [Algebra R K] [IsScalarTower R F K]

include k in
theorem independent_words (hp : ∀ i, Prime (P i)) (hd : ∀ i j, i ≠ j → ¬ P i ∣ P j)
    (hr : ∀ i, 0 < r i) {z : E → K} (hz : ∀ i, z i ^ r i = algebraMap R K (P i)) :
    LinearIndependent F (word r z) := by
  have hinj : Function.Injective (algebraMap R K) := by
    rw [IsScalarTower.algebraMap_eq R F K]
    exact (algebraMap F K).injective.comp (IsFractionRing.injective R F)
  have hne (i : E) : z i ≠ 0 := by
    intro h
    have he := hz i
    rw [h,zero_pow (hr i).ne',eq_comm] at he
    exact (map_ne_zero_iff _ hinj).mpr (hp i).ne_zero he
  have hnon (s : ∀ i, Fin (r i)) : word r z s ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hne i)
  have hpow (s : ∀ i, Fin (r i)) :
      word r z s ^ (∏ i, r i) = algebraMap R K (∏ j, P j ^ weight r s j) := by
    rw [word, ← prod_pow, map_prod]
    apply prod_congr rfl
    intro i _
    rw [map_pow, ← hz i, ← pow_mul, ← pow_mul, weight, ← mul_assoc,
      Nat.mul_div_cancel' (dvd_prod_of_mem _ (mem_univ i)), Nat.mul_comm]
  apply independent_of_ratios k F (m := ∏ i, r i) (prod_pos fun i _ => hr i) hnon
  · intro s
    rw [hpow, IntermediateField.mem_bot, IsScalarTower.algebraMap_apply R F K]
    exact Set.mem_range_self _
  intro s t h
  obtain ⟨x,hx⟩ := IntermediateField.mem_bot.mp h
  obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective R x
  have hb' := nonZeroDivisors.ne_zero hb
  rw [← hab, map_div₀, ← IsScalarTower.algebraMap_apply R F K,
    ← IsScalarTower.algebraMap_apply R F K] at hx
  have ha : a ≠ 0 := by
    intro heq
    rw [heq, map_zero, zero_div] at hx
    exact div_ne_zero (hnon s) (hnon t) hx.symm
  apply weight_inj hp hd hr s t ha hb'
  apply hinj
  rw [map_mul, map_mul, map_pow, map_pow, ← hpow, ← hpow, ← mul_pow, ← mul_pow]
  exact congrArg (fun d => d ^ (∏ i, r i))
    ((div_eq_div_iff ((map_ne_zero_iff _ hinj).mpr hb') (hnon t)).mp hx).symm

end Radicals
end ES.Radicals
