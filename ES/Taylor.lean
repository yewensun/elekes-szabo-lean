import Mathlib

/-! # A two-parameter Taylor homomorphism at a ramification place

The two derivations need not commute. We first expand along the direction D,
then use that homomorphism on the coefficients in the expansion along U.
-/

noncomputable section
namespace ES.Taylor
open PowerSeries

variable {k₀ O R : Type} [Field k₀] [CommRing O] [Algebra k₀ O]
  [CommRing R] [Algebra k₀ R] (D : Derivation k₀ O O) (ρ : O →ₐ[k₀] R)

def series (a : O) : PowerSeries R := mk fun i =>
  (Nat.factorial i : k₀)⁻¹ • ρ (D^[i] a)

@[simp] theorem coeff_series (a : O) (n : ℕ) :
    coeff n (series D ρ a) = (Nat.factorial n : k₀)⁻¹ • ρ (D^[n] a) :=
  coeff_mk _ _

@[simp] theorem constant_series (a : O) :
    constantCoeff (series D ρ a) = ρ a := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_series]
  simp

variable [CharZero k₀]

@[simp] theorem derivative_series (a : O) :
    derivative (series D ρ a) = series D ρ (D a) := by
  ext n
  rw [coeff_derivative, coeff_series, coeff_series, Function.iterate_succ_apply,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [mul_comm, ← Nat.cast_add_one, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul k₀,
    smul_smul, Nat.cast_add_one, mul_inv_rev, mul_comm, mul_assoc, inv_mul_cancel₀,
    mul_one]
  exact_mod_cast Nat.succ_ne_zero n

omit [CharZero k₀] in
theorem series_add (a b : O) : series D ρ (a + b) = series D ρ a + series D ρ b := by
  have h (n : ℕ) : D^[n] (a+b) = D^[n] a + D^[n] b := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,D.map_add,
        Function.iterate_succ_apply',Function.iterate_succ_apply']
  ext n
  simp only [coeff_series,h,map_add,smul_add]

omit [CharZero k₀] in
theorem series_constant {a : O} (ha : D a = 0) : series D ρ a = C (ρ a) := by
  ext n
  rw [coeff_series,coeff_C]
  cases n with
  | zero => simp
  | succ n => simp [Function.iterate_succ_apply,ha,Function.iterate_fixed (D.map_zero)]

omit [CharZero k₀] in
theorem series_linear {a : O} (ha : D a = 1) : series D ρ a = C (ρ a) + X := by
  ext n
  rw [coeff_series,map_add,coeff_C,coeff_X]
  match n with
  | 0 => simp
  | 1 => simp [ha]
  | n+2 => simp [Function.iterate_succ_apply,ha,Function.iterate_fixed (D.map_zero)]

theorem series_mul (a b : O) : series D ρ (a * b) = series D ρ a * series D ρ b := by
  ext n
  induction n generalizing a b with
  | zero => simp only [coeff_zero_eq_constantCoeff_apply, map_mul, constant_series]
  | succ n ih =>
    have hu : IsUnit ((n : R) + 1) := by
      simpa using (isUnit_iff_ne_zero.mpr (show (n : k₀) + 1 ≠ 0 by
        exact_mod_cast Nat.succ_ne_zero n)).map (algebraMap k₀ R)
    apply hu.mul_right_cancel
    rw [← coeff_derivative, ← coeff_derivative, derivative_series, D.leibniz,
      smul_eq_mul,smul_eq_mul,series_add,map_add,ih,ih,
      derivative.leibniz,derivative_series,derivative_series,smul_eq_mul,smul_eq_mul,map_add]

/-- The formal exponential of a derivation followed by a coefficient map. -/
def oneParameter : O →ₐ[k₀] PowerSeries R where
  toFun := series D ρ
  map_zero' := by rw [series_constant D ρ D.map_zero,map_zero,map_zero]
  map_one' := by rw [series_constant D ρ (show D 1 = 0 by simp),map_one,map_one]
  map_add' := series_add D ρ
  map_mul' := series_mul D ρ
  commutes' a := by
    rw [series_constant D ρ (D.map_algebraMap a), ρ.commutes,PowerSeries.algebraMap_apply]

@[simp] theorem constant_oneParameter (a : O) : constantCoeff (oneParameter D ρ a) = ρ a :=
  constant_series D ρ a

variable (U : Derivation k₀ O O)

def expand (D U : Derivation k₀ O O) (ρ : O →ₐ[k₀] R) :
    O →ₐ[k₀] PowerSeries (PowerSeries R) :=
  oneParameter U (oneParameter D ρ)

theorem expand_y (D U : Derivation k₀ O O) (ρ : O →ₐ[k₀] R)
    {y : O} (h₁ : D y = 1) (h₂ : U y = 0) :
    expand D U ρ y = C (C (ρ y) + X) := by
  exact (series_constant U _ h₂).trans (congrArg C (series_linear D ρ h₁))

theorem expand_W (D U : Derivation k₀ O O) (ρ : O →ₐ[k₀] R)
    {W : O} (h₁ : D W = 0) (h₂ : U W = 1) (h₃ : ρ W = 0) :
    expand D U ρ W = X := by
  change series U (oneParameter D ρ) W = _
  rw [series_linear U _ h₂,show oneParameter D ρ W = C (ρ W) from series_constant D ρ h₁,
    h₃,map_zero,map_zero,zero_add]

@[simp] theorem constant_expand (D U : Derivation k₀ O O) (ρ : O →ₐ[k₀] R) (a : O) :
    constantCoeff (constantCoeff (expand D U ρ a)) = ρ a := by
  simp [expand]

end ES.Taylor
