import ES.Taylor

/-! # Taylor maps evaluated on formal arcs through the ramification point -/

noncomputable section
namespace ES.Taylor
open PowerSeries MvPowerSeries.WithPiTopology

section Subst

variable {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* PowerSeries S) {w : PowerSeries S} (hw : constantCoeff w = 0)

/-- A power series whose coefficients are themselves power series can be
evaluated at any formal series with zero constant term. -/
def evaluate : PowerSeries R →+* PowerSeries S :=
  letI : UniformSpace R := ⊥
  letI : UniformSpace S := ⊥
  eval₂Hom (φ := φ) continuous_of_discreteTopology
    (HasSubst.of_constantCoeff_zero' hw).hasEval

@[simp] theorem evaluate_C (a : R) : evaluate φ hw (C a) = φ a := by
  let : UniformSpace R := ⊥
  let : UniformSpace S := ⊥
  unfold evaluate
  rw [coe_eval₂Hom,eval₂_C]

@[simp] theorem evaluate_X : evaluate φ hw X = w := by
  let : UniformSpace R := ⊥
  let : UniformSpace S := ⊥
  unfold evaluate
  rw [coe_eval₂Hom,eval₂_X]

@[simp] theorem evaluate_constant (p : PowerSeries R) :
    constantCoeff (evaluate φ hw p) = constantCoeff (φ (constantCoeff p)) := by
  conv_lhs => rw [eq_X_mul_shift_add_const p]
  rw [map_add,map_mul,evaluate_X,evaluate_C,map_add,map_mul,hw,zero_mul,zero_add]

/-- Substitution is compatible with reduction modulo every power of t.
The proof uses only the identity f(X) = f(0) + X g(X). -/
theorem evaluate_dvd {f g : PowerSeries S}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (n : ℕ) (h : X ^ n ∣ f - g) (p : PowerSeries R) :
    X ^ n ∣ evaluate φ hf p - evaluate φ hg p := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    let q := mk fun i => coeff (i+1) p
    have hq : p = X * q + C (constantCoeff p) := eq_X_mul_shift_add_const p
    rw [hq,map_add,map_add,map_mul,map_mul,evaluate_C,evaluate_C,evaluate_X,evaluate_X,
      add_sub_add_right_eq_sub]
    rw [show f * evaluate φ hf q - g * evaluate φ hg q =
      (f-g) * evaluate φ hf q + g * (evaluate φ hf q - evaluate φ hg q) by ring]
    apply dvd_add (dvd_mul_of_dvd_left h _)
    rw [pow_succ']
    exact mul_dvd_mul (X_dvd_iff.mpr hg) (ih (dvd_trans (pow_dvd_pow _ n.le_succ) h) q)

end Subst

variable {k₀ O k S : Type} [Field k₀] [CharZero k₀] [CommRing O] [Algebra k₀ O]
    [Field k] [Field S] [Algebra k₀ k] [Algebra k S] [Algebra k₀ S] [IsScalarTower k₀ k S]
    (D U : Derivation k₀ O O) (ρ : O →ₐ[k₀] k) {v w : PowerSeries S}
    (hv : constantCoeff v = 0) (hw : constantCoeff w = 0)

/-- Substitute the y-increment v and the ramification coordinate w into the
two-variable expansion. The residue map may take values in an extension. -/
def substitute : O →ₐ[k₀] PowerSeries S where
  toRingHom := (evaluate (evaluate (C.comp (algebraMap k S)) hv) hw).comp
    (expand D U ρ).toRingHom
  commutes' a := by
    change evaluate (evaluate (C.comp (algebraMap k S)) hv) hw
      (expand D U ρ (algebraMap k₀ O a)) = _
    simp only [AlgHom.commutes, PowerSeries.algebraMap_apply,evaluate_C,RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply]

theorem substitute_apply (x : O) : substitute D U ρ hv hw x =
    evaluate (evaluate (C.comp (algebraMap k S)) hv) hw (expand D U ρ x) := rfl

theorem substitute_y {y : O} (h₁ : D y = 1) (h₂ : U y = 0) :
    substitute D U ρ hv hw y = C (algebraMap k S (ρ y)) + v := by
  rw [substitute_apply,expand_y D U ρ h₁ h₂,evaluate_C,map_add,evaluate_C,evaluate_X]
  rfl

theorem substitute_W {W : O} (h₁ : D W = 0) (h₂ : U W = 1) (h₃ : ρ W = 0) :
    substitute D U ρ hv hw W = w := by
  rw [substitute_apply,expand_W D U ρ h₁ h₂ h₃,evaluate_X]

theorem substitute_const (x : O) :
    constantCoeff (substitute D U ρ hv hw x) = algebraMap k S (ρ x) := by
  rw [substitute_apply,evaluate_constant,evaluate_constant,constant_expand,
    RingHom.comp_apply,constantCoeff_C]

/-- The arc y = y₀ + v, W = t w(t). -/
def path (w : PowerSeries S) : O →ₐ[k₀] PowerSeries S :=
  substitute D U ρ hv (w := X * w) (by simp)

theorem path_y (w : PowerSeries S) {y : O} (h₁ : D y = 1) (h₂ : U y = 0) :
    path D U ρ hv w y = C (algebraMap k S (ρ y)) + v :=
  substitute_y D U ρ hv _ h₁ h₂

theorem path_W (w : PowerSeries S) {W : O} (h₁ : D W = 0) (h₂ : U W = 1) (h₃ : ρ W = 0) :
    path D U ρ hv w W = X * w :=
  substitute_W D U ρ hv _ h₁ h₂ h₃

theorem path_const (w : PowerSeries S) (x : O) :
    constantCoeff (path D U ρ hv w x) = algebraMap k S (ρ x) :=
  substitute_const D U ρ hv _ x

theorem path_dvd (x : O) {n : ℕ} {f g : PowerSeries S} (h : X ^ n ∣ f - g) :
    X ^ (n+1) ∣ path D U ρ hv f x - path D U ρ hv g x := by
  unfold path
  rw [substitute_apply,substitute_apply]
  apply evaluate_dvd
  rw [pow_succ', ← mul_sub]
  exact mul_dvd_mul (dvd_refl _) h

end ES.Taylor

