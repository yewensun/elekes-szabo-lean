import Mathlib

/-!
# A scalar implicit equation with a moving unit (§6)

The unit a(w) is allowed to be an arbitrary function of a formal series.
Only a one-order gain in the X-adic congruence is required. This is the
gain resulting from substituting W = Xw into a Taylor map.
-/

noncomputable section
namespace ES
open PowerSeries

variable {S : Type} [Field S]

private theorem powerDifference (r : ℕ) {f g : PowerSeries S}
    (h : constantCoeff f = constantCoeff g) :
    ∃ q : PowerSeries S, f^r - g^r = (f-g)*q ∧
      constantCoeff q = (r : S) * constantCoeff g ^ (r-1) := by
  induction r with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨q,hq,hc⟩ := ih
    refine ⟨f^r + g*q, ?_, ?_⟩
    · rw [pow_succ, pow_succ]
      linear_combination g * hq
    · rw [map_add, map_pow, map_mul, h, hc]
      cases r with
      | zero => simp
      | succ r =>
        simp only [Nat.cast_succ, Nat.add_sub_cancel, pow_succ]
        ring

private theorem same_zero (a : PowerSeries S → PowerSeries S)
    (ha : ∀ (n : ℕ) f g, X ^ n ∣ f - g → X ^ (n+1) ∣ a f - a g) (f g) :
    constantCoeff (a f) = constantCoeff (a g) := by
  have h := X_pow_dvd_iff.mp (ha 0 f g (by simp)) 0 (by decide)
  rwa [coeff_zero_eq_constantCoeff_apply, map_sub, sub_eq_zero] at h

private theorem adjust (a : PowerSeries S → PowerSeries S)
    (ha : ∀ (n : ℕ) f g, X ^ n ∣ f - g → X ^ (n+1) ∣ a f - a g)
    (r n : ℕ) {w₀ : S} {f g : PowerSeries S}
    (hf : constantCoeff f = w₀) (hg : constantCoeff g = w₀) (hd : X^n ∣ f - g) :
    coeff n (a f * f^r) - coeff n (a g * g^r) =
      (coeff n f - coeff n g) * (constantCoeff (a (C w₀)) * (r * w₀^(r-1))) := by
  obtain ⟨q,hq,hc⟩ := powerDifference r (hf.trans hg.symm)
  have hz := X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (ha n f g hd) (f^r)) n (Nat.lt_succ_self n)
  have e : a f * f^r - a g * g^r = (a f-a g)*f^r + (f-g)*(a g*q) := by
    linear_combination a g * hq
  obtain ⟨d,hd⟩ := hd
  rw [← map_sub, e, map_add, hz, zero_add, ← map_sub, hd, mul_assoc]
  simp only [coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
    map_mul, hc, hg, same_zero a ha g (C w₀)]

/-- A simple nonzero root of the special equation lifts to a solution of the
moving-unit equation over the original coefficient field. -/
theorem implicit_series [CharZero S] {r : ℕ} (hr : 0 < r) (a : PowerSeries S → PowerSeries S)
    (ha : ∀ (n : ℕ) f g, X ^ n ∣ f - g → X ^ (n+1) ∣ a f - a g)
    (rhs : PowerSeries S) (w₀ : S) (hw : w₀ ≠ 0)
    (ha₀ : constantCoeff (a (C w₀)) ≠ 0)
    (hinit : constantCoeff rhs = constantCoeff (a (C w₀)) * w₀ ^ r) :
    ∃ w : PowerSeries S, constantCoeff w = w₀ ∧ a w * w ^ r = rhs := by
  let D : S := constantCoeff (a (C w₀)) * (r * w₀^(r-1))
  have hD : D ≠ 0 := mul_ne_zero ha₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hr.ne') (pow_ne_zero _ hw))
  let δ (n : ℕ) (f : PowerSeries S) := (coeff n rhs - coeff n (a f * f^r)) / D
  let u : ℕ → PowerSeries S := Nat.rec (motive := fun _ => PowerSeries S) (C w₀)
    (fun n f => f + X^(n+1) * C (δ (n+1) f))
  have uz : u 0 = C w₀ := rfl
  have us (n : ℕ) : u (n+1) = u n + X^(n+1) * C (δ (n+1) (u n)) := rfl
  have stable (m n : ℕ) (hmn : m ≤ n) : coeff m (u n) = coeff m (u m) := by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih =>
      rw [us, map_add, coeff_X_pow_mul', ite_eq_right (by omega), add_zero, ih]
  have init (n : ℕ) : constantCoeff (u n) = w₀ := by
    rw [← coeff_zero_eq_constantCoeff_apply, stable 0 n (Nat.zero_le n), uz,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_C]
  have solved (n : ℕ) : coeff n (a (u n) * (u n)^r) = coeff n rhs := by
    cases n with
    | zero => simp [uz, coeff_zero_eq_constantCoeff_apply, hinit]
    | succ n =>
      have he : u (n+1) - u n = X^(n+1) * C (δ (n+1) (u n)) := by rw [us, add_sub_cancel_left]
      have h := adjust a ha r (n+1) (init (n+1)) (init n) ⟨_,he⟩
      rw [← map_sub (coeff (n+1)) (u (n+1)), he, coeff_X_pow_mul', ite_eq_left le_rfl,
        Nat.sub_self, coeff_zero_eq_constantCoeff_apply, constantCoeff_C] at h
      change _ - _ = (coeff (n+1) rhs - coeff (n+1) (a (u n) * (u n)^r)) / D * D at h
      rw [div_mul_cancel₀ _ hD] at h
      exact sub_left_inj.mp h
  let w := PowerSeries.mk fun n => coeff n (u n)
  have hw₀ : constantCoeff w = w₀ := by
    unfold w
    rw [constantCoeff_mk, coeff_zero_eq_constantCoeff_apply, init]
  refine ⟨w,hw₀,PowerSeries.ext fun n => ?_⟩
  have he (m : ℕ) (hm : m ≤ n) : coeff m w = coeff m (u n) := by
    rw [stable _ _ hm]
    exact coeff_mk _ _
  have hd : X^n ∣ w - u n := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [map_sub, he i hi.le, sub_self]
  have h := adjust a ha r n hw₀ (init n) hd
  rw [he n le_rfl, sub_self, zero_mul, solved, sub_eq_zero] at h
  exact h

end ES
