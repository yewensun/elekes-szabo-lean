import Mathlib

/-!
# Section 6. Rescaling at a mixed branch point

The branch equation is an arbitrary bivariate polynomial, with no assumption
that the normalization is monogenic. The local chart only enters through the
identity b(x,y) = a W^r. In particular, a need not be a constant or an r-th power.
The calculation of the divided differences and redundancy of the fourth
equation are valid on points valued in algebras with zero divisors.
-/

noncomputable section
namespace ES.Deform

open MvPolynomial

variable {k : Type} [Field k]

abbrev Plane (k : Type) [Field k] := MvPolynomial (Fin 2) k
abbrev Four (k : Type) [Field k] := MvPolynomial (Fin 4) k

/-- Two polynomial divided differences, with prescribed values on the diagonal. -/
structure Secants (b : Plane k) where
  dx : Four k
  dy : Four k
  diff : ∀ {R : Type} [CommRing R] [Algebra k R] (x y z w : R),
    aeval ![x,y] b - aeval ![z,w] b =
    (x-z) * aeval ![x,y,z,w] dx + (y-w) * aeval ![x,y,z,w] dy
  diagX : ∀ {R : Type} [CommRing R] [Algebra k R] (x y : R),
    aeval ![x,y,x,y] dx = aeval ![x,y] (pderiv 0 b)
  diagY : ∀ {R : Type} [CommRing R] [Algebra k R] (x y : R),
    aeval ![x,y,x,y] dy = aeval ![x,y] (pderiv 1 b)

private theorem evalRight {R : Type} [CommRing R] [Algebra k R]
    (b : Plane k) (x y z w : R) :
    aeval ![x,y,z,w] (aeval ![X 2, X 3] b : Four k) = aeval ![z,w] b := by
  rw [comp_aeval_apply]
  congr 2
  funext i
  fin_cases i <;> simp

theorem hasSecants (b : Plane k) : Nonempty (Secants b) := by
  induction b using MvPolynomial.induction_on with
  | C c => exact ⟨⟨0,0,by intros; simp,by intros; simp,by intros; simp⟩⟩
  | add p q hp hq =>
    obtain ⟨s⟩ := hp
    obtain ⟨t⟩ := hq
    refine ⟨⟨s.dx + t.dx,s.dy + t.dy,?_,?_,?_⟩⟩
    · intro R _ _ x y z w
      simp only [map_add]
      linear_combination s.diff x y z w + t.diff x y z w
    · intros; simp [s.diagX, t.diagX]
    · intros; simp [s.diagY, t.diagY]
  | mul_X p i hp =>
    obtain ⟨s⟩ := hp
    fin_cases i
    · refine ⟨⟨X 0 * s.dx + aeval ![X 2, X 3] p, X 0 * s.dy,?_,?_,?_⟩⟩
      · intro R _ _ x y z w
        simp only [map_add, map_mul, evalRight]; simp
        linear_combination x * s.diff x y z w
      · intros; simp only [map_add, map_mul, evalRight]; simp [s.diagX]; ring
      · intros; simp [s.diagY, pderiv_X]
    · refine ⟨⟨X 1 * s.dx, X 1 * s.dy + aeval ![X 2, X 3] p,?_,?_,?_⟩⟩
      · intro R _ _ x y z w
        simp only [map_add, map_mul, evalRight]; simp
        linear_combination y * s.diff x y z w
      · intros; simp [s.diagX, pderiv_X]
      · intros; simp only [map_add, map_mul, evalRight]; simp [s.diagY]; ring

/-- Data at the chosen smooth point of the mixed curve. -/
structure Branch (k : Type) [Field k] where
  b : Plane k
  x₀ : k
  y₀ : k
  a₀ : k
  r : ℕ
  ram : 2 ≤ r
  onCurve : aeval ![x₀,y₀] b = 0
  unit : a₀ ≠ 0
  smoothX : aeval ![x₀,y₀] (pderiv 0 b) ≠ 0
  smoothY : aeval ![x₀,y₀] (pderiv 1 b) ≠ 0

namespace Branch
variable (d : Branch k)

def α : k := d.a₀ / aeval ![d.x₀,d.y₀] (pderiv 0 d.b)
def β : k := -d.a₀ / aeval ![d.x₀,d.y₀] (pderiv 1 d.b)

theorem α_ne : d.α ≠ 0 := div_ne_zero d.unit d.smoothX
theorem β_ne : d.β ≠ 0 := div_ne_zero (neg_ne_zero.mpr d.unit) d.smoothY

def sec : Secants d.b := Classical.choice (hasSecants d.b)

variable {R : Type} [CommRing R] [Algebra k R]

def left (t u : R) := algebraMap k R d.x₀ + algebraMap k R d.α * t^d.r * u
def right (t v : R) := algebraMap k R d.y₀ + algebraMap k R d.β * t^d.r * v

/-- The extension of t^(-r) b to the entire parameter line, without inverting t. -/
def quotient (t u v : R) : R :=
  let P := ![d.left t u, d.right t v, algebraMap k R d.x₀, algebraMap k R d.y₀]
  algebraMap k R d.α * u * aeval P d.sec.dx +
    algebraMap k R d.β * v * aeval P d.sec.dy

private theorem base_eval (p : Plane k) :
    aeval ![algebraMap k R d.x₀, algebraMap k R d.y₀] p =
      algebraMap k R (aeval ![d.x₀,d.y₀] p) := by
  change _ = (Algebra.ofId k R) _
  rw [comp_aeval_apply]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem factor (t u v : R) :
    aeval ![d.left t u, d.right t v] d.b = t ^ d.r * d.quotient t u v := by
  have h := d.sec.diff (d.left t u) (d.right t v) (algebraMap k R d.x₀) (algebraMap k R d.y₀)
  rw [d.base_eval, d.onCurve, map_zero, sub_zero] at h
  rw [h]
  unfold quotient left right
  ring

def quotientPoly : MvPolynomial (Fin 3) k := d.quotient (X 0) (X 1) (X 2)

theorem quotientPoly_eval (t u v : R) :
    aeval ![t,u,v] d.quotientPoly = d.quotient t u v := by
  let f : MvPolynomial (Fin 3) k →ₐ[k] R := aeval ![t,u,v]
  have he (p : Four k) :
      f (aeval ![d.left (X 0) (X 1), d.right (X 0) (X 2),
          algebraMap k (MvPolynomial (Fin 3) k) d.x₀,
          algebraMap k (MvPolynomial (Fin 3) k) d.y₀] p) =
      aeval ![d.left t u, d.right t v, algebraMap k R d.x₀, algebraMap k R d.y₀] p := by
    rw [comp_aeval_apply]
    congr 2
    funext i
    fin_cases i <;> simp [left, right, f]
  change f (d.quotient (X 0) (X 1) (X 2)) = _
  unfold quotient
  dsimp only
  rw [map_add, map_mul, map_mul, f.commutes, he, map_mul, map_mul, f.commutes, he]
  simp [f]

theorem left_zero (u : R) : d.left 0 u = algebraMap k R d.x₀ := by
  simp [left, zero_pow (show d.r ≠ 0 by have := d.ram; omega)]

theorem right_zero (v : R) : d.right 0 v = algebraMap k R d.y₀ := by
  simp [right, zero_pow (show d.r ≠ 0 by have := d.ram; omega)]

theorem quotient_zero (u v : R) :
    d.quotient 0 u v = algebraMap k R d.a₀ * (u-v) := by
  have hx := congrArg (algebraMap k R) (div_mul_cancel₀ d.a₀ d.smoothX)
  have hy := congrArg (algebraMap k R) (div_mul_cancel₀ (-d.a₀) d.smoothY)
  rw [map_mul] at hx
  rw [map_mul, map_neg] at hy
  simp only [quotient, left_zero, right_zero, d.sec.diagX, d.sec.diagY, d.base_eval, α, β]
  linear_combination u * hx + v * hy

/-- The function inverted in the chart where the fourth equation is redundant. -/
def secX (x z y : R) := aeval ![x,y,z,y] d.sec.dx

theorem secX_unit :
    IsUnit (d.secX (algebraMap k R d.x₀) (algebraMap k R d.x₀) (algebraMap k R d.y₀)) := by
  rw [secX, d.sec.diagX, d.base_eval]
  exact (isUnit_iff_ne_zero.mpr d.smoothX).map _

/-- Scheme-theoretic cancellation on the open set of the divided difference. -/
theorem redundant {t u v w x y W a : R}
    (hchart : aeval ![x,y] d.b = a * W ^ d.r)
    (hopen : IsUnit (d.secX x (d.left t u) y))
    (hy : y = d.right t v) (hW : W = t * w) (ha : a * w^d.r = d.quotient t u v) :
    x = d.left t u := by
  have he : aeval ![x,y] d.b = aeval ![d.left t u,y] d.b := by
    rw [hchart, hW, mul_pow, hy, d.factor, ← ha]
    ring
  have h := d.sec.diff x y (d.left t u) y
  rw [he, sub_self, sub_self, zero_mul, add_zero] at h
  apply sub_eq_zero.mp
  exact hopen.mul_right_cancel (by rw [zero_mul]; exact h.symm)

theorem special_iff (u v w : R) :
    algebraMap k R d.a₀ * w ^ d.r = d.quotient 0 u v ↔ w ^ d.r = u - v := by
  rw [d.quotient_zero]
  exact ((isUnit_iff_ne_zero.mpr d.unit).map (algebraMap k R)).mul_right_inj

/-- Over the punctured base the auxiliary coordinate w is determined uniquely. -/
theorem punctured_iff {K : Type} [Field K] [Algebra k K] {t u v w x y W a : K}
    (ht : t ≠ 0) (hchart : aeval ![x,y] d.b = a * W ^ d.r)
    (hopen : IsUnit (d.secX x (d.left t u) y)) :
    (y = d.right t v ∧ W = t * w ∧ a * w^d.r = d.quotient t u v) ↔
      (x = d.left t u ∧ y = d.right t v ∧ w = W / t) := by
  constructor
  · rintro ⟨hy,hW,ha⟩
    exact ⟨d.redundant hchart hopen hy hW ha, hy, (eq_div_iff ht).mpr ((mul_comm _ _).trans hW.symm)⟩
  · rintro ⟨hx,hy,hw⟩
    have hW : W = t * w := by rw [hw, mul_div_cancel₀ _ ht]
    refine ⟨hy, hW, mul_left_cancel₀ (pow_ne_zero d.r ht) ?_⟩
    rw [← d.factor, ← hx, ← hy, hchart, hW, mul_pow]
    ring

end Branch
end ES.Deform
