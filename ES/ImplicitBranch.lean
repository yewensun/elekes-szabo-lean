import ES.Deform
import ES.Implicit
import ES.TaylorPath
import ER.SeriesLift

/-!
# Lifting at the mixed branch by X-adic approximation (§6)

This argument only uses substitution along the two local parameters.
No presentation of an affine neighborhood of the normalization is needed.
-/

noncomputable section
namespace ES.Deform.Branch
open PowerSeries
open MvPolynomial (aeval)
open ER.SeriesLift (constantCoeff_aeval)

variable {k : Type} [Field k] (d : Branch k)

private theorem quotient_red {S : Type} [Field S] [Algebra k S] (u v : S) :
    constantCoeff (d.quotient X (C u) (C v)) = d.quotient 0 u v := by
  rw [← d.quotientPoly_eval, ← d.quotientPoly_eval (R := S),
    constantCoeff_aeval (x := ![0,u,v])]
  intro i
  fin_cases i <;> simp

private theorem secant_unit {S : Type} [Field S] [Algebra k S] (u : S)
    {x y : PowerSeries S} (hx : constantCoeff x = algebraMap k S d.x₀)
    (hy : constantCoeff y = algebraMap k S d.y₀) :
    IsUnit (d.secX x (d.left X (C u)) y) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [secX, constantCoeff_aeval (x := ![algebraMap k S d.x₀, algebraMap k S d.y₀,
    algebraMap k S d.x₀, algebraMap k S d.y₀])]
  · exact d.secX_unit
  · intro i
    have hr : d.r ≠ 0 := by have := d.ram; omega
    fin_cases i <;> simp [hx, hy, left, PowerSeries.algebraMap_apply, zero_pow hr]

variable {O : Type} [CommRing O] [Algebra ℂ O] [Algebra ℂ k]

/-- The root and the local functions are solved simultaneously, with
specified reductions. The formal series lie over S itself. -/
theorem taylorLift (D U : Derivation ℂ O O) (σ : O →ₐ[ℂ] k) {x y W a : O} {b : Plane ℂ}
    (hb : d.b = MvPolynomial.map (algebraMap ℂ k) b) (hx : d.x₀ = σ x)
    (hy : d.y₀ = σ y) (ha : d.a₀ = σ a) (hW : σ W = 0)
    (he : aeval ![x,y] b = a * W^d.r)
    (hDy : D y = 1) (hUy : U y = 0) (hDW : D W = 0) (hUW : U W = 1)
    (S : Type) [Field S] [Algebra k S] [Algebra ℂ S] [IsScalarTower ℂ k S]
    (u v z : S) (hz : z ^ d.r = u - v) (hn : z ≠ 0) :
    ∃ (f : O →ₐ[ℂ] PowerSeries S) (w : PowerSeries S),
      (∀ c, constantCoeff (f c) = algebraMap k S (σ c)) ∧
      f x = d.left X (C u) ∧ f y = d.right X (C v) ∧
      f W = X*w ∧ constantCoeff w = z := by
  let : CharZero S := Algebra.charZero_of_charZero ℂ S
  have hr : 0 < d.r := by have := d.ram; omega
  let t : PowerSeries S := algebraMap k (PowerSeries S) d.β * X^d.r * C v
  have ht : constantCoeff t = 0 := by simp [t, zero_pow hr.ne']
  let L := Taylor.path D U σ ht
  have hL := Taylor.path_const D U σ ht
  have hY (w) : L w y = d.right X (C v) := by
    rw [show L w y = _ from Taylor.path_y D U σ ht w hDy hUy, right, hy]
    simp only [t, PowerSeries.algebraMap_apply]
  have h₀ : constantCoeff (L (C z) a) = algebraMap k S d.a₀ := by rw [ha]; exact hL _ _
  have h₁ : constantCoeff (L (C z) a) ≠ 0 := by rw [h₀]; exact (map_ne_zero _).mpr d.unit
  have h₂ : constantCoeff (d.quotient X (C u) (C v)) = constantCoeff (L (C z) a) * z ^ d.r := by
    rw [d.quotient_red, h₀]
    exact ((d.special_iff u v z).mpr hz).symm
  obtain ⟨w,hw,hw'⟩ := implicit_series hr (fun f => L f a)
    (fun _ _ _ h => Taylor.path_dvd D U σ ht a h) (d.quotient X (C u) (C v)) z hn h₁ h₂
  have hW' : L w W = X*w := Taylor.path_W D U σ ht w hDW hUW hW
  refine ⟨L w,w,hL w,?_,hY w,hW',hw⟩
  have hm : aeval ![L w x,L w y] d.b = L w a * (L w W)^d.r := by
    rw [hb, MvPolynomial.aeval_map_algebraMap]
    have he' := congrArg (L w) he
    rw [MvPolynomial.comp_aeval_apply, map_mul, map_pow] at he'
    rw [← he']
    congr 2
    funext i
    fin_cases i <;> rfl
  have ho : IsUnit (d.secX (L w x) (d.left X (C u)) (L w y)) := by
    exact d.secant_unit u (by rw [hx]; exact hL _ _) (by rw [hy]; exact hL _ _)
  exact d.redundant hm ho (hY w) hW' hw'

end ES.Deform.Branch
