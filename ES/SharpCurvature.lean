import ES.SharpPolynomial

/-! The explicit mixed logarithmic derivative in the lower-bound example.
Taking the logarithmic derivative as the quotient f'/f keeps the formula
valid across any branch cut. -/

noncomputable section
open Filter Topology
namespace ES.Sharp

def graphSlope (x y : ℂ) :=
  deriv (fun a => f a y) x / deriv (f x) y

theorem graphSlope_eq (x y : ℂ) :
    graphSlope x y = (1 + 2 * (x-y)) / (-2 * (x-y)) := by
  have dx : HasDerivAt (fun a => f a y) (1 + 2 * (x - y)) x := by
    simpa [f] using
      (hasDerivAt_id' x).fun_add (((hasDerivAt_id' x).sub_const y).fun_pow 2)
  have dy : HasDerivAt (fun b => f x b) (-2 * (x - y)) y := by
    simpa [f] using (((hasDerivAt_id' y).const_sub x).fun_pow 2).const_add x
  exact congrArg₂ (· / ·) dx.deriv dy.deriv

theorem graphSlope_logDeriv {x y : ℂ} (h : x-y ≠ 0) (h' : 1 + 2 * (x-y) ≠ 0) :
    deriv (fun a => graphSlope a y) x / graphSlope x y =
      2 / (1 + 2 * (x-y)) - 1 / (x-y) := by
  have hd : HasDerivAt (fun a => 1 + 2 * (a-y)) 2 x := by
    simpa using (((hasDerivAt_id' x).sub_const y).const_mul 2).const_add 1
  have he : HasDerivAt (fun a => -2 * (a-y)) (-2) x := by
    simpa using ((hasDerivAt_id' x).sub_const y).const_mul (-2)
  simp_rw [graphSlope_eq]
  rw [(hd.fun_div he (mul_ne_zero (by norm_num) h)).deriv]
  field_simp
  ring

theorem graphSlope_curvature {x y : ℂ} (h : x-y ≠ 0) (h' : 1 + 2 * (x-y) ≠ 0) :
    deriv (fun b => deriv (fun a => graphSlope a b) x / graphSlope x b) y =
      4 / (1 + 2 * (x-y)) ^ 2 - 1 / (x-y) ^ 2 := by
  have hd : HasDerivAt (fun b => 1 + 2 * (x-b)) (-2) y := by
    simpa using (((hasDerivAt_id' y).const_sub x).const_mul 2).const_add 1
  have he := (hasDerivAt_id' y).const_sub x
  have hh := ((hasDerivAt_const y (2 : ℂ)).fun_div hd h').sub
      ((hasDerivAt_const y (1 : ℂ)).fun_div he h)
  apply HasDerivAt.deriv
  refine (hh.congr_deriv ?_).congr_of_eventuallyEq ?_
  · ring
  · filter_upwards [hd.continuousAt.eventually_ne h', he.continuousAt.eventually_ne h]
      with b hb hb'
    exact graphSlope_logDeriv hb' hb

theorem graphSlope_curvature_nonzero :
    deriv (fun b => deriv (fun a => graphSlope a b) 1 / graphSlope 1 b) 0 ≠ 0 := by
  rw [graphSlope_curvature (by norm_num) (by norm_num)]
  norm_num

end ES.Sharp
