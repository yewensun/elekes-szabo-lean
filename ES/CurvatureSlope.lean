import ES.Mixed
import ES.CurvatureChart
import ES.CurvatureSeparate

/-!
# The cleared curvature identity on the implicit graph

Write A, B, C for the three partials. The tangent operators C∂x − A∂z
and C∂y − B∂z compute derivatives on z=g(x,y) after division by C.
In particular the vanishing numerator in ES.traceCurvature gives flatness.
-/

noncomputable section
open Filter Topology MvPolynomial
namespace ES.Curvature

def tangent (F : Poly) (i : Fin 3) (P : Poly) : Poly :=
  pderiv 2 F * pderiv i P - pderiv i F * pderiv 2 P

def H (F : Poly) : Poly :=
  tangent F 0 (pderiv 0 F) * pderiv 1 F - pderiv 0 F * tangent F 0 (pderiv 1 F)

def K (F : Poly) : Poly := pderiv 2 F * pderiv 0 F * pderiv 1 F

def regular (F : Poly) (a b c : ℂ) : Prop :=
  value (pderiv 0 F) a b c ≠ 0 ∧ value (pderiv 1 F) a b c ≠ 0 ∧
    value (pderiv 2 F) a b c ≠ 0

variable {F : Poly} {x y z : ℂ} {g : ℂ → ℂ → ℂ}

theorem regular.near {a b c : ℂ → ℂ → ℂ} (h : regular F (a x y) (b x y) (c x y))
    (ha : ContinuousAt (Function.uncurry a) (x,y))
    (hb : ContinuousAt (Function.uncurry b) (x,y))
    (hc : ContinuousAt (Function.uncurry c) (x,y)) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (x,y), regular F (a p.1 p.2) (b p.1 p.2) (c p.1 p.2) := by
  have hv (P : Poly) : ContinuousAt
      (fun p : ℂ × ℂ => value P (a p.1 p.2) (b p.1 p.2) (c p.1 p.2)) (x,y) :=
    (smooth (E := (ℂ × ℂ) × ℂ) P (a := fun p => p.1.1) (b := fun p => p.1.2)
      (c := Prod.snd) (by fun_prop) (by fun_prop) (by fun_prop)).continuous.continuousAt.comp
      (f := fun p : ℂ × ℂ => ((a p.1 p.2, b p.1 p.2), c p.1 p.2)) ((ha.prodMk hb).prodMk hc)
  exact ((hv _).eventually_ne h.1).and
    (((hv _).eventually_ne h.2.1).and ((hv _).eventually_ne h.2.2))

theorem chart_z (h : value F x y z = 0) (hr : regular F x y z) :
    ∃ g, Chart (value F) x y z g := by
  refine chart_of_nonzero (smooth F (by fun_prop) (by fun_prop) (by fun_prop)) h ?_ hr.2.2
  simpa using along F (hasDerivAt_const z x) (hasDerivAt_const z y) (hasDerivAt_id' z)

theorem chart_y (h : value F x y z = 0) (hr : regular F x y z) :
    ∃ g, Chart (fun a c b => value F a b c) x z y g := by
  refine chart_of_nonzero (smooth F (by fun_prop) (by fun_prop) (by fun_prop)) h ?_ hr.2.1
  simpa using along F (hasDerivAt_const y x) (hasDerivAt_id' y) (hasDerivAt_const y z)

/-- Implicit x derivative of a polynomial restricted to the chart. -/
theorem along_x {a b : ℂ} (P : Poly)
    (hd : DifferentiableAt ℂ (fun s => g s b) a)
    (he : ∀ᶠ s in 𝓝 a, value F s b (g s b) = 0)
    (hn : value (pderiv 2 F) a b (g a b) ≠ 0) :
    HasDerivAt (fun s => value P s b (g s b))
      (value (tangent F 0 P) a b (g a b) / value (pderiv 2 F) a b (g a b)) a := by
  have hv := (along F (hasDerivAt_id' a) (hasDerivAt_const a b) hd.hasDerivAt).unique
    ((hasDerivAt_const a (0 : ℂ)).congr_of_eventuallyEq he)
  refine (along P (hasDerivAt_id' a) (hasDerivAt_const a b) hd.hasDerivAt).congr_deriv ?_
  apply (eq_div_iff hn).mpr
  simp only [tangent, value, map_sub, map_mul] at *
  linear_combination eval ![a,b,g a b] (pderiv 2 P) * hv

/-- Implicit y derivative of a polynomial restricted to the chart. -/
theorem along_y {a b : ℂ} (P : Poly)
    (hd : DifferentiableAt ℂ (g a) b) (he : ∀ᶠ s in 𝓝 b, value F a s (g a s) = 0)
    (hn : value (pderiv 2 F) a b (g a b) ≠ 0) :
    HasDerivAt (fun s => value P a s (g a s))
      (value (tangent F 1 P) a b (g a b) / value (pderiv 2 F) a b (g a b)) b := by
  have hv := (along F (hasDerivAt_const b a) (hasDerivAt_id' b) hd.hasDerivAt).unique
    ((hasDerivAt_const b (0 : ℂ)).congr_of_eventuallyEq he)
  refine (along P (hasDerivAt_const b a) (hasDerivAt_id' b) hd.hasDerivAt).congr_deriv ?_
  apply (eq_div_iff hn).mpr
  simp only [tangent, value, map_sub, map_mul] at *
  linear_combination eval ![a,b,g a b] (pderiv 2 P) * hv

def slope (F : Poly) (g : ℂ → ℂ → ℂ) (a b : ℂ) :=
  value (pderiv 0 F) a b (g a b) / value (pderiv 1 F) a b (g a b)

def logSlope (F : Poly) (g : ℂ → ℂ → ℂ) (a b : ℂ) :=
  value (H F) a b (g a b) / value (K F) a b (g a b)

private theorem slope_eq {a b c u v : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (u / c * b - a * (v / c)) / b ^ 2 =
      ((u * b - a * v) / (c * a * b)) * (a / b) := by
  field_simp

private theorem logSlope_eq {u v c h k : ℂ} (h₀ : u * k - h * v = 0) :
    (u / c * k - h * (v / c)) / k ^ 2 = 0 := by
  rw [show u / c * k - h * (v / c) = (u * k - h * v) / c by ring, h₀, zero_div, zero_div]

theorem flat_of_trace (chart : Chart (value F) x y z g) (hr : regular F x y z)
    (hc : ∀ a b c, value F a b c = 0 → value (traceCurvature F) a b c = 0) :
    Flat (slope F g) (logSlope F g) x y := by
  rw [← chart.center] at hr
  have hn := regular.near (x := x) (y := y) (a := fun a _ => a) (b := fun _ b => b) (c := g)
    hr continuousAt_fst continuousAt_snd chart.regular.self_of_nhds.continuousAt
  filter_upwards [chart.left, chart.right, chart.graph, hn] with p h₁ h₂ hg h₃
  obtain ⟨ha, hb, hz⟩ := h₃
  have dx := fun P => along_x (F := F) (g := g) P h₁.1 h₁.2 hz
  have dy := fun P => along_y (F := F) (g := g) P h₂.1 h₂.2 hz
  refine ⟨div_ne_zero ha hb, ?_,
    ((dy (pderiv 0 F)).fun_div (dy (pderiv 1 F)) hb).differentiableAt, ?_⟩
  · refine ((dx (pderiv 0 F)).fun_div (dx (pderiv 1 F)) hb).congr_deriv ?_
    simp only [logSlope, slope, H, K, value, map_sub, map_mul]
    exact slope_eq ha hb hz
  · have hk : value (K F) p.1 p.2 (g p.1 p.2) ≠ 0 := by
      simp only [K, value, map_mul]
      exact mul_ne_zero (mul_ne_zero hz ha) hb
    refine ((dy (H F)).fun_div (dy (K F)) hk).congr_deriv ?_
    apply logSlope_eq
    have ht : value (tangent F 1 (H F) * K F - H F * tangent F 1 (K F))
        p.1 p.2 (g p.1 p.2) = 0 := hc _ _ _ hg
    simpa only [value, map_sub, map_mul] using ht

end ES.Curvature
