import ES.Statement

/-!
# Separating the slope of a flat web

If R is the slope, E = ∂x R / R and ∂y E = 0, then R(x,y)/R(x,y₀)
is independent of x. Integrating the two separate factors on disks provides
the first two local coordinate changes. The proof uses no branch of logarithm.
-/

noncomputable section
open Filter Topology Metric
namespace ES.Curvature

variable {x y : ℂ} {R E : ℂ → ℂ → ℂ}

theorem const_right {G : ℂ → ℂ → ℂ}
    (h : ∀ᶠ p : ℂ × ℂ in 𝓝 (x,y), HasDerivAt (G p.1) 0 p.2) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (x,y), G p.1 p.2 = G p.1 y := by
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp hV
  have hs : U ×ˢ ball y r ∈ 𝓝 (x,y) := mem_nhds_prod_iff.mpr
    ⟨U, hU, ball y r, ball_mem_nhds _ hr, Set.Subset.rfl⟩
  filter_upwards [hs] with p hp
  have hd (b) (hb : b ∈ ball y r) : HasDerivAt (G p.1) 0 b :=
    hUV (show (p.1,b) ∈ U ×ˢ V from ⟨hp.1,hrV hb⟩)
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball y r).isPreconnected
    (fun b hb => (hd b hb).differentiableAt.differentiableWithinAt)
    (fun b hb => (hd b hb).deriv) hp.2 (mem_ball_self hr)

theorem const_left {G : ℂ → ℂ → ℂ}
    (h : ∀ᶠ p : ℂ × ℂ in 𝓝 (x,y), HasDerivAt (fun a => G a p.2) 0 p.1) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (x,y), G p.1 p.2 = G x p.2 := by
  have hv := const_right (x := y) (y := x) (G := fun b a => G a b)
    ((show ContinuousAt Prod.swap (y,x) by fun_prop).tendsto.eventually h)
  exact (show ContinuousAt Prod.swap (x,y) by fun_prop).tendsto.eventually hv

def Flat (R E : ℂ → ℂ → ℂ) (x y : ℂ) : Prop :=
  ∀ᶠ p : ℂ × ℂ in 𝓝 (x,y), R p.1 p.2 ≠ 0 ∧
    HasDerivAt (fun a => R a p.2) (E p.1 p.2 * R p.1 p.2) p.1 ∧
    DifferentiableAt ℂ (R p.1) p.2 ∧ HasDerivAt (E p.1) 0 p.2

theorem Flat.ratio (h : Flat R E x y) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (x,y), R p.1 y = (R x y / R x p.2) * R p.1 p.2 := by
  have hE := const_right (G := E) (x := x) (y := y) (h.mono fun _ hp => hp.2.2.2)
  have hY := (show ContinuousAt (fun p : ℂ × ℂ => (p.1,y)) (x,y) by fun_prop).tendsto.eventually h
  have ht : ∀ᶠ p : ℂ × ℂ in 𝓝 (x,y), R p.1 y / R p.1 p.2 = R x y / R x p.2 := by
    apply const_left (G := fun a b => R a y / R a b)
    filter_upwards [h, hY, hE] with p hp hq he
    apply (hq.2.1.fun_div hp.2.1 hp.1).congr_deriv
    rw [he]
    ring
  filter_upwards [ht, h] with p he hp
  exact (div_eq_iff hp.1).mp he

private theorem primitive {A : ℂ → ℂ} (h : ∀ᶠ a in 𝓝 x, DifferentiableAt ℂ A a) :
    ∃ φ, ∀ᶠ a in 𝓝 x, HasDerivAt φ (A a) a := by
  obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp h
  have hd : DifferentiableOn ℂ A (ball x r) :=
    fun a ha => (show DifferentiableAt ℂ A a from hU ha).differentiableWithinAt
  obtain ⟨φ,hφ⟩ := hd.isExactOn_ball
  exact ⟨φ, (eventually_mem_set.mpr (ball_mem_nhds x hr)).mono hφ⟩

/-- The first two coordinate maps are locally biholomorphic and their
derivatives have the prescribed quotient R. -/
structure Separated (R : ℂ → ℂ → ℂ) (x y : ℂ) (φ ψ : ℂ → ℂ) : Prop where
  fst_ne : deriv φ x ≠ 0
  snd_ne : deriv ψ y ≠ 0
  fst : ∀ᶠ a in 𝓝 x, DifferentiableAt ℂ φ a
  snd : ∀ᶠ b in 𝓝 y, DifferentiableAt ℂ ψ b
  slope : ∀ᶠ p : ℂ × ℂ in 𝓝 (x,y), deriv φ p.1 = deriv ψ p.2 * R p.1 p.2

theorem Flat.separate (h : Flat R E x y) : ∃ φ ψ, Separated R x y φ ψ := by
  have hY := (continuousAt_id (x := x)).prodMk (continuousAt_const (y := y))
  have hX := (continuousAt_const (x := y) (y := x)).prodMk continuousAt_id
  obtain ⟨φ,hφ⟩ := primitive (A := fun a => R a y) (x := x)
    ((hY.tendsto.eventually h).mono fun _ hp => hp.2.1.differentiableAt)
  obtain ⟨ψ,hψ⟩ := primitive (A := fun b => R x y / R x b) (x := y)
    ((hX.tendsto.eventually h).mono fun _ hp => (hasDerivAt_const _ (R x y)).differentiableAt.div hp.2.2.1 hp.1)
  refine ⟨φ,ψ,?_,?_,hφ.mono fun _ hd => hd.differentiableAt,
    hψ.mono fun _ hd => hd.differentiableAt,?_⟩
  · rw [hφ.self_of_nhds.deriv]
    exact h.self_of_nhds.1
  · rw [hψ.self_of_nhds.deriv]
    exact div_ne_zero h.self_of_nhds.1 h.self_of_nhds.1
  · filter_upwards [h.ratio, continuousAt_fst.tendsto.eventually hφ,
      continuousAt_snd.tendsto.eventually hψ] with p he h₁ h₂
    rw [h₁.deriv, h₂.deriv]
    exact he

end ES.Curvature
