import ES.Curvature
import ES.RegularPoint

/-!
# A polynomial test for group type (§8)

Differentiating a local additive chart twice along x shows that the
logarithmic x derivative of the slope is independent of y. Therefore the
cleared curvature expression vanishes on a principal open. Irreducibility
and the Nullstellensatz give a single divisibility test.
-/

noncomputable section
open Filter Topology MvPolynomial

namespace ES.Curvature
variable {F : Poly} {φ ψ χ : ℂ → ℂ} {x y z : ℂ} {g : ℂ → ℂ → ℂ}

private theorem slope_of_additive
    (hd : DifferentiableAt ℂ (fun t => g t y) x) (he : DifferentiableAt ℂ (g x) y)
    (hF : ∀ᶠ p : ℂ × ℂ in 𝓝 (x,y), value F p.1 p.2 (g p.1 p.2) = 0)
    (hr : regular F x y (g x y))
    (hφ : DifferentiableAt ℂ φ x) (hψ : DifferentiableAt ℂ ψ y)
    (hχ : DifferentiableAt ℂ χ (g x y))
    (ha : ∀ᶠ p : ℂ × ℂ in 𝓝 (x,y), φ p.1 + ψ p.2 + χ (g p.1 p.2) = 0) :
    deriv φ x = deriv ψ y * slope F g x y := by
  have tx : Tendsto (fun a => (a,y)) (𝓝 x) (𝓝 (x,y)) :=
    (by fun_prop : ContinuousAt (fun a => (a,y)) x).tendsto
  have ty : Tendsto (fun b => (x,b)) (𝓝 y) (𝓝 (x,y)) :=
    (by fun_prop : ContinuousAt (fun b => (x,b)) y).tendsto
  have ex := (along F (hasDerivAt_id' x) (hasDerivAt_const x y) hd.hasDerivAt).unique
    ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq (tx.eventually hF))
  have ey := (along F (hasDerivAt_const y x) (hasDerivAt_id' y) he.hasDerivAt).unique
    ((hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq (ty.eventually hF))
  have ax := ((hφ.hasDerivAt.add_const (ψ y)).fun_add
    (hχ.hasDerivAt.comp x hd.hasDerivAt)).unique
    ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq (tx.eventually ha))
  have ay := ((hψ.hasDerivAt.const_add (φ x)).fun_add
    (hχ.hasDerivAt.comp y he.hasDerivAt)).unique
    ((hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq (ty.eventually ha))
  rw [slope, ← mul_div_assoc, eq_div_iff hr.2.1]
  linear_combination value (pderiv 1 F) x y (g x y) * ax - value (pderiv 0 F) x y (g x y) * ay +
    (deriv χ (g x y) * deriv (g x) y) * ex -
    (deriv χ (g x y) * deriv (fun t => g t y) x) * ey

private theorem logSlope_constant (hg : Chart (value F) x y z g)
    (hr : regular F x y z) (hn : deriv φ x ≠ 0)
    (hs : ∀ᶠ p : ℂ × ℂ in 𝓝 (x,y), deriv φ p.1 = deriv ψ p.2 * slope F g p.1 p.2) :
    HasDerivAt (logSlope F g x) 0 y := by
  have hreg : ∀ᶠ b in 𝓝 y, regular F x b (g x b) := by
    rw [← hg.center] at hr
    have he := regular.near (x := x) (y := y) (a := fun a _ => a) (b := fun _ b => b) (c := g)
      hr continuousAt_fst continuousAt_snd hg.regular.self_of_nhds.continuousAt
    exact (show ContinuousAt (fun b => (x,b)) y by fun_prop).tendsto.eventually he
  have ty : Tendsto (fun b => (x,b)) (𝓝 y) (𝓝 (x,y)) :=
    (by fun_prop : ContinuousAt (fun b => (x,b)) y).tendsto
  have hconst : ∀ᶠ b in 𝓝 y, HasDerivAt (deriv φ) (logSlope F g x b * deriv φ x) x := by
    filter_upwards [hreg, ty.eventually hg.left, ty.eventually (eventually_eventually_nhds.mpr hs)]
      with b hb hl h
    have he : ∀ᶠ a in 𝓝 x, deriv φ a = deriv ψ b * slope F g a b :=
      (show ContinuousAt (fun a => (a,b)) x by fun_prop).tendsto.eventually h
    have dx := fun P => along_x (F := F) (g := g) (a := x) (b := b) P hl.1 hl.2 hb.2.2
    have hd : HasDerivAt (fun a => slope F g a b) (logSlope F g x b * slope F g x b) x := by
      refine ((dx (pderiv 0 F)).fun_div (dx (pderiv 1 F)) hb.2.1).congr_deriv ?_
      obtain ⟨ha, hb, hz⟩ := hb
      simp only [logSlope, slope, H, K, value, map_sub, map_mul] at *
      field_simp
    exact ((hd.const_mul (deriv ψ b)).congr_deriv (by rw [he.self_of_nhds]; ring)).congr_of_eventuallyEq he
  apply (hasDerivAt_const y (logSlope F g x y)).congr_of_eventuallyEq
  exact hconst.mono fun _ hb => mul_right_cancel₀ hn (hb.unique hconst.self_of_nhds)

private theorem trace_of_logSlope (hg : Chart (value F) x y z g)
    (hr : regular F x y z) (hd : HasDerivAt (logSlope F g x) 0 y) :
    value (traceCurvature F) x y z = 0 := by
  rw [← hg.center] at hr ⊢
  obtain ⟨ha,hb,hz⟩ := hr
  obtain ⟨h₁,h₂⟩ := hg.right.self_of_nhds
  have hk : value (K F) x y (g x y) ≠ 0 := by
    simp only [K, value, map_mul]
    exact mul_ne_zero (mul_ne_zero hz ha) hb
  have dy := fun P => along_y (F := F) (g := g) (a := x) (b := y) P h₁ h₂ hz
  have e := ((dy (H F)).fun_div (dy (K F)) hk).unique hd
  field_simp at e
  change value (tangent F 1 (H F) * K F - H F * tangent F 1 (K F)) x y (g x y) = 0
  simp only [value, map_sub, map_mul] at e ⊢
  linear_combination e

/-- At a coordinate-regular point, the analytic group alternative forces the
cleared curvature numerator to vanish. -/
theorem trace_of_local (h : value F x y z = 0) (hr : regular F x y z)
    (ha : LocalAdd F x y z) : value (traceCurvature F) x y z = 0 := by
  obtain ⟨g,hg⟩ := chart_z h hr
  obtain ⟨φ,ψ,χ,hn,_,_,U,hU,V,hV,W,hW,dφ,dψ,dχ,he⟩ := ha
  apply trace_of_logSlope hg hr
  apply logSlope_constant (ψ := ψ) hg hr hn
  have ha' : ∀ᶠ p : ℂ × ℂ in 𝓝 (x,y), φ p.1 + ψ p.2 + χ (g p.1 p.2) = 0 := by
    filter_upwards [continuousAt_fst.tendsto.eventually hU, continuousAt_snd.tendsto.eventually hV,
      hg.tendsto.eventually hW, hg.graph] with p hu hv hw hF
    exact (he _ hu _ hv _ hw).mp hF
  rw [← hg.center] at hr
  have hn' := regular.near (x := x) (y := y) (a := fun a _ => a) (b := fun _ b => b) (c := g)
    hr continuousAt_fst continuousAt_snd hg.regular.self_of_nhds.continuousAt
  have hu : ∀ᶠ a in 𝓝 x, U ∈ 𝓝 a := eventually_eventually_nhds.mpr hU
  have hv : ∀ᶠ b in 𝓝 y, V ∈ 𝓝 b := eventually_eventually_nhds.mpr hV
  have hw : ∀ᶠ c in 𝓝 z, W ∈ 𝓝 c := eventually_eventually_nhds.mpr hW
  filter_upwards [continuousAt_fst.tendsto.eventually hu, continuousAt_snd.tendsto.eventually hv,
    hg.tendsto.eventually hw, hg.left, hg.right, hn', eventually_eventually_nhds.mpr hg.graph,
    eventually_eventually_nhds.mpr ha'] with p hu' hv' hw' hl hr' hp hf he'
  exact slope_of_additive (χ := χ) hl.1 hr'.1 hf hp
    (dφ.differentiableAt hu') (dψ.differentiableAt hv') (dχ.differentiableAt hw') he'

end ES.Curvature

namespace ES

theorem groupType_iff_dvd_traceCurvature {F : Poly}
    (hi : Irreducible F) (ha : AllVariables F) :
    GroupType F ↔ F ∣ traceCurvature F := by
  constructor
  · rintro ⟨Q,⟨a,b,c,h,hQ⟩,hg⟩
    by_contra hn
    have hq : ¬F ∣ Q := by
      rintro ⟨R,rfl⟩
      apply hQ
      simp only [value, map_mul] at h ⊢
      rw [h, zero_mul]
    have hp : ¬F ∣ Q * pderiv 0 F * pderiv 1 F * pderiv 2 F * traceCurvature F := by
      intro hd
      have h₃ := (hi.prime.dvd_or_dvd hd).resolve_right hn
      have h₂ := (hi.prime.dvd_or_dvd h₃).resolve_right (not_dvd_pderiv hi ha 2)
      have h₁ := (hi.prime.dvd_or_dvd h₂).resolve_right (not_dvd_pderiv hi ha 1)
      exact hq ((hi.prime.dvd_or_dvd h₁).resolve_right (not_dvd_pderiv hi ha 0))
    obtain ⟨x,y,z,hf,he⟩ := point_avoiding hi hp
    simp only [value, map_mul, mul_ne_zero_iff] at he
    obtain ⟨⟨⟨⟨heQ,h₀⟩,h₁⟩,h₂⟩,ht⟩ := he
    exact ht (Curvature.trace_of_local hf ⟨h₀,h₁,h₂⟩ (hg x y z hf heQ))
  · rintro ⟨P,hP⟩
    refine groupType_of_curvature ?_ (regular_point hi ha)
    intro x y z h
    simp only [value, hP, map_mul] at h ⊢
    rw [h, zero_mul]

end ES
