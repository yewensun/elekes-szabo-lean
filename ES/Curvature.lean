import ES.CurvatureSlope

/-!
# From zero curvature to the local additive alternative (§4)

On the second chart y=k(x,z), the first two primitives have sum constant
as x varies with z fixed. Its negative defines the last coordinate map.
The nonzero derivative of the second coordinate change lets us recover
the full local equivalence of equations.
-/

noncomputable section
open Filter Topology MvPolynomial

namespace ES.Curvature

variable {F : Poly} {φ ψ χ : ℂ → ℂ} {x y z : ℂ} {g k : ℂ → ℂ → ℂ}

private theorem injective_near {f : ℂ → ℂ} {a : ℂ}
    (hd : ∀ᶠ b in 𝓝 a, DifferentiableAt ℂ f b) (hn : deriv f a ≠ 0) :
    ∃ U ∈ 𝓝 a, Set.InjOn f U := by
  let U := {b | DifferentiableAt ℂ f b}
  have hu : DifferentiableOn ℂ f U := fun _ hb =>
    (show DifferentiableAt ℂ f _ from hb).differentiableWithinAt
  have hl := (hu.analyticAt (z := a) hd).hasStrictDerivAt.eventually_left_inverse hn
  exact ⟨_, hl, fun _ h₁ _ h₂ he => Eq.trans (Eq.symm h₁) ((congrArg _ he).trans h₂)⟩

private theorem differentiableOn_near {f : ℂ → ℂ} {a : ℂ} {U : Set ℂ}
    (hd : ∀ᶠ b in 𝓝 a, DifferentiableAt ℂ f b) (hU : U ∈ 𝓝 a) :
    ∃ A ∈ 𝓝 a, A ⊆ U ∧ DifferentiableOn ℂ f A := by
  let A := {b | DifferentiableAt ℂ f b}
  exact ⟨U ∩ A, inter_mem hU hd, Set.inter_subset_left,
    fun b hb => (show DifferentiableAt ℂ f b from hb.2).differentiableWithinAt⟩

private theorem box {P : ℂ → ℂ → ℂ → Prop}
    (h : ∀ᶠ p : (ℂ × ℂ) × ℂ in 𝓝 ((x,z),y), P p.1.1 p.2 p.1.2) :
    ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∃ W ∈ 𝓝 z, ∀ a ∈ U, ∀ b ∈ V, ∀ c ∈ W, P a b c := by
  obtain ⟨A,hA,V,hV,hAV⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨U,hU,W,hW,hUW⟩ := mem_nhds_prod_iff.mp hA
  refine ⟨U,hU,V,hV,W,hW,?_⟩
  intro a ha b hb c hc
  have h1 : (a,c) ∈ A := hUW (show (a,c) ∈ U ×ˢ W from ⟨ha, hc⟩)
  exact hAV (show ((a,c),b) ∈ A ×ˢ V from ⟨h1, hb⟩)

private theorem mk_localAdd
    (hφ : ∀ᶠ t in 𝓝 x, DifferentiableAt ℂ φ t) (nφ : deriv φ x ≠ 0)
    (hψ : ∀ᶠ t in 𝓝 y, DifferentiableAt ℂ ψ t) (nψ : deriv ψ y ≠ 0)
    (hχ : ∀ᶠ t in 𝓝 z, DifferentiableAt ℂ χ t) (nχ : deriv χ z ≠ 0)
    (h : ∀ᶠ p : (ℂ × ℂ) × ℂ in 𝓝 ((x,z),y),
      value F p.1.1 p.2 p.1.2 = 0 ↔ φ p.1.1 + ψ p.2 + χ p.1.2 = 0) :
    LocalAdd F x y z := by
  obtain ⟨U,hU,V,hV,W,hW,eq⟩ := box
    (P := fun a b c => value F a b c = 0 ↔ φ a + ψ b + χ c = 0) h
  obtain ⟨U',hU',su,dφ⟩ := differentiableOn_near hφ hU
  obtain ⟨V',hV',sv,dψ⟩ := differentiableOn_near hψ hV
  obtain ⟨W',hW',sw,dχ⟩ := differentiableOn_near hχ hW
  refine ⟨φ, ψ, χ, nφ, nψ, nχ, U', hU', V', hV', W', hW', dφ, dψ, dχ, ?_⟩
  intro a ha b hb c hc
  exact eq a (su ha) b (sv hb) c (sw hc)

private theorem graph_derivative {a b c : ℂ}
    (hφ : DifferentiableAt ℂ φ a) (hψ : DifferentiableAt ℂ ψ b)
    (hk : DifferentiableAt ℂ (fun u => k u c) a)
    (he : ∀ᶠ u in 𝓝 a, value F u (k u c) c = 0) (hkc : k a c = b)
    (hn : value (pderiv 1 F) a b c ≠ 0)
    (hR : deriv φ a = deriv ψ b * (value (pderiv 0 F) a b c / value (pderiv 1 F) a b c)) :
    HasDerivAt (fun u => φ u + ψ (k u c)) 0 a := by
  subst b
  have hf := (along F (hasDerivAt_id' a) hk.hasDerivAt (hasDerivAt_const a c)).unique
    ((hasDerivAt_const a (0 : ℂ)).congr_of_eventuallyEq he)
  refine (hφ.hasDerivAt.fun_add (hψ.hasDerivAt.comp a hk.hasDerivAt)).congr_deriv ?_
  rw [hR]
  field_simp
  linear_combination deriv ψ (k a c) * hf

private theorem sum_fixed
    (hz : Chart (value F) x y z g)
    (hy : Chart (fun a c b => value F a b c) x z y k)
    (hr : regular F x y z) (hs : Separated (slope F g) x y φ ψ) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (x,z), φ p.1 + ψ (k p.1 p.2) = φ x + ψ (k x p.2) := by
  have hn : ∀ᶠ p : ℂ × ℂ in 𝓝 (x,z), regular F p.1 (k p.1 p.2) p.2 := by
    rw [← hy.center] at hr
    exact regular.near (x := x) (y := z) (a := fun a _ => a) (b := k) (c := fun _ c => c)
      hr continuousAt_fst hy.regular.self_of_nhds.continuousAt continuousAt_snd
  have ht : Tendsto (fun p : ℂ × ℂ => (p.1, k p.1 p.2)) (𝓝 (x,z)) (𝓝 (x,y)) :=
    continuousAt_fst.tendsto.prodMk_nhds hy.tendsto
  have hv : Tendsto (fun p : ℂ × ℂ => ((p.1, k p.1 p.2),p.2)) (𝓝 (x,z)) (𝓝 ((x,y),z)) :=
    ht.prodMk_nhds continuousAt_snd.tendsto
  apply const_left (G := fun a c => φ a + ψ (k a c))
  filter_upwards [hn, hy.left, hy.graph, ht.eventually hs.slope, hv.eventually hz.eq_iff,
    continuousAt_fst.tendsto.eventually hs.fst, hy.tendsto.eventually hs.snd]
    with p hn' hl hg hs' he hφ hψ
  refine graph_derivative (k := k) hφ hψ hl.1 hl.2 rfl hn'.2.1 ?_
  have he' : g p.1 (k p.1 p.2) = p.2 := he.mp hg
  simpa only [slope, he', Function.uncurry] using hs'

private theorem third_nonzero
    (hy : Chart (fun a c b => value F a b c) x z y k)
    (hr : regular F x y z) (hψ : DifferentiableAt ℂ ψ y) (nψ : deriv ψ y ≠ 0) :
    deriv (fun c => -(φ x + ψ (k x c))) z ≠ 0 := by
  have hd : DifferentiableAt ℂ (k x) z := hy.right.self_of_nhds.1
  have he : ∀ᶠ c in 𝓝 z, value F x (k x c) c = 0 := hy.right.self_of_nhds.2
  have hf := (along F (hasDerivAt_const z x) hd.hasDerivAt (hasDerivAt_id' z)).unique
    ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq he)
  have hn : deriv (k x) z ≠ 0 := by
    intro h
    apply hr.2.2
    simpa [hy.center, h] using hf
  rw [← hy.center] at hψ nψ
  have hd' := ((hψ.hasDerivAt.comp z hd.hasDerivAt).const_add (φ x)).neg
  exact hd'.deriv.symm ▸ neg_ne_zero.mpr (mul_ne_zero nψ hn)

theorem of_separated
    (hz : Chart (value F) x y z g)
    (hy : Chart (fun a c b => value F a b c) x z y k)
    (hr : regular F x y z) (hs : Separated (slope F g) x y φ ψ) :
    LocalAdd F x y z := by
  let χ := fun c => -(φ x + ψ (k x c))
  have hχ : ∀ᶠ c in 𝓝 z, DifferentiableAt ℂ χ c := by
    have ht : Tendsto (fun c => (x,c)) (𝓝 z) (𝓝 (x,z)) := (by fun_prop : ContinuousAt
      (fun c => (x,c)) z).tendsto
    filter_upwards [ht.eventually hy.right, (hy.tendsto.comp ht).eventually hs.snd]
      with c hc hψ
    exact ((hψ.comp (g := ψ) c hc.1).const_add (φ x)).neg
  have nχ : deriv χ z ≠ 0 := third_nonzero hy hr hs.snd.self_of_nhds hs.snd_ne
  refine mk_localAdd hs.fst hs.fst_ne hs.snd hs.snd_ne hχ nχ ?_
  obtain ⟨U, hU, hinj⟩ := injective_near hs.snd hs.snd_ne
  have ht : Tendsto (Prod.fst : (ℂ × ℂ) × ℂ → ℂ × ℂ) (𝓝 ((x,z),y)) (𝓝 (x,z)) :=
    continuousAt_fst.tendsto
  filter_upwards [hy.eq_iff, ht.eventually (sum_fixed hz hy hr hs),
    (hy.tendsto.comp ht).eventually hU, continuousAt_snd.tendsto.eventually hU]
    with p he hv hu hw
  change value F p.1.1 p.2 p.1.2 = 0 ↔
    φ p.1.1 + ψ p.2 + -(φ x + ψ (k x p.1.2)) = 0
  rw [he, ← sub_eq_add_neg, sub_eq_zero, ← hv, add_right_inj]
  exact ⟨fun e => congrArg ψ e.symm, fun e => hinj hu hw e.symm⟩

theorem local_of_trace (h : value F x y z = 0) (hr : regular F x y z)
    (hc : ∀ a b c, value F a b c = 0 → value (traceCurvature F) a b c = 0) :
    LocalAdd F x y z := by
  obtain ⟨g,hg⟩ := chart_z h hr
  obtain ⟨k,hk⟩ := chart_y h hr
  obtain ⟨φ,ψ,hs⟩ := (flat_of_trace hg hr hc).separate
  exact of_separated hg hk hr hs

end ES.Curvature

namespace ES

/-- The rational curvature test implies the analytic definition of group type.
The exceptional polynomial is exactly the product of the three partials. -/
theorem groupType_of_curvature {F : Poly}
    (hc : ∀ x y z, value F x y z = 0 → value (traceCurvature F) x y z = 0)
    (hr : ∃ x y z, value F x y z = 0 ∧
      value (pderiv 0 F * pderiv 1 F * pderiv 2 F) x y z ≠ 0) : GroupType F := by
  refine ⟨_, hr, fun x y z h hn => Curvature.local_of_trace h ?_ hc⟩
  simpa [Curvature.regular, value, mul_ne_zero_iff, and_assoc] using hn

end ES
