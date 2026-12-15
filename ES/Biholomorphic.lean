import ES.Statement

/-!
# The analytic formulation of group type (§1)

We spell out both open coordinate neighborhoods and the holomorphic inverses.
The inverse function theorem justifies shrinking neighborhoods when the given
functions have nonzero derivatives at the center. We also allow an arbitrary
family of equations defining the proper exceptional subset of the surface.
-/

open Filter Topology
namespace ES

/-- A holomorphic isomorphism from U onto its open image. The values of
both maps outside their specified domains are irrelevant. -/
def BiholomorphicOn (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  IsOpen U ∧ IsOpen (f '' U) ∧ DifferentiableOn ℂ f U ∧
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (f '' U) ∧ Set.MapsTo g (f '' U) U ∧
      Set.LeftInvOn g f U ∧ Set.RightInvOn g f (f '' U)

/-- The literal local additive representation by three biholomorphic maps. -/
def LocalBiholomorphicAdd (F : Poly) (x y z : ℂ) : Prop :=
  ∃ (φ ψ χ : ℂ → ℂ) (U V W : Set ℂ), x ∈ U ∧ y ∈ V ∧ z ∈ W ∧
    BiholomorphicOn φ U ∧ BiholomorphicOn ψ V ∧ BiholomorphicOn χ W ∧
    ∀ a ∈ U, ∀ b ∈ V, ∀ c ∈ W, (value F a b c = 0 ↔ φ a + ψ b + χ c = 0)

/-- A proper algebraic subset of the surface is cut out on the surface
by a family S of polynomials. The first conjunct witnesses properness. -/
def BiholomorphicGroupType (F : Poly) : Prop :=
  ∃ S : Set Poly,
    (∃ x y z, value F x y z = 0 ∧ ¬(∀ P ∈ S, value P x y z = 0)) ∧
    ∀ x y z, value F x y z = 0 → ¬(∀ P ∈ S, value P x y z = 0) →
      LocalBiholomorphicAdd F x y z

variable {f : ℂ → ℂ} {U : Set ℂ} {x y z : ℂ}

theorem BiholomorphicOn.deriv_ne_zero (hf : BiholomorphicOn f U) (hx : x ∈ U) :
    deriv f x ≠ 0 := by
  obtain ⟨hu,hv,df,g,dg,_,hl,_⟩ := hf
  have hf' := (df.differentiableAt (hu.mem_nhds hx)).hasDerivAt
  have hg' := (dg.differentiableAt (hv.mem_nhds (Set.mem_image_of_mem f hx))).hasDerivAt
  have h : HasDerivAt (g ∘ f) 1 x := by
    apply (hasDerivAt_id' x).congr_of_eventuallyEq
    exact (eventually_mem_set.mpr (hu.mem_nhds hx)).mono fun _ ha => hl ha
  have e := (hg'.comp x hf').unique h
  exact right_ne_zero_of_mul (e.trans_ne one_ne_zero)

theorem exists_biholomorphicOn (hU : U ∈ 𝓝 x) (hd : DifferentiableOn ℂ f U)
    (hn : deriv f x ≠ 0) : ∃ V ⊆ U, x ∈ V ∧ BiholomorphicOn f V := by
  have ha := hd.analyticAt hU
  let g := ha.hasStrictDerivAt.localInverse f (deriv f x) x hn
  have hl : ∀ᶠ a in 𝓝 x, g (f a) = a := ha.hasStrictDerivAt.eventually_left_inverse hn
  have hr : ∀ᶠ b in 𝓝 (f x), f (g b) = b := ha.hasStrictDerivAt.eventually_right_inverse hn
  have hg : AnalyticAt ℂ g (f x) := ha.analyticAt_localInverse hn
  obtain ⟨A,hA,hAo,hx⟩ := mem_nhds_iff.mp (inter_mem hU hl)
  have hsub : A ⊆ U := hA.trans Set.inter_subset_left
  have h₀ : ∀ᶠ b in 𝓝 (f x), g b ∈ A := hg.continuousAt.tendsto.eventually
    (eventually_mem_set.mpr (hAo.mem_nhds (by rw [hl.self_of_nhds]; exact hx)))
  obtain ⟨B,hB,hBo,hfx⟩ := mem_nhds_iff.mp (h₀.and (hr.and hg.eventually_analyticAt))
  let V := A ∩ f ⁻¹' B
  have hVA : V ⊆ A := Set.inter_subset_left
  have hVU : V ⊆ U := hVA.trans hsub
  have hinv (b) (hb : b ∈ B) : g b ∈ V := by
    have hr' : f (g b) = b := (hB hb).2.1
    exact ⟨(hB hb).1, show f (g b) ∈ B from hr'.symm ▸ hb⟩
  have him : f '' V = B := by
    ext b
    constructor
    · rintro ⟨a,ha',rfl⟩
      exact ha'.2
    · intro hb
      exact ⟨g b,hinv b hb,(hB hb).2.1⟩
  refine ⟨V,hVU,⟨hx,hfx⟩,(hd.mono hsub).continuousOn.isOpen_inter_preimage hAo hBo,
    him.symm ▸ hBo,hd.mono hVU,g,?_⟩
  rw [him]
  exact ⟨fun b hb => (show AnalyticAt ℂ g b from (hB hb).2.2).differentiableAt.differentiableWithinAt,
    fun b hb => hinv b hb, fun _ ha' => (hA (hVA ha')).2, fun _ hb => (hB hb).2.1⟩

theorem localAdd_iff_biholomorphic {F : Poly} :
    LocalAdd F x y z ↔ LocalBiholomorphicAdd F x y z := by
  constructor
  · rintro ⟨φ,ψ,χ,nφ,nψ,nχ,U,hU,V,hV,W,hW,dφ,dψ,dχ,h⟩
    obtain ⟨A,ha,hx,fA⟩ := exists_biholomorphicOn hU dφ nφ
    obtain ⟨B,hb,hy,fB⟩ := exists_biholomorphicOn hV dψ nψ
    obtain ⟨C,hc,hz,fC⟩ := exists_biholomorphicOn hW dχ nχ
    exact ⟨φ,ψ,χ,A,B,C,hx,hy,hz,fA,fB,fC,
      fun a pa b pb c pc => h a (ha pa) b (hb pb) c (hc pc)⟩
  · rintro ⟨φ,ψ,χ,U,V,W,hx,hy,hz,fU,fV,fW,h⟩
    exact ⟨φ,ψ,χ,fU.deriv_ne_zero hx,fV.deriv_ne_zero hy,fW.deriv_ne_zero hz,
      U,fU.1.mem_nhds hx,V,fV.1.mem_nhds hy,W,fW.1.mem_nhds hz,
      fU.2.2.1,fV.2.2.1,fW.2.2.1,h⟩

theorem groupType_iff_biholomorphic {F : Poly} :
    GroupType F ↔ BiholomorphicGroupType F := by
  constructor
  · rintro ⟨Q,⟨a,b,c,hf,hq⟩,h⟩
    refine ⟨{Q},⟨a,b,c,hf,fun e => hq (e Q rfl)⟩,?_⟩
    intro i j k he hn
    exact localAdd_iff_biholomorphic.mp (h i j k he (by simpa using hn))
  · rintro ⟨S,⟨a,b,c,hf,hn⟩,h⟩
    push Not at hn
    obtain ⟨Q,hQ,hq⟩ := hn
    exact ⟨Q,⟨a,b,c,hf,hq⟩,fun i j k he hz =>
      localAdd_iff_biholomorphic.mpr (h i j k he fun e => hz (e Q hQ))⟩

end ES
