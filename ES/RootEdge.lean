import ES.SheetColors
import ES.ConsistentAxes
import ES.AxisTest

/-! # Choosing a root after fixing both axis lifts

The mark is algebraic over its endpoints, so it lies in the image of
any glued algebraic closure. Its inverse image gives the color.
-/
noncomputable section
open MvPolynomial Filter IntermediateField
namespace ES.Sheet
variable {F : Poly} (m : Sheet F)

theorem pull_root (ha : AllVariables F)
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] {x y z : Ω}
    (hxy : AlgebraicIndependent ℂ ![x,y]) (he : aeval ![x,y,z] F = 0)
    (ψ : m.J →ₐ[ℂ] Ω) (hx : ψ (m.p 0) = x) (hy : ψ (m.p 1) = y) :
    ∃ t : m.Roots, ψ t.val = z := by
  have hz := edge_alg ha x y z hxy he
  have halg : IsAlgebraic (adjoin ℂ (ψ '' {m.p 0, m.p 1})) z := by
    rw [Set.image_insert_eq, Set.image_singleton,hx,hy]
    exact hz
  obtain ⟨t,rfl⟩ := Inertia.alg_in_range ψ halg
  refine ⟨⟨t,ψ.injective ?_⟩,rfl⟩
  change ψ (aeval ![m.p 0,m.p 1,t] F) = ψ 0
  rw [comp_aeval_apply,map_zero]
  have hq : ψ ∘ ![m.p 0,m.p 1,t] = ![x,y,ψ t] := by
    funext i
    fin_cases i <;> simp [hx,hy]
  change aeval (ψ ∘ ![m.p 0,m.p 1,t]) F = 0
  rw [hq]
  exact he

end ES.Sheet

namespace ES.Spine
variable {I D : Type} (s : Spine I) (m : Sheet s.F)
  {V : Ultrafilter D} {π : D → I}

theorem axis_at_germ (k : Fin 3) (hπ : Tendsto π (V : Filter D) (s.U : Filter I))
    (t : D → s.Request m) (ht : Tendsto t (V : Filter D) atTop)
    (x : D → ℂ) (u : D → m.J → ℂ)
    (hu : ∀ i, s.AxisTest m k (t i) (π i) (x i) (u i)) :
    letI := (s.base hπ).toAlgebra
    ∃ f : m.J →ₐ[ℂ] G V, f (m.p k) = Germ.ofFun x ∧ ∀ a, f a = Germ.ofFun (fun i => u i a) := by
  classical
  let _ := (s.base hπ).toAlgebra
  let g (a : m.J) : G V := Germ.ofFun (fun i => u i a)
  have consts (a : ℂ) : g (algebraMap ℂ m.J a) = algebraMap ℂ (G V) a := by
    change _ = s.base hπ a
    rw [base_apply]
    apply Germ.coe_eq.mpr
    filter_upwards [ht.eventually (eventually_ge_atTop ((∅,{a}) : s.Request m))] with i hi
    exact (hu i).2.2 a (Finset.singleton_subset_iff.mp hi.2)
  have occurs (a : m.J) : ∀ᶠ i in (V : Filter D), a ∈ (t i).1 := by
    filter_upwards [ht.eventually (eventually_ge_atTop (({a},∅) : s.Request m))] with i hi
    exact Finset.singleton_subset_iff.mp hi.1
  let f : m.J →ₐ[ℂ] G V := {
    toFun := g
    map_zero' := by simpa using consts 0
    map_one' := by simpa using consts 1
    map_add' := fun a b => by
      apply Germ.coe_eq.mpr
      filter_upwards [occurs a,occurs b] with i h₁ h₂
      exact ((hu i).2.1 a h₁ b h₂).1
    map_mul' := fun a b => by
      apply Germ.coe_eq.mpr
      filter_upwards [occurs a,occurs b] with i h₁ h₂
      exact ((hu i).2.1 a h₁ b h₂).2
    commutes' := consts }
  exact ⟨f,Germ.coe_eq.mpr (Eventually.of_forall fun i => (hu i).1),fun _ => rfl⟩

theorem root_at_germ (hi : Irreducible s.F) (ha : AllVariables s.F)
    (t : m.Roots → s.Request m) (hπ : Tendsto π (V : Filter D) (s.U : Filter I))
    (b : D → s.Request m) (ht : Tendsto b (V : Filter D) atTop)
    (p : D → Fin 2 → ℂ) (z : D → ℂ)
    (hxy : letI := (s.base hπ).toAlgebra
           AlgebraicIndependent ℂ (val V p))
    (hc : ∀ i, value (s.equation (π i)) (p i 0) (p i 1) (z i) = 0)
    (u v : D → m.J → ℂ)
    (hu : ∀ i, s.AxisTest m 0 (b i) (π i) (p i 0) (u i))
    (hv : ∀ i, s.AxisTest m 1 (b i) (π i) (p i 1) (v i)) :
    ∃ r : m.Roots, ∀ᶠ i in (V : Filter D), s.EdgeTest (m.color hi ha r) (t r) (π i)
      (p i 0) (p i 1) (z i) (u i) (v i) := by
  let _ := (s.base hπ).toAlgebra
  have : IsAlgClosed (G V) := germ_closed V
  let x := fun i => p i 0
  let y := fun i => p i 1
  let q := fun i => ![x i,y i,z i]
  have he : aeval (val V q) s.F = 0 :=
    (s.holds hπ q).trans (Germ.coe_eq.mpr (Eventually.of_forall hc))
  have heq : val V q = ![val V p 0,val V p 1,(Germ.ofFun z : G V)] := by
    funext j
    fin_cases j <;> rfl
  rw [heq] at he
  have hp : ![val V p 0,val V p 1] = val V p := by funext j; fin_cases j <;> rfl

  obtain ⟨f,hf,hfu⟩ := s.axis_at_germ m 0 hπ b ht _ u hu
  obtain ⟨g,hg,hgv⟩ := s.axis_at_germ m 1 hπ b ht _ v hv
  have hpair : AlgebraicIndependent ℂ ![val V p 0,val V p 1] := by rw [hp]; exact hxy
  obtain ⟨ψ,hx,hy,hu',hv'⟩ := m.glue_at_pair hi ha _ _ hpair f g hf hg
  obtain ⟨r,hr⟩ := m.pull_root ha hpair he ψ hx hy
  refine ⟨r,s.realize_diagram (m.color hi ha r) (t r) ψ.toRingHom
    (fun c => (ψ.commutes c).trans (s.base_apply hπ c)) x y z hx hy hr u v ?_ ?_⟩
  · intro a ha'
    exact (hu' a ((s.axis_mem (m.color hi ha r) 0 _ _).mp ha').2).trans (hfu a)
  · intro a ha'
    exact (hv' a ((s.axis_mem (m.color hi ha r) 1 _ _).mp ha').2).trans (hgv a)

end ES.Spine
