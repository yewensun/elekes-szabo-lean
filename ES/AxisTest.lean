import ES.FiniteChoice

/-!
# Finite tests on a single axis (§5)

An arbitrary transcendental specialization of one coordinate can be extended
to every finite list of field equations. We specialize a finitely generated
subalgebra over the rational function field through a maximal ideal. This
only requires one transcendental germ in the target field.
-/
noncomputable section
namespace ES.Spine
open MvPolynomial Filter

private theorem closed_point (F A Ω : Type) [Field F] [CommRing A] [Field Ω]
    [Algebra F A] [Nontrivial A] [Algebra.FiniteType F A] [Algebra F Ω] [IsAlgClosed Ω] :
    Nonempty (A →ₐ[F] Ω) := by
  obtain ⟨M,hM⟩ := Ideal.exists_maximal A
  let _ := Ideal.Quotient.field M
  have := finite_of_finite_type_of_isJacobsonRing F (A ⧸ M)
  exact ⟨(IsAlgClosed.lift : (A ⧸ M) →ₐ[F] Ω).comp (Ideal.Quotient.mkₐ F M)⟩

private theorem specialize_finite {F J Ω : Type} [Field F] [Field J] [Field Ω]
    [Algebra F J] [Algebra F Ω] [IsAlgClosed Ω] (T : Finset J) :
    ∃ g : J → Ω, (∀ c : F, g (algebraMap F J c) = algebraMap F Ω c) ∧
      ∀ u ∈ T, ∀ v ∈ T, g (u+v) = g u + g v ∧ g (u*v) = g u * g v := by
  classical
  let A := Algebra.adjoin F (T : Set J)
  have : Algebra.FiniteType F A := Algebra.FiniteType.adjoin_of_finite T.finite_toSet
  obtain ⟨φ⟩ := closed_point F A Ω
  let g (u : J) := if hu : u ∈ A then φ ⟨u,hu⟩ else 0
  refine ⟨g,fun c => ?_, fun u hu v hv => ?_⟩
  · unfold g
    rw [dite_eq_left (A.algebraMap_mem c)]
    exact φ.commutes c
  · have hu' : u ∈ A := Algebra.subset_adjoin hu
    have hv' : v ∈ A := Algebra.subset_adjoin hv
    unfold g
    rw [dite_eq_left hu',dite_eq_left hv',dite_eq_left (A.add_mem hu' hv'),dite_eq_left (A.mul_mem hu' hv')]
    exact ⟨map_add φ ⟨u,hu'⟩ ⟨v,hv'⟩,map_mul φ ⟨u,hu'⟩ ⟨v,hv'⟩⟩

private theorem specialize_axis {J Ω : Type} [Field J] [Field Ω] [Algebra ℂ J]
    [Algebra ℂ Ω] [IsAlgClosed Ω] {a : J} {x : Ω} (ha : Transcendental ℂ a)
    (hx : Transcendental ℂ x) (T : Finset J) :
    ∃ g : J → Ω, g a = x ∧ (∀ c : ℂ, g (algebraMap ℂ J c) = algebraMap ℂ Ω c) ∧
      ∀ u ∈ T, ∀ v ∈ T, g (u+v) = g u + g v ∧ g (u*v) = g u * g v := by
  let j : RatFunc ℂ →ₐ[ℂ] J :=
    (IntermediateField.val _).comp (RatFunc.algEquivOfTranscendental a ha).toAlgHom
  let k : RatFunc ℂ →ₐ[ℂ] Ω :=
    (IntermediateField.val _).comp (RatFunc.algEquivOfTranscendental x hx).toAlgHom
  let _ := j.toRingHom.toAlgebra
  let _ := k.toRingHom.toAlgebra
  obtain ⟨g,hg,hop⟩ := specialize_finite (F := RatFunc ℂ) (Ω := Ω) T
  change ∀ t, g (j t) = k t at hg
  refine ⟨g,?_,fun c => ?_,hop⟩
  · have hj : j RatFunc.X = a := RatFunc.algEquivOfTranscendental_X a ha
    have hk : k RatFunc.X = x := RatFunc.algEquivOfTranscendental_X x hx
    exact (congrArg g hj.symm).trans ((hg _).trans hk)
  · rw [← j.commutes, hg, k.commutes]


variable {I : Type} (s : Spine I) (m : Sheet s.F)

/-- The finite field equations and coefficient tests with one coordinate prescribed. -/
def AxisTest (k : Fin 3) (t : s.Request m) (i : I) (x : ℂ) (f : m.J → ℂ) : Prop :=
  f (m.p k) = x ∧
    (∀ a ∈ t.1, ∀ b ∈ t.1, f (a+b) = f a + f b ∧ f (a*b) = f a * f b) ∧
    (∀ a ∈ t.2, f (algebraMap ℂ m.J a) = s.c a i)

/-- A polynomial of uniformly bounded degree removes all exceptions on a single axis. -/
theorem axis_test (k : Fin 3) (hk : Transcendental ℂ (m.p k)) (t : s.Request m) :
    ∃ d : ℕ, ∀ᶠ i in (s.U : Filter I), ∃ P : MvPolynomial Unit ℂ,
      P ≠ 0 ∧ P.totalDegree ≤ d ∧ ∀ x : ℂ, eval (fun _ => x) P ≠ 0 →
        ∃ f, s.AxisTest m k t i x f := by
  by_contra h
  let B (_ : ℕ) (i : I) (x : Unit → ℂ) (_ : Unit) := ¬∃ f, s.AxisTest m k t i (x ()) f
  have bad : ∀ n d : ℕ, ∀ᶠ i in (s.U : Filter I), ∀ Q : MvPolynomial Unit ℂ,
      Q ≠ 0 → Q.totalDegree ≤ d → ∃ x w, B n i x w ∧ eval x Q ≠ 0 := by
    intro n d
    filter_upwards [Ultrafilter.eventually_not.mpr (not_exists.mp h d)] with i hi
    intro Q hQ hd
    by_contra hn
    apply hi
    refine ⟨Q,hQ,hd,fun x hx => ?_⟩
    by_contra hbad
    exact hn ⟨fun _ => x,(),hbad,hx⟩
  obtain ⟨D,V,π,hπ,_,x,_,-,hb,hx⟩ := s.generic B bad
  let _ := (s.base hπ).toAlgebra
  have : IsAlgClosed (G V) := germ_closed V
  have htr : Transcendental ℂ (val V x ()) := hx.transcendental ()
  obtain ⟨g,hg,hgc,hop⟩ := specialize_axis hk htr t.1
  have hr (a : m.J) : ∃ f : D → ℂ, g a = Germ.ofFun f :=
    Germ.inductionOn (g a) fun f => ⟨f,rfl⟩
  choose f hf using hr
  have he : ∀ᶠ i in (V : Filter D), f (m.p k) i = x i () :=
    Germ.coe_eq.mp ((hf _).symm.trans hg)
  have hxy : ∀ᶠ i in (V : Filter D), ∀ a ∈ t.1, ∀ b ∈ t.1,
      f (a+b) i = f a i + f b i ∧ f (a*b) i = f a i * f b i := by
    apply (eventually_all_finset _).mpr
    intro a ha
    apply (eventually_all_finset _).mpr
    intro b hb'
    apply Eventually.and
    · apply Germ.coe_eq.mp
      rw [← hf,(hop a ha b hb').1,hf a,hf b]
      rfl
    · apply Germ.coe_eq.mp
      rw [← hf,(hop a ha b hb').2,hf a,hf b]
      rfl
  have hc : ∀ᶠ i in (V : Filter D), ∀ a ∈ t.2, f (algebraMap ℂ m.J a) i = s.c a (π i) :=
    (eventually_all_finset _).mpr fun a _ =>
      Germ.coe_eq.mp ((hf _).symm.trans ((hgc a).trans (s.base_apply hπ a)))
  obtain ⟨i,hi,hi',hi''⟩ := (he.and (hxy.and hc)).exists
  exact hb i ⟨fun a => f a i,hi,hi',hi''⟩

end ES.Spine
