import ES.Diagram

/-! Consistency of the two axis lifts at the generic point. -/
noncomputable section
open MvPolynomial Filter
namespace ES.Spine
variable {I D τ : Type} (s : Spine I) {V : Ultrafilter D} {π : D → I}

open IntermediateField
variable (m : Sheet s.F) {L : ℕ}

abbrev Data (L : ℕ) :=
  (Cuts.Edge L → ℂ) × (Vertex L → m.J → ℂ) × (Vertex L → m.J → ℂ)

def Fits (t : s.Request m) (i : I) (v : Vertex L → ℂ) (w : s.Data m L) : Prop :=
  ∀ e, s.EdgeTest m t i (v (Deform.first e)) (v (Deform.second e)) (w.1 e)
    (w.2.1 (Deform.first e)) (w.2.2 (Deform.second e))

theorem matches_of_fits (h : Tendsto π (V : Filter D) (s.U : Filter I))
    (t : D → s.Request m) (ht : Tendsto t (V : Filter D) atTop)
    (v : D → Vertex L → ℂ) (w : D → s.Data m L)
    (hw : ∀ i, s.Fits m (t i) (π i) (v i) (w i)) :
    letI := (s.base h).toAlgebra
    m.Matches (val V v) (val V (fun i => (w i).1)) := by
  classical
  let := (s.base h).toAlgebra
  unfold Fits EdgeTest at hw
  choose f hx hy hz hop hc ha hb using hw
  let g (e : Cuts.Edge L) (a : m.J) : G V := Germ.ofFun (fun i => f i e a)
  have consts (e : Cuts.Edge L) (a : ℂ) :
      g e (algebraMap ℂ m.J a) = algebraMap ℂ (G V) a := by
    change _ = s.base h a
    rw [base_apply]
    apply Germ.coe_eq.mpr
    filter_upwards [ht.eventually (eventually_ge_atTop ((∅,{a}) : s.Request m))] with i hi
    exact hc i e a (Finset.singleton_subset_iff.mp hi.2)
  have occurs (a : m.J) : ∀ᶠ i in (V : Filter D), a ∈ (t i).1 := by
    filter_upwards [ht.eventually (eventually_ge_atTop (({a},∅) : s.Request m))] with i hi
    exact Finset.singleton_subset_iff.mp hi.1

  let ψ (e : Cuts.Edge L) : m.J →ₐ[ℂ] G V := {
    toFun := g e
    map_zero' := by simpa using consts e 0
    map_one' := by simpa using consts e 1
    map_add' := fun a b => by
      apply Germ.coe_eq.mpr
      filter_upwards [occurs a,occurs b] with i h₁ h₂
      exact (hop i e a h₁ b h₂).1
    map_mul' := fun a b => by
      apply Germ.coe_eq.mpr
      filter_upwards [occurs a,occurs b] with i h₁ h₂
      exact (hop i e a h₁ b h₂).2
    commutes' := consts e }
  refine ⟨ψ, fun e => Germ.coe_eq.mpr (Eventually.of_forall fun i => hx i e),
    fun e => Germ.coe_eq.mpr (Eventually.of_forall fun i => hy i e),
    fun e => Germ.coe_eq.mpr (Eventually.of_forall fun i => hz i e), ?_, ?_⟩
  · intro e e' he a hA
    change g e a = g e' a
    apply Germ.coe_eq.mpr
    filter_upwards [occurs a] with i hi
    have hm := (s.axis_mem m 0 (t i) a).mpr ⟨hi,hA⟩
    rw [ha i e a hm,ha i e' a hm,he]
  · intro e e' he a hA
    change g e a = g e' a
    apply Germ.coe_eq.mpr
    filter_upwards [occurs a] with i hi
    have hm := (s.axis_mem m 1 (t i) a).mpr ⟨hi,hA⟩
    rw [hb i e a hm,hb i e' a hm,he]

end ES.Spine
