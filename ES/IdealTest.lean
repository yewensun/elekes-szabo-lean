import ES.Families
import ES.DiagramLimit
import ES.SheetClosure

/-!
# A finite test for membership in the marked component (§5)

For a fixed complex polynomial, an identity on every matching configuration
can be checked using only finitely many field operations and axis equalities.
No independence assumption is made on the complex points being tested.
-/

noncomputable section
namespace ES.Sheet

open Filter MvPolynomial
variable {F : Poly} (m : Sheet F) {L : ℕ}

/-- Evaluation in an ultraproduct with constant coefficients. -/
private theorem constant_eval {D : Type} {U : Ultrafilter D}
    (h : Tendsto (fun _ => ()) (U : Filter D) ((constantSpine F).U : Filter Unit))
    (x : D → Vertex L → ℂ) (y : D → Cuts.Edge L → ℂ)
    (P : MvPolynomial (Vertex L ⊕ Cuts.Edge L) ℂ) :
    eval₂ ((constantSpine F).base h) (Sum.elim (Spine.val U x) (Spine.val U y)) P =
      (Germ.ofFun (fun i => eval (Sum.elim (x i) (y i)) P) : Spine.G U) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval₂_C,eval_C]
    exact (constantSpine F).base_apply h a
  | add p q hp hq => simp only [eval₂_add,map_add,hp,hq]; rfl
  | mul_X p i hp =>
    simp only [eval₂_mul,eval₂_X,map_mul,eval_X,hp]
    cases i <;> rfl

/-- Compactness of the diagram tests, applied to the finite generators of
an ideal of polynomial relations. -/
theorem finite_ideal_test (I : Ideal (MvPolynomial (Vertex L ⊕ Cuts.Edge L) ℂ))
    (hs : ∀ {K : Type} [Field K] [Algebra ℂ K] {x : Vertex L → K} {y : Cuts.Edge L → K},
      m.Matches x y → ∀ P ∈ I, aeval (Sum.elim x y) P = 0) :
    ∃ t : (constantSpine F).Request m,
      ∀ (v' : Vertex L → ℂ) (w : (constantSpine F).Data m L),
      (constantSpine F).Fits m t () v' w → ∀ P ∈ I, eval (Sum.elim v' w.1) P = 0 := by
  classical
  obtain ⟨T,hT⟩ := I.fg_of_isNoetherianRing
  change Ideal.span (↑T) = I at hT
  by_contra! h
  choose x w hw p hp hn using h
  let s := constantSpine F
  let D := s.Request m
  let U := Ultrafilter.of (atTop : Filter D)
  have hπ : Tendsto (fun _ => ()) (U : Filter D) (s.U : Filter Unit) := tendsto_const_pure
  have ht : Tendsto id (U : Filter D) atTop := tendsto_id'.mpr (Ultrafilter.of_le _)
  let := (s.base hπ).toAlgebra
  have hm := s.matches_of_fits m hπ id ht x w hw
  have hgen : ∀ᶠ t in (U : Filter D), ∀ P ∈ T, eval (Sum.elim (x t) (w t).1) P = 0 := by
    apply (eventually_all_finset T).mpr
    intro P hP
    have hmem : P ∈ I := Ideal.span_le.mp hT.le hP
    have he := hs hm P hmem
    apply Germ.coe_eq.mp
    exact (constant_eval (F := F) hπ x (fun i => (w i).1) P).symm.trans he
  obtain ⟨t,he⟩ := hgen.exists
  have hker : I ≤ RingHom.ker (eval (Sum.elim (x t) (w t).1)) := by
    rw [← hT,Ideal.span_le]
    exact fun P hP => he P hP
  exact hn t (hker (hp t))

/-- One request forces every polynomial relation of the generic marked
configuration, including at specializations with dependent vertices. -/
theorem ideal_test (hi : Irreducible F) (ha : AllVariables F)
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω] {L : ℕ}
    {v : Vertex L → Ω} {z : Cuts.Edge L → Ω}
    (hv : AlgebraicIndependent ℂ v) (hm : m.Matches v z) :
    ∃ t : (constantSpine F).Request m,
      ∀ (v' : Vertex L → ℂ) (w : (constantSpine F).Data m L),
      (constantSpine F).Fits m t () v' w →
        ∀ P ∈ ideal v z, eval (Sum.elim v' w.1) P = 0 := by
  apply m.finite_ideal_test
  intro K _ _ x y h P hP
  exact m.specialize_ideal hi ha hv hm h P hP

end ES.Sheet
