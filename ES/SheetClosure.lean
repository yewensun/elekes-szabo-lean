import ES.SheetIdeal
import ES.SheetTaylor
import ES.ArcIndependent

/-!
## Specialization of the ideal of a marked component (§5)

Move every vertex along a line with its own algebraically independent
direction. The lifted arcs respect shared algebraic axes. Over an algebraic
closure of the fraction field of the power series ring their ideal agrees
with the generic ideal. Evaluation at the closed point of the arc then
specializes every polynomial identity, even if the target vertices satisfy
additional relations.
-/

namespace ES.Sheet
open MvPolynomial

private theorem direction_exists (K I : Type) [Field K] [Algebra ℂ K] :
    ∃ (S : Type) (_ : Field S) (_ : Algebra ℂ S) (_ : Algebra K S)
      (_ : IsScalarTower ℂ K S) (u : I → S), AlgebraicIndependent K u := by
  let R := MvPolynomial I K
  let S := FractionRing R
  let i := IsScalarTower.toAlgHom K R S
  have hi : Function.Injective i := IsFractionRing.injective R S
  exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, i ∘ X,
    (algebraicIndependent_X I K).map (f := i) hi.injOn⟩

private theorem embed_series (S : Type) [Field S] [Algebra ℂ S] :
    ∃ (T : Type) (_ : Field T) (_ : Algebra ℂ T) (_ : IsAlgClosed T)
      (j : PowerSeries S →ₐ[ℂ] T), Function.Injective j := by
  let R := PowerSeries S
  let K := FractionRing R
  let T := AlgebraicClosure K
  let j := IsScalarTower.toAlgHom ℂ R K
  let i := IsScalarTower.toAlgHom ℂ K T
  have hj : Function.Injective j := IsFractionRing.injective R K
  exact ⟨T, inferInstance, inferInstance, inferInstance, i.comp j, i.injective.comp hj⟩

theorem specialize_ideal {F : Poly} (m : Sheet F) (hi : Irreducible F) (ha : AllVariables F)
    {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra ℂ Ω] [Algebra ℂ Ω'] [IsAlgClosed Ω]
    {L : ℕ} {v : Vertex L → Ω} {z : Cuts.Edge L → Ω} {v' : Vertex L → Ω'} {z' : Cuts.Edge L → Ω'}
    (hv : AlgebraicIndependent ℂ v) (hm : m.Matches v z) (hm' : m.Matches v' z')
    (P : MvPolynomial (Vertex L ⊕ Cuts.Edge L) ℂ) (he : aeval (Sum.elim v z) P = 0) :
    aeval (Sum.elim v' z') P = 0 := by
  obtain ⟨S, _, _, _, _, u, hu⟩ := direction_exists Ω' (Vertex L)
  obtain ⟨T, _, _, _, j, hj⟩ := embed_series S
  obtain ⟨f, hx, hy, hz, ax, ay⟩ := m.taylor hi ha hm' u
  let w := arc v' u
  let r := fun e => f e (m.p 2)
  have hw : AlgebraicIndependent ℂ w := arc_independent v' hu
  have hs : m.Matches (j ∘ w) (j ∘ r) := by
    refine ⟨fun e => j.comp (f e), ?_, ?_, fun _ => rfl, ?_, ?_⟩
    · exact fun e => congrArg j (hx e)
    · exact fun e => congrArg j (hy e)
    · exact fun e e' h t ht => congrArg j (ax e e' h t ht)
    · exact fun e e' h t ht => congrArg j (ay e e' h t ht)
  have h := (m.same_ideal hi ha hv (hw.map (f := j) hj.injOn) hm hs P).mp he
  have hcomp : Sum.elim (j ∘ w) (j ∘ r) = fun i => j (Sum.elim w r i) := by
    funext i
    cases i <;> rfl
  rw [hcomp, ← comp_aeval_apply, map_eq_zero_iff j hj] at h
  let c : PowerSeries S →ₐ[ℂ] S :=
    { PowerSeries.constantCoeff with
      commutes' := fun a => PowerSeries.constantCoeff_C (algebraMap ℂ S a) }
  have hc : (fun i => c (Sum.elim w r i)) = algebraMap Ω' S ∘ Sum.elim v' z' := by
    funext i
    cases i with
    | inl i => exact arc_constant v' u i
    | inr e => exact hz e
  have h0 := congrArg c h
  rwa [comp_aeval_apply, hc, aeval_algebraMap_apply, map_zero,
    map_eq_zero_iff _ (algebraMap Ω' S).injective] at h0

end ES.Sheet
