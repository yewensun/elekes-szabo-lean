import ES.Transport
noncomputable section
open MvPolynomial Filter
namespace ES.Spine
variable {I D τ : Type} (s : Spine I) {V : Ultrafilter D} {π : D → I}

/-- Simultaneous generic selection along an arbitrary directed parameter.
Every request fixes a parameter and finitely many filter sets and polynomial
tests. The product of these tests specializes to a nonzero polynomial of
bounded degree on a large set. A cofinal ultrafilter on the requests
therefore preserves the original ultrafilter and avoids every fixed test. -/
theorem generic {T W : Type} [Nonempty T] [Preorder T] [IsDirectedOrder T]
    (B : T → I → (τ → ℂ) → W → Prop)
    (bad : ∀ t d, ∀ᶠ i in (s.U : Filter I), ∀ Q : MvPolynomial τ ℂ,
      Q ≠ 0 → Q.totalDegree ≤ d → ∃ x w, B t i x w ∧ eval x Q ≠ 0) :
    ∃ (D : Type) (V : Ultrafilter D) (π : D → I)
      (h : Tendsto π (V : Filter D) (s.U : Filter I))
      (t : D → T) (x : D → τ → ℂ) (w : D → W),
      Tendsto t (V : Filter D) atTop ∧ (∀ i, B (t i) (π i) (x i) (w i)) ∧
      (letI := (s.base h).toAlgebra
       AlgebraicIndependent ℂ (val V x)) := by
  classical
  let Large := {a : Set I // a ∈ (s.U : Filter I)}
  let Test := {p : MvPolynomial τ (I → ℂ) // p.map (Generic.germHom s.U) ≠ 0}
  let Index := T × Finset Large × Finset Test
  have request (k : Index) :
      ∃ (i : I) (x : τ → ℂ) (w : W), B k.1 i x w ∧
        (∀ a ∈ k.2.1, i ∈ a.val) ∧
        ∀ p ∈ k.2.2, eval x (p.val.map (Generic.specialize i)) ≠ 0 := by
    let P := ∏ p ∈ k.2.2, p.val
    have hn : P.map (Generic.germHom s.U) ≠ 0 := by
      unfold P
      rw [map_prod, Finset.prod_ne_zero_iff]
      exact fun p _ => p.property
    have hp : ∀ᶠ i in (s.U : Filter I), P.map (Generic.specialize i) ≠ 0 := by
      apply Ultrafilter.eventually_not.mpr
      intro he
      apply hn
      rw [← map_zero (MvPolynomial.map (Generic.germHom s.U)), Generic.identity_iff]
      simpa only [map_zero] using he
    have hm : ∀ᶠ i in (s.U : Filter I), ∀ a ∈ k.2.1, i ∈ a.val :=
      (eventually_all_finset _).mpr fun a _ => a.property
    obtain ⟨i,hi,hpi,hmi⟩ := ((bad k.1 P.totalDegree).and (hp.and hm)).exists
    have hdeg : (P.map (Generic.specialize i)).totalDegree ≤ P.totalDegree :=
      Finset.sup_mono (support_map_subset _ _)
    obtain ⟨x,w,hb,he⟩ := hi _ hpi hdeg
    exact ⟨i,x,w,hb,hmi,by simpa only [P,map_prod,Finset.prod_ne_zero_iff] using he⟩
  choose π x w hb hm hn using request
  have : IsDirectedOrder Index := by
    constructor
    intro a b
    obtain ⟨t,ha,hb⟩ := exists_ge_ge a.1 b.1
    exact ⟨(t, a.2 ⊔ b.2), ⟨ha,le_sup_left⟩, ⟨hb,le_sup_right⟩⟩
  let V := Ultrafilter.of (atTop : Filter Index)
  let t₀ := Classical.arbitrary T
  have hv : (V : Filter Index) ≤ atTop := Ultrafilter.of_le _
  have hπ : Tendsto π (V : Filter Index) (s.U : Filter I) := by
    intro a ha
    let A : Large := ⟨a,ha⟩
    change ∀ᶠ i in (V : Filter Index), π i ∈ a
    apply Eventually.filter_mono hv
    filter_upwards [eventually_ge_atTop ((t₀,{A},∅) : Index)] with i hi
    exact hm i A (Finset.singleton_subset_iff.mp hi.2.1)
  refine ⟨Index,V,π,hπ,Prod.fst,x,w,?_,hb,?_⟩
  · apply tendsto_atTop.mpr
    intro t
    apply Eventually.filter_mono hv
    filter_upwards [eventually_ge_atTop ((t,∅,∅) : Index)] with i hi
    exact hi.1
  · let _ := (s.base hπ).toAlgebra
    apply algebraicIndependent_iff.mpr
    intro P hP
    by_contra hp
    obtain ⟨Q,hQ⟩ := Generic.lift_mvPolynomial s.U (P.map s.emb)
    have hq : Q.map (Generic.germHom s.U) ≠ 0 := by
      rw [hQ]
      exact (map_ne_zero_iff _ (MvPolynomial.map_injective s.emb s.emb.injective)).mpr hp
    let q : Test := ⟨Q,hq⟩
    have ht : ∀ᶠ i in (V : Filter Index), eval (x i) (Q.map (Generic.specialize (π i))) ≠ 0 := by
      apply Eventually.filter_mono hv
      filter_upwards [eventually_ge_atTop ((t₀,∅,{q}) : Index)] with i hi
      exact hn i q (Finset.singleton_subset_iff.mp hi.2.2)
    change eval₂ (s.base hπ) (val V x) P = 0 at hP
    rw [base, ← eval_map, ← MvPolynomial.map_map, ← hQ, transfer] at hP
    obtain ⟨i,hi,he⟩ := (ht.and (Germ.coe_eq.mp hP)).exists
    exact hi he

end ES.Spine
