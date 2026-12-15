import ES.Diagram
import ES.GenericEdge

/-!
# Finite choice of endpoint lifts (§§5, 8)

Work with the slots assigned to the two axes independently. At a generic
pair of endpoints every prescribed root induces an embedding of the
single-edge field. Specializing representatives of that embedding preserves
any given finite list of field operations and the two slot assignments.
-/
noncomputable section
namespace ES.Spine
open MvPolynomial Filter

variable {I D : Type} (s : Spine I) (m : Sheet s.F)
  {V : Ultrafilter D} {π : D → I}

/-- Roots of polynomials over an arbitrary refined field of germs.
As in ER.GenericField, a nonzero coefficient keeps the chosen degree
positive on a large set of indices. -/
theorem germ_closed (V : Ultrafilter D) : IsAlgClosed (G V) := by
  apply IsAlgClosed.of_exists_root
  intro P _ hirr
  let n := P.natDegree
  have hn : 0 < n := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_irreducible hirr)
  have hp : P.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
  let f : (D → ℂ) →+* G V := Germ.coeRingHom (V : Filter D)
  have hs : Function.Surjective f := fun x => Germ.inductionOn x (fun w => ⟨w,rfl⟩)
  obtain ⟨Q,hQ⟩ := Polynomial.map_surjective f hs P
  have hx (i : D) :
      ∃ z, (Q.map (Generic.specialize i)).eval z * (Q.coeff n) i = 0 := by
    by_cases hz : Q.coeff n i = 0
    · exact ⟨0, mul_eq_zero_of_right _ hz⟩
    have hd : (Q.map (Generic.specialize i)).degree ≠ 0 := by
      intro he
      have hdeg : (Q.map (Generic.specialize i)).natDegree = 0 :=
        Polynomial.natDegree_eq_of_degree_eq_some (by simpa using he)
      have hcoeff := Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hn)
      rw [Polynomial.coeff_map] at hcoeff
      exact hz hcoeff
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ hd
    exact ⟨z,mul_eq_zero_of_left hz _⟩
  choose z hz using hx
  have he : Q.eval z * Q.coeff n = 0 := by
    funext i
    have h := hz i
    change (Q.map (Generic.specialize i)).eval (Generic.specialize i z) * (Q.coeff n) i = 0 at h
    rw [Polynomial.eval_map_apply] at h
    exact h
  refine ⟨f z, ?_⟩
  apply (mul_eq_zero.mp (show P.eval (f z) * P.coeff n = 0 from ?_)).resolve_right hp
  rw [← hQ, Polynomial.eval_map_apply, Polynomial.coeff_map, ← map_mul,he,map_zero]

theorem realize_diagram (t : Request s m)
    (g : m.J →+* G V) (hg : ∀ a : ℂ, g (algebraMap ℂ m.J a) = Germ.ofFun (s.c a ∘ π))
    (x y z : D → ℂ) (hx : g (m.p 0) = Germ.ofFun x)
    (hy : g (m.p 1) = Germ.ofFun y) (hz : g (m.p 2) = Germ.ofFun z)
    (u v : D → m.J → ℂ)
    (hu : ∀ a ∈ s.onAxis m 0 t, g a = Germ.ofFun (fun i => u i a))
    (hv : ∀ a ∈ s.onAxis m 1 t, g a = Germ.ofFun (fun i => v i a)) :
    ∀ᶠ i in (V : Filter D), s.EdgeTest m t (π i) (x i) (y i) (z i) (u i) (v i) := by
  have hr (a : m.J) : ∃ f : D → ℂ, g a = Germ.ofFun f :=
    Germ.inductionOn (g a) fun f => ⟨f,rfl⟩
  choose f hf using hr
  have hxy : ∀ᶠ i in (V : Filter D), ∀ a ∈ t.1, ∀ b ∈ t.1,
      f (a+b) i = f a i + f b i ∧ f (a*b) i = f a i * f b i := by
    apply (eventually_all_finset _).mpr
    intro a _
    apply (eventually_all_finset _).mpr
    intro b _
    apply Eventually.and
    · apply Germ.coe_eq.mp
      rw [← hf,map_add,hf a,hf b]
      rfl
    · apply Germ.coe_eq.mp
      rw [← hf,map_mul,hf a,hf b]
      rfl
  have hc : ∀ᶠ i in (V : Filter D), ∀ a ∈ t.2, f (algebraMap ℂ m.J a) i = s.c a (π i) :=
    (eventually_all_finset _).mpr fun a _ => Germ.coe_eq.mp ((hf _).symm.trans (hg a))
  have hu' : ∀ᶠ i in (V : Filter D), ∀ a ∈ s.onAxis m 0 t, f a i = u i a :=
    (eventually_all_finset _).mpr fun a ha => Germ.coe_eq.mp ((hf a).symm.trans (hu a ha))
  have hv' : ∀ᶠ i in (V : Filter D), ∀ a ∈ s.onAxis m 1 t, f a i = v i a :=
    (eventually_all_finset _).mpr fun a ha => Germ.coe_eq.mp ((hf a).symm.trans (hv a ha))
  filter_upwards [Germ.coe_eq.mp ((hf _).symm.trans hx), Germ.coe_eq.mp ((hf _).symm.trans hy),
    Germ.coe_eq.mp ((hf _).symm.trans hz),hxy,hc,hu',hv'] with i hi hj hk h₁ h₂ h₃ h₄
  exact ⟨fun a => f a i,hi,hj,hk,h₁,h₂,h₃,h₄⟩

private theorem realize_edge (hi : Irreducible s.F) (ha : AllVariables s.F)
    (t : Request s m) {r l : ℕ} {u : I → ℂ → Fin r → m.J → ℂ}
    {v : I → ℂ → Fin l → m.J → ℂ}
    (hu : s.Assignment (m.p 0) (s.onAxis m 0 t) r u)
    (hv : s.Assignment (m.p 1) (s.onAxis m 1 t) l v)
    (hπ : Tendsto π (V : Filter D) (s.U : Filter I))
    (p : D → Fin 2 → ℂ) (z : D → ℂ)
    (hxy : letI := (s.base hπ).toAlgebra
           AlgebraicIndependent ℂ (val V p))
    (hc : ∀ i, value (s.equation (π i)) (p i 0) (p i 1) (z i) = 0) :
    ∃ a b, ∀ᶠ i in (V : Filter D), s.EdgeTest m t (π i) (p i 0) (p i 1) (z i)
      (u (π i) (p i 0) a) (v (π i) (p i 1) b) := by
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
  obtain ⟨g,hx,hy,hz⟩ := embed_edge hi ha m.ker m.algGen _ _ _
    (by rw [hp]; exact hxy) he
  have hg (c : ℂ) : g.toRingHom (algebraMap ℂ m.J c) = Germ.ofFun (s.c c ∘ π) :=
    (g.commutes c).trans (s.base_apply hπ c)
  obtain ⟨a,hu'⟩ := hu V π hπ g.toRingHom hg x hx
  obtain ⟨b,hv'⟩ := hv V π hπ g.toRingHom hg y hy
  exact ⟨a,b,s.realize_diagram m t g.toRingHom hg x y z hx hy hz
    (fun i => u (π i) (x i) a) (fun i => v (π i) (y i) b) hu' hv'⟩

/-- Finite lists of lifts on the two axes work outside one plane curve.
Its degree and the numbers of slots are uniform along the ultrafilter. -/
theorem edge_choices (hi : Irreducible s.F) (ha : AllVariables s.F) (t : Request s m) :
    ∃ r l d : ℕ, ∀ᶠ i in (s.U : Filter I),
      ∃ (Δ : MvPolynomial (Fin 2) ℂ) (ua : ℂ → Fin r → m.J → ℂ) (vb : ℂ → Fin l → m.J → ℂ),
        Δ ≠ 0 ∧ Δ.totalDegree ≤ d ∧ ∀ x y z : ℂ, eval ![x,y] Δ ≠ 0 →
          value (s.equation i) x y z = 0 →
          ∃ a b, s.EdgeTest m t i x y z (ua x a) (vb y b) := by
  obtain ⟨r,u,hu⟩ := s.slots _ m.trX (s.onAxis m 0 t)
    (fun a h => ((s.axis_mem m _ _ _).mp h).2)
  obtain ⟨l,v,hv⟩ := s.slots _ m.trY (s.onAxis m 1 t)
    (fun a h => ((s.axis_mem m _ _ _).mp h).2)
  refine ⟨r,l,?_⟩
  by_contra h
  let B (_ : ℕ) (i : I) (p : Fin 2 → ℂ) (z : ℂ) :=
    value (s.equation i) (p 0) (p 1) z = 0 ∧
      ¬∃ a b, s.EdgeTest m t i (p 0) (p 1) z (u i (p 0) a) (v i (p 1) b)
  have bad : ∀ k d : ℕ, ∀ᶠ i in (s.U : Filter I), ∀ Q : MvPolynomial (Fin 2) ℂ,
      Q ≠ 0 → Q.totalDegree ≤ d → ∃ p z, B k i p z ∧ eval p Q ≠ 0 := by
    intro k d
    filter_upwards [Ultrafilter.eventually_not.mpr (not_exists.mp h d)] with i hi
    intro Q hQ hd
    by_contra hn
    apply hi
    refine ⟨Q,u i,v i,hQ,hd,fun x y z he hz => ?_⟩
    by_contra hbad
    exact hn ⟨![x,y],z,⟨hz,hbad⟩,he⟩
  obtain ⟨D,V,π,hπ,k,p,z,-,hb,hxy⟩ := s.generic B bad
  obtain ⟨a,b,he⟩ := s.realize_edge m hi ha t hu hv hπ p z hxy (fun i => (hb i).1)
  obtain ⟨i,hi⟩ := he.exists
  exact (hb i).2 ⟨a,b,hi⟩

end ES.Spine
