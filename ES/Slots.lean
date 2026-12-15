import ES.Spine

/-!
# Finitely many labels for algebraic lifts of a vertex

A rational function of one vertex can be evaluated using the chosen lifts of
the constants and the vertex value. This construction is compatible with any
embedding into a finer field of germs. For algebraic elements, enumerate the
roots of a polynomial obtained from these rational functions. Each index
needs only a fixed finite number of slots. Ultrafiltration lets us use one
slot throughout a large set of indices.
-/

namespace ES.Spine

open Filter IntermediateField Polynomial
noncomputable section
variable {I : Type} (s : Spine I) {J : Type} [Field J] [Algebra ℂ J]

private theorem specialize_rational (x a : J) (ha : a ∈ adjoin ℂ ({x} : Set J)) :
    ∃ f : I → ℂ → ℂ, ∀ {D : Type} (V : Ultrafilter D) (π : D → I)
      (g : J →+* Germ (V : Filter D) ℂ),
      (∀ b : ℂ, g (algebraMap ℂ J b) = Germ.ofFun (s.c b ∘ π)) →
      ∀ u : D → ℂ, g x = Germ.ofFun u →
        g a = Germ.ofFun (fun d => f (π d) (u d)) := by
  induction ha using IntermediateField.adjoin_induction with
  | mem a ha =>
    have : a = x := ha
    subst a
    exact ⟨fun _ z => z, fun _ _ _ _ _ h => h⟩
  | algebraMap a =>
    exact ⟨fun i _ => s.c a i, fun _ _ _ hg _ _ => hg a⟩
  | add a b _ _ ha hb =>
    obtain ⟨f,hf⟩ := ha
    obtain ⟨k,hk⟩ := hb
    refine ⟨fun i z => f i z + k i z, ?_⟩
    intro D V π g hg u hu
    rw [map_add, hf V π g hg u hu, hk V π g hg u hu]
    rfl
  | mul a b _ _ ha hb =>
    obtain ⟨f,hf⟩ := ha
    obtain ⟨k,hk⟩ := hb
    refine ⟨fun i z => f i z * k i z, ?_⟩
    intro D V π g hg u hu
    rw [map_mul, hf V π g hg u hu, hk V π g hg u hu]
    rfl
  | inv a _ ha =>
    obtain ⟨f,hf⟩ := ha
    refine ⟨fun i z => (f i z)⁻¹, ?_⟩
    intro D V π g hg u hu
    rw [map_inv₀, hf V π g hg u hu]
    rfl

private theorem specialize_polynomial (x : J) (P : Polynomial (adjoin ℂ ({x} : Set J))) :
    ∃ (n : ℕ) (Q : I → ℂ → Polynomial ℂ), (∀ i a, (Q i a).natDegree ≤ n) ∧
      ∀ {D : Type} (V : Ultrafilter D) (π : D → I)
        (g : J →+* Germ (V : Filter D) ℂ),
        (∀ b : ℂ, g (algebraMap ℂ J b) = Germ.ofFun (s.c b ∘ π)) →
        ∀ u : D → ℂ, g x = Germ.ofFun u →
        ∀ (t : J) (v : D → ℂ), g t = Germ.ofFun v →
          g (aeval t P) = Germ.ofFun (fun d => (Q (π d) (u d)).eval (v d)) := by
  induction P using Polynomial.induction_on' with
  | add P R hp hr =>
    obtain ⟨m,Q,hQ,hq⟩ := hp
    obtain ⟨n,S,hS,hs⟩ := hr
    refine ⟨max m n, fun i a => Q i a + S i a,
      fun i a => (natDegree_add_le _ _).trans (max_le_max (hQ i a) (hS i a)), ?_⟩
    intro D V π g hg u hu t v hv
    simp only [map_add, eval_add, hq V π g hg u hu t v hv, hs V π g hg u hu t v hv]
    rfl
  | monomial m a =>
    obtain ⟨f,hf⟩ := s.specialize_rational x a a.property
    refine ⟨m, fun i z => monomial m (f i z), fun _ _ => natDegree_monomial_le _, ?_⟩
    intro D V π g hg u hu t v hv
    rw [aeval_monomial, map_mul, map_pow, hv]
    simp only [eval_monomial]
    change g a.val * _ = _
    rw [hf V π g hg u hu]
    rfl

private theorem index_roots {n : ℕ} (P : Polynomial ℂ) (hn : P.natDegree ≤ n) :
    ∃ f : Fin n → ℂ, ∀ z, P ≠ 0 → P.eval z = 0 → ∃ j, z = f j := by
  classical
  let A := P.roots.toFinset
  have h : Fintype.card A ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact P.roots.toFinset_card_le.trans ((card_roots' P).trans hn)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨Function.extend e Subtype.val (fun _ => 0), ?_⟩
  intro z hP hz
  have hmem : z ∈ A := Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hz)
  exact ⟨e ⟨z,hmem⟩, (e.injective.extend_apply Subtype.val (fun _ => (0 : ℂ)) ⟨z,hmem⟩).symm⟩

private theorem represent {D : Type} {V : Ultrafilter D} (a : Germ (V : Filter D) ℂ) :
    ∃ v : D → ℂ, a = Germ.ofFun v :=
  Germ.inductionOn a (fun v => ⟨v, rfl⟩)

private theorem slot_one (x t : J)
    (ht : IsAlgebraic (adjoin ℂ ({x} : Set J)) t) :
    ∃ (r : ℕ) (f : I → ℂ → Fin r → ℂ),
      ∀ {D : Type} (V : Ultrafilter D) (π : D → I)
        (g : J →+* Germ (V : Filter D) ℂ),
        (∀ b : ℂ, g (algebraMap ℂ J b) = Germ.ofFun (s.c b ∘ π)) →
        ∀ u : D → ℂ, g x = Germ.ofFun u →
          ∃ j, g t = Germ.ofFun (fun d => f (π d) (u d) j) := by
  obtain ⟨P,hP,hpt⟩ := ht
  obtain ⟨n,Q,hQ,heval⟩ := s.specialize_polynomial x P
  choose f hf using fun i z => index_roots (Q i z) (hQ i z)
  refine ⟨n,f,?_⟩
  intro D V π g hg u hu
  have test : ∃ b : J, aeval b P ≠ 0 := by
    by_contra! he
    apply hP
    apply Polynomial.funext
    intro b
    have h := he (algebraMap (adjoin ℂ ({x} : Set J)) J b)
    rw [aeval_algebraMap_apply_eq_algebraMap_eval, map_eq_zero] at h
    rw [h, eval_zero]
  obtain ⟨b,hb⟩ := test
  obtain ⟨w,hw⟩ := represent (g b)
  have hne : ∀ᶠ d in (V : Filter D), (Q (π d) (u d)).eval (w d) ≠ 0 := by
    apply Ultrafilter.eventually_not.mpr
    intro h
    have he : g (aeval b P) = 0 := (heval V π g hg u hu b w hw).trans (Germ.coe_eq.mpr h)
    exact hb ((map_eq_zero g).mp he)
  obtain ⟨v,hv⟩ := represent (g t)
  have hzero : ∀ᶠ d in (V : Filter D), (Q (π d) (u d)).eval (v d) = 0 := by
    apply Germ.coe_eq.mp
    rw [← heval V π g hg u hu t v hv, hpt, map_zero]
    rfl
  have hev : ∀ᶠ d in (V : Filter D), ∃ j, v d = f (π d) (u d) j := by
    filter_upwards [hne, hzero] with d hn' he
    exact hf _ _ _ (fun hz => hn' (by rw [hz,eval_zero])) he
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp hev
  exact ⟨j, hv.trans (Germ.coe_eq.mpr hj)⟩

/-- A finite tuple of algebraic lifts has a uniform finite set of labels.
The proof also works for algebraic x because each embedding preserves
the nonvanishing of the polynomial tested at an auxiliary field point. -/
theorem slots (x : J) (_hx : Transcendental ℂ x) (T : Finset J)
    (hT : ∀ t ∈ T, IsAlgebraic (IntermediateField.adjoin ℂ {x}) t) :
    ∃ r slots, s.Assignment x T r slots := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨1, fun _ _ _ _ => 0, ?_⟩
    intro D V π hπ g hg u hu
    exact ⟨0, by simp⟩
  | @insert t T _ ih =>
    obtain ⟨r,f,hf⟩ := s.slot_one x t (hT t (Finset.mem_insert_self _ _))
    obtain ⟨m,k,hk⟩ := ih fun y hy => hT y (Finset.mem_insert_of_mem hy)
    let idx : Fin (r*m) → Fin r × Fin m := finProdFinEquiv.symm
    refine ⟨r*m, fun i a j y => if y = t then f i a (idx j).1 else k i a (idx j).2 y, ?_⟩
    intro D V π hπ g hg u hu
    obtain ⟨j,hj⟩ := hf V π g hg u hu
    obtain ⟨l,hl⟩ := hk V π hπ g hg u hu
    refine ⟨finProdFinEquiv (j,l), ?_⟩
    intro y hy
    by_cases h : y = t
    · subst y
      simpa [idx] using hj
    · simpa [idx, h] using hl y ((Finset.mem_insert.mp hy).resolve_left h)

end
end ES.Spine
