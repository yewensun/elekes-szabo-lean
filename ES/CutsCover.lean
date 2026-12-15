import ES.CutsKummer

/-!
# The affine ring of a multi-root cover

The quotient is spanned by monomials with each exponent reduced modulo the
corresponding root degree. Their independent images give both a basis and
an embedding of the *whole* quotient into the splitting field.
-/

noncomputable section
namespace ES.Radicals

open Finset MvPolynomial

variable {E R : Type*} [CommRing R]
  (P : E → R) (r : E → ℕ)

/-- The simultaneous equations over the polynomial base. -/
def relations : Ideal (MvPolynomial E R) :=
  Ideal.span (Set.range fun i => X i ^ r i - C (P i))

abbrev Cover := MvPolynomial E R ⧸ relations P r

def root (e : E) : Cover P r := Ideal.Quotient.mk (relations P r) (X e)

theorem root_pow (i : E) : root P r i ^ r i = algebraMap R (Cover P r) (P i) := by
  unfold root
  rw [← map_pow]
  apply Ideal.Quotient.eq.mpr
  exact Ideal.subset_span ⟨i,rfl⟩

variable {P r} {K : Type*} [Field K] [Algebra R K] {z : E → K}

def specialize (hz : ∀ i, z i ^ r i = algebraMap R K (P i)) :
    Cover P r →ₐ[R] K :=
  Ideal.Quotient.liftₐ _ (aeval z) (by
    change relations P r ≤ RingHom.ker (aeval z)
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,map_sub,map_pow,aeval_X,aeval_C,hz,sub_self])

@[simp] theorem specialize_root (hz : ∀ i, z i ^ r i = algebraMap R K (P i)) (i : E) :
    specialize hz (root P r i) = z i :=
  aeval_X z i

variable [Fintype E]

theorem span_words (P : E → R) (hr : ∀ i, 0 < r i) :
    ⊤ ≤ Submodule.span R (Set.range (word r (root P r))) := by
  intro x hx
  clear hx
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective R (relations P r) x
  let q := Ideal.Quotient.mkₐ R (relations P r)
  induction p using MvPolynomial.induction_on' with
  | add p t hp ht => rw [map_add]; exact add_mem hp ht
  | monomial s a =>
    let t : ∀ i, Fin (r i) := fun i => ⟨s i % r i, Nat.mod_lt _ (hr i)⟩
    have he : q (monomial s a) =
        (a * ∏ i, P i ^ (s i / r i)) • word r (root P r) t := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), map_mul,
        map_prod, Algebra.smul_def (R := R) (A := Cover P r), map_mul, map_prod, mul_assoc, word, ← prod_mul_distrib]
      congr 1
      apply prod_congr rfl
      intro i _
      rw [map_pow,map_pow,← root_pow, ← pow_mul, ← pow_add]
      change root P r i ^ s i = root P r i ^ (r i * (s i / r i) + s i % r i)
      rw [Nat.div_add_mod]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t,rfl⟩)

theorem specialize_word (hz : ∀ i, z i ^ r i = algebraMap R K (P i))
    (s : ∀ i, Fin (r i)) : specialize hz (word r (root P r) s) = word r z s := by
  simp [word,map_prod]

theorem cover_basis (hr : ∀ i, 0 < r i) (hz : ∀ i, z i ^ r i = algebraMap R K (P i))
    (hi : LinearIndependent R (word r z)) :
    Nonempty (Module.Basis (∀ i, Fin (r i)) R (Cover P r)) ∧
    Function.Injective (specialize hz) := by
  classical
  have hzero : ∀ c : (∀ i, Fin (r i)) → R,
      specialize hz (∑ s, c s • word r (root P r) s) = 0 → ∀ i, c i = 0 := by
    intro c h
    simp only [map_sum, map_smul, specialize_word] at h
    exact Fintype.linearIndependent_iff.mp hi _ h
  have hl : LinearIndependent R (word r (root P r)) :=
    Fintype.linearIndependent_iff.mpr fun c h => hzero c (by rw [h,map_zero])
  refine ⟨⟨Module.Basis.mk hl (span_words P hr)⟩, ?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp (span_words P hr
    (show x ∈ (⊤ : Submodule R (Cover P r)) from trivial))
  simp [hzero c hx]


/-- Every prime gives an independent branch. The affine ring is a domain,
with no extra components over the branch locus. -/
theorem finite_free_domain (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    [IsDomain R] [WfDvdMonoid R] [Algebra k R]
    (hp : ∀ i, Prime (P i)) (hd : ∀ i j, i ≠ j → ¬ P i ∣ P j)
    (hr : ∀ i, 0 < r i) :
    IsDomain (Cover P r) ∧ Module.Free R (Cover P r) ∧ Module.Finite R (Cover P r) ∧
      Module.finrank R (Cover P r) = ∏ i, r i := by
  classical
  let F := FractionRing R
  let Ω := AlgebraicClosure F
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (algebraMap R Ω (P i)) (hr i)
  have hl := independent_words k F hp hd hr hz
  have hinj : Function.Injective (fun t : R => t • (1 : F)) := by
    simpa only [Algebra.smul_def, mul_one] using IsFractionRing.injective R F
  obtain ⟨⟨b⟩, h⟩ := cover_basis hr hz (hl.restrict_scalars hinj)
  exact ⟨Function.Injective.isDomain _ h, .of_basis b, .of_basis b,
    by simp [Module.finrank_eq_card_basis b, Fintype.card_pi]⟩

end ES.Radicals
