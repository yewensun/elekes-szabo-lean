import ES.GenericGerm
import ES.Mixed
import ER.GenericField

/-!
## The irreducible coefficient locus (§8)

The fixed finite exponent box encodes the coefficients of all degree ≤ d
surfaces. A Noetherian subsequence has a prime vanishing ideal and eventually
avoids every polynomial outside it. Over any escaping ultrafilter the germ of
its coefficient tuple is therefore a generic point of the same locus.
-/

noncomputable section
namespace ES.Generic

open MvPolynomial Filter
open ER.JointlyGeneric

abbrev Box (d : ℕ) := Fin 3 → Fin (d+1)
abbrev Mon := Fin 3 →₀ ℕ

def exponent {d : ℕ} (a : Box d) : Mon :=
  Finsupp.equivFunOnFinite.symm (fun j => (a j).val)

def box (d : ℕ) : Finset Mon := (Finset.univ : Finset (Box d)).image exponent

def coeffs (d : ℕ) (F : Poly) (a : Box d) := F.coeff (exponent a)

abbrev locus (d : ℕ) (F : ℕ → Poly) := vanishingIdeal ℂ (Set.range (coeffs d ∘ F))

def Dense (d : ℕ) (F : ℕ → Poly) : Prop :=
  (locus d F).IsPrime ∧ ∀ P : MvPolynomial (Box d) ℂ,
    (∀ i, eval (coeffs d (F i)) P = 0) ∨ ∀ᶠ i in atTop, eval (coeffs d (F i)) P ≠ 0

theorem extract (d : ℕ) (F : ℕ → Poly) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Dense d (F ∘ φ) := ER.generic_subsequence_prime (coeffs d ∘ F)

variable {d : ℕ} {F : ℕ → Poly}

theorem in_box {P : Poly} (hd : P.totalDegree ≤ d) : P.support ⊆ box d := by
  intro m hm
  have hb (j : Fin 3) : m j ≤ d := (le_degreeOf_of_mem_support j hm).trans
    ((degreeOf_le_totalDegree P j).trans hd)
  let a : Box d := fun j => ⟨m j, Nat.lt_succ_of_le (hb j)⟩
  refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
  apply Finsupp.equivFunOnFinite.injective
  unfold exponent
  rw [Equiv.apply_symm_apply]
  rfl

theorem coeffs_injective {P Q : Poly} (hp : P.totalDegree ≤ d)
    (hq : Q.totalDegree ≤ d) (he : coeffs d P = coeffs d Q) : P = Q := by
  apply MvPolynomial.ext
  intro m
  by_cases h : m ∈ box d
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
    exact congrFun he a
  rw [notMem_support_iff.mp (fun hh => h (in_box hp hh)), notMem_support_iff.mp (fun hh => h (in_box hq hh))]

/-- A common polynomial lift of the family, prior to taking germs. -/
def family (σ : Type) (d : ℕ) (F : ℕ → Poly) : MvPolynomial (Fin 3) (Index σ → ℂ) :=
  ∑ m ∈ box d, monomial m (fun t : Index σ => (F t.1).coeff m)

theorem family_coeff (σ : Type) (hd : ∀ i, (F i).totalDegree ≤ d) (m : Mon) :
    (family σ d F).coeff m = fun t => (F t.1).coeff m := by
  simp only [family, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split
  · rfl
  · next hm =>
    funext t
    exact (notMem_support_iff.mp (fun hh => hm (in_box (hd t.1) hh))).symm

variable {σ : Type}

theorem family_specialize (hd : ∀ i, (F i).totalDegree ≤ d) (t : Index σ) :
    (family σ d F).map (specialize t) = F t.1 := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_map, family_coeff σ hd]
  rfl

def model (d : ℕ) (F : ℕ → Poly) (U : Ultrafilter (Index σ)) :
    MvPolynomial (Fin 3) (Ultra U) := (family σ d F).map (germHom U)

theorem curvature_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial (Fin 3) R) :
    traceCurvature (P.map f) = (traceCurvature P).map f := by
  simp only [traceCurvature, pderiv_map, ← map_mul, ← map_sub]

/-- The algebraic tests on the generic polynomial. -/
def Tests {K : Type} [Field K] (d : ℕ) (P : MvPolynomial (Fin 3) K) : Prop :=
  Irreducible P ∧ (∀ i, pderiv i P ≠ 0) ∧ P.totalDegree ≤ d ∧ ¬ P ∣ traceCurvature P

variable (U : Ultrafilter (Index σ))

theorem model_coeff (hd : ∀ i, (F i).totalDegree ≤ d) (m : Mon) :
    (model d F U).coeff m = (Germ.ofFun (fun t => (F t.1).coeff m) : Ultra U) := by
  rw [model, coeff_map, family_coeff σ hd]
  rfl

theorem model_degree (hd : ∀ i, (F i).totalDegree ≤ d) : (model d F U).totalDegree ≤ d := by
  apply Finset.sup_le
  intro m hm
  obtain ⟨i, hi⟩ : ∃ i, (F i).coeff m ≠ 0 := by
    by_contra! h
    apply mem_support_iff.mp hm
    rw [model_coeff U hd]
    simp only [h]
    rfl
  exact (Finset.le_sup (f := fun s : Mon => s.sum fun _ e => e)
    (mem_support_iff.mpr hi)).trans (hd i)

theorem tests_model (h : ∀ i, Tests d (F i)) : Tests d (model d F U) := by
  have hd := fun i => (h i).2.2.1
  refine ⟨irreducible_of_eventually U _ ?_, fun j => pderiv_ne_of_eventually U _ j ?_,
    model_degree U hd, ?_⟩
  · exact Eventually.of_forall fun t => by rw [family_specialize hd]; exact (h t.1).1
  · exact Eventually.of_forall fun t => by rw [family_specialize hd]; exact (h t.1).2.1 j
  · unfold model
    rw [curvature_map]
    apply not_dvd_of_eventually
    exact Eventually.of_forall fun t => by
      rw [← curvature_map, family_specialize hd]
      exact (h t.1).2.2.2

/-- Exact kernel of the generic tuple. -/
theorem generic_coeffs (hg : Dense d F) (hu : Tendsto Prod.fst (U : Filter (Index σ)) atTop)
    (P : MvPolynomial (Box d) ℂ) : aeval (params (coeffs d ∘ F) U) P = 0 ↔ P ∈ locus d F := by
  rw [eval_params_zero_iff (c := coeffs d ∘ F) hg.2 hu]
  simp only [locus, mem_vanishingIdeal_iff, Set.forall_mem_range, aeval_eq_eval]

/-- The entries of the parameter tuple really are the coefficients of the model. -/
theorem coefficients_model (hd : ∀ i, (F i).totalDegree ≤ d) (a : Box d) :
    (model d F U).coeff (exponent a) = params (coeffs d ∘ F) U a := model_coeff U hd _

end ES.Generic
