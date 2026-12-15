import ES.Lang
import ER.GeometryTools

/-! Relative Lang covering, allowing projection away from edge labels. -/
noncomputable section
namespace ES
open Filter MvPolynomial IntermediateField
open UniformBombieriLang UniformBombieriLang.BirationalTypes
open UniformBombieriLang.DynamicalSetting UniformBombieriLang.UniformBounds.GeneralPosition

structure Family (ι ρ : Type) (n : ℕ) where
  Y : Set (ι ⊕ Fin n → ℂ)
  proj : ρ → ι ⊕ Fin n

namespace Family
variable {ι ρ : Type} {n : ℕ} (f : Family ι ρ n)

def fiber (s : ι → ℂ) : Set (Fin n → ℂ) := {x | Sum.elim s x ∈ f.Y}

def image : Set (ρ → ℂ) := (fun y => y ∘ f.proj) '' f.Y

def Test (P : MvPolynomial ρ ℂ) : Prop := ∃ v ∈ f.image, eval v P ≠ 0

/-- General type of the function field over the actual parameter field. -/
def GenericGT : Prop :=
  ∀ (E : Type) [Field E] [Algebra ℂ E] (s : ι → E) (x : Fin n → E),
    (∀ P ∈ vanishingIdeal ℂ f.Y, aeval (Sum.elim s x) P = 0) →
    (∀ P, f.Test P → aeval ((Sum.elim s x) ∘ f.proj) P ≠ 0) →
    let T := adjoin ℂ (Set.range s)
    GeneralType T (adjoin T (Set.range x))

def Bad (B : ℕ) (s : ι → ℂ) (x : Fin n → ℂ) : Prop :=
  ∃ Z, Irred (f.fiber s) Z ∧ CutOutInWeight B Z ∧ ¬ ER.HasCoordinateForms Z ∧ x ∈ Z

theorem sub_fiber {s : ι → ℂ} {Z : Set (Fin n → ℂ)} (hi : Irred (f.fiber s) Z) :
    Z ⊆ f.fiber s := by
  obtain ⟨T, he⟩ := hi.1
  rw [he]
  exact fun _ h => h.1

/-- Restrict forms to a moving subvariety via its function field. -/
theorem moving (res : ER.RestrictGT) {F E : Type} [Field F] [Field E]
    [Algebra ℂ F] [Algebra ℂ E] [Algebra F E] [IsScalarTower ℂ F E]
    (s : ι → F) (x : Fin n → E) (hx : adjoin F (Set.range x) = ⊤)
    (hg : let T := adjoin ℂ (Set.range (algebraMap F E ∘ s))
          GeneralType T (adjoin T (Set.range x))) :
    GeneralType F E := by
  let T := adjoin ℂ (Set.range (algebraMap F E ∘ s))
  let e := IsScalarTower.toAlgHom ℂ F E
  have hle : T ≤ e.fieldRange := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨s i,rfl⟩
  let l := (AlgEquiv.ofInjectiveField e).symm.toAlgHom.comp (inclusion hle)
  have hi (a : T) : algebraMap F E (l a) = (a : E) := by
    exact congrArg Subtype.val ((AlgEquiv.ofInjectiveField e).apply_symm_apply (inclusion hle a))
  let : Algebra T F := l.toRingHom.toAlgebra
  let : IsScalarTower T F E := IsScalarTower.of_algebraMap_eq fun a => (hi a).symm
  let M := adjoin T (Set.range x)
  have ht : adjoin F (Set.range M.val) = ⊤ := by
    apply top_unique
    rw [← hx]
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact subset_adjoin _ _ ⟨⟨x i, subset_adjoin T _ (Set.mem_range_self i)⟩, rfl⟩
  refine res T F E M M.val hg ?_ ?_
  · rw [← hx]
    exact fg_adjoin_of_finite (Set.finite_range x)
  · rw [ht]
    constructor
    intro a
    exact isAlgebraic_algebraMap (⟨a,mem_top⟩ : (⊤ : IntermediateField F E))

variable {I : Type} (U : Ultrafilter I)
abbrev Ultra := Germ (U : Filter I) ℂ

def lift {τ : Type} (z : I → τ → ℂ) (i : τ) : Ultra U := Germ.ofFun (fun t => z t i)

def diagonal : ℂ →+* Ultra U where
  toFun a := Germ.ofFun (fun _ => a)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

scoped instance complexAlg : Algebra ℂ (Ultra U) := (diagonal U).toAlgebra

theorem lift_eval {τ : Type} (z : I → τ → ℂ) (P : MvPolynomial τ ℂ) :
    aeval (lift U z) P = (Germ.ofFun (fun i => eval (z i) P) : Ultra U) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C,eval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]; rfl
  | mul_X p i hp => simp only [map_mul, hp, eval_X, aeval_X]; rfl

theorem lift_sum (s : I → ι → ℂ) (x : I → Fin n → ℂ) :
    lift U (fun i => Sum.elim (s i) (x i)) = Sum.elim (lift U s) (lift U x) := by
  funext i
  cases i <;> rfl

def plug {F : Type} [Field F] [Algebra ℂ F] (s : ι → F) :
    MvPolynomial (ι ⊕ Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) F :=
  aeval (Sum.elim (C ∘ s) X)

theorem plug_eval {F E : Type} [Field F] [Field E] [Algebra ℂ F] [Algebra ℂ E]
    [Algebra F E] [IsScalarTower ℂ F E] (s : ι → F) (x : Fin n → E)
    (P : MvPolynomial (ι ⊕ Fin n) ℂ) :
    aeval x (plug s P) = aeval (Sum.elim (algebraMap F E ∘ s) x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [plug, aeval_C, IsScalarTower.algebraMap_apply ℂ F (MvPolynomial (Fin n) F),
      algebraMap_eq, IsScalarTower.algebraMap_apply ℂ F E]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul]
    cases i <;> simp [plug]

theorem lift_plug (s : I → ι → ℂ) (x : I → Fin n → ℂ) (P : MvPolynomial (ι ⊕ Fin n) ℂ) :
    eval (lift U x) (plug (lift U s) P) = 0 ↔
      ∀ᶠ i in (U : Filter I), eval (Sum.elim (s i) (x i)) P = 0 := by
  rw [← aeval_eq_eval, plug_eval, show (algebraMap (Ultra U) (Ultra U) ∘ lift U s) = lift U s from rfl,
    ← lift_sum, lift_eval]
  exact Germ.coe_eq

end Family
end ES
