import ES.Spine
import ES.GenericGerm

/-! Pull a generic surface back to an ultrafilter on a family of marked points. -/
noncomputable section
open MvPolynomial Filter
namespace ES.Spine
variable {I D τ : Type} (s : Spine I) {V : Ultrafilter D} {π : D → I}

abbrev G {A : Type} (U : Ultrafilter A) := Germ (U : Filter A) ℂ

def pull (h : Tendsto π (V : Filter D) (s.U : Filter I)) : G s.U →+* G V where
  toFun a := a.compTendsto π h
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by
    induction x using Germ.inductionOn with | _ x =>
      induction y using Germ.inductionOn with | _ y => rfl
  map_mul' x y := by
    induction x using Germ.inductionOn with | _ x =>
      induction y using Germ.inductionOn with | _ y => rfl

def base (h : Tendsto π (V : Filter D) (s.U : Filter I)) := (s.pull h).comp s.emb

theorem base_apply (h : Tendsto π (V : Filter D) (s.U : Filter I)) (a : ℂ) :
    s.base h a = Germ.ofFun (s.c a ∘ π) := by
  rw [base, RingHom.comp_apply, s.rep]
  rfl

def val {D : Type} (V : Ultrafilter D) (x : D → τ → ℂ) (j : τ) : G V :=
  Germ.ofFun (fun i => x i j)

theorem transfer (h : Tendsto π (V : Filter D) (s.U : Filter I))
    (P : MvPolynomial τ (I → ℂ)) (x : D → τ → ℂ) :
    eval (val V x) (P.map (Germ.coeRingHom (s.U : Filter I)) |>.map (s.pull h)) =
      (Germ.ofFun (fun i => eval (x i) (P.map (Generic.specialize (π i)))) : G V) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [map_C,eval_C]; rfl
  | add p q hp hq => simp only [map_add,hp,hq]; rfl
  | mul_X p j hp => simp only [map_mul,map_X,eval_X,hp]; rfl

theorem holds (h : Tendsto π (V : Filter D) (s.U : Filter I)) (x : D → Fin 3 → ℂ) :
    eval₂ (s.base h) (val V x) s.F =
      Germ.ofFun (fun i => eval (x i) (s.equation (π i))) := by
  obtain ⟨P,hP,hq⟩ := s.realizes
  rw [base, ← eval_map, ← MvPolynomial.map_map, ← hP, transfer]
  simp only [Generic.specialize,hq]
