import ES.AxisTaylor
import ES.ConsistentAxes
import ES.TaylorPath
import ER.FormFrame

/-! # Matched edge lifts along first-order vertex arcs (§5)

Translate the two independent coordinates using their dual derivations.
On a shared vertex the initial lifts agree on the algebraic axis. The
uniqueness of an algebraic Taylor lift preserves that agreement throughout
the arc, while the edge labels are recovered at its origin.
-/
noncomputable section
namespace ES.Sheet
open IntermediateField PowerSeries

variable {Ω S : Type} [Field Ω] [Field S] [Algebra Ω S] {L : ℕ}

/-- The straight formal arc starting at a vertex value. -/
def arc (v : Vertex L → Ω) (u : Vertex L → S) (i : Vertex L) : PowerSeries S :=
  C (algebraMap Ω S (v i)) + X * C (u i)

@[simp] theorem arc_constant (v : Vertex L → Ω) (u : Vertex L → S) (i : Vertex L) :
    constantCoeff (arc v u i) = algebraMap Ω S (v i) := by simp [arc]

variable [Algebra ℂ Ω] [Algebra ℂ S] [IsScalarTower ℂ Ω S]

private theorem substitute_second {J : Type} [Field J] [Algebra ℂ J]
    (D U : Derivation ℂ J J) (ρ : J →ₐ[ℂ] Ω)
    {v w : PowerSeries S} (hv : constantCoeff v = 0) (hw : constantCoeff w = 0)
    {a : J} (h₁ : D a = 0) (h₂ : U a = 1) :
    Taylor.substitute D U ρ hv hw a = C (algebraMap Ω S (ρ a)) + w := by
  have he : Taylor.expand D U ρ a = C (C (ρ a)) + X := by
    change Taylor.series U (Taylor.oneParameter D ρ) a = _
    rw [Taylor.series_linear U _ h₂]
    exact congrArg (fun b => C b + X) (Taylor.series_constant D ρ h₁)
  rw [Taylor.substitute_apply,he,map_add,Taylor.evaluate_C,Taylor.evaluate_C,Taylor.evaluate_X]
  rfl


theorem taylor {F : Poly} (m : Sheet F) (hi : Irreducible F) (ha : AllVariables F)
    {v : Vertex L → Ω} {z : Cuts.Edge L → Ω} (hm : m.Matches v z) (u : Vertex L → S) :
    ∃ f : Cuts.Edge L → m.J →ₐ[ℂ] PowerSeries S,
      (∀ e, f e (m.p 0) = arc v u (Deform.first e)) ∧
      (∀ e, f e (m.p 1) = arc v u (Deform.second e)) ∧
      (∀ e, constantCoeff (f e (m.p 2)) = algebraMap Ω S (z e)) ∧
      (∀ e e', Deform.first e = Deform.first e' → ∀ t : m.J,
        IsAlgebraic (adjoin ℂ {m.p 0}) t → f e t = f e' t) ∧
      (∀ e e', Deform.second e = Deform.second e' → ∀ t : m.J,
        IsAlgebraic (adjoin ℂ {m.p 1}) t → f e t = f e' t) := by
  obtain ⟨ψ,hx,hy,hz,h₀,h₁⟩ := hm
  have hb := m.axes_basis hi ha
  obtain ⟨D,hD,_⟩ := ER.FormFrame.exists_derivation hb (![1,0] : Fin 2 → m.J)
  obtain ⟨U,hU,_⟩ := ER.FormFrame.exists_derivation hb (![0,1] : Fin 2 → m.J)
  have h (i : Vertex L) : constantCoeff (X * C (u i)) = 0 := by simp
  let f := fun e => Taylor.substitute D U (ψ e) (h (Deform.first e)) (h (Deform.second e))
  have hfx (e) : f e (m.p 0) = arc v u (Deform.first e) := by
    unfold f arc
    rw [Taylor.substitute_y (y := m.p 0) D U _ _ _ (hD 0) (hU 0),hx]
  have hfy (e) : f e (m.p 1) = arc v u (Deform.second e) := by
    unfold f arc
    rw [substitute_second (a := m.p 1) D U _ _ _ (hD 1) (hU 1),hy]
  have hc (e) (t : m.J) : constantCoeff (f e t) = algebraMap Ω S (ψ e t) :=
    Taylor.substitute_const _ _ _ _ _ _
  refine ⟨f,hfx,hfy,fun e => by rw [hc,hz],?_,?_⟩
  · intro e e' he
    apply axis_taylor
    · rw [hfx,hfx,he]
    · intro t ht
      rw [hc,hc,h₀ e e' he t ht]
  · intro e e' he
    apply axis_taylor
    · rw [hfy,hfy,he]
    · intro t ht
      rw [hc,hc,h₁ e e' he t ht]

end ES.Sheet
