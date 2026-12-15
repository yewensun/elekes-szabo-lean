import ES.DeformDirect
import ES.Place
import ES.ImplicitBranch

/-!
# Section 6. From ramification coordinates to general type

This version uses the valuation ring itself. In particular no regularity
of the original third coordinate at the chosen place is required.
-/

noncomputable section
namespace ES.Branch.Coordinates
open ES.Cuts IntermediateField UniformBombieriLang.BirationalTypes MvPolynomial
variable {k E K : Type} [Field E] [Field k] [Field K] [Algebra ℂ E] [Algebra ℂ k] [Algebra ℂ K]
    {O : ValuationSubring E} [Algebra ℂ O] {p : Fin 3 → E} {L : ℕ}

def data (c : Coordinates O k p) : ES.Deform.Branch k where
  b := MvPolynomial.map (algebraMap ℂ k) c.b
  x₀ := c.σ c.x
  y₀ := c.σ c.y
  a₀ := c.σ c.a
  r := c.r
  ram := c.ram
  onCurve := by
    rw [aeval_map_algebraMap, ← local_eval, c.relation, map_mul, map_pow, c.σW,
      zero_pow (by have := c.ram; omega), mul_zero]
  unit := (c.unit.map c.σ).ne_zero
  smoothX := by rw [pderiv_map, aeval_map_algebraMap]; exact c.smoothX
  smoothY := by rw [pderiv_map, aeval_map_algebraMap]; exact c.smoothY

omit [Algebra ℂ E] in
theorem taylor (c : Coordinates O k p) : ES.Deform.TaylorLift O c.σ c.x c.y c.W c.data :=
  c.data.taylorLift c.D c.U c.σ (b := c.b) (a := c.a) rfl rfl rfl rfl c.σW
    c.relation c.Dy c.Uy c.DW c.UW

/-- Transfer in the function field of any compatible component finite
over the vertex variables. Both general type principles are explicit. -/
theorem transfer [IsDiscreteValuationRing O] [IsScalarTower ℂ O E]
    (c : Coordinates O k p) (spec : ER.SpecialGT) (desc : ER.DescendGT)
    (v : Vertex L → K) (w : Edge L → K)
    (hc : ES.Deform.Compatible O c.σ c.x c.y c.W v w)
    (hf : FiniteDimensional (adjoin ℂ (Set.range v)) K) :
    GeneralType (ES.Deform.boundaryField ℂ v) K :=
  ES.Deform.direct spec desc O c.σ c.x c.y c.W c.uniformizer c.data c.taylor v w hc hf

end ES.Branch.Coordinates
