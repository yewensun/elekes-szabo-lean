import ER.GeometryTools
namespace ER
open IntermediateField UniformBombieriLang.BirationalTypes MvPolynomial

def DescendGT : Prop :=
  ∀ (k F L K : Type) [Field k] [CharZero k] [Field F] [Field L] [Field K]
    [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k K]
    (j : K →ₐ[k] L), (⊤ : IntermediateField k K).FG →
      adjoin F (Set.range j) = ⊤ → Algebra.trdeg F L = Algebra.trdeg k K →
      GeneralType F L → GeneralType k K
end ER
