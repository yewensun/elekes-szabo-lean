import ES.Mixed
import ER.LogFrame

/-!
# A valuative route to the curvature obstruction, Section 4

Instead of splitting a product cover one can work on the curve over ℂ(x).
At a place of this curve we show that ∂x log(∂x z / ∂y z) is integral
unless one of the projections has mixed ramification.
-/

noncomputable section
namespace ES.Branch
open ER.DiscreteOrder MvPolynomial

variable {E : Type} [Field E] [Algebra ℂ E] {O : ValuationSubring E}
  {x y z t : E}

/-- Properties needed of a divisor. The second property is boundedness of
the poles of differentials of regular functions. The last one expresses
separability of the residue extension over any nonconstant residue. -/
structure CurvePlace (O : ValuationSubring E) [IsDiscreteValuationRing O] : Prop where
  const : ∀ c : ℂ, algebraMap ℂ E c ∈ O
  bounded : ∀ D : Derivation ℂ E E, ∃ b : ℤ, ∀ a ∈ O, w O (D a) ≤ b
  residue : ∀ x, Varies O x → ∀ u ∈ O, ∃ P : MvPolynomial (Fin 2) ℂ,
    O.valuation (aeval ![x,u] P) < 1 ∧ O.valuation (aeval ![x,u] (pderiv 1 P)) = 1

def Regular (O : ValuationSubring E) (D : Derivation ℂ E E) : Prop :=
  ∀ u ∈ O, D u ∈ O

theorem chain (D : Derivation ℂ E E) (x y : E) (P : MvPolynomial (Fin 2) ℂ) :
    D (aeval ![x,y] P) =
      D x * aeval ![x,y] (pderiv 0 P) + D y * aeval ![x,y] (pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [D.map_algebraMap]
  | add P Q hp hq =>
    simp only [map_add,hp,hq]
    ring
  | mul_X P j hp =>
    fin_cases j <;>
      simp [pderiv_X,D.leibniz,smul_eq_mul,hp] <;> ring

variable [IsDiscreteValuationRing O]
variable {D : Derivation ℂ E E}

theorem CurvePlace.eval_mem (hO : CurvePlace O) (hx : x ∈ O) (hy : y ∈ O)
    (P : MvPolynomial (Fin 2) ℂ) : aeval ![x,y] P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hO.const a
  | add P Q hp hq => rw [map_add]; exact O.add_mem _ _ hp hq
  | mul_X P j hp =>
    rw [map_mul,aeval_X]
    apply O.mul_mem _ _ hp
    fin_cases j
    · exact hx
    · exact hy

omit [Algebra ℂ E] [IsDiscreteValuationRing O] in
private theorem small_mul (hx : O.valuation x < 1) (hy : y ∈ O) :
    O.valuation (x * y) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hy)).trans_lt hx

omit [Algebra ℂ E] [IsDiscreteValuationRing O] in
private theorem small_add (hx : O.valuation x < 1) (hy : O.valuation y < 1) :
    O.valuation (x + y) < 1 :=
  (O.valuation.map_add x y).trans_lt (max_lt hx hy)

theorem CurvePlace.small_chain (hO : CurvePlace O) (hx : x ∈ O) (hy : y ∈ O)
    (hdx : O.valuation (D x) < 1) (hdy : O.valuation (D y) < 1)
    (P : MvPolynomial (Fin 2) ℂ) : O.valuation (D (aeval ![x,y] P)) < 1 := by
  rw [chain]
  exact small_add (small_mul hdx (hO.eval_mem hx hy _))
    (small_mul hdy (hO.eval_mem hx hy _))

theorem CurvePlace.residue_zero (hO : CurvePlace O) (hx : Varies O x)
    (hdx : O.valuation (D x) < 1) (ht : ∀ a, O.valuation a < 1 → O.valuation (D a) < 1)
    (u : E) (hu : u ∈ O) : O.valuation (D u) < 1 := by
  obtain ⟨P,hp,hq⟩ := hO.residue x hx u hu
  have h := ht _ hp
  rw [chain] at h
  have e := (O.valuation.map_sub _ _).trans_lt
    (max_lt h (small_mul hdx (hO.eval_mem hx.1 hu (pderiv 0 P))))
  rwa [add_sub_cancel_left,map_mul,hq,mul_one] at e

def Tangent (O : ValuationSubring E) (D : Derivation ℂ E E) : Prop :=
  ∀ a : E, D a / a ∈ O

omit [IsDiscreteValuationRing O] in
theorem Tangent.small (ht : Tangent O D) (a : E) (ha : O.valuation a < 1) :
    O.valuation (D a) < 1 := by
  by_cases h : a = 0
  · simp [h]
  simpa [mul_div_cancel₀ _ h] using small_mul ha (ht a)

private theorem log_eq (hreg : Regular O D) {π : O} (hπ : Irreducible π)
    {a : E} (ha : a ≠ 0) :
    ∃ b ∈ O, D a / a = b + ((-w O a : ℤ) : E) / (π : E) * D (π : E) := by
  obtain ⟨u,hu⟩ := unit_factor O ha hπ
  have hπ0 : (π:E) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  have hu0 : ((u:O):E) ≠ 0 := fun h => u.ne_zero (Subtype.ext h)
  have hi : (((u:O):E)⁻¹) ∈ O := by
    apply O.mem_of_valuation_le_one
    rw [map_inv₀,O.valuation_unit,inv_one]
  refine ⟨D ((u:O):E) / ((u:O):E), ?_, ?_⟩
  · rw [div_eq_mul_inv]; exact O.mul_mem _ _ (hreg _ (u:O).property) hi
  · conv_lhs => rw [hu]
    exact ER.LogFrame.log_deriv_unit_pow D hu0 hπ0 _

theorem Regular.dichotomy (hO : CurvePlace O) (hreg : Regular O D) :
    Tangent O D ∨ ∀ a : E, w O a ≠ 0 → w O (D a / a) = 1 := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hπ0 : (π:E) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  have hmem := (O.valuation_le_one_iff _).mpr (hreg _ π.property)
  rcases hmem.lt_or_eq with hs | he
  · left
    intro a
    by_cases ha : a = 0
    · simp [ha]
    obtain ⟨b,hb,h⟩ := log_eq hreg hπ ha
    rw [h,mul_comm (_ / _),← mul_div_assoc,mul_comm,mul_div_assoc]
    apply O.add_mem _ _ hb
    apply O.mul_mem _ _
    · simp
    by_cases hd : D (π:E) = 0
    · simp [hd]
    rw [← w_nonpos_iff,w_div O hd hπ0,w_uniformizer O hπ]
    have hm := (w_lt_zero_iff O hd).mpr (O.mem_nonunits_iff.mpr hs)
    omega
  · right
    intro a ha
    have ha0 : a ≠ 0 := fun h => ha (by simp [h])
    obtain ⟨b,hb,h⟩ := log_eq hreg hπ ha0
    have hd := O.valuation.ne_zero_iff.mp (he.symm ▸ one_ne_zero)
    let : CharZero E := Algebra.charZero_of_charZero ℂ E
    have hc : ((-w O a : ℤ) : E) ≠ 0 := Int.cast_ne_zero.mpr (neg_ne_zero.mpr ha)
    have hc' : w O ((-w O a : ℤ) : E) = 0 := by
      simpa using w_const O hO.const ((-w O a : ℤ) : ℂ)
    have hh : w O (((-w O a : ℤ) : E) / (π:E) * D (π:E)) = 1 := by
      rw [w_mul O (div_ne_zero hc hπ0) hd,w_div O hc hπ0,hc',w_uniformizer O hπ,
        (w_eq_zero_iff O hd).mpr he]
      norm_num
    rw [h,w_add_eq_of_lt O (mul_ne_zero (div_ne_zero hc hπ0) hd) _,hh]
    rw [hh]
    exact ((w_nonpos_iff O _).mpr hb).trans_lt (by decide)

end ES.Branch
