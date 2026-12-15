import ES.PlaceBasis

/-!
# The branch equation at a mixed place (§6)

The residue extension is separable in characteristic zero. Choose a
relation with nonvanishing second partial. Applying the tangent
derivation to this relation proves that its first partial is a unit too.
-/

noncomputable section
namespace ES.Branch
open ER.DiscreteOrder IsLocalRing MvPolynomial

variable {E : Type} [Field E] [Algebra ℂ E] {O : ValuationSubring E}
    [IsDiscreteValuationRing O] [Algebra ℂ O] [IsScalarTower ℂ O E]

variable {k : Type} [Field k] [Algebra ℂ k]

/-- A coordinate chart at a geometric point of the divisor. The third
surface coordinate need not belong to the valuation ring. -/
structure Coordinates (O : ValuationSubring E) [Algebra ℂ O] (k : Type)
    [Field k] [Algebra ℂ k] (p : Fin 3 → E) where
  x : O
  y : O
  W : O
  a : O
  D : Derivation ℂ O O
  U : Derivation ℂ O O
  σ : O →ₐ[ℂ] k
  b : MvPolynomial (Fin 2) ℂ
  r : ℕ
  x_eq : (x:E) = p 0
  y_eq : (y:E) = p 1
  uniformizer : Irreducible W
  unit : IsUnit a
  ram : 2 ≤ r
  relation : aeval ![x,y] b = a * W ^ r
  Dy : D y = 1
  DW : D W = 0
  Uy : U y = 0
  UW : U W = 1
  local_map : IsLocalHom σ
  σW : σ W = 0
  smoothX : aeval ![σ x,σ y] (pderiv 0 b) ≠ 0
  smoothY : aeval ![σ x,σ y] (pderiv 1 b) ≠ 0

omit [Algebra ℂ E] [IsScalarTower ℂ O E] [IsDiscreteValuationRing O] in
theorem local_eval {R : Type} [CommRing R] [Algebra ℂ R] (f : O →ₐ[ℂ] R)
    (x y : O) (P : MvPolynomial (Fin 2) ℂ) :
    f (aeval ![x,y] P) = aeval ![f x,f y] P := by
  rw [comp_aeval_apply]
  congr 2
  funext i
  fin_cases i <;> rfl

omit [IsDiscreteValuationRing O] in
theorem local_coe (x y : O) (P : MvPolynomial (Fin 2) ℂ) :
    ((aeval ![x,y] P : O) : E) = aeval ![(x:E),(y:E)] P :=
  local_eval (IsScalarTower.toAlgHom ℂ O E) x y P

omit [IsDiscreteValuationRing O] in
theorem local_unit (x y : O) (P : MvPolynomial (Fin 2) ℂ)
    (h : O.valuation (aeval ![(x:E),(y:E)] P) = 1)
    (f : O →ₐ[ℂ] k) : aeval ![f x,f y] P ≠ 0 := by
  rw [← local_eval]
  apply IsUnit.ne_zero
  apply IsUnit.map f
  exact (O.valuation_eq_one_iff _).mpr (by rw [local_coe,h])

omit [Algebra ℂ O] [IsScalarTower ℂ O E] in
theorem first_unit {x y : E} (hO : CurvePlace O) (hx : x ∈ O) (hy : y ∈ O)
    {D : Derivation ℂ E E} (hd : Regular O D) (hdy : D y = 1) (ht : Tangent O D)
    {P : MvPolynomial (Fin 2) ℂ} (hb : O.valuation (aeval ![x,y] P) < 1)
    (hu : O.valuation (aeval ![x,y] (pderiv 1 P)) = 1) :
    O.valuation (aeval ![x,y] (pderiv 0 P)) = 1 := by
  apply ((O.valuation_le_one_iff _).mpr (hO.eval_mem hx hy _)).eq_of_not_lt
  intro h
  have h1 := ht.small _ hb
  rw [chain,hdy,one_mul] at h1
  have h2 : O.valuation (D x * aeval ![x,y] (pderiv 0 P)) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hd x hx))).trans_lt h
  have h3 := O.valuation.map_sub_lt h1 h2
  rw [add_sub_cancel_left,hu] at h3
  exact lt_irrefl _ h3

theorem coordinates {p : Fin 3 → E} (hdeg : Algebra.trdeg ℂ E ≤ Cardinal.mk (Fin 2))
    (hb : IsTranscendenceBasis ℂ ![p 0,p 1])
    (hO : CurvePlace O) (hr : Ramified O (p 0) (p 1))
    (σ : O →ₐ[ℂ] k) (hl : IsLocalHom σ) :
    Nonempty (Coordinates O k p) := by
  let x : O := ⟨p 0,hr.1.1⟩
  let y : O := ⟨p 1,hr.2.1.1⟩
  obtain ⟨W,hW⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨D,U,hDy,hDW,hUy,hUW,hD,hU,hT⟩ := local_dual (W := W) (y := y) hdeg hO hr.2.1 hW
  obtain ⟨d,hd⟩ := restrict_derivation D hD
  obtain ⟨v,hv⟩ := restrict_derivation U hU
  obtain ⟨P,hP,hPy⟩ := hO.residue (p 0) hr.1 (p 1) hr.2.1.1
  have hPx := first_unit hO hr.1.1 hr.2.1.1 hD hDy hT hP hPy
  have hn : aeval ![p 0,p 1] P ≠ 0 := by
    intro h
    have hp := algebraicIndependent_iff.mp hb.1 P h
    simp [hp] at hPy
  have hs := (w_lt_zero_iff O hn).mpr (O.mem_nonunits_iff.mpr hP)
  have hr' := hr.order O P hs
  obtain ⟨a,ha⟩ := unit_factor O hn hW
  let r := (-w O (aeval ![p 0,p 1] P)).toNat
  have he : (r : ℤ) = -w O (aeval ![p 0,p 1] P) := by unfold r; omega
  have hσ : σ W = 0 := by
    by_contra hn
    exact hW.not_isUnit (hl.map_nonunit W (isUnit_iff_ne_zero.mpr hn))
  refine ⟨⟨x,y,W,a,d,v,σ,P,r,rfl,rfl,hW,a.isUnit,by omega,?_,?_,?_,?_,?_,hl,hσ,
    local_unit x y _ hPx σ, local_unit x y _ hPy σ⟩⟩
  · apply Subtype.ext
    rw [local_coe]
    change aeval ![p 0,p 1] P = algebraMap O E ((a:O) * W^r)
    rw [map_mul,map_pow, ← zpow_natCast,he]
    exact ha
  · exact Subtype.ext ((hd y).trans hDy)
  · exact Subtype.ext ((hd W).trans hDW)
  · exact Subtype.ext ((hv y).trans hUy)
  · exact Subtype.ext ((hv W).trans hUW)

end ES.Branch

