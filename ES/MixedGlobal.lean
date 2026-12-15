import ES.MixedField
import ES.MixedResidue
import ES.Pole
import ES.CurvatureCriterion

/-!
# No mixed ramification implies the group alternative (Section 4)

We prove the manuscript's implication directly on the function field.
If the curvature is nonzero, the first coordinate x and the logarithmic
x derivative q of the implicit slope form a transcendence basis. On the
curve over ℂ(x), q then has a pole. At this divisor the local slope
calculation forces a mixed ramification on one of the three projections.
-/

noncomputable section
namespace ES

open MvPolynomial ER.FormFrame Branch Curvature

variable {E : Type} [Field E] [Algebra ℂ E] {p : Fin 3 → E} {F : Poly}

private theorem chain3 (D : Derivation ℂ E E) (p : Fin 3 → E) (P : Poly) :
    D (aeval p P) = D (p 0) * aeval p (pderiv 0 P) +
      D (p 1) * aeval p (pderiv 1 P) + D (p 2) * aeval p (pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [D.map_algebraMap]
  | add P Q hp hq =>
    simp only [map_add,hp,hq]
    ring
  | mul_X P j hp =>
    fin_cases j <;>
      simp [pderiv_X,D.leibniz,smul_eq_mul,hp] <;> ring

private theorem differentiating (D : Derivation ℂ E E)
    (hF : aeval p F = 0) (hc : aeval p (pderiv 2 F) ≠ 0)
    (i : Fin 3) (hd : (i = 0 ∧ D (p 0) = 1 ∧ D (p 1) = 0) ∨
                     (i = 1 ∧ D (p 0) = 0 ∧ D (p 1) = 1)) :
    D (p 2) = -aeval p (pderiv i F) / aeval p (pderiv 2 F) ∧
    ∀ P : Poly, D (aeval p P) = aeval p (tangent F i P) / aeval p (pderiv 2 F) := by
  have ht (P : Poly) : D (aeval p P) =
      aeval p (pderiv i P) + D (p 2) * aeval p (pderiv 2 P) := by
    rcases hd with ⟨rfl,h₀,h₁⟩ | ⟨rfl,h₀,h₁⟩ <;> simp [chain3,h₀,h₁]
  have hz : D (p 2) = -aeval p (pderiv i F) / aeval p (pderiv 2 F) := by
    have h := ht F
    rw [hF,map_zero] at h
    exact (eq_div_iff hc).mpr (eq_neg_of_add_eq_zero_right h.symm)
  refine ⟨hz,fun P => ?_⟩
  rw [ht P,hz,tangent,map_sub,map_mul,map_mul]
  field_simp
  ring


private theorem trace_of_log (A B : Derivation ℂ E E)
    (hp : FieldModel F p) (hi : Irreducible F) (ha : AllVariables F)
    (ax : A (p 0) = 1) (ay : A (p 1) = 0) (bx : B (p 0) = 0) (by' : B (p 1) = 1) :
    A (p 2) ≠ 0 ∧ B (p 2) ≠ 0 ∧
    (B (A (A (p 2) / B (p 2)) / (A (p 2) / B (p 2))) = 0 → F ∣ traceCurvature F) := by
  have hF := (hp.1 F).mpr (dvd_refl _)
  have h (i) : aeval p (pderiv i F) ≠ 0 := fun he => not_dvd_pderiv hi ha i ((hp.1 _).mp he)
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  obtain ⟨az,da⟩ := differentiating A hF h₂ 0 (Or.inl ⟨rfl,ax,ay⟩)
  obtain ⟨bz,db⟩ := differentiating B hF h₂ 1 (Or.inr ⟨rfl,bx,by'⟩)
  have hs : A (p 2) / B (p 2) = aeval p (pderiv 0 F) / aeval p (pderiv 1 F) := by
    rw [az,bz]
    field_simp
  have hq : A (A (p 2) / B (p 2)) / (A (p 2) / B (p 2)) = aeval p (H F) / aeval p (K F) := by
    rw [hs,A.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,da,da]
    simp only [H,K,map_mul,map_sub]
    field_simp
  refine ⟨az.symm ▸ div_ne_zero (neg_ne_zero.mpr h₀) h₂,
    bz.symm ▸ div_ne_zero (neg_ne_zero.mpr h₁) h₂,?_⟩
  intro he
  have hk : aeval p (K F) ≠ 0 := by
    simp only [K,map_mul]; exact mul_ne_zero (mul_ne_zero h₂ h₀) h₁
  rw [hq,B.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,db,db] at he
  apply (hp.1 _).mp
  change aeval p (tangent F 1 (H F) * K F - H F * tangent F 1 (K F)) = 0
  rw [map_sub,map_mul,map_mul]
  field_simp at he
  linear_combination he


/-- Each mixed divisor of a coordinate plane gives the statement in the
corresponding orientation. -/
theorem FieldModel.mixed_orientation (hp : FieldModel F p)
    (O : ValuationSubring E) [IsDiscreteValuationRing O] (hO : CurvePlace O)
    (hr : Ramified O (p 0) (p 1) ∨ Ramified O (p 0) (p 2) ∨ Ramified O (p 1) (p 2)) :
    ∃ σ : Equiv.Perm (Fin 3), Mixed (MvPolynomial.rename σ F) := by
  have h (σ : Equiv.Perm (Fin 3)) (hr : Ramified O (p (σ.symm 0)) (p (σ.symm 1))) :
      Mixed (MvPolynomial.rename σ F) :=
    ⟨E, inferInstance, inferInstance, _, hp.rename σ, O, inferInstance, hO.const, hr⟩
  rcases hr with hr | hr | hr
  · exact ⟨1,h _ hr⟩
  · let σ := Equiv.swap (1 : Fin 3) 2
    exact ⟨σ,h σ (by rw [show σ.symm 0 = 0 by decide, show σ.symm 1 = 2 by decide]; exact hr)⟩
  · let σ := (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (1 : Fin 3) 2)
    exact ⟨σ,h σ (by rw [show σ.symm 0 = 1 by decide, show σ.symm 1 = 2 by decide]; exact hr)⟩


/-- Section 4, contrapositive. On a non-group surface some projection
has mixed ramification, even allowing the third coordinate to have poles. -/
theorem mixed_of_non_group (hi : Irreducible F) (ha : AllVariables F) (hn : ¬ GroupType F) :
    ∃ σ : Equiv.Perm (Fin 3), Mixed (MvPolynomial.rename σ F) := by
  obtain ⟨L, _, _, p, hp⟩ := fieldModel_exists hi
  have ht := hp.basis hi ha
  obtain ⟨D,hD⟩ := exists_dual ht
  have h (i j : Fin 2) : D i (![p 0,p 1] j) = if i = j then 1 else 0 :=
    (congrArg (fun M => M i j) hD).trans Matrix.one_apply
  have ax : D 0 (p 0) = 1 := h 0 0
  have ay : D 0 (p 1) = 0 := h 0 1
  have bx : D 1 (p 0) = 0 := h 1 0
  have by' : D 1 (p 1) = 1 := h 1 1
  obtain ⟨az,bz,hc⟩ := trace_of_log _ _ hp hi ha ax ay bx by'
  let r := D 0 (p 2) / D 1 (p 2)
  let q := D 0 r / r
  have hd : D 1 q ≠ 0 := fun e => hn ((groupType_iff_dvd_traceCurvature hi ha).mpr (hc e))
  have hb : IsTranscendenceBasis ℂ ![p 0,q] := by
    apply basis_of_det (ε := D) ht
    simp [Matrix.det_fin_two,jacobian,ax,bx,hd]
  obtain ⟨O,_,_,_,_,hx,hq⟩ := pole_exists _ _ hp.fg hb
  have hO := curvePlace O (hp.trdeg_le hi.ne_zero)
  apply hp.mixed_orientation O hO
  by_contra! hr
  exact hq (hO.slope_integral hx hr.1 hr.2.1 hr.2.2 ax ay bx by' az bz)

/-- The lemma in the manuscript's original direction. -/
theorem groupType_of_no_mixed (hi : Irreducible F) (ha : AllVariables F)
    (hm : ∀ σ : Equiv.Perm (Fin 3), ¬Mixed (MvPolynomial.rename σ F)) : GroupType F := by
  by_contra hn
  obtain ⟨σ,hσ⟩ := mixed_of_non_group hi ha hn
  exact hm σ hσ

end ES
