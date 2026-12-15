import ES.MixedResidue
import ES.MixedField

/-!
# The branch equation and the ramification index (Sections 4 and 6)

The kernel of specialization of the two varying coordinates is a
height-one prime of the plane polynomial ring. Its generator gives
the branch curve and the positive generator of the restricted value group.
-/
noncomputable section
namespace ES.Branch
open MvPolynomial ER.DiscreteOrder IsLocalRing
abbrev PlanePoly := MvPolynomial (Fin 2) ℂ

private theorem principal_curve (I : Ideal PlanePoly) [I.IsPrime] (hn : I ≠ ⊥)
    (hm : ¬ I.IsMaximal) : ∃ b : PlanePoly, Irreducible b ∧ ∀ P : PlanePoly, P ∈ I ↔ b ∣ P := by
  obtain ⟨M,hM,hle⟩ := I.exists_le_maximal Ideal.IsPrime.ne_top'
  have hlt : I < M := lt_of_le_of_ne hle (fun h => hm (h.symm ▸ hM))
  have hM' : M.height ≤ 1 + 1 := by
    have h := Ideal.height_le_ringKrullDim_of_isPrime (I := M)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, Nat.card_fin,zero_add] at h
    exact WithBot.coe_le_coe.mp (by norm_num at h ⊢; exact h)
  have hi : I.height = 1 := by
    apply le_antisymm
    · exact (ENat.add_le_add_iff_right (by simp)).mp
        ((Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans hM')
    · simpa using Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hn)
  have hp := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hi
  obtain ⟨b,hb⟩ := Submodule.IsPrincipal.principal I
  change I = Ideal.span {b} at hb
  have hb0 : b ≠ 0 := fun h => hn (by rw [hb,h,Ideal.span_singleton_eq_bot.mpr rfl])
  refine ⟨b,((Ideal.span_singleton_prime hb0).mp ?_).irreducible,?_⟩
  · rw [← hb]; infer_instance
  · intro P; rw [hb,Ideal.mem_span_singleton]


variable {E : Type} [Field E] [Algebra ℂ E] {O : ValuationSubring E}
    [IsDiscreteValuationRing O] [Algebra ℂ O] [IsScalarTower ℂ O E] {x y : E}

theorem Ramified.generator (hr : Ramified O x y) :
    ∃ b : PlanePoly, Irreducible b ∧ ∀ P : PlanePoly, O.valuation (aeval ![x,y] P) < 1 ↔ b ∣ P := by
  let t : Fin 2 → O := ![⟨x,hr.1.1⟩,⟨y,hr.2.1.1⟩]
  let I := RingHom.ker ((residue O).comp (aeval t (R := ℂ)).toRingHom)
  have hi : I.IsPrime := RingHom.ker_isPrime _
  have he (P : PlanePoly) : (aeval t P : E) = aeval ![x,y] P := by
    let φ := IsScalarTower.toAlgHom ℂ O E
    have ht : (fun i => φ (t i)) = ![x,y] := by funext i; fin_cases i <;> rfl
    exact (comp_aeval_apply t φ P).trans (by rw [ht])
  have hI (P : PlanePoly) : P ∈ I ↔ O.valuation (aeval ![x,y] P) < 1 := by
    change residue O (aeval t P) = 0 ↔ _
    rw [residue_eq_zero_iff,O.valuation_lt_one_iff,he]
  have hn : I ≠ ⊥ := by
    obtain ⟨Q,hQ⟩ := hr.2.2.1
    have heq : aeval ![x,y] Q ≠ 0 := fun h => by simp [h] at hQ
    have hQ' := (hI Q).mpr (O.mem_nonunits_iff.mp ((w_lt_zero_iff O heq).mp hQ))
    intro h
    rw [h,Ideal.mem_bot] at hQ'
    exact heq (by rw [hQ',map_zero])
  have hm : ¬ I.IsMaximal := by
    intro h
    obtain ⟨p,hp⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ h
    have hl : X 0 - C (p 0) ∈ I := by
      rw [hp]
      simp [mem_vanishingIdeal_iff]
    rw [hI,map_sub,aeval_X,aeval_C] at hl
    exact hr.1.2 (p 0) (O.mem_nonunits_iff.mpr hl)
  obtain ⟨b,hb,hd⟩ := principal_curve I hn hm
  exact ⟨b,hb,fun P => (hI P).symm.trans (hd P)⟩


omit [IsDiscreteValuationRing O] in
private theorem eval_in_ring (hx : x ∈ O) (hy : y ∈ O) (P : PlanePoly) :
    aeval ![x,y] P ∈ O := by
  let t : Fin 2 → O := ![⟨x,hx⟩,⟨y,hy⟩]
  let φ := IsScalarTower.toAlgHom ℂ O E
  have ht : (fun i => φ (t i)) = ![x,y] := by funext i; fin_cases i <;> rfl
  rw [← ht,← comp_aeval_apply]
  exact (aeval t P).property

private theorem generator_dvd (hx : x ∈ O) (hy : y ∈ O) {b : PlanePoly}
    (hb : w O (aeval ![x,y] b) < 0)
    (hd : ∀ P : PlanePoly, O.valuation (aeval ![x,y] P) < 1 ↔ b ∣ P)
    (P : PlanePoly) : w O (aeval ![x,y] b) ∣ w O (aeval ![x,y] P) := by
  by_cases hp : w O (aeval ![x,y] P) = 0
  · rw [hp]; exact dvd_zero _
  have hn : aeval ![x,y] P ≠ 0 := fun h => hp (by simp [h])
  have hl := lt_of_le_of_ne ((w_nonpos_iff O _).mpr (eval_in_ring hx hy P)) hp
  obtain ⟨Q,hQ⟩ := (hd P).mp (O.mem_nonunits_iff.mp ((w_lt_zero_iff O hn).mp hl))
  rw [hQ,map_mul] at hn
  have he := w_mul O (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
  rw [hQ,map_mul,he]
  exact dvd_add (dvd_refl _) (generator_dvd hx hy hb hd Q)
termination_by (-w O (aeval ![x,y] P)).toNat
decreasing_by
  rw [hQ,map_mul,he]
  have := (w_nonpos_iff O _).mpr (eval_in_ring hx hy Q)
  omega


/-- A generator of the restriction of the normalized discrete value group.
The multiple is attained on the irreducible equation of the centre. -/
def PlaneIndex (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (x y : E) (e : ℕ) : Prop :=
  (∃ b : PlanePoly, Irreducible b ∧ w O (aeval ![x,y] b) = -(e:ℤ)) ∧
  ∀ a ∈ IntermediateField.adjoin ℂ ({x,y} : Set E), (e:ℤ) ∣ w O a

theorem Ramified.index (hr : Ramified O x y) :
    ∃ e : ℕ, 2 ≤ e ∧ PlaneIndex O x y e := by
  obtain ⟨b,hb,hd⟩ := hr.generator
  have hn : aeval ![x,y] b ≠ 0 := by
    obtain ⟨P,hP⟩ := hr.2.2.1
    have hp : aeval ![x,y] P ≠ 0 := fun h => by simp [h] at hP
    obtain ⟨Q,hQ⟩ := (hd P).mp (O.mem_nonunits_iff.mp ((w_lt_zero_iff O hp).mp hP))
    rw [hQ,map_mul] at hp
    exact left_ne_zero_of_mul hp
  have hneg := (w_lt_zero_iff O hn).mpr (O.mem_nonunits_iff.mpr ((hd b).mpr (dvd_refl _)))
  have hle := hr.order O b hneg
  let e := (-w O (aeval ![x,y] b)).toNat
  have he : w O (aeval ![x,y] b) = -(e:ℤ) := by unfold e; omega
  refine ⟨e,by omega,⟨b,hb,he⟩,?_⟩
  intro a ha
  rw [show ({x,y} : Set E) = Set.range ![x,y] by rw [Matrix.range_cons_cons_empty]] at ha
  obtain ⟨P,Q,hQ⟩ := (IntermediateField.mem_adjoin_range_iff ℂ ![x,y] a).mp ha
  rw [hQ]
  by_cases hp : aeval ![x,y] P = 0
  · simp [hp]
  by_cases hq : aeval ![x,y] Q = 0
  · simp [hq]
  rw [w_div O hp hq,← neg_dvd,← he]
  exact dvd_sub (generator_dvd hr.1.1 hr.2.1.1 hneg hd P)
    (generator_dvd hr.1.1 hr.2.1.1 hneg hd Q)


omit [Algebra ℂ O] [IsScalarTower ℂ O E] in
theorem PlaneIndex.ramified {e : ℕ} (h : PlaneIndex O x y e) (he : 2 ≤ e)
    (hx : Varies O x) (hy : Varies O y) : Ramified O x y := by
  obtain ⟨⟨b,_,hb⟩,hd⟩ := h
  refine ⟨hx,hy,⟨b,by omega⟩,?_⟩
  rintro ⟨P,hP⟩
  have hp : aeval ![x,y] P ∈ IntermediateField.adjoin ℂ ({x,y} : Set E) := by
    rw [show ({x,y} : Set E) = Set.range ![x,y] by rw [Matrix.range_cons_cons_empty],IntermediateField.mem_adjoin_range_iff]
    exact ⟨P,1,by simp⟩
  have hu := hd _ hp
  rw [hP,dvd_neg] at hu
  have := Int.le_of_dvd (show (0:ℤ) < 1 by decide) hu
  omega

theorem ramified_iff (hx : Varies O x) (hy : Varies O y) :
    Ramified O x y ↔ ∃ e : ℕ, 2 ≤ e ∧ PlaneIndex O x y e :=
  ⟨Ramified.index,fun ⟨_,he,h⟩ => h.ramified he hx hy⟩

end ES.Branch

namespace ES
open Branch

/-- Equivalence with the intrinsic ramification-index condition in the manuscript.
The value group of the restriction to ℂ(x,y) is eℤ. -/
theorem mixed_iff_planeIndex (F : Poly) : Mixed F ↔
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℂ E) (p : Fin 3 → E), FieldModel F p ∧
      ∃ (O : ValuationSubring E) (_ : IsDiscreteValuationRing O),
      (∀ c : ℂ, algebraMap ℂ E c ∈ O) ∧ Varies O (p 0) ∧ Varies O (p 1) ∧
      ∃ e : ℕ, 2 ≤ e ∧ PlaneIndex O (p 0) (p 1) e := by
  constructor
  · rintro ⟨E,_,_,p,hp,O,_,hk,hr⟩
    let : Algebra ℂ O := ((algebraMap ℂ E).codRestrict O hk).toAlgebra
    have : IsScalarTower ℂ O E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact ⟨E,inferInstance,inferInstance,p,hp,O,inferInstance,hk,hr.1,hr.2.1,hr.index⟩
  · rintro ⟨E,_,_,p,hp,O,_,hk,hx,hy,e,he,hr⟩
    exact ⟨E,inferInstance,inferInstance,p,hp,O,inferInstance,hk,hr.ramified he hx hy⟩

end ES
