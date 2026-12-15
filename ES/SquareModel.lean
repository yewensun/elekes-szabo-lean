import ES.RegularTree
import ES.Model

/-!
# The chain model for rational square differences (§8)

Keep the original edge labels as coordinates. The reversal of successive
edges is dealt with only after passing to the generic function field.
-/

noncomputable section
namespace ES.Square
open MvPolynomial
open ES.Cuts (left right Edge boundary)

abbrev width (L : ℕ) := Fintype.card (Vertex L ⊕ Edge L)
def index (L : ℕ) := Fintype.equivFin (Vertex L ⊕ Edge L)
abbrev Ix (L : ℕ) := (Empty ⊕ Pins) ⊕ Fin (width L)

variable {L : ℕ}

def vslot (x : Vertex L) : Fin (width L) := index L (Sum.inl x)
def eslot (e : Edge L) : Fin (width L) := index L (Sum.inr e)
def endVertex (L : ℕ) (i : Pins) : Vertex L :=
  (if i.1 then Fin.last (L+1) else 0, i.2)

def equations {R : Type} [CommRing R] (p : Ix L → R) : Prop :=
  (∀ i : Pins, p (.inl (.inr i)) = p (.inr (vslot (endVertex L i)))) ∧
  (∀ e : Edge L, p (.inr (eslot e)) ^ 2 =
    if e.1.val % 2 = 0 then p (.inr (vslot (left e))) - p (.inr (vslot (right e)))
    else p (.inr (vslot (right e))) - p (.inr (vslot (left e))))

def model (L : ℕ) : ChainModel Empty L (width L) := ⟨{p | equations p},vslot⟩

theorem model_realizes (c : Empty → ℂ) (K : IntermediateField ℚ ℂ) (v : Vertex L → ℂ)
    (hv : ∀ i, v i ∈ K)
    (h : ∀ e : Edge L, ∃ z ∈ K, z^2 =
      if e.1.val % 2 = 0 then v (left e) - v (right e) else v (right e) - v (left e)) :
    (model L).Realizes c K v := by
  choose z hz he using h
  let x := Sum.elim v z ∘ (index L).symm
  have hx (i : Vertex L) : x (vslot i) = v i := by simp [x,vslot]
  have hw (e : Edge L) : x (eslot e) = z e := by simp [x,eslot]
  refine ⟨x,funext hx,?_,?_⟩
  · change equations (Sum.elim (Sum.elim c (pin v)) x)
    constructor
    · exact fun i => (hx (endVertex L i)).symm
    · intro e
      simp only [Sum.elim_inr,hw,hx,he]
  · intro i
    unfold x
    rw [Function.comp_apply]
    cases (index L).symm i with
    | inl j => exact hv j
    | inr e => exact hz e

theorem model_image (L : ℕ) : (model L).family.image = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  let v : Vertex L → ℂ := p ∘ Sum.inr
  obtain ⟨x,hx,hy,_⟩ := model_realizes (p ∘ Sum.inl) ⊤ v
    (fun _ => IntermediateField.mem_top)
    (fun e => by
      obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq
        (if e.1.val % 2 = 0 then v (left e) - v (right e) else v (right e) - v (left e))
        (by decide : 0 < 2)
      exact ⟨z,IntermediateField.mem_top,hz⟩)
  refine ⟨_,hy,?_⟩
  funext i
  cases i with
  | inl j => exact j.elim
  | inr j => exact congrFun hx j

theorem model_equations {R : Type} [Field R] [Algebra ℂ R] (p : Ix L → R)
    (h : ∀ P ∈ vanishingIdeal ℂ (model L).Y, aeval p P = 0) : equations p := by
  constructor
  · intro i
    let P : MvPolynomial (Ix L) ℂ := X (.inl (.inr i)) - X (.inr (vslot (endVertex L i)))
    have hp : P ∈ vanishingIdeal ℂ (model L).Y := by
      apply mem_vanishingIdeal_iff.mpr
      intro q hq
      simpa only [P,map_sub,aeval_X,sub_eq_zero] using (show equations q from hq).1 i
    simpa only [P,map_sub,aeval_X,sub_eq_zero] using h P hp
  · intro e
    let P : MvPolynomial (Ix L) ℂ := X (.inr (eslot e)) ^ 2 -
      (if e.1.val % 2 = 0 then X (.inr (vslot (left e))) - X (.inr (vslot (right e)))
       else X (.inr (vslot (right e))) - X (.inr (vslot (left e))))
    have hp : P ∈ vanishingIdeal ℂ (model L).Y := by
      apply mem_vanishingIdeal_iff.mpr
      intro q hq
      by_cases hh : e.1.val % 2 = 0 <;>
        simpa [P,hh,sub_eq_zero] using (show equations q from hq).2 e
    by_cases hh : e.1.val % 2 = 0 <;> simpa [P,hh,sub_eq_zero] using h P hp

theorem model_closed (L : ℕ) :
    zeroLocus ℂ (vanishingIdeal ℂ (model L).Y) = (model L).Y := by
  ext x
  rw [mem_zeroLocus_iff]
  exact ⟨model_equations x, fun h P hp => mem_vanishingIdeal_iff.mp hp x h⟩

theorem model_prime (L : ℕ) : (vanishingIdeal ℂ (model L).family.image).IsPrime := by
  rw [model_image]
  have hzero : vanishingIdeal ℂ (Set.univ : Set (Empty ⊕ Vertex L → ℂ)) = ⊥ := by
    apply eq_bot_iff.mpr
    intro P hP
    apply Ideal.mem_bot.mpr
    apply MvPolynomial.funext
    intro x
    rw [map_zero, ← aeval_eq_eval]
    exact mem_vanishingIdeal_iff.mp hP x (Set.mem_univ _)
  rw [hzero]
  infer_instance

end ES.Square
