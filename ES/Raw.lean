import ES.SquareModel
import ES.Boundary
import ES.Pack
import ES.Spine

/-! # Arithmetic on a chain in the original coordinates

The fiber remembers every vertex and one label per edge. The auxiliary
lifts used to select colors do not enter this affine space.
-/

noncomputable section
namespace ES.Raw

open MvPolynomial UniformBombieriLang.DynamicalSetting
open UniformBombieriLang.UniformBounds.GeneralPosition
open ES.Square (width vslot eslot endVertex)

variable {L : ℕ}

def tuple (v : Vertex L → ℂ) (z : Cuts.Edge L → ℂ) : Fin (width L) → ℂ :=
  Sum.elim v z ∘ (Square.index L).symm

@[simp] theorem tuple_vertex (v : Vertex L → ℂ) (z : Cuts.Edge L → ℂ) (i : Vertex L) :
    tuple v z (vslot i) = v i := by simp [tuple,vslot]

@[simp] theorem tuple_edge (v : Vertex L → ℂ) (z : Cuts.Edge L → ℂ) (e : Cuts.Edge L) :
    tuple v z (eslot e) = z e := by simp [tuple,eslot]

def fiber (L : ℕ) (F : Poly) (p : Pins → ℂ) : Set (Fin (width L) → ℂ) :=
  {x | (∀ j, x (vslot (endVertex L j)) = p j) ∧ ∀ e : Cuts.Edge L,
    value F (x (vslot (Deform.first e))) (x (vslot (Deform.second e))) (x (eslot e)) = 0}

def Bad (F : Poly) (B : ℕ) (v : Vertex L → ℂ) (z : Cuts.Edge L → ℂ) : Prop :=
  ∃ Z, Irred (fiber L F (pin v)) Z ∧ CutOutInWeight B Z ∧ ¬ ER.HasCoordinateForms Z ∧
    tuple v z ∈ Z

def edgeEquation (F : Poly) (e : Cuts.Edge L) : MvPolynomial (Fin (width L)) ℂ :=
  rename ![vslot (Deform.first e), vslot (Deform.second e), eslot e] F

theorem edge_aeval {R : Type} [CommRing R] [Algebra ℂ R] (F : Poly)
    (e : Cuts.Edge L) (x : Fin (width L) → R) :
    aeval x (edgeEquation F e) =
      aeval ![x (vslot (Deform.first e)),x (vslot (Deform.second e)),x (eslot e)] F := by
  rw [edgeEquation, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem edge_eval (F : Poly) (e : Cuts.Edge L) (x : Fin (width L) → ℂ) :
    eval x (edgeEquation F e) =
      value F (x (vslot (Deform.first e))) (x (vslot (Deform.second e))) (x (eslot e)) := by
  rw [← aeval_eq_eval, edge_aeval, aeval_eq_eval]
  rfl

theorem fiber_bound {F : Poly} {σ : ℕ} (h₁ : 1 ≤ σ) (hd : F.totalDegree ≤ σ)
    (p : Pins → ℂ) : CutOutInWeight σ (fiber L F p) := by
  let pinEquation : Pins → MvPolynomial (Fin (width L)) ℂ :=
    fun j => X (vslot (endVertex L j)) - C (p j)
  refine ⟨Set.range pinEquation ∪ Set.range (edgeEquation (L := L) F), ?_, ?_⟩
  · rintro _ (⟨j,rfl⟩ | ⟨e,rfl⟩)
    · exact (totalDegree_sub _ _).trans (max_le (by simpa) (by simp))
    · exact (totalDegree_rename_le _ F).trans hd
  · ext x
    simp only [fiber, Set.mem_ofPred_eq, Set.forall_mem_union, Set.forall_mem_range,
      pinEquation, map_sub,eval_X,eval_C,sub_eq_zero,edge_eval]

theorem tuple_within {v : Vertex L → ℂ} {z : Cuts.Edge L → ℂ}
    {K : IntermediateField ℚ ℂ} (hv : ∀ i, v i ∈ K) (hz : ∀ e, z e ∈ K) :
    ∀ i, tuple v z i ∈ K := by
  intro i
  unfold tuple
  rw [Function.comp_apply]
  cases (Square.index L).symm i with
  | inl j => exact hv j
  | inr e => exact hz e

theorem tuple_mem {F : Poly} {v : Vertex L → ℂ} {z : Cuts.Edge L → ℂ}
    (hf : ∀ e, value F (v (Deform.first e)) (v (Deform.second e)) (z e) = 0) :
    tuple v z ∈ fiber L F (pin v) := by
  constructor
  · intro j
    rw [tuple_vertex]
    rfl
  · intro e
    simpa only [tuple_vertex,tuple_edge] using hf e

/-- For the original affine fiber the complexity and ambient dimension depend
only on d and L. A single common bound works for every surface and every field. -/
theorem raw_thin (lang : UniformBombieriLang.Statement) (d h L : ℕ) :
    ∃ B M : ℕ, ∀ F : Poly, F.totalDegree ≤ d →
      ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → Module.finrank ℚ K ≤ h →
      ∀ (A B' : Finset ℂ), Within K A → Within K B' →
      ∀ (G : Finset (ℂ × ℂ)) (Q : MvPolynomial (Vertex L) ℂ),
        (∀ w : Fin (L+2) → ℂ × ℂ, Chain A B' G w → eval (coords w) Q ≠ 0 →
          ∃ z : Cuts.Edge L → ℂ, (∀ e, z e ∈ K) ∧
            (∀ e, value F (coords w (Deform.first e)) (coords w (Deform.second e)) (z e) = 0) ∧
            ¬ Bad F B (coords w) z) →
        Thin A B' G Q M := by
  classical
  let σ := width L + d + h + 1
  let B := ack 23 (σ+1)
  refine ⟨B,B,?_⟩
  intro F hd K hfin hk A B' hA hB G Q hr W hW hb
  rcases W.eq_empty_or_nonempty with rfl | ⟨w₀,h₀⟩
  · simp
  choose! z hz hf hnb using fun w hw => hr w (hW w hw).1 (hW w hw).2
  let x := fun w => tuple (coords w) (z w)
  have hi : Set.InjOn x ↑W := by
    intro v _ w _ he
    apply eq_of_coords
    funext i
    simpa only [x,tuple_vertex] using congrFun he (vslot i)
  let p := pin (coords w₀)
  let X := fiber L F p
  let E := {y | ∃ Z, Irred X Z ∧ CutOutInWeight B Z ∧ ¬ ER.HasCoordinateForms Z ∧ y ∈ Z}
  rw [← Finset.card_image_of_injOn hi]
  apply lang_off_exception (σ := σ) lang hfin (hk.trans (by unfold σ; omega))
    (by unfold σ; omega) (by unfold σ; omega) X E
    (fiber_bound (by unfold σ; omega) (hd.trans (by unfold σ; omega)) p)
  · intro Z hi hd hn
    by_cases hs : Z.Subsingleton
    · exact Or.inl hs
    right
    exact fun y hy => ⟨Z,hi,hd,fun h => hn _ (h.dominates (Set.not_subsingleton_iff.mp hs)),hy⟩
  · intro y hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    have hp : p = pin (coords w) := pin_eq (hb w₀ h₀ w hw)
    unfold E X
    rw [hp]
    exact ⟨tuple_mem (hf w hw),hnb w hw,tuple_within (coordsWithin hA hB (hW w hw).1) (hz w hw)⟩

end ES.Raw
