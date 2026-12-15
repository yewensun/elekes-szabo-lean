import ES.RootChoice
import ES.IdealTest
import ES.SheetGeneric
import ES.EverySheet

/-! # A degree-sized coloring on the original complex surface (§§5–6)

A consistent lift at each coordinate value permits one color per root.
All monochromatic chains, even those with repeated vertices, satisfy
the same minimal prime of the original edge equations. The generic
configuration realizes this prime, with independent vertex coordinates.
-/
noncomputable section
open MvPolynomial
namespace ES.Sheet
variable {F : Poly} (m : Sheet F) {L : ℕ}

def Monochromatic (Δ : MvPolynomial (Fin 2) ℂ) (κ : ℂ → ℂ → ℂ → Fin (F.degreeOf 2))
    (v : Vertex L → ℂ) (z : Cuts.Edge L → ℂ) : Prop :=
  ∃ j, ∀ e : Cuts.Edge L,
    let x := v (Deform.first e)
    let y := v (Deform.second e)
    eval ![x,y] Δ ≠ 0 ∧ value F x y (z e) = 0 ∧ κ x y (z e) = j

theorem coloring_at (hi : Irreducible F) (ha : AllVariables F)
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    {v : Vertex L → Ω} {z : Cuts.Edge L → Ω}
    (hv : AlgebraicIndependent ℂ v) (hm : m.Matches v z) :
    ∃ (Δ : MvPolynomial (Fin 2) ℂ) (κ : ℂ → ℂ → ℂ → Fin (F.degreeOf 2)), Δ ≠ 0 ∧
      ∀ (p : Vertex L → ℂ) (w : Cuts.Edge L → ℂ), Monochromatic Δ κ p w →
        Sum.elim p w ∈ zeroLocus ℂ (ideal v z) := by
  classical
  let s := constantSpine F
  obtain ⟨index⟩ := m.roots_embed hi ha
  choose t ht using fun r : m.Roots =>
    (m.color hi ha r).ideal_test hi ha hv ((m.matches_iff (m.color hi ha r)).mp hm)
  obtain ⟨Δ,u,b,hΔ,hcol⟩ := m.root_choices hi ha t
  let _ : Nonempty m.Roots := ⟨m.original⟩
  choose! root hroot using hcol
  refine ⟨Δ,fun x y z => index (root x y z),hΔ,?_⟩
  rintro p w ⟨j,hj⟩
  let e₀ : Cuts.Edge L := (0,false,false)
  let r := root (p (Deform.first e₀)) (p (Deform.second e₀)) (w e₀)
  have hr : index r = j := (hj e₀).2.2
  have hfit : s.Fits (m.color hi ha r) (t r) () p (w,u ∘ p,b ∘ p) := by
    intro e
    obtain ⟨he,hf,hk⟩ := hj e
    have eq : root (p (Deform.first e)) (p (Deform.second e)) (w e) = r :=
      index.injective (hk.trans hr.symm)
    have h := hroot _ _ _ he hf
    rw [eq] at h
    exact h
  rw [mem_zeroLocus_iff]
  intro P hP
  rw [aeval_eq_eval]
  exact ht r _ _ hfit P hP

/-- The component in the original coordinates and the coloring by at most
deg_z F colors, together with the dominance of its map to vertex space. -/
theorem coloring (hi : Irreducible F) (ha : AllVariables F) (L : ℕ) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (_ : IsAlgClosed Ω)
      (v : Vertex L → Ω) (z : Cuts.Edge L → Ω),
      AlgebraicIndependent ℂ v ∧ m.Matches v z ∧
      ideal v z ∈ (edgeIdeal F L).minimalPrimes ∧
      ∃ (Δ : MvPolynomial (Fin 2) ℂ) (κ : ℂ → ℂ → ℂ → Fin (F.degreeOf 2)), Δ ≠ 0 ∧
        ∀ (p : Vertex L → ℂ) (w : Cuts.Edge L → ℂ), Monochromatic Δ κ p w →
          Sum.elim p w ∈ zeroLocus ℂ (ideal v z) := by
  obtain ⟨Ω,_,_,_,v,z,hv,hm⟩ := m.generic_exists hi ha L
  exact ⟨Ω,inferInstance,inferInstance,inferInstance,v,z,hv,hm,
    m.ideal_minimal ha hv hm,m.coloring_at hi ha hv hm⟩

end ES.Sheet
