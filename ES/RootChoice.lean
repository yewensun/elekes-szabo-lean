import ES.RootEdge
import ES.Families

/-! # A single choice of lift per coordinate (§5)

We first find finite tests strong enough for arbitrary prescribed lifts.
Their dependence on the coordinates is only through single-variable tests.
The colors are the roots on the generic plane.
-/
noncomputable section
open Filter MvPolynomial
namespace ES.Spine
variable {I : Type} (s : Spine I) (m : Sheet s.F)

theorem root_test (hi : Irreducible s.F) (ha : AllVariables s.F)
    (t : m.Roots → s.Request m) :
    ∃ (b : s.Request m) (d : ℕ), ∀ᶠ i in (s.U : Filter I),
      ∃ Δ : MvPolynomial (Fin 2) ℂ, Δ ≠ 0 ∧ Δ.totalDegree ≤ d ∧
        ∀ x y z : ℂ, ∀ u v, eval ![x,y] Δ ≠ 0 → value (s.equation i) x y z = 0 →
          s.AxisTest m 0 b i x u → s.AxisTest m 1 b i y v →
          ∃ r, s.EdgeTest (m.color hi ha r) (t r) i x y z u v := by
  classical
  by_contra h
  let B (b : s.Request m) (i : I) (p : Fin 2 → ℂ) (w : ℂ × (m.J → ℂ) × (m.J → ℂ)) :=
    value (s.equation i) (p 0) (p 1) w.1 = 0 ∧
      s.AxisTest m 0 b i (p 0) w.2.1 ∧ s.AxisTest m 1 b i (p 1) w.2.2 ∧
      ¬∃ r, s.EdgeTest (m.color hi ha r) (t r) i (p 0) (p 1) w.1 w.2.1 w.2.2
  have bad : ∀ b d, ∀ᶠ i in (s.U : Filter I), ∀ Q : MvPolynomial (Fin 2) ℂ,
      Q ≠ 0 → Q.totalDegree ≤ d → ∃ p w, B b i p w ∧ eval p Q ≠ 0 := by
    intro b d
    filter_upwards [Ultrafilter.eventually_not.mpr (not_exists.mp (not_exists.mp h b) d)] with i hi'
    intro Q hQ hd
    by_contra hn
    apply hi'
    refine ⟨Q,hQ,hd,fun x y z u v he hz hu hv => ?_⟩
    by_contra hbad
    exact hn ⟨![x,y],(z,u,v),⟨hz,hu,hv,hbad⟩,he⟩
  obtain ⟨D,V,π,hπ,b,p,w,ht,hb,hxy⟩ := s.generic B bad
  obtain ⟨r,hr⟩ := s.root_at_germ m hi ha t hπ b ht p (fun i => (w i).1) hxy
    (fun i => (hb i).1) (fun i => (w i).2.1) (fun i => (w i).2.2)
    (fun i => (hb i).2.1) (fun i => (hb i).2.2.1)
  obtain ⟨i,hi'⟩ := hr.exists
  exact (hb i).2.2.2 ⟨r,hi'⟩

end ES.Spine

namespace ES.Sheet
variable {F : Poly} (m : Sheet F)

theorem root_choices (hi : Irreducible F) (ha : AllVariables F)
    (t : m.Roots → (constantSpine F).Request m) :
    ∃ (Δ : MvPolynomial (Fin 2) ℂ) (u v : ℂ → m.J → ℂ), Δ ≠ 0 ∧
      ∀ x y z : ℂ, eval ![x,y] Δ ≠ 0 → value F x y z = 0 →
        ∃ r, (constantSpine F).EdgeTest (m.color hi ha r) (t r) () x y z (u x) (v y) := by
  classical
  let s := constantSpine F
  obtain ⟨b,_,hb⟩ := s.root_test m hi ha t
  obtain ⟨_,hx⟩ := s.axis_test m 0 m.trX b
  obtain ⟨_,hy⟩ := s.axis_test m 1 m.trY b
  obtain ⟨i,⟨D,hD,_,h⟩,⟨P,hP,_,h₁⟩,Q,hQ,_,h₂⟩ := (hb.and (hx.and hy)).exists
  choose! u hu using h₁
  choose! v hv using h₂
  let a : Unit → Fin 2 := fun _ => 0
  let b' : Unit → Fin 2 := fun _ => 1
  have ha' : rename a P ≠ 0 :=
    (rename_injective a (Function.injective_of_subsingleton _)).ne hP |>.trans_eq (map_zero _)
  have hb' : rename b' Q ≠ 0 :=
    (rename_injective b' (Function.injective_of_subsingleton _)).ne hQ |>.trans_eq (map_zero _)
  refine ⟨D * rename a P * rename b' Q,u,v,mul_ne_zero (mul_ne_zero hD ha') hb',?_⟩
  intro x y z he hz
  rw [map_mul,map_mul,eval_rename,eval_rename] at he
  obtain ⟨he',hv'⟩ := mul_ne_zero_iff.mp he
  obtain ⟨hd,hu'⟩ := mul_ne_zero_iff.mp he'
  exact h _ _ _ _ _ hd hz (hu x hu') (hv y hv')

end ES.Sheet
