import ES.DiagramLimit
import ES.RawLimit
import ES.Capture
import ES.FiniteChoice

/-! §8. One finite choice of lifts and one bounded-degree exceptional
polynomial work for every number field and every boundary in each sample. -/
noncomputable section
open MvPolynomial Filter
namespace ES.Spine
variable {I D τ : Type} (s : Spine I) {V : Ultrafilter D} {π : D → I}

variable (m : Sheet s.F) {L : ℕ}

theorem uniform_test (res : ER.RestrictGT) (lim : ER.LimitGT)
    (hv : AllVariables s.F) (hg : m.Transfers L) (B : ℕ) :
    ∃ (t : s.Request m) (d : ℕ), ∀ᶠ i in (s.U : Filter I),
      ∃ Q : MvPolynomial (Vertex L) ℂ, Q ≠ 0 ∧ Q.totalDegree ≤ d ∧
      ∀ v w, s.Fits m t i v w → eval v Q ≠ 0 → ¬ Raw.Bad (s.equation i) B v w.1 := by
  classical
  let bad (t : s.Request m) (i : I) (v : Vertex L → ℂ) (w : s.Data m L) :=
    s.Fits m t i v w ∧ Raw.Bad (s.equation i) B v w.1
  by_contra h
  have req : ∀ t d, ∀ᶠ i in (s.U : Filter I), ∀ Q : MvPolynomial (Vertex L) ℂ,
      Q ≠ 0 → Q.totalDegree ≤ d → ∃ v w, bad t i v w ∧ eval v Q ≠ 0 := by
    intro t d
    have fail := Ultrafilter.eventually_not.mpr (not_exists.mp (not_exists.mp h t) d)
    filter_upwards [fail] with i hi
    intro Q hQ hd
    by_contra! hn
    exact hi ⟨Q,hQ,hd,fun v w hf he hb => he (hn v w ⟨hf,hb⟩)⟩
  obtain ⟨A,V,π,hπ,t,v,w,ht,hw,hi⟩ := s.generic bad req
  apply s.no_bad res lim hv hπ v (fun i => (w i).1) (B := B) (fun i => (hw i).2) hi
  let := (s.base hπ).toAlgebra
  let : IsAlgClosed (G V) := germ_closed V
  exact hg _ _ _ hi (s.matches_of_fits m hπ t ht v w (fun i => (hw i).1))

/-- Only a finite amount of lift information is used to define the colors.
The Lang cover and all bounds are independent of the field of the sample. -/
theorem capture (lang : UniformBombieriLang.Statement) (res : ER.RestrictGT) (lim : ER.LimitGT)
    (hi : Irreducible s.F) (hv : AllVariables s.F) (hg : m.Transfers L) (h : ℕ) :
    ∃ D M r : ℕ, ∀ᶠ i in (s.U : Filter I), Captured (s.equation i) h L D M r := by
  obtain ⟨B,M,hthin⟩ := Raw.raw_thin lang s.bound h L
  obtain ⟨t,d,ht⟩ := s.uniform_test m res lim hv hg B
  obtain ⟨r,l,d',hc⟩ := s.edge_choices m hi hv t
  refine ⟨max d' d,M,r*l,?_⟩
  filter_upwards [ht,hc] with i htest hcolor
  obtain ⟨Q,hQ,hQd,hbad⟩ := htest
  obtain ⟨Δ,ua,vb,hΔ,hΔd,hs⟩ := hcolor
  refine ⟨Δ,hΔ,hΔd.trans (le_max_left _ _),?_⟩
  intro K hf hk A C ha hc
  let R (x y z : ℂ) (u v : m.J → ℂ) :=
    s.EdgeTest m t i x y z u v ∧ value (s.equation i) x y z = 0
  have hR : ∀ x y z : ℂ, eval ![x,y] Δ ≠ 0 → value (s.equation i) x y z = 0 →
      ∃ a b, R x y z (ua x a) (vb y b) := by
    intro x y z hn he
    obtain ⟨a,b,ht⟩ := hs x y z hn he
    exact ⟨a,b,ht,he⟩
  obtain ⟨G,hh,hl⟩ := pack R (s.equation i) K A C Δ r l L ua vb hR
  refine ⟨G,hh,fun j => ⟨(hl j).1,Q,hQ,hQd.trans (le_max_right _ _),?_⟩⟩
  apply hthin _ (s.degree i) K hf hk A C ha hc
  intro w hw hne
  obtain ⟨z,a,b,hz,he⟩ := (hl j).2 w hw
  exact ⟨z,hz,fun e => (he e).2,hbad _ (z,a,b) (fun e => (he e).1) hne⟩

end ES.Spine
