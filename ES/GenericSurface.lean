import ES.GenericField
import ES.Curvature
import ES.RegularPoint

/-!
§8. The geometric generic member of a dense coefficient family of
non-group surfaces satisfies all the required algebraic tests, including
nonzero rational curvature. This uses only the direction from vanishing
curvature to group type.
-/
namespace ES
open MvPolynomial

theorem Surface.tests {d : ℕ} {F : Poly} (h : Surface d F) : Generic.Tests d F := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rintro ⟨G, he⟩
  apply h.2.2.2
  refine groupType_of_curvature ?_ (regular_point h.1 h.2.1)
  intro x y z hv
  rw [he, value, map_mul]
  exact mul_eq_zero_of_left hv _

namespace Generic

theorem surface_polynomial {d : ℕ} {F : ℕ → Poly} (hg : Dense d F)
    (h : ∀ i, Surface d (F i)) : Tests d (polynomial hg) :=
  tests_polynomial hg fun i => (h i).tests

/-- Select an irreducible coefficient variety along any sequence of admissible
surfaces. The generic polynomial is taken over the algebraic closure of the
residue field of its prime ideal, with no extra geometric hypotheses. -/
theorem extract_surface {d : ℕ} {F : ℕ → Poly} (h : ∀ i, Surface d (F i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ hg : Dense d (F ∘ φ), Tests d (polynomial hg) := by
  obtain ⟨φ, hφ, hg⟩ := extract d F
  exact ⟨φ, hφ, hg, surface_polynomial hg (fun i => h (φ i))⟩

end Generic
end ES
