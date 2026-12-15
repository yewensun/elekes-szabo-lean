import ES.Statement
import ES.FiberElimination

/-!
§8. Count the triples over their projected pairs. If the vertical polynomial
is identically zero, its leading coefficient before specialization vanishes.
Elimination with that coefficient bounds each coordinate projection of the bad
pairs by 2d². This gives the uniform (non-optimal) cost 4d⁴ per element of C.
-/

noncomputable section
namespace ES

def fiberCost (d : ℕ) := ((d+d)*d)^2

namespace Fiber

open MvPolynomial

/-- Convert to a univariate polynomial in Z over ℂ[Y,X]. -/
def inZ (F : Poly) : Polynomial (MvPolynomial (Fin 2) ℂ) :=
  finSuccEquiv ℂ 2 (rename Fin.revPerm F)

def slice (F : Poly) (x y : ℂ) := (inZ F).map (eval ![y,x])

theorem slice_eval (F : Poly) (x y z : ℂ) : Polynomial.eval z (slice F x y) = value F x y z := by
  unfold slice inZ value
  rw [← eval_eq_eval_mv_eval', eval_rename]
  have he : Fin.cons z ![y,x] ∘ (Fin.revPerm : Equiv.Perm (Fin 3)) = ![x,y,z] := by
    funext i
    fin_cases i <;> rfl
  rw [he]

theorem slice_degree (F : Poly) (x y : ℂ) : (slice F x y).natDegree ≤ F.totalDegree := by
  refine Polynomial.natDegree_map_le.trans ?_
  unfold inZ
  rw [natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree _ _).trans (totalDegree_rename_le _ _)

theorem slice_zero (F : Poly) (x y : ℂ) : slice F x y = 0 ↔ ∀ z, value F x y z = 0 := by
  constructor
  · intro h z
    rw [← slice_eval, h, Polynomial.eval_zero]
  · intro h
    exact Polynomial.funext fun z => by rw [slice_eval, h, Polynomial.eval_zero]

private theorem inZ_ne {F : Poly} (hf : F ≠ 0) : inZ F ≠ 0 := by
  have h := (rename_injective _ (Fin.revPerm (n := 3)).injective).ne hf
  simpa only [inZ, map_zero] using (finSuccEquiv ℂ 2).injective.ne h

/-- A polynomial vanishing at all bad pairs, independent of Z and nonzero. -/
theorem leading {F : Poly} (hf : F ≠ 0) (hz : F.degreeOf 2 ≠ 0) :
    ∃ G : Poly, (¬ F ∣ G) ∧ G.totalDegree ≤ F.totalDegree ∧
      ∀ x y, (∀ z, value F x y z = 0) → ∀ z, value G x y z = 0 := by
  let k : Fin 2 → Fin 3 := fun i => i.rev.castSucc
  have hk : Function.Injective k := by
    unfold Function.Injective k
    decide
  let Q := (inZ F).leadingCoeff
  have hq : Q ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (inZ_ne hf)
  let G : Poly := rename k Q
  have hg : G ≠ 0 := by simpa [G] using (rename_injective k hk).ne hq
  refine ⟨G, ?_, (totalDegree_rename_le k Q).trans ?_, ?_⟩
  · have hnot : (2 : Fin 3) ∉ G.vars := by
      intro h
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp (vars_rename k Q h)
      exact (show ∀ j, k j ≠ 2 by unfold k; decide) i he
    rintro ⟨H, he⟩
    have hh : H ≠ 0 := fun h => hg (by rw [he, h, mul_zero])
    apply hnot
    rw [mem_vars_iff_degreeOf_ne_zero, he, degreeOf_mul_eq hf hh]
    omega
  · have h := totalDegree_coeff_finSuccEquiv_add_le (rename Fin.revPerm F) (inZ F).natDegree hq
    exact (Nat.le_add_right _ _).trans (h.trans (totalDegree_rename_le _ _))
  · intro x y h z
    have he : ![x,y,z] ∘ k = ![y,x] := by funext i; fin_cases i <;> rfl
    unfold value G
    rw [eval_rename, he]
    have hc := congrArg (fun p : Polynomial ℂ => p.coeff (inZ F).natDegree)
      ((slice_zero F x y).mpr h)
    simpa only [slice, Polynomial.coeff_map, Polynomial.coeff_natDegree,
      Polynomial.coeff_zero] using hc

/-- Eliminate X. The second coordinate can take only boundedly many values. -/
theorem right_count {F : Poly} {d : ℕ}
    (hir : Irreducible F) (hx : F.degreeOf 0 ≠ 0) (hz : F.degreeOf 2 ≠ 0)
    (hd : F.totalDegree ≤ d) {S : Finset ℂ}
    (hS : ∀ y ∈ S, ∃ x, ∀ z, value F x y z = 0) :
    S.card ≤ (d+d)*d := by
  obtain ⟨G, hnd, hdeg, hgood⟩ := leading hir.ne_zero hz
  obtain ⟨R, hr, hrdeg, hev⟩ := Elimination.eliminate hir hx hnd hd (hdeg.trans hd)
  refine (Elimination.line_count hr (S := S) ?_).trans hrdeg
  intro y hy z
  obtain ⟨x, he⟩ := hS y hy
  exact hev x y z (he z) (hgood x y he z)

theorem degree_ne {F : Poly} (h : AllVariables F) (i : Fin 3) : F.degreeOf i ≠ 0 :=
  mem_vars_iff_degreeOf_ne_zero.mp <| by
    by_contra hn
    exact h i (pderiv_eq_zero_of_notMem_vars hn)

/-- Both coordinate projections are bounded independently of the input sets. -/
theorem bad_pairs {F : Poly} {d : ℕ} (hir : Irreducible F)
    (hv : AllVariables F) (hd : F.totalDegree ≤ d) {S : Finset (ℂ × ℂ)}
    (hS : ∀ p ∈ S, ∀ z, value F p.1 p.2 z = 0) :
    S.card ≤ fiberCost d := by
  have hright : (S.image Prod.snd).card ≤ (d+d)*d := by
    apply right_count hir (degree_ne hv 0) (degree_ne hv 2) hd
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨p.1, hS p hp⟩
  let e := Equiv.swap (0 : Fin 3) 1
  have hleft : (S.image Prod.fst).card ≤ (d+d)*d := by
    have hi : Irreducible (rename e F) := hir.map (renameEquiv ℂ e)
    have hh (i : Fin 3) : (rename e F).degreeOf (e i) ≠ 0 := by
      rw [degreeOf_rename_of_injective e.injective]
      exact degree_ne hv i
    apply right_count hi (hh 1) (hh 2) ((totalDegree_rename_le _ _).trans hd)
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨p.2, fun z => ?_⟩
    have he : ![p.2,p.1,z] ∘ e = ![p.1,p.2,z] := by funext i; fin_cases i <;> rfl
    rw [value, eval_rename, he]
    exact hS p hp z
  have sub : S ⊆ S.image Prod.fst ×ˢ S.image Prod.snd := fun _ hp =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  refine (Finset.card_le_card sub).trans ?_
  rw [Finset.card_product, fiberCost, pow_two]
  exact Nat.mul_le_mul hleft hright

theorem regular_count {F : Poly} {x y : ℂ} (h : slice F x y ≠ 0) (C : Finset ℂ) :
    (C.filter fun z => value F x y z = 0).card ≤ F.totalDegree := by
  refine (Polynomial.card_le_degree_of_subset_roots ?_).trans (slice_degree F x y)
  intro z hz
  apply (Polynomial.mem_roots h).mpr
  rw [Polynomial.IsRoot, slice_eval]
  exact (Finset.mem_filter.mp hz).2

theorem count_eq (F : Poly) (A B C : Finset ℂ) :
    incidences F A B C = ∑ p ∈ A ×ˢ B, (C.filter fun z => value F p.1 p.2 z = 0).card := by
  simp only [incidences, Finset.card_filter, Finset.sum_product]

end Fiber

open ES.Fiber

/-- Nonzero vertical polynomials have at most d roots, and only O_d(1)
pairs give the zero polynomial. -/
theorem incidences_le_pairs {F : Poly} {d N : ℕ} (hir : Irreducible F)
    (hv : AllVariables F) (hd : F.totalDegree ≤ d) {A B C : Finset ℂ} (hc : C.card ≤ N) :
    incidences F A B C ≤ d * ((A ×ˢ B).filter fun p => ∃ z ∈ C, value F p.1 p.2 z = 0).card
      + fiberCost d * N := by
  classical
  let S := A ×ˢ B
  let good (p : ℂ × ℂ) := ∃ z ∈ C, value F p.1 p.2 z = 0
  let bad (p : ℂ × ℂ) := slice F p.1 p.2 = 0
  have hb : (S.filter bad).card ≤ fiberCost d :=
    bad_pairs hir hv hd fun p hp => (slice_zero _ _ _).mp (Finset.mem_filter.mp hp).2
  rw [count_eq]
  calc
    _ ≤ ∑ p ∈ S, ((if good p then d else 0) + if bad p then N else 0) := by
      refine Finset.sum_le_sum fun p _ => ?_
      by_cases hb' : bad p
      · simp only [hb', ↓reduceIte]
        exact ((Finset.card_filter_le _ _).trans hc).trans (Nat.le_add_left _ _)
      simp only [hb', ↓reduceIte, add_zero]
      split
      · exact (regular_count hb' _).trans hd
      · rename_i hn
        have he : (C.filter fun z => value F p.1 p.2 z = 0) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro z hz
          exact hn ⟨z, Finset.mem_filter.mp hz⟩
        simp [he]
    _ = d * (S.filter good).card + (S.filter bad).card * N := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
        Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_comm d]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right N hb) _

end ES
