import ES.RegularForm
import ES.TreeJacobian

/-! # Distinct branch hyperplanes of the rectangle chain -/

noncomputable section
namespace ES.Power

open Finset ES.Cuts MvPolynomial

variable {k : Type} [Field k] {L : ℕ}

def branch (b : Vertex L → k) (e : Edge L) := form b (left e) - form b (right e)

private theorem inside_edge (hL : 0 < L) (e : Edge L) :
    left e ∉ boundary ∨ right e ∉ boundary := by
  by_contra! h
  have h₁ : (left e).1 = 0 ∨ (left e).1 = Fin.last (L+1) := by
    simpa [boundary] using h.1
  have h₂ : (right e).1 = 0 ∨ (right e).1 = Fin.last (L+1) := by
    simpa [boundary] using h.2
  simp only [left, right, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_zero,
    Fin.val_last] at h₁ h₂
  omega

private theorem form_coeff (b : Vertex L → k) (x : Vertex L) (i : Fin (2*L)) :
    (form b x).coeff (Finsupp.single i 1) = if x = ↑(interior L i) then 1 else 0 := by
  by_cases h : x ∈ boundary
  · have hne : x ≠ ↑(interior L i) := fun he => mem_compl.mp (interior L i).property (he ▸ h)
    rw [form_boundary b x h,coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero),
      ite_eq_right hne]
  obtain ⟨j,rfl⟩ := interior_exists h
  rw [form_interior,coeff_X]
  simp [Finsupp.single_eq_single_iff]

theorem branch_prime (b : Vertex L → k) (hL : 0 < L) (i : Edge L) :
    Prime (branch b i) := by
  have hl (x : Vertex L) : (form b x).totalDegree ≤ 1 := by
    unfold form
    split <;> simp
  have hle : (branch b i).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (hl _) (hl _))
  have hne : ∃ t : Fin (2*L), (branch b i).coeff (Finsupp.single t 1) ≠ 0 := by
    rcases inside_edge hL i with h | h
    · obtain ⟨t,ht⟩ := interior_exists h
      exact ⟨t,by simp [branch, form_coeff, ht, (left_ne_right i).symm]⟩
    · obtain ⟨t,ht⟩ := interior_exists h
      exact ⟨t,by simp [branch, form_coeff, ht, left_ne_right i]⟩
  obtain ⟨t,ht⟩ := hne
  have hdeg : (branch b i).totalDegree = 1 := by
    by_contra h
    have hc := totalDegree_eq_zero_iff_eq_C.mp (show (branch b i).totalDegree = 0 by omega)
    exact ht ((congrArg (fun p : MvPolynomial (Fin (2*L)) k => p.coeff (Finsupp.single t 1)) hc).trans
      (coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero) _))
  apply Irreducible.prime
  apply irreducible_of_totalDegree_eq_one hdeg
  intro x hx
  apply isUnit_iff_ne_zero.mpr
  rintro rfl
  exact ht (zero_dvd_iff.mp (hx _))

theorem form_inj (b : Vertex L → k) (hb : Set.InjOn b ↑(boundary (L := L))) :
    Function.Injective (form b) := by
  intro x y h
  have ht (i : Fin (2*L)) := congrArg (fun p : MvPolynomial (Fin (2*L)) k => p.coeff (Finsupp.single i 1)) h
  simp only [form_coeff] at ht
  by_cases hx : x ∈ boundary
  · by_cases hy : y ∈ boundary
    · rw [form_boundary _ _ hx,form_boundary _ _ hy] at h
      exact hb hx hy (C_injective _ _ h)
    obtain ⟨i,hi⟩ := interior_exists hy
    by_contra hne
    simpa [hi,hne] using ht i
  obtain ⟨i,hi⟩ := interior_exists hx
  by_contra hne
  simpa [hi,Ne.symm hne] using ht i

private theorem branch_collapsed (b : Vertex L → k)
    (hb : Set.InjOn b ↑(boundary (L := L))) (x y : Vertex L) (hx : x ∉ boundary)
    (j : Edge L) (hd : form b x - form b y ∣ branch b j) :
    (x = left j ∧ y = right j) ∨ (x = right j ∧ y = left j) := by
  let f := fun t => if (interior L t).val = x then form b y else X t
  let g := fun z => if z = x then y else z
  have he (z : Vertex L) : bind₁ f (form b z) = form b (g z) := by
    by_cases hz : z ∈ boundary
    · have hzx : z ≠ x := fun e => hx (e ▸ hz)
      simp [g,hzx,hz]
    obtain ⟨t,rfl⟩ := interior_exists hz
    rw [form_interior,bind₁_X_right]
    by_cases he : (interior L t).val = x <;> simp [f,g,he]
  have hxy : g x = g y := by
    by_cases h : y = x <;> simp [g,h]
  have hc := map_dvd (bind₁ f) hd
  rw [map_sub,he,he,hxy,sub_self,zero_dvd_iff,branch,map_sub,he,he,sub_eq_zero] at hc
  have h := form_inj b hb hc
  unfold g at h
  have hj := left_ne_right j
  split_ifs at h <;> grind

private theorem edges_eq {i j : Edge L} (hl : left i = left j) (hr : right i = right j) :
    i = j := by
  simp only [left, right, Prod.mk.injEq, Fin.castSucc_inj, Fin.succ_inj] at hl hr
  exact Prod.ext hl.1 (Prod.ext hl.2 hr.2)

private theorem no_reversed {i j : Edge L} (hl : left i = right j) (hr : right i = left j) :
    False := by
  have hi := left_lt_right i
  rw [hl,hr] at hi
  exact (left_lt_right j).asymm hi

/-- Collapse one interior endpoint onto the other endpoint. The only
edge difference killed by the resulting substitution is its own. -/
theorem branch_nodvd (b : Vertex L → k) (hL : 0 < L)
    (hb : Set.InjOn b ↑(boundary (L := L))) (i j : Edge L) (h : i ≠ j) :
    ¬ branch b i ∣ branch b j := by
  intro hd
  rcases inside_edge hL i with hl | hr
  · rcases branch_collapsed b hb _ _ hl j hd with h' | h'
    · exact h (edges_eq h'.1 h'.2)
    · exact no_reversed h'.1 h'.2
  · have hd' : form b (right i) - form b (left i) ∣ branch b j := by
      rw [← neg_sub,neg_dvd]
      exact hd
    rcases branch_collapsed b hb _ _ hr j hd' with h' | h'
    · exact no_reversed h'.2 h'.1
    · exact h (edges_eq h'.2 h'.1)

end ES.Power
