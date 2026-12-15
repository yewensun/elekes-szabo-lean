import ES.Mixed

/-! The function field of the square-difference surface (§8). -/

noncomputable section
namespace ES.Square
open MvPolynomial

def F : Poly := X 1 + X 2 ^ 2 - X 0

@[simp] theorem value_F (x y z : ℂ) : value F x y z = y + z^2 - x := by
  simp [F, value]

theorem irreducible : Irreducible F := by
  let φ := aeval (![F, X 1, X 2] : Fin 3 → Poly) (R := ℂ)
  have h : φ F = X 0 := by simp [φ, F]
  have hcomp : φ.comp φ = AlgHom.id ℂ _ := by
    ext i
    fin_cases i <;> simp [φ, F]
  let e := AlgEquiv.ofAlgHom φ φ hcomp hcomp
  exact Irreducible.of_map (f := e)
    (by change Irreducible (φ F); rw [h]; exact X_prime.irreducible)

theorem allVariables : AllVariables F := by
  intro i h
  have h0 := congrArg (eval (![1,1,1] : Fin 3 → ℂ)) h
  fin_cases i <;> norm_num [F, pderiv_pow, Pi.single_apply] at h0

abbrev k := RatFunc ℂ
abbrev E := RatFunc k
def y : E := algebraMap k E RatFunc.X
def z : E := RatFunc.X
def p : Fin 3 → E := ![y + z^2, y, z]

private theorem independent : Function.Injective (aeval (![z,y] : Fin 2 → E) (R := ℂ)) := by
  let f := (IsScalarTower.toAlgHom ℂ (Polynomial ℂ) k).comp
    (uniqueAlgEquiv ℂ (Fin 1)).toAlgHom
  have hf : Function.Injective f :=
    (RatFunc.algebraMap_injective ℂ).comp (uniqueAlgEquiv ℂ (Fin 1)).injective
  have hfx : f (X 0) = RatFunc.X := by
    change algebraMap (Polynomial ℂ) k (uniqueAlgEquiv ℂ (Fin 1) (X 0)) = _
    rw [uniqueAlgEquiv_apply]
    simp
  let g := (IsScalarTower.toAlgHom ℂ (Polynomial k) E).comp
    ((Polynomial.mapAlgHom f).comp (MvPolynomial.finSuccEquiv ℂ 1).toAlgHom)
  have hg : aeval (![z,y] : Fin 2 → E) (R := ℂ) = g := by
    ext i
    rw [aeval_X]
    change _ = algebraMap (Polynomial k) E
      (Polynomial.map f.toRingHom (MvPolynomial.finSuccEquiv ℂ 1 (X i)))
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [finSuccEquiv_X_zero, Polynomial.map_X, RatFunc.algebraMap_X]
      rfl
    · rw [finSuccEquiv_X_succ, Polynomial.map_C, RatFunc.algebraMap_C]
      rw [Subsingleton.elim j (0 : Fin 1)]
      change y = RatFunc.C (f (X 0))
      rw [hfx]
      rfl
  rw [hg]
  exact (RatFunc.algebraMap_injective k).comp
    ((Polynomial.map_injective f.toRingHom hf).comp (MvPolynomial.finSuccEquiv ℂ 1).injective)

private def sub : Fin 3 → MvPolynomial (Fin 2) ℂ := ![X 1 + X 0 ^ 2, X 1, X 0]

private theorem rem_dvd (P : Poly) : F ∣ rename (![2,1] : Fin 2 → Fin 3) (bind₁ sub P) - P := by
  let φ := (rename (![2,1] : Fin 2 → Fin 3) (R := ℂ)).comp (bind₁ sub)
  change F ∣ φ P - P
  induction P using MvPolynomial.induction_on with
  | C c => simp [φ]
  | add P Q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X P i hp =>
    have hx : F ∣ φ (X i) - X i := by
      fin_cases i <;> simp [φ, sub, F]
    rw [map_mul, show φ P * φ (X i) - P * X i =
      (φ P - P) * φ (X i) + P * (φ (X i) - X i) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hx _)

private theorem kernel (P : Poly) : aeval p P = 0 ↔ F ∣ P := by
  constructor
  · intro h
    have he : bind₁ sub P = 0 := by
      apply independent
      rw [map_zero, aeval_bind₁]
      have hs : (fun i => aeval (![z,y] : Fin 2 → E) (sub i)) = p := by
        funext i
        fin_cases i <;> simp [p, sub]
      rwa [hs]
    simpa [he] using rem_dvd P
  · rintro ⟨Q, rfl⟩
    simp [F, p]

private theorem generated : IntermediateField.adjoin ℂ (Set.range p) = ⊤ := by
  let L := IntermediateField.adjoin ℂ (Set.range p)
  have hy : y ∈ L := IntermediateField.subset_adjoin ℂ _ ⟨1,rfl⟩
  have hz : z ∈ L := IntermediateField.subset_adjoin ℂ _ ⟨2,rfl⟩
  have hconst (c : k) : algebraMap k E c ∈ L := by
    have h : c ∈ IntermediateField.adjoin ℂ ({RatFunc.X} : Set k) := by
      rw [RatFunc.adjoin_X]
      exact IntermediateField.mem_top
    induction h using IntermediateField.adjoin_induction with
    | mem a ha => rwa [Set.mem_singleton_iff.mp ha]
    | algebraMap a => rw [← IsScalarTower.algebraMap_apply]; exact L.algebraMap_mem a
    | add a b _ _ ha hb => rw [map_add]; exact L.add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact L.mul_mem ha hb
    | inv a _ ha => rw [map_inv₀]; exact L.inv_mem ha
  apply eq_top_iff.mpr
  intro t ht
  clear ht
  have h : t ∈ IntermediateField.adjoin k ({RatFunc.X} : Set E) := by
    rw [RatFunc.adjoin_X]
    exact IntermediateField.mem_top
  induction h using IntermediateField.adjoin_induction with
  | mem a ha => rwa [Set.mem_singleton_iff.mp ha]
  | algebraMap a => exact hconst a
  | add a b _ _ ha hb => exact L.add_mem ha hb
  | mul a b _ _ ha hb => exact L.mul_mem ha hb
  | inv a _ ha => exact L.inv_mem ha

theorem field_model : FieldModel F p := ⟨kernel, generated⟩

end ES.Square
