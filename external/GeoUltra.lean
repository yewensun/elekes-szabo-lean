import Mathlib
-- Adapted from project-04/src/P/M85983.lean. See README.md.
set_option autoImplicit false
noncomputable section
namespace w803620.w301416
variable {Ι : Type} {𝒰 : Ultrafilter Ι}
open Filter MvPolynomial Set

section
variable {A B : Ι → Type} [∀ n, Field (A n)] [∀ n, Field (B n)] {F G E : Type} [Field F] [Field G] [Field E]

structure w977758 (π : (∀ n, A n) →+* F) : Prop where
  w069986 : Function.Surjective π
  ker : ∀ f, π f = 0 ↔ ∀ᶠ n in (𝒰 : Filter Ι), f n = 0

variable (A) in
theorem w302246 : ∃ (F : Type) (_ : Field F) (π : (∀ n, A n) →+* F), w977758 (𝒰:=𝒰) π := by
  let I : Ideal (∀ n, A n) :=
    { carrier := {f | ∀ᶠ n in (𝒰 : Filter Ι), f n = 0}
      add_mem' := fun ha hb => by filter_upwards [ha, hb] with n p q using by simp [p, q]
      zero_mem' := Eventually.of_forall fun _ => rfl
      smul_mem' := fun c f h => by filter_upwards [h] with n p using by simp [p] }
  have : I.IsMaximal := Ideal.isMaximal_iff.2 ⟨fun h => by
      obtain ⟨n, hn⟩ := Eventually.exists h
      exact one_ne_zero hn, fun J x le hx w955980 => by
      have h : 1 - x⁻¹ * x ∈ I := by
        filter_upwards [Ultrafilter.eventually_not.2 hx] with n p using by simp [p]
      simpa using J.add_mem (le h) (J.mul_mem_left x⁻¹ w955980)⟩
  let _ := Ideal.Quotient.field I
  exact ⟨_, inferInstance, Ideal.Quotient.mk I, Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

variable {π : (∀ n, A n) →+* F} {ϖ : (∀ n, B n) →+* G}

theorem w977758.eq (h : w977758 (𝒰:=𝒰) π) (f g : ∀ n, A n) : π f = π g ↔ ∀ᶠ n in (𝒰 : Filter Ι), f n = g n := by
  rw [← sub_eq_zero, ← map_sub, h.ker]
  simp only [Pi.sub_apply, sub_eq_zero]

theorem w977758.map (h : w977758 (𝒰:=𝒰) π) (h' : w977758 (𝒰:=𝒰) ϖ) (g : ∀ n, A n →+* B n) : ∃ γ : F →+* G, ∀ f, γ (π f) = ϖ fun n => g n (f n) :=
  ⟨π.liftOfSurjective h.w069986 ⟨ϖ.comp (RingHom.pi fun n => (g n).comp (Pi.evalRingHom A n)), fun f hf => (h'.ker _).2 (by
    filter_upwards [(h.ker f).1 hf] with n p using (congrArg (g n) p).trans (map_zero _))⟩,
    fun f => π.liftOfRightInverse_comp_apply _ _ _ f⟩

theorem w977758.v417229 [∀ n, IsAlgClosed (A n)] (h : w977758 (𝒰:=𝒰) π) : IsAlgClosed F := by
  refine IsAlgClosed.of_exists_root _ fun p m i => ?_
  obtain ⟨q, rfl, e, m'⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := π) (Polynomial.map_surjective π h.w069986 p) m
  choose x hx using fun n => IsAlgClosed.exists_root (q.map (Pi.evalRingHom A n)) (by
    rw [m'.degree_map, e]; exact (Polynomial.degree_pos_of_irreducible i).ne')
  refine ⟨π x, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show q.eval x = 0 from funext fun n => ?_, map_zero]
  exact (Polynomial.eval₂_at_apply (Pi.evalRingHom A n) x).symm.trans ((Polynomial.eval_map _ _).symm.trans (hx n))

theorem w418405 {R σ : Type} [CommRing R] (ρ : E →+* F) {g : ∀ n, R →+* A n} {γ : R →+* E} (hγ : ∀ r, ρ (γ r) = π fun n => g n r)
    {z : ∀ n, σ → A n} {y : σ → E} (hy : ∀ i, ρ (y i) = π fun n => z n i) (P : MvPolynomial σ R) :
    ρ (eval₂ γ y P) = π fun n => eval₂ (g n) (z n) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa only [eval₂_C] using hγ r
  | add p q hp hq => simp only [eval₂_add]; rw [map_add, hp, hq, ← map_add]; rfl
  | mul_X p i hp => simp only [eval₂_mul, eval₂_X]; rw [map_mul, hp, hy, ← map_mul]; rfl

theorem w977758.w418405 (h : w977758 (𝒰:=𝒰) π) {R σ : Type} [CommRing R] (ρ : E →+* F) {g : ∀ n, R →+* A n} {γ : R →+* E}
    (hγ : ∀ r, ρ (γ r) = π fun n => g n r) {z : ∀ n, σ → A n} {y : σ → E} (hy : ∀ i, ρ (y i) = π fun n => z n i) (P : MvPolynomial σ R) :
    eval₂ γ y P = 0 ↔ ∀ᶠ n in (𝒰 : Filter Ι), eval₂ (g n) (z n) P = 0 := by
  rw [← h.ker, ← w301416.w418405 ρ hγ hy, map_eq_zero]

theorem w977758.fin (h : w977758 (𝒰:=𝒰) π) {k σ : Type} [Field k] [Finite σ] [∀ n, Algebra k (A n)] [Algebra k E] (ρ : E →+* F)
    (hγ : ∀ r, ρ (algebraMap k E r) = π fun n => algebraMap k (A n) r) {z : ∀ n, σ → A n} {y : σ → E}
    (hy : ∀ i, ρ (y i) = π fun n => z n i) : ∀ᶠ n in (𝒰 : Filter Ι), ∀ P : MvPolynomial σ k, aeval y P = 0 → aeval (z n) P = 0 := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker (aeval y : MvPolynomial σ k →ₐ[k] E))
  have : ∀ᶠ n in (𝒰 : Filter Ι), ∀ P ∈ s, aeval (z n) P = 0 := (eventually_all_finset s).2 fun P m =>
    (h.w418405 ρ hγ hy P).1 (show P ∈ RingHom.ker (aeval y : MvPolynomial σ k →ₐ[k] E) from hs ▸ Submodule.subset_span m)
  filter_upwards [this] with n p P hP
  exact (Submodule.span_le (p := RingHom.ker (aeval (z n) : MvPolynomial σ k →ₐ[k] A n))).2 p (hs.ge hP)
end

theorem clear {k L L' σ ν : Type} [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L'] {ξ : σ → L} {τ : σ → L'}
    (h : ∀ Q : MvPolynomial σ k, aeval ξ Q = 0 → aeval τ Q = 0) {y : ν → L} {x : ν → L'}
    (hy : ∀ i, ∃ a b : MvPolynomial σ k, aeval τ b ≠ 0 ∧ y i * aeval ξ b = aeval ξ a ∧ x i * aeval τ b = aeval τ a)
    (P : MvPolynomial ν k) (hP : aeval y P = 0) : aeval x P = 0 := by
  have : ∃ a b : MvPolynomial σ k, aeval τ b ≠ 0 ∧ aeval y P * aeval ξ b = aeval ξ a ∧ aeval x P * aeval τ b = aeval τ a := by
    clear hP
    induction P using MvPolynomial.induction_on with
    | C r => exact ⟨C r, 1, by simp, by simp, by simp⟩
    | add p q hp hq =>
      obtain ⟨a, b, p0, p1, p2⟩ := hp
      obtain ⟨a', b', q0, w087246, w105579⟩ := hq
      refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero p0 q0, ?_, ?_⟩
      · simp only [map_add, map_mul]; rw [← p1, ← w087246]; ring
      · simp only [map_add, map_mul]; rw [← p2, ← w105579]; ring
    | mul_X p i hp =>
      obtain ⟨a, b, p0, p1, p2⟩ := hp
      obtain ⟨a', b', q0, w087246, w105579⟩ := hy i
      refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero p0 q0, ?_, ?_⟩
      · simp only [map_mul, aeval_X]; rw [← p1, ← w087246]; ring
      · simp only [map_mul, aeval_X]; rw [← p2, ← w105579]; ring
  obtain ⟨a, b, p0, p1, p2⟩ := this
  rw [hP, zero_mul] at p1
  exact (mul_eq_zero.1 (p2.trans (h a p1.symm))).resolve_right p0


theorem w903254 {F E μ : Type} [Field F] [Field E] [Algebra F E] (w : μ → E) :
    IntermediateField.adjoin F (range fun i => (⟨w i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩ : IntermediateField.adjoin F (range w))) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← range_comp]
  rfl

theorem w287822 {F G μ : Type} [Field F] [Field G] (β : F →+* G) (g : μ → G) : ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (ρ : E →+* G)
    (y : μ → E), IntermediateField.adjoin F (range y) = ⊤ ∧ (∀ i, ρ (y i) = g i) ∧ ∀ c, ρ (algebraMap F E c) = β c :=
  letI := β.toAlgebra
  ⟨IntermediateField.adjoin F (range g), _, _, (IntermediateField.val _).toRingHom, _, w903254 g, fun _ => rfl, fun _ => rfl⟩

section
variable {k F G E σ : Type} [Field k] [Field F] [Field G] [Field E] {B : Ι → Type} [∀ n, Field (B n)] {ϖ : (∀ n, B n) →+* G}

theorem w977758.v964276 (h : w977758 (𝒰:=𝒰) ϖ) (u v : ∀ n, B n) (v0 : ∀ n, v n ≠ 0) : ϖ u / ϖ v = ϖ fun n => u n / v n := by
  rw [div_eq_iff fun z => ((h.ker v).1 z).exists.elim v0, ← map_mul]
  exact congrArg ϖ (funext fun n => (div_mul_cancel₀ _ (v0 n)).symm)

theorem w487973 [∀ n, Algebra k (B n)] [Algebra F E] {π : (Ι → k) →+* F} (ρ : E →+* G)
    (h : ∀ f, ρ (algebraMap F E (π f)) = ϖ fun n => algebraMap k (B n) (f n)) {z : ∀ n, σ → B n} {y : σ → E}
    (hy : ∀ i, ρ (y i) = ϖ fun n => z n i) (Q : MvPolynomial σ (Ι → k)) :
    ρ (aeval y (MvPolynomial.map π Q)) = ϖ fun n => aeval (z n) (MvPolynomial.map (Pi.evalRingHom (fun _ => k) n) Q) := by
  simp only [aeval_def, eval₂_map]
  exact w418405 ρ h hy Q


variable [∀ n, Algebra k (B n)] [Algebra F E] {π : (Ι → k) →+* F} (l : w977758 (𝒰:=𝒰) π) (w570789 : w977758 (𝒰:=𝒰) ϖ) (ρ : E →+* G)
  (h : ∀ f, ρ (algebraMap F E (π f)) = ϖ fun n => algebraMap k (B n) (f n)) {ξ : ∀ n, σ → B n} {Y : Ι → Set (σ → k)}
  (hξ : ∀ n P, aeval (ξ n) P = 0 ↔ ∀ x ∈ Y n, eval x P = 0)
include l w570789 h hξ

theorem v279909 {y : σ → E} (hy : ∀ i, ρ (y i) = ϖ fun n => ξ n i) {Z : Ι → Set (σ → k)} (le : ∀ n, Z n ⊆ Y n)
    (w512847 : ∀ n (P : MvPolynomial σ k), (∀ x ∈ Z n, eval x P = 0) → ∀ x ∈ Y n, eval x P = 0)
    (P : MvPolynomial σ F) (hP : aeval y P ≠ 0) : ∃ x : Ι → σ → k, (∀ᶠ n in (𝒰 : Filter Ι), x n ∈ Z n) ∧
      (∀ Q : MvPolynomial σ F, aeval y Q = 0 → aeval (fun i => π fun n => x n i) Q = 0) ∧ aeval (fun i => π fun n => x n i) P ≠ 0 := by
  obtain ⟨P, rfl⟩ := map_surjective π l.w069986 P
  have : ∀ᶠ n in (𝒰 : Filter Ι), ∃ x, x ∈ Z n ∧ eval x (MvPolynomial.map (Pi.evalRingHom (fun _ => k) n) P) ≠ 0 := by
    filter_upwards [Ultrafilter.eventually_not.2 fun z => hP ((map_eq_zero ρ).1 ((w487973 ρ h hy P).trans ((w570789.ker _).2 z)))] with n p
    by_contra! c
    exact p ((hξ n _).2 (w512847 n _ c))
  obtain ⟨x, hx⟩ := this.choice
  have e := w487973 (B := fun _ => k) (ϖ := π) (π := π) (RingHom.id F) (fun _ => rfl) (z := x) (y := fun i => π fun n => x n i) fun _ => rfl
  refine ⟨x, hx.mono fun _ p => p.1, fun Q hQ => ?_, fun z => ?_⟩
  · obtain ⟨Q, rfl⟩ := map_surjective π l.w069986 Q
    refine (e Q).trans ((l.ker _).2 ?_)
    filter_upwards [hx, (w570789.ker _).1 ((w487973 ρ h hy Q).symm.trans ((map_eq_zero ρ).2 hQ))] with n p q using (hξ n _).1 q _ (le n p.1)
  · obtain ⟨n, p, q⟩ := (hx.and ((l.ker _).1 ((e P).symm.trans z))).exists
    exact p.2 q


end

end w803620.w301416
