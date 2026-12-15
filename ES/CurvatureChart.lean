import ES.Statement

/-!
# Local calculus for §4

The derivative of a trivariate polynomial along a holomorphic arc is the
sum of its three formal partials times the three velocities. We will use
two implicit charts, solving first for z and then for y.
-/

noncomputable section
open Filter Topology MvPolynomial
namespace ES.Curvature

theorem along (P : Poly) {a b c : ℂ → ℂ} {a' b' c' t : ℂ}
    (da : HasDerivAt a a' t) (db : HasDerivAt b b' t) (dc : HasDerivAt c c' t) :
    HasDerivAt (fun s => value P (a s) (b s) (c s))
      (value (pderiv 0 P) (a t) (b t) (c t) * a' +
       value (pderiv 1 P) (a t) (b t) (c t) * b' +
       value (pderiv 2 P) (a t) (b t) (c t) * c') t := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa [value] using hasDerivAt_const t r
  | add P Q hP hQ =>
    simp only [map_add, value] at *
    exact (hP.fun_add hQ).congr_deriv (by ring)
  | mul_X P i hP =>
    have hi : HasDerivAt (fun s => value (X i) (a s) (b s) (c s))
        (value (pderiv 0 (X i)) (a t) (b t) (c t) * a' +
         value (pderiv 1 (X i)) (a t) (b t) (c t) * b' +
         value (pderiv 2 (X i)) (a t) (b t) (c t) * c') t := by
      fin_cases i <;> simp [value, da, db, dc]
    simp only [value, pderiv_mul, map_add, map_mul] at *
    exact (hP.fun_mul hi).congr_deriv (by ring)

theorem smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : Poly) {a b c : E → ℂ} (da : ContDiff ℂ 1 a) (db : ContDiff ℂ 1 b)
    (dc : ContDiff ℂ 1 c) : ContDiff ℂ 1 (fun s => value P (a s) (b s) (c s)) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp only [value, eval_C]; exact contDiff_const
  | add P Q hP hQ =>
    simp only [value, map_add] at *
    exact hP.add hQ
  | mul_X P i hP =>
    simp only [value, map_mul, eval_X] at *
    apply hP.mul
    fin_cases i <;> simp [da, db, dc]

/-- A chart is valid on a product neighborhood. It includes both directions
of the defining identity, needed to recover the group alternative. -/
structure Chart (P : ℂ → ℂ → ℂ → ℂ) (x y z : ℂ) (g : ℂ → ℂ → ℂ) : Prop where
  center : g x y = z
  regular : ∀ᶠ p : ℂ × ℂ in 𝓝 (x,y), DifferentiableAt ℂ (Function.uncurry g) p
  graph : ∀ᶠ p : ℂ × ℂ in 𝓝 (x,y), P p.1 p.2 (g p.1 p.2) = 0
  eq_iff : ∀ᶠ p : (ℂ × ℂ) × ℂ in 𝓝 ((x,y),z), P p.1.1 p.1.2 p.2 = 0 ↔ g p.1.1 p.1.2 = p.2

variable {P : ℂ → ℂ → ℂ → ℂ} {x y z d : ℂ} {g : ℂ → ℂ → ℂ}

theorem chart_of_nonzero
    (hs : ContDiff ℂ 1 (fun p : (ℂ × ℂ) × ℂ => P p.1.1 p.1.2 p.2))
    (hp : P x y z = 0) (hd : HasDerivAt (P x y) d z) (hn : d ≠ 0) :
    ∃ g, Chart P x y z g := by
  let G := fun p : (ℂ × ℂ) × ℂ => P p.1.1 p.1.2 p.2
  let u := ((x,y),z)
  have hc : ContDiffAt ℂ 1 G u := hs.contDiffAt
  have h₁ : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have hinv : (fderiv ℂ G u ∘L .inr ℂ (ℂ × ℂ) ℂ).IsInvertible := by
    have hcs : ContDiffAt ℂ 1 (P x y) z :=
      hc.comp z (f := fun t => ((x,y),t)) (by fun_prop)
    have hne : deriv (P x y) z ≠ 0 := hd.deriv.symm ▸ hn
    exact ⟨_, ((hcs.hasStrictDerivAt h₁).hasStrictFDerivAt_equiv hne).hasFDerivAt.unique
      (((hc.differentiableAt h₁).hasFDerivAt.comp z (hasFDerivAt_prodMk_right (x,y) z)))⟩
  let h := hc.implicitFunction h₁ hinv
  refine ⟨fun a b => h (a,b), hc.implicitFunction_apply_self h₁ hinv, ?_, ?_, ?_⟩
  · have hev := (hc.contDiffAt_implicitFunction h₁ hinv).eventually (by simp)
    exact hev.mono fun _ h' => h'.differentiableAt h₁
  · exact (hc.eventually_apply_implicitFunction h₁ hinv).mono fun _ hv => hv.trans hp
  · exact (hc.eventually_apply_eq_iff_implicitFunction h₁ hinv).mono fun _ hv =>
      (by rw [← hp]; exact hv)

theorem Chart.tendsto (h : Chart P x y z g) :
    Tendsto (Function.uncurry g) (𝓝 (x,y)) (𝓝 z) := by
  rw [← h.center]
  exact h.regular.self_of_nhds.continuousAt.tendsto

theorem Chart.left (h : Chart P x y z g) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (x,y), DifferentiableAt ℂ (fun a => g a p.2) p.1 ∧
      ∀ᶠ a in 𝓝 p.1, P a p.2 (g a p.2) = 0 := by
  filter_upwards [h.regular, eventually_eventually_nhds.mpr h.graph] with p hd he
  have hf : DifferentiableAt ℂ (fun a => (a,p.2)) p.1 := by fun_prop
  exact ⟨hd.comp (g := Function.uncurry g) _ hf, hf.continuousAt.tendsto.eventually he⟩

theorem Chart.right (h : Chart P x y z g) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (x,y), DifferentiableAt ℂ (g p.1) p.2 ∧
      ∀ᶠ b in 𝓝 p.2, P p.1 b (g p.1 b) = 0 := by
  filter_upwards [h.regular, eventually_eventually_nhds.mpr h.graph] with p hd he
  have hf : DifferentiableAt ℂ (fun b => (p.1,b)) p.2 := by fun_prop
  exact ⟨hd.comp (g := Function.uncurry g) _ hf, hf.continuousAt.tendsto.eventually he⟩

end ES.Curvature
