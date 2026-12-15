import ES.SharpPolynomial

/-!
# No local additive chart for the sharpness example

Differentiate the additive identity on the graph in each variable.
The two equalities eliminate the derivative of the third coordinate map.
Testing the resulting identity at the corners of two rectangles suffices.
This avoids dividing by partial derivatives on their zero loci.
-/

namespace ES.Sharp

open Filter Topology

private theorem derivative_relation {φ ψ χ : ℂ → ℂ} {x y : ℂ}
    (hφ : DifferentiableAt ℂ φ x) (hψ : DifferentiableAt ℂ ψ y)
    (hχ : DifferentiableAt ℂ χ (f x y))
    (h : ∀ᶠ p : ℂ × ℂ in 𝓝 (x,y), φ p.1 + ψ p.2 + χ (f p.1 p.2) = 0) :
    deriv φ x * (-2 * (x - y)) = deriv ψ y * (1 + 2 * (x - y)) := by
  have dx : HasDerivAt (fun a => f a y) (1 + 2 * (x - y)) x := by
    simpa [f] using
      (hasDerivAt_id' x).fun_add (((hasDerivAt_id' x).sub_const y).fun_pow 2)
  have dy : HasDerivAt (fun b => f x b) (-2 * (x - y)) y := by
    simpa [f] using (((hasDerivAt_id' y).const_sub x).fun_pow 2).const_add x
  have hx : HasDerivAt (fun a => φ a + ψ y + χ (f a y)) 0 x := by
    apply (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
    exact (show ContinuousAt (fun a => (a, y)) x by fun_prop).tendsto.eventually h
  have hy : HasDerivAt (fun b => φ x + ψ b + χ (f x b)) 0 y := by
    apply (hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq
    exact (show ContinuousAt (fun b => (x, b)) y by fun_prop).tendsto.eventually h
  have ex := ((hφ.hasDerivAt.add_const (ψ y)).fun_add (hχ.hasDerivAt.comp x dx)).unique hx
  have ey := ((hψ.hasDerivAt.const_add (φ x)).fun_add (hχ.hasDerivAt.comp y dy)).unique hy
  linear_combination (-2 * (x - y)) * ex - (1 + 2 * (x - y)) * ey

set_option maxHeartbeats 600000 in
private theorem rectangle_identity {a b u v A B C D : ℂ}
    (e₀₀ : A * b = B * a)
    (e₁₀ : C * (b - u) = B * (a + u))
    (e₀₁ : A * (b + v) = D * (a - v))
    (e₁₁ : C * (b - u + v) = D * (a + u - v)) :
    A * u * v * (a + b) * (a - b + u - v) = 0 := by
  linear_combination
    (a + u) * (a - v) * (b - u + v) * e₀₀ -
    a * (a - v) * (b - u + v) * e₁₀ -
    a * (b - u) * (a + u - v) * e₀₁ +
    a * (b - u) * (a - v) * e₁₁

private theorem rectangle {A B : ℂ → ℂ} {x y u v : ℂ}
    (ha : A x ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ∀ i ∈ ({x,x+u} : Set ℂ), ∀ j ∈ ({y,y+v} : Set ℂ),
      A i * (-2 * (i - j)) = B j * (1 + 2 * (i - j))) :
    1 + 4 * (x-y) + 2 * u - 2 * v = 0 := by
  have hr := rectangle_identity (u := 2 * u) (v := 2 * v) (C := A (x+u)) (D := B (y+v))
    (h x (by simp) y (by simp))
    (by linear_combination h (x+u) (by simp) y (by simp))
    (by linear_combination h x (by simp) (y+v) (by simp))
    (by linear_combination h (x+u) (by simp) (y+v) (by simp))
  rw [show 1 + 2 * (x-y) + -2 * (x-y) = 1 by ring, mul_one] at hr
  have he := (mul_eq_zero.mp hr).resolve_left (by simp [ha, hu, hv])
  linear_combination he

/-- Even assuming only that the first coordinate map has nonzero derivative
at the center, the additive identity is impossible near a point of the graph. -/
theorem not_additive_graph {φ ψ χ : ℂ → ℂ} {x y : ℂ} (hx : deriv φ x ≠ 0)
    (h : ∀ᶠ p : ℂ × ℂ in 𝓝 (x,y),
      DifferentiableAt ℂ φ p.1 ∧ DifferentiableAt ℂ ψ p.2 ∧
      DifferentiableAt ℂ χ (f p.1 p.2) ∧ φ p.1 + ψ p.2 + χ (f p.1 p.2) = 0) :
    False := by
  have he : ∀ᶠ p : ℂ × ℂ in 𝓝 (x,y),
      deriv φ p.1 * (-2 * (p.1 - p.2)) = deriv ψ p.2 * (1 + 2 * (p.1 - p.2)) := by
    filter_upwards [eventually_eventually_nhds.mpr h] with p hp
    obtain ⟨hφ,hψ,hχ,_⟩ := hp.self_of_nhds
    exact derivative_relation hφ hψ hχ (hp.mono fun _ h' => h'.2.2.2)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp he
  have good : ∀ᶠ t : ℂ in 𝓝 0, x + t ∈ U ∧ y + t ∈ V ∧ y + 2*t ∈ V := by
    have h₁ : Tendsto (fun t => x+t) (𝓝 0) (𝓝 x) := by
      simpa using (show ContinuousAt (fun t => x+t) (0 : ℂ) by fun_prop).tendsto
    have h₂ : Tendsto (fun t => y+t) (𝓝 0) (𝓝 y) := by
      simpa using (show ContinuousAt (fun t => y+t) (0 : ℂ) by fun_prop).tendsto
    have h₃ : Tendsto (fun t => y+2*t) (𝓝 0) (𝓝 y) := by
      simpa using (show ContinuousAt (fun t => y+2*t) (0 : ℂ) by fun_prop).tendsto
    exact (h₁.eventually hU).and ((h₂.eventually hV).and (h₃.eventually hV))
  obtain ⟨t, ⟨htx,hty,h2ty⟩, ht⟩ := ((good.filter_mono
    (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))).and eventually_mem_nhdsWithin).exists
  change t ≠ 0 at ht
  have step (v : ℂ) (hv : v ≠ 0) (hv' : y+v ∈ V) :
      1 + 4 * (x-y) + 2 * t - 2 * v = 0 := by
    apply rectangle (B := deriv ψ) hx ht hv
    intro i hi j hj
    have hi' : i ∈ U := by
      rcases hi with rfl | hi
      · exact mem_of_mem_nhds hU
      · exact Set.mem_singleton_iff.mp hi ▸ htx
    have hj' : j ∈ V := by
      rcases hj with rfl | hj
      · exact mem_of_mem_nhds hV
      · exact Set.mem_singleton_iff.mp hj ▸ hv'
    exact hUV (show (i,j) ∈ U ×ˢ V from ⟨hi', hj'⟩)
  apply ht
  linear_combination (step t ht hty - step (2*t) (by simp [ht]) h2ty) / 2

end ES.Sharp
