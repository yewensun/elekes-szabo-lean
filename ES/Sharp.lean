import ES.Statement
import ES.SharpLocal
import ES.SharpCurvature

/-!
# Sharpness of the exponent in §1

The same quadratic surface works at every scale. We verify the local obstruction
at every point, the exact finite construction, and the real-exponent lower bound.
-/

namespace ES.Sharp

open Filter Topology

theorem not_localAdd {x y z : ℂ} (hz : value F x y z = 0) :
    ¬ LocalAdd F x y z := by
  obtain rfl : f x y = z := sub_eq_zero.mp ((eval_F x y z).symm.trans hz)
  rintro ⟨φ, ψ, χ, hφ, _, _, U, hU, V, hV, W, hW, dφ, dψ, dχ, h⟩
  have hu : ∀ᶠ a in 𝓝 x, U ∈ 𝓝 a := eventually_eventually_nhds.mpr hU
  have hv : ∀ᶠ b in 𝓝 y, V ∈ 𝓝 b := eventually_eventually_nhds.mpr hV
  have hw : ∀ᶠ c in 𝓝 (f x y), W ∈ 𝓝 c := eventually_eventually_nhds.mpr hW
  have hf : ContinuousAt (fun p : ℂ × ℂ => f p.1 p.2) (x,y) := by
    unfold f
    fun_prop
  apply not_additive_graph (ψ := ψ) (χ := χ) (y := y) hφ
  filter_upwards [continuousAt_fst.tendsto.eventually hu,
    continuousAt_snd.tendsto.eventually hv, hf.tendsto.eventually hw] with p hp hq hr
  refine ⟨dφ.differentiableAt hp, dψ.differentiableAt hq, dχ.differentiableAt hr, ?_⟩
  exact (h _ (mem_of_mem_nhds hp) _ (mem_of_mem_nhds hq) _ (mem_of_mem_nhds hr)).mp
    (by simp [value])

theorem not_groupType : ¬ GroupType F := by
  rintro ⟨Q, ⟨x,y,z,hz,hQ⟩, hadd⟩
  exact not_localAdd hz (hadd x y z hz hQ)

theorem surface : Surface 2 F :=
  ⟨irreducible_F, partial_F, degree_F.le, not_groupType⟩

/-- The integer interval from 1 through N, inclusive. -/
def interval (N : ℕ) : Finset ℤ := Finset.Icc 1 N

@[simp] theorem card_interval (N : ℕ) : (interval N).card = N := by
  simp [interval, Int.card_Icc]

private theorem mem_interval {n N : ℕ} (h₁ : 1 ≤ n) (h₂ : n ≤ N) :
    (n : ℂ) ∈ integers (interval N) := by
  refine Finset.mem_image.mpr ⟨(n : ℤ), Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · exact_mod_cast h₁
  · exact_mod_cast h₂
  · simp

noncomputable def count (N : ℕ) : ℕ :=
  let S := integers (interval N)
  incidences F S S S

/-- Use the distinct triples (k, k+j, k+j²). -/
theorem count_ge (N : ℕ) :
    N / 2 * ((N / 2).sqrt + 1) ≤ count N := by
  let P := Finset.Icc 1 (N/2) ×ˢ Finset.Icc 0 (N/2).sqrt
  let t : ℕ × ℕ → ℂ × ℂ × ℂ := fun (k,j) => (k, (k : ℂ) + j, (k : ℂ) + (j : ℂ)^2)
  have hP : P.card = N / 2 * ((N / 2).sqrt + 1) := by
    simp [P, Finset.card_product, Nat.card_Icc]
  rw [← hP]
  unfold count incidences
  apply Finset.card_le_card_of_injOn t
  · rintro ⟨k,j⟩ h
    obtain ⟨hk,hk'⟩ : 1 ≤ k ∧ k ≤ N/2 := Finset.mem_Icc.mp (Finset.mem_product.mp h).1
    have hj : j ≤ (N/2).sqrt := (Finset.mem_Icc.mp (Finset.mem_product.mp h).2).2
    have hj2 : j^2 ≤ N/2 := Nat.le_sqrt'.mp hj
    have hj' := hj.trans (Nat.sqrt_le_self _)
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_interval hk (by omega),
      Finset.mem_product.mpr ⟨?_, ?_⟩⟩, ?_⟩
    · simpa [t] using mem_interval (n := k+j) (N := N) (by omega) (by omega)
    · change (k : ℂ) + (j : ℂ)^2 ∈ integers (interval N)
      rw [← Nat.cast_pow, ← Nat.cast_add]
      exact mem_interval (by omega) (by omega)
    · simp [t, value, f]
  · rintro ⟨k,j⟩ _ ⟨k',j'⟩ _ ht
    have hk : (k : ℂ) = k' := congrArg Prod.fst ht
    have hj : (k : ℂ) + j = (k' : ℂ) + j' := congrArg (fun p => p.2.1) ht
    rw [hk] at hj
    exact Prod.ext (Nat.cast_injective hk) (Nat.cast_injective (add_left_cancel hj))

theorem lower_bound (N : ℕ) (h : 2 ≤ N) :
    (1/6 : ℝ) * (N : ℝ) ^ (3/2 : ℝ) ≤ (count N : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h₁ : (N : ℝ) ≤ 3 * ↑(N/2 : ℕ) := by
    exact_mod_cast (show N ≤ 3 * (N/2) by omega)
  have h₂ : Real.sqrt N ≤ 2 * (↑((N/2).sqrt : ℕ) + (1 : ℝ)) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hb : (N : ℝ) ≤ 3 * (↑((N/2).sqrt : ℕ) + (1 : ℝ)) ^ 2 := by
      exact_mod_cast (show N ≤ 3 * ((N/2).sqrt + 1)^2 by
        have : N/2 < ((N/2).sqrt + 1)^2 := Nat.lt_succ_sqrt' (N / 2)
        omega)
    nlinarith [sq_nonneg (↑((N/2).sqrt : ℕ) + (1 : ℝ))]
  rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hn, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  calc
    _ ≤ (↑(N/2 : ℕ) : ℝ) * (↑((N/2).sqrt : ℕ) + 1) := by
      linarith only [mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (by positivity)]
    _ ≤ _ := by exact_mod_cast count_ge N

/-- Along all sufficiently large intervals, every smaller exponent fails,
regardless of its implied constant. -/
theorem defeats_smaller_exponent (α c : ℝ) (h : α < 3/2) :
    ∀ᶠ N : ℕ in atTop, c * (N : ℝ)^α < (count N : ℝ) := by
  have hg : Tendsto (fun n : ℕ => (n : ℝ)^(3/2 - α)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hg.eventually (eventually_gt_atTop (6*c)), eventually_ge_atTop 2] with N hb hN
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [Real.rpow_sub hn] at hb
  have := (lt_div_iff₀ (Real.rpow_pos_of_pos hn α)).mp hb
  linarith only [this, lower_bound N hN]

end ES.Sharp
