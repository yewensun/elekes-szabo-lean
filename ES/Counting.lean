import ES.Core
import ES.Walk

/-!
## Counting chains by their boundary (§§2, 8)

The two endpoint layers have at most `N^4` possible values. A bound of
`M` away from one exceptional polynomial therefore contradicts the
branching estimate as soon as `T^(L+2) > M*N^4`. Choosing `T` by rounding
up gives a uniform constant, including for small N.
-/

namespace ES

open Finset

theorem Thin.card_le {L M N : ℕ} {A B : Finset ℂ} {G : Finset (ℂ × ℂ)}
    {Q : MvPolynomial (Fin (L+2) × Bool) ℂ} (h : Thin A B G Q M)
    (hA : A.card ≤ N) (hB : B.card ≤ N)
    (W : Finset (Fin (L+2) → ℂ × ℂ))
    (hW : ∀ w ∈ W, Chain A B G w ∧ MvPolynomial.eval (coords w) Q ≠ 0) :
    W.card ≤ M * N^4 := by
  classical
  let side := fun i : Fin (L+2) => if i.val % 2 = 0 then A else B
  let square := fun i => side i ×ˢ side i
  let bd := square 0 ×ˢ square (Fin.last (L+1))
  have hsq (i : Fin (L+2)) : (square i).card ≤ N^2 := by
    have hu : (side i).card ≤ N := by unfold side; split <;> assumption
    rw [show square i = side i ×ˢ side i from rfl, card_product, sq]
    exact Nat.mul_le_mul hu hu
  have hbd : bd.card ≤ N^4 := by
    unfold bd
    rw [card_product, show N^4 = N^2 * N^2 by ring]
    exact Nat.mul_le_mul (hsq _) (hsq _)
  have hmap : ∀ w ∈ W, ends w ∈ bd := fun w hw =>
    mem_product.mpr ⟨(hW w hw).1.1 _, (hW w hw).1.1 _⟩
  refine (card_le_mul_card_image_of_maps_to hmap M ?_).trans (Nat.mul_le_mul_left _ hbd)
  intro e _
  apply h
  · exact fun w hw => hW w (mem_filter.mp hw).1
  · exact fun w hw v hv => (mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm

private theorem threshold {ε : ℝ} (he : 0 < ε) {L : ℕ}
    (hL : 4 ≤ ε * ((L+2 : ℕ) : ℝ)) (D M : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ N m : ℕ, N ≠ 0 →
      (∀ T : ℕ, 16 * (D + 1) ≤ T → M * N^4 < T^(L+2) →
        m^2 ≤ 100 * N^3 * T^2) →
      (m : ℝ) ≤ c * (N : ℝ) ^ (3/2 + ε) := by
  let K : ℕ := 16 * (D + 1) + M + 1
  have hk : 1 ≤ K := by unfold K; omega
  have hkm : M < K := by unfold K; omega
  refine ⟨10 * ((K : ℝ) + 1), by positivity, ?_⟩
  intro N m hN hm
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hn
  have hr := Real.one_le_rpow hn he.le
  let T := ⌈(K : ℝ) * (N : ℝ)^ε⌉₊
  have ht : (K : ℝ) * (N : ℝ)^ε ≤ T := Nat.le_ceil _
  have ht' : (T : ℝ) ≤ ((K : ℝ) + 1) * (N : ℝ)^ε := by
    unfold T
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [add_mul, one_mul]
    exact add_le_add_right hr _
  have hmin : 16 * (D + 1) ≤ T := by
    have hkt : (K : ℝ) ≤ T := (le_mul_of_one_le_right (by positivity) hr).trans ht
    have : K ≤ T := by exact_mod_cast hkt
    unfold K at this
    omega
  have hsize : M * N^4 < T^(L+2) := by
    have hpow : (N : ℝ)^4 ≤ ((N : ℝ)^ε)^(L+2) := by
      rw [← Real.rpow_mul_natCast hp.le]
      exact (Real.rpow_natCast N 4).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le hn (by exact_mod_cast hL))
    have hkpow : (M : ℝ) < (K : ℝ)^(L+2) := by
      have : M < K^(L+2) := hkm.trans_le (le_self_pow₀ hk (by omega))
      exact_mod_cast this
    have : (M : ℝ) * (N : ℝ)^4 < (T : ℝ)^(L+2) := calc
      _ < (K : ℝ)^(L+2) * ((N : ℝ)^ε)^(L+2) :=
        mul_lt_mul_of_pos_of_nonneg' hkpow hpow (by positivity) (by positivity)
      _ = ((K : ℝ) * (N : ℝ)^ε)^(L+2) := (mul_pow _ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) ht _
    exact_mod_cast this
  apply le_of_sq_le_sq _ (by positivity)
  have h32 : ((N : ℝ) ^ (3/2 : ℝ)) ^ (2 : ℕ) = (N : ℝ)^3 := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast _ 3]
    norm_num
  calc
    (m : ℝ)^2 ≤ 100 * (N : ℝ)^3 * (T : ℝ)^2 := by exact_mod_cast hm T hmin hsize
    _ ≤ 100 * (N : ℝ)^3 * (((K : ℝ) + 1) * (N : ℝ)^ε)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht' _) (by positivity)
    _ = _ := by rw [Real.rpow_add hp, ← h32]; ring


/-- The deterministic chain argument gives the uniform graph estimate for
every fixed chain length long enough to overcome the four boundary choices. -/
theorem graph_bound_at {ε : ℝ} (he : 0 < ε) {L : ℕ}
    (hL : 4 ≤ ε * ((L+2 : ℕ) : ℝ)) (D M : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (A B : Finset ℂ) (G : Finset (ℂ × ℂ))
      (Q : MvPolynomial (Fin (L+2) × Bool) ℂ),
      A.card ≤ N → B.card ≤ N → G ⊆ A ×ˢ B → Q ≠ 0 → Q.totalDegree ≤ D →
      Thin A B G Q M → (G.card : ℝ) ≤ c * (N : ℝ) ^ (3/2 + ε) := by
  obtain ⟨c, hc, hc'⟩ := threshold he hL D M
  refine ⟨c, hc, ?_⟩
  intro N A B G Q hA hB hG hQ hD hthin
  by_cases hN : N = 0
  · have h0 : G.card = 0 := by
      have hcard := card_le_card hG
      rw [card_product, show A.card = 0 by omega, zero_mul] at hcard
      omega
    rw [h0, Nat.cast_zero]
    positivity
  apply hc' N G.card hN
  intro T ht hsize
  by_contra! hd
  obtain ⟨W, hw, hW⟩ := many_walks (L+2) Q hQ (T := T) (by omega)
    (dense_core hA hB hG (by omega) hd)
  exact (not_le_of_gt hsize) (hw.trans (hthin.card_le hA hB W hW))

/-- Choose the chain length before the degree and fiber bounds. -/
theorem graph_bound {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ D M : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ (N : ℕ) (A B : Finset ℂ) (G : Finset (ℂ × ℂ))
        (Q : MvPolynomial (Fin (L+2) × Bool) ℂ),
        A.card ≤ N → B.card ≤ N → G ⊆ A ×ˢ B → Q ≠ 0 → Q.totalDegree ≤ D →
        Thin A B G Q M → (G.card : ℝ) ≤ c * (N : ℝ) ^ (3/2 + ε) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (4 / ε)
  refine ⟨k+1, by omega, fun D M => graph_bound_at he ?_ D M⟩
  rw [mul_comm, ← div_le_iff₀ he]
  exact hk.trans (Nat.cast_le.mpr (by omega))

end ES
