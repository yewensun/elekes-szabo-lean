import ES.Walk
import ES.WalkLaw

/-!
# A law for all exceptional polynomials at once

At a prefix the witness for a polynomial is an assignment of *all* future
layers, unconstrained by the graph, that gives a nonzero value. A random
transition loses the witness only on a bivariate zero set. The construction
of the law uses the pair core alone.
-/

namespace ES.Walk

open Finset MvPolynomial
open scoped Classical

variable {A B : Finset ℂ} {G : Finset (ℂ × ℂ)} {T k n r : ℕ}

def Avoids (μ : Law (Fin k → ℂ × ℂ)) (w : Fin k → ℂ × ℂ) (n r T : ℕ) : Prop :=
  ∀ (Q : MvPolynomial (Fin k × Bool) ℂ) (v : Fin k → ℂ × ℂ), Extends n w v →
    eval (coords v) Q ≠ 0 →
    μ.prob (fun u => eval (coords u) Q = 0) ≤ 8 * (r : ℝ) * Q.totalDegree / T

private theorem average_bound {U : Finset ℂ} {V : Finset (ℂ × ℂ)} {D : ℕ}
    (ht : 0 < T) (hu : T ≤ U.card) (hd : U.card^2 ≤ 8 * V.card)
    (bad : ℂ × ℂ → Prop) (hb : (V.filter bad).card ≤ D * U.card)
    (e : ℂ × ℂ → ℝ) (he : ∀ q ∈ V, e q ≤ 1)
    (hg : ∀ q ∈ V, ¬ bad q → e q ≤ 8 * (r : ℝ) * D / T) :
    (∑ q ∈ V, e q) / V.card ≤ 8 * ((r+1 : ℕ) : ℝ) * D / T := by
  have hv : 0 < V.card := by
    have hp := ht.trans_le hu
    have : 0 < U.card ^ 2 := by positivity
    omega
  have hbad : ((V.filter bad).card : ℝ) / V.card ≤ 8 * (D : ℝ) / T := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hn : (V.filter bad).card * T ≤ 8 * D * V.card := calc
      _ ≤ (D * U.card) * U.card := Nat.mul_le_mul hb hu
      _ = D * U.card^2 := by ring
      _ ≤ D * (8 * V.card) := Nat.mul_le_mul_left D hd
      _ = _ := by ring
    exact_mod_cast hn
  let a := 8 * (r : ℝ) * D / T
  have hs : (∑ q ∈ V, e q) ≤ (V.card : ℝ) * a + (V.filter bad).card := by
    rw [← sum_boole, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro q hq
    split
    · exact (he q hq).trans (le_add_of_nonneg_left (by unfold a; positivity))
    · next h => simpa only [add_zero] using hg q hq h
  refine (div_le_div_of_nonneg_right hs (by positivity)).trans ?_
  rw [add_div, mul_div_cancel_left₀ _ (by positivity)]
  refine (add_le_add le_rfl hbad).trans ?_
  unfold a
  push_cast
  exact le_of_eq (by ring)

private theorem step_avoid {U : Finset ℂ} {V : Finset (ℂ × ℂ)} {w : Fin k → ℂ × ℂ}
    (ht : 0 < T) (hu : T ≤ U.card) (hv : V ⊆ U ×ˢ U) (hd : U.card^2 ≤ 8 * V.card)
    (hp : 0 < V.card) (hn : n < k)
    (μ : ℂ × ℂ → Law (Fin k → ℂ × ℂ))
    (hk : ∀ q ∈ V, ∀ u ∈ (μ q).supp, u ⟨n,hn⟩ = q)
    (hμ : ∀ q ∈ V, Avoids (μ q) (Function.update w ⟨n,hn⟩ q) (n+1) r T) :
    Avoids (Law.mix V hp (fun u => u ⟨n,hn⟩) μ hk) w n (r+1) T := by
  intro Q v hext hQ
  rw [Law.mix_prob]
  let j : Fin k := ⟨n,hn⟩
  let bad := fun q => eval (coords (Function.update v j q)) Q = 0
  have hb := (card_le_card (filter_subset_filter bad hv)).trans (update_zeros hQ j U)
  apply average_bound ht hu hd bad hb _ (fun q _ => (μ q).prob_le_one _)
  intro q hq good
  apply hμ q hq Q (Function.update v j q) _ good
  intro i hi
  by_cases hij : i = j
  · subst i
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hij, Function.update_of_ne hij]
    apply hext
    exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun h => hij (Fin.ext h))

/-- A uniform walk from a prescribed prefix, with joint point-mass and
exceptional-event bounds. -/
theorem sample {S : Bool → Finset (ℂ × ℂ)} (rich : Rich A B G T S) (ht : 0 < T)
    {w : Fin k → ℂ × ℂ} {p : ℂ × ℂ} (r : ℕ) (hn : n+r = k)
    (hp : p ∈ S (decide (n % 2 = 0))) (pre : Prefix A B G n p w) :
    ∃ μ : Law (Fin k → ℂ × ℂ),
      (∀ u ∈ μ.supp, Extends n w u ∧ Chain A B G u ∧ μ.mass u ≤ (8 / (T : ℝ)^2)^r) ∧
      Avoids μ w n r T := by
  induction r generalizing n p w with
  | zero =>
    rw [Nat.add_zero] at hn
    subst n
    refine ⟨Law.pure w, ?_, ?_⟩
    · simp [Law.pure, Extends, pre.chain]
    · intro Q v he hQ
      have h : v = w := funext fun i => he i i.isLt
      subst v
      rw [Law.pure_prob_zero (x := w) (P := fun u => eval (coords u) Q = 0) hQ]
      simp
  | succ r ih =>
    have hnk : n < k := by omega
    let j : Fin k := ⟨n,hnk⟩
    obtain ⟨U, hU, hu, V, hV, hd, he⟩ := rich _ p hp
    have hpos : 0 < V.card := by
      have h := ht.trans_le hU
      have : 0 < U.card ^ 2 := by positivity
      omega
    have next (q : ℂ × ℂ) (hq : q ∈ V) :=
      ih (n := n+1) (by omega) (p := q) (by rw [← parity]; exact (he q hq).1)
        (pre.succ hnk hu (hV hq) (he q hq).2)
    choose! μ hmass havoids using next
    have hk (q : ℂ × ℂ) (hq : q ∈ V) (u) (h : u ∈ (μ q).supp) : u j = q :=
      ((hmass q hq u h).1 j (Nat.lt_succ_self n)).trans (Function.update_self _ _ _)
    refine ⟨Law.mix V hpos (fun u => u j) μ hk, ?_,
      step_avoid ht hU hV hd hpos hnk μ hk havoids⟩
    intro u h
    obtain ⟨q,hq,h⟩ := Law.mix_mem V hpos (fun u => u j) μ hk h
    obtain ⟨hext,chain,hbound⟩ := hmass q hq u h
    refine ⟨?_, chain, ?_⟩
    · intro i hi
      exact (hext i (by omega)).trans (Function.update_of_ne
        (show i ≠ j from fun h => (Nat.ne_of_lt hi) (congrArg Fin.val h)) _ _)
    · change (μ (u j)).mass u / V.card ≤ _
      rw [hk q hq u h, pow_succ, div_eq_mul_one_div]
      refine mul_le_mul hbound ?_ (by positivity) (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast (Nat.pow_le_pow_left hU 2).trans hd

end ES.Walk
