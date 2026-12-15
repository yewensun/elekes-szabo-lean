import ES.Core
import ES.WalkProbability

/-!
# Section 2. Sampling chains of rectangles

The probability mass function is supported on graph homomorphisms. We use
its outer measure to state the probabilities of arbitrary sets, including
sets given by a bound on the number of walks in each boundary fiber.
-/

namespace ES
open Finset Filter MvPolynomial
open scoped Classical

namespace Walk

private theorem size_threshold {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ 2 ≤ ⌈(N : ℝ)^δ⌉₊ ∧
      ∀ m : ℕ, c * (N : ℝ)^(3/2 + δ) ≤ m → 100 * N^3 * ⌈(N : ℝ)^δ⌉₊ < m^2 := by
  have lim : Tendsto (fun N : ℕ => (N : ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, lim.eventually (eventually_gt_atTop 2),
      lim.eventually (eventually_gt_atTop (200 / c^2))] with N hn h2 hlarge
  have hN : (0 : ℝ) < N := by positivity
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (N : ℝ)^δ by positivity)
  refine ⟨hn, ?_, ?_⟩
  · have hmin := h2.le.trans (Nat.le_ceil _)
    exact_mod_cast hmin
  intro m hm
  have hs : ((N : ℝ)^(3/2 : ℝ))^(2 : ℕ) = (N : ℝ)^3 := by
    rw [← Real.rpow_mul_natCast hN.le, ← Real.rpow_natCast _ 3]
    norm_num
  have hl : (200 : ℝ) < (N : ℝ)^δ * c^2 := (div_lt_iff₀ (by positivity)).mp hlarge
  have hstep : (100 : ℝ) * ⌈(N : ℝ)^δ⌉₊ < c^2 * ((N : ℝ)^δ)^2 := by
    have := mul_lt_mul_of_pos_right hl (show (0 : ℝ) < (N : ℝ)^δ by positivity)
    nlinarith
  have : 100 * (N : ℝ)^3 * ⌈(N : ℝ)^δ⌉₊ < (m : ℝ)^2 := calc
    _ = (N : ℝ)^3 * (100 * ⌈(N : ℝ)^δ⌉₊) := by ring
    _ < (N : ℝ)^3 * (c^2 * ((N : ℝ)^δ)^2) :=
      mul_lt_mul_of_pos_left hstep (by positivity)
    _ = (c * (N : ℝ)^(3/2+δ))^2 := by rw [Real.rpow_add hN, ← hs]; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hm _
  exact_mod_cast this

private theorem event_card {L M N : ℕ} {A B : Finset ℂ} {G : Finset (ℂ × ℂ)}
    (hA : A.card ≤ N) (hB : B.card ≤ N)
    {μ : Law (Fin (L+2) → ℂ × ℂ)} (hμ : ∀ w ∈ μ.supp, Chain A B G w)
    (E : Set (Fin (L+2) → ℂ × ℂ))
    (hE : ∀ e, {w ∈ E | ends w = e}.encard ≤ M) :
    (μ.supp.filter (· ∈ E)).card ≤ M * N^4 := by
  let side := fun i : Fin (L+2) => if i.val % 2 = 0 then A else B
  let square := fun i => side i ×ˢ side i
  let bd := square 0 ×ˢ square (Fin.last (L+1))
  have hs (i : Fin (L+2)) : (square i).card ≤ N^2 := by
    have h : (side i).card ≤ N := by unfold side; split <;> assumption
    unfold square
    rw [card_product, sq]
    exact Nat.mul_le_mul h h
  have hb : bd.card ≤ N^4 := by
    unfold bd
    rw [card_product, show N^4 = N^2 * N^2 by ring]
    exact Nat.mul_le_mul (hs _) (hs _)
  have hmap : ∀ w ∈ μ.supp.filter (· ∈ E), ends w ∈ bd := by
    intro w hw
    have hc := (hμ w (mem_filter.mp hw).1).1
    exact mem_product.mpr ⟨hc _,hc _⟩
  refine (card_le_mul_card_image_of_maps_to hmap M ?_).trans (Nat.mul_le_mul_left _ hb)
  intro e _
  have sub : (((μ.supp.filter (· ∈ E)).filter (fun w => ends w = e)) :
      Set (Fin (L+2) → ℂ × ℂ)) ⊆ {w ∈ E | ends w = e} := by
    intro w hw
    obtain ⟨h1,h2⟩ := mem_filter.mp hw
    exact ⟨(mem_filter.mp h1).2,h2⟩
  have h := (Set.encard_mono sub).trans (hE e)
  rw [Set.encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h

private theorem event_prob {L M N T : ℕ} {A B : Finset ℂ} {G : Finset (ℂ × ℂ)}
    (hA : A.card ≤ N) (hB : B.card ≤ N)
    {μ : Law (Fin (L+2) → ℂ × ℂ)} (hμ : ∀ w ∈ μ.supp, Chain A B G w)
    (hm : ∀ w ∈ μ.supp, μ.mass w ≤ (8 / (T : ℝ)^2)^(L+2))
    (E : Set (Fin (L+2) → ℂ × ℂ))
    (hE : ∀ e, {w ∈ E | ends w = e}.encard ≤ M)
    {δ : ℝ} (hn : 0 < N) (ht : (N : ℝ)^δ ≤ T) :
    μ.prob (· ∈ E) ≤ (M : ℝ) * (N : ℝ)^4 * (8 * (N : ℝ)^(-2*δ))^(L+2) := by
  have he := event_card hA hB hμ E hE
  have step : 8 / (T : ℝ)^2 ≤ 8 * (N : ℝ)^(-2*δ) := by
    have hp : (0 : ℝ) < N := by positivity
    rw [show -2*δ = -(δ*(↑(2 : ℕ) : ℝ)) by push_cast; ring,
      Real.rpow_neg hp.le, Real.rpow_mul_natCast hp.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) ht _)
  unfold Law.prob
  calc
    _ ≤ ∑ _ ∈ μ.supp.filter (· ∈ E), (8 / (T : ℝ)^2)^(L+2) :=
      sum_le_sum fun w hw => hm w (mem_filter.mp hw).1
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul (by exact_mod_cast he) (pow_le_pow_left₀ (by positivity) step _)
        (by positivity) (by positivity)

end Walk

/-- Lemma 2.1. The same distribution works simultaneously for every
nonzero polynomial and every family of bounded boundary multiplicity.
Only positivity of δ is needed for the implication. -/
theorem sampling_chains (L : ℕ) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ (A B : Finset ℂ) (G : Finset (ℂ × ℂ)),
      A.card ≤ N → B.card ≤ N → G ⊆ A ×ˢ B → c * (N : ℝ)^(3/2 + δ) ≤ G.card →
      ∃ μ : PMF (Fin (L+2) → ℂ × ℂ), μ.support ⊆ {w | Chain A B G w} ∧
        (∀ (D : ℕ) (Q : MvPolynomial (Fin (L+2) × Bool) ℂ), Q ≠ 0 → Q.totalDegree ≤ D →
          μ.toOuterMeasure {w | eval (coords w) Q = 0} ≤
            ENNReal.ofReal (8 * ((L : ℝ)+2) * D * (N : ℝ)^(-δ))) ∧
        (∀ (M : ℕ) (E : Set (Fin (L+2) → ℂ × ℂ)),
          (∀ e, {w ∈ E | ends w = e}.encard ≤ M) →
          μ.toOuterMeasure E ≤
            ENNReal.ofReal ((M : ℝ) * (N : ℝ)^4 * (8 * (N : ℝ)^(-2*δ))^(L+2))) := by
  filter_upwards [Walk.size_threshold hδ hc] with N h
  obtain ⟨hn,ht,hsize⟩ := h
  intro A B G hA hB hG hM
  let T := ⌈(N : ℝ)^δ⌉₊
  have hT : (N : ℝ)^δ ≤ T := Nat.le_ceil _
  obtain ⟨S,⟨p,hp⟩,hr⟩ := dense_core' hA hB hG ht (hsize G.card hM)
  have pre : Walk.Prefix A B G 0 p (0 : Fin (L+2) → ℂ × ℂ) := by simp [Walk.Prefix]
  obtain ⟨μ, hs, avoid⟩ := Walk.sample hr (by omega) (L+2) (Nat.zero_add _) hp pre
  refine ⟨μ.pmf, fun w hw => (hs w (μ.pmf_support hw)).2.1, ?_, ?_⟩
  · intro D Q hQ hd
    have hex : ∃ x, eval x Q ≠ 0 := by
      by_contra! hall
      exact hQ (MvPolynomial.funext fun x => by rw [hall x, map_zero])
    obtain ⟨x,hx⟩ := hex
    let v := fun i : Fin (L+2) => (x (i,false), x (i,true))
    have heq : coords v = x := by funext ⟨i,b⟩; cases b <;> rfl
    rw [Walk.Law.pmf_prob, Real.rpow_neg (by positivity), ← div_eq_mul_inv]
    apply ENNReal.ofReal_le_ofReal
    refine (avoid Q v (by simp [Walk.Extends]) (by rw [heq]; exact hx)).trans ?_
    push_cast
    gcongr
  · intro M E hE
    rw [show E = {w | w ∈ E} from rfl, Walk.Law.pmf_prob]
    exact ENNReal.ofReal_le_ofReal (Walk.event_prob hA hB (fun w hw => (hs w hw).2.1)
      (fun w hw => (hs w hw).2.2) E hE hn hT)

end ES
