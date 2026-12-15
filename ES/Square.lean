import ES.SquareField

/-!
## A mixed projection on a surface of group type (§8)

For x = y + z², the place z = 0 on ℂ(y)(z) has both residues equal
to the transcendental y. Every plane polynomial is constant modulo z²
over ℂ(y), so an order-one parameter cannot descend from the plane.
-/

noncomputable section
namespace ES.Square
open ER.DiscreteOrder MvPolynomial
open scoped Topology

theorem groupType : GroupType F := by
  refine ⟨X 2, ⟨1,0,1, by simp, by simp [value]⟩, ?_⟩
  intro a b c _ hc
  have hn : c ≠ 0 := by simpa [value] using hc
  refine ⟨fun t => -t, id, fun t => t^2, ?_, ?_, ?_, Set.univ, Filter.univ_mem,
    Set.univ, Filter.univ_mem, Set.univ, Filter.univ_mem, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simpa [deriv_pow] using hn
  · exact (differentiable_id.neg).differentiableOn
  · exact differentiable_id.differentiableOn
  · exact (differentiable_id.pow 2).differentiableOn
  · intro x _ b _ c _
    rw [value_F, id_eq, show b + c^2 - x = -x + b + c^2 by ring]

private abbrev O : ValuationSubring E := ((Polynomial.idealX k).valuation E).valuationSubring

private theorem constants (c : k) : algebraMap k E c ∈ O := by
  rw [Valuation.mem_valuationSubring_iff, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C]
  exact (Polynomial.idealX k).valuation_le_one _

private theorem z_neg : w O z < 0 := by
  rw [w_lt_zero_iff O (show z ≠ 0 from RatFunc.X_ne_zero), ValuationSubring.mem_nonunits_iff_or]
  right
  rw [Valuation.mem_valuationSubring_iff, not_le]
  let v := (Polynomial.idealX k).valuation E
  have he : v z = WithZero.exp (-1 : ℤ) := Polynomial.valuation_X_eq_neg_one k
  change 1 < v z⁻¹
  rw [map_inv₀ v z, he, ← WithZero.exp_neg]
  norm_num

private theorem zsq : w O (z^2) ≤ -2 := by
  rw [w_pow]
  have h := z_neg
  norm_num
  omega

private theorem x_ne (c : ℂ) : (RatFunc.X : k) ≠ algebraMap ℂ k c := by
  intro h
  have ht : Transcendental ℂ (RatFunc.X : k) := RatFunc.transcendental_X
  rw [h] at ht
  exact ht (isAlgebraic_algebraMap _)

private theorem y_const (c : ℂ) : y - algebraMap ℂ E c ≠ 0 ∧ w O (y - algebraMap ℂ E c) = 0 := by
  unfold y
  rw [IsScalarTower.algebraMap_apply ℂ k E, ← map_sub]
  exact ⟨(map_ne_zero (algebraMap k E)).mpr (sub_ne_zero.mpr (x_ne c)), w_const O constants _⟩

private theorem varies_left : Branch.Varies O (y + z^2) := by
  refine ⟨O.add_mem _ _ (constants _) ((w_nonpos_iff O _).mp (zsq.trans (by decide))), ?_⟩
  intro c
  rw [add_sub_right_comm]
  obtain ⟨hne, hwt⟩ := y_const c
  have hlt : w O (z^2) < w O (y - algebraMap ℂ E c) := by rw [hwt]; exact zsq.trans_lt (by decide)
  rw [← w_lt_zero_iff O (add_ne_zero_of_w_ne O hlt.ne'), w_add_eq_of_gt O hne hlt, hwt]
  exact lt_irrefl _

private theorem varies_right : Branch.Varies O y := by
  refine ⟨constants _, ?_⟩
  intro c
  obtain ⟨hne, hwt⟩ := y_const c
  rw [← w_lt_zero_iff O hne, hwt]
  exact lt_irrefl _

private theorem expansion (P : MvPolynomial (Fin 2) ℂ) :
    ∃ a : k, ∃ b ∈ O, aeval ![y+z^2, y] P = algebraMap k E a + z^2 * b := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨algebraMap ℂ k c, 0, O.zero_mem, by
      rw [aeval_C, IsScalarTower.algebraMap_apply ℂ k E, mul_zero, add_zero]⟩
  | add P Q hp hq =>
    obtain ⟨a,b,hb,he⟩ := hp
    obtain ⟨c,d,hd,hf⟩ := hq
    exact ⟨a+c,b+d,O.add_mem _ _ hb hd, by rw [map_add, he, hf, map_add]; ring⟩
  | mul_X P i hp =>
    obtain ⟨a,b,hb,he⟩ := hp
    rw [map_mul, aeval_X, he]
    have hy : y ∈ O := constants _
    have hx : y + z^2 ∈ O := varies_left.1
    fin_cases i
    · refine ⟨a * RatFunc.X, algebraMap k E a + b * (y+z^2),
        O.add_mem _ _ (constants _) (O.mul_mem _ _ hb hx), ?_⟩
      rw [map_mul]
      change (_ + _ * b) * (y + z^2) = _ * y + _
      ring
    · refine ⟨a * RatFunc.X, b * y, O.mul_mem _ _ hb hy, ?_⟩
      rw [map_mul]
      change (_ + _ * b) * y = _ * y + _
      ring

private theorem no_parameter : ¬ Branch.Simple O (y+z^2) y := by
  rintro ⟨P,hP⟩
  obtain ⟨a,b,hb,he⟩ := expansion P
  rw [he] at hP
  by_cases h : b = 0
  · rw [h,mul_zero,add_zero,w_const O constants] at hP
    contradiction
  have hlt : w O (z^2 * b) ≤ -2 := by
    have hz : z^2 ≠ (0:E) := by
      intro e
      have h' := zsq
      rw [e,w_zero] at h'
      omega
    rw [w_mul O hz h]
    exact (add_le_of_nonpos_right ((w_nonpos_iff O _).mpr hb)).trans zsq
  by_cases ha : a = 0
  · rw [ha,map_zero,zero_add] at hP
    omega
  have hf : w O (z^2 * b) < w O (algebraMap k E a) := by
    rw [w_const O constants]
    exact hlt.trans_lt (by decide)
  rw [w_add_eq_of_gt O ((map_ne_zero (algebraMap k E)).mpr ha) hf,w_const O constants] at hP
  contradiction

theorem mixed : Mixed F := by
  refine ⟨E, inferInstance, inferInstance, p, field_model, O, inferInstance, ?_,
    varies_left, varies_right, ⟨X 0 - X 1, ?_⟩, no_parameter⟩
  · intro c
    rw [IsScalarTower.algebraMap_apply ℂ k E]
    exact constants _
  · change w O (aeval ![y+z^2,y] (X 0 - X 1 : MvPolynomial (Fin 2) ℂ)) < 0
    simpa using (show w O (y + z^2 - y) < 0 by
      rw [add_sub_cancel_left]
      exact zsq.trans_lt (by decide))

open scoped Classical in
/-- `plus = false` gives differences, and `plus = true` gives sums. -/
def squarePairs {R : Type} [CommRing R] (plus : Bool) (A B : Finset R) :=
  (A ×ˢ B).filter fun p => ∃ z : R, z^2 = if plus then p.1 + p.2 else p.1 - p.2

private theorem bound_map {R : Type} [CommRing R] (ι : R →+* ℂ) (hi : Function.Injective ι)
    {K : IntermediateField ℚ ℂ} (hk : ∀ x, ι x ∈ K)
    (plus : Bool) (A B : Finset R) :
    (squarePairs plus A B).card ≤
      (witnessed F K (A.image ι) (B.image fun t => if plus then -ι t else ι t)).card := by
  classical
  let f := fun p : R × R => (ι p.1, if plus then -ι p.2 else ι p.2)
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    obtain ⟨hp, z, hz⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩, ι z, hk z, ?_⟩
    rw [value_F, ← map_pow, hz]
    cases plus <;> simp [f]
  · intro p _ q _ he
    apply Prod.ext
    · exact hi (congrArg Prod.fst he)
    · have ht := congrArg Prod.snd he
      cases plus <;> simp only [f, Bool.false_eq_true, ↓reduceIte, neg_inj] at ht
      all_goals exact hi ht

private theorem bound_embedded {R : Type} [CommRing R] (ι : R →+* ℂ)
    (hi : Function.Injective ι) {K : IntermediateField ℚ ℂ} (hv : ∀ x, ι x ∈ K)
    {plus : Bool} {N : ℕ} {A B : Finset R} (ha : A.card ≤ N) (hb : B.card ≤ N)
    {b : ℝ} (hu : ∀ X Y : Finset ℂ, X.card ≤ N → Y.card ≤ N → Within K X → Within K Y →
      ((witnessed F K X Y).card : ℝ) ≤ b) : ((squarePairs plus A B).card : ℝ) ≤ b := by
  refine (Nat.cast_le.mpr (bound_map ι hi hv plus A B)).trans
    (hu _ _ (Finset.card_image_le.trans ha) (Finset.card_image_le.trans hb) ?_ ?_)
  · intro t ht
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ht
    exact hv a
  · intro t ht
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ht
    split
    · exact K.neg_mem (hv y)
    · exact hv y

theorem numberField_pairs (hp : PairBound F) (h : ℕ) (hh : 0 < h) (ε : ℝ) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K →
      Module.finrank ℚ K ≤ h → ∀ (plus : Bool) (N : ℕ) (A B : Finset K),
      A.card ≤ N → B.card ≤ N → ((squarePairs plus A B).card : ℝ) ≤ c * (N : ℝ)^(3/2+ε) := by
  obtain ⟨c,hc,hu⟩ := hp h hh ε he
  refine ⟨c,hc,?_⟩
  intro K hf hk plus N A B ha hb
  exact bound_embedded K.subtype K.subtype_injective (fun x => x.property)
    ha hb (hu K hf hk N)

theorem rational_pairs (hp : PairBound F) (ε : ℝ) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (plus : Bool) (N : ℕ) (A B : Finset ℚ), A.card ≤ N → B.card ≤ N →
      ((squarePairs plus A B).card : ℝ) ≤ c * (N : ℝ)^(3/2+ε) := by
  obtain ⟨c,hc,hu⟩ := hp 1 one_pos ε he
  refine ⟨c,hc,?_⟩
  intro plus N A B ha hb
  exact bound_embedded (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
    (fun x => IntermediateField.algebraMap_mem _ x) ha hb
    (hu ⊥ inferInstance IntermediateField.finrank_bot.le N)

theorem integer_pairs (hp : PairBound F) (ε : ℝ) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (plus : Bool) (N : ℕ) (A B : Finset ℤ), A.card ≤ N → B.card ≤ N →
      ((squarePairs plus A B).card : ℝ) ≤ c * (N : ℝ)^(3/2+ε) := by
  obtain ⟨c,hc,hu⟩ := hp 1 one_pos ε he
  refine ⟨c,hc,?_⟩
  intro plus N A B ha hb
  exact bound_embedded (Int.castRingHom ℂ) Int.cast_injective
    (fun x => IntermediateField.intCast_mem _ x) ha hb
    (hu ⊥ inferInstance IntermediateField.finrank_bot.le N)

end ES.Square
