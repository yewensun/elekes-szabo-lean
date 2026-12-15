import ES.Deform
import ER.SeriesLift

/-!
# Section 6. Lift at an étale chart

Use a square presentation in a neighbourhood of the selected point, including
the coordinate functions y and W as its last two equations. The chart may
have arbitrarily many other coordinates. Solving with fixed normalized
vertices only requires the edge variables to move.
-/

noncomputable section
namespace ES.Deform
open MvPolynomial ER.SeriesLift

variable {k S ι : Type} [Field k] [Field S] [Algebra k S] [Fintype ι] [DecidableEq ι]

/-- Equations for an affine patch of the normalization, with the two rows
specified by the local parameters. The two marked coordinates have values y₀
and 0 at the ramification point. -/
structure Chart (d : Branch k) (ι : Type) [Fintype ι] [DecidableEq ι] where
  p : ι → k
  y : ι
  W : ι
  ne : y ≠ W
  x : MvPolynomial ι k
  a : MvPolynomial ι k
  P : ι → MvPolynomial ι k
  py : P y = X y - C d.y₀
  pW : P W = X W
  init : ∀ i, aeval p (P i) = 0
  x_init : aeval p x = d.x₀
  a_init : aeval p a = d.a₀
  etale : (Matrix.of fun i j => aeval p (pderiv j (P i))).det ≠ 0
  branch : ∀ {R : Type} [CommRing R] [Algebra k R] (s : ι → R),
    (∀ i, i ≠ y → i ≠ W → aeval s (P i) = 0) →
    aeval ![aeval s x, s y] d.b = aeval s a * (s W)^d.r

namespace Chart

variable {d : Branch k} (c : Chart d ι)

abbrev Poly (ι S : Type) [Field S] := MvPolynomial (Option (Option ι)) S

/-- `none` is t, `some none` is w, `some (some i)` is chart coordinate i. -/
def slot (i : ι) : Option (Option ι) := some (some i)

def embed (S : Type) [Field S] [Algebra k S] (f : MvPolynomial ι k) : Poly ι S :=
  rename slot (MvPolynomial.map (algebraMap k S) f)

def rhs (d : Branch k) (u v : S) : Poly ι S :=
  aeval ![X none, C u, C v] (MvPolynomial.map (algebraMap k S) d.quotientPoly)

def system (u v : S) : Option ι → Poly ι S
  | none => embed S c.a * X (some none)^d.r - rhs d u v
  | some i => embed S (c.P i) -
    (if i = c.y then C (algebraMap k S d.β * v) * X none ^ d.r
     else if i = c.W then X none * X (some none) else 0)

def start (w : S) (i : Option ι) : S := i.elim w (algebraMap k S ∘ c.p)

omit [Fintype ι] [DecidableEq ι] in
private theorem eval_embed {A : Type} [CommRing A] [Algebra S A] [Algebra k A]
    [IsScalarTower k S A] (t : A) (z : Option ι → A) (p : MvPolynomial ι k) :
    aeval (fun i => Option.elim i t z) (embed S p) =
      aeval (fun i => z (some i)) p := by
  rw [embed, aeval_rename, aeval_map_algebraMap]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem eval_rhs {A : Type} [CommRing A] [Algebra S A] [Algebra k A]
    [IsScalarTower k S A] (u v : S) (t : A) (z : Option ι → A) :
    aeval (fun i => Option.elim i t z) (rhs d u v) =
      d.quotient t (algebraMap S A u) (algebraMap S A v) := by
  rw [rhs, comp_aeval_apply, aeval_map_algebraMap, ← d.quotientPoly_eval]
  congr 2
  funext i
  fin_cases i <;> simp

private theorem eval_start (w : S) (p : MvPolynomial ι k) :
    aeval (fun i => Option.elim i 0 (c.start w)) (embed S p) =
      algebraMap k S (aeval c.p p) := by
  rw [eval_embed]
  change _ = (Algebra.ofId k S) _
  rw [comp_aeval_apply]
  rfl

theorem zero_system {u v w : S} (hw : w ^ d.r = u - v) (i : Option ι) :
    aeval (fun j => Option.elim j 0 (c.start w)) (c.system u v i) = 0 := by
  cases i with
  | none =>
    rw [system, map_sub, map_mul, c.eval_start, c.a_init, map_pow, aeval_X,
      eval_rhs, sub_eq_zero]
    exact (d.special_iff u v w).mpr hw
  | some i =>
    rw [system, map_sub, c.eval_start, c.init, map_zero]
    split_ifs <;> simp [zero_pow (show d.r ≠ 0 by have := d.ram; omega)]

omit [Fintype ι] [DecidableEq ι] in
private theorem pd_embed (j : ι) (p : MvPolynomial ι k) :
    pderiv (some (some j)) (embed S p) = embed S (pderiv j p) := by
  have hinj : Function.Injective (slot (ι := ι)) := fun _ _ h => Option.some.inj (Option.some.inj h)
  exact (pderiv_rename hinj j _).trans (by rw [pderiv_map]; rfl)

omit [Fintype ι] [DecidableEq ι] in
private theorem pd_embed_w (p : MvPolynomial ι k) :
    pderiv (some none) (embed S p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C => simp [embed]
  | add p q hp hq => simp [embed] at *; simp [hp,hq]
  | mul_X p i hp => simp [embed,slot] at *; simp [hp]

omit [Fintype ι] [DecidableEq ι] in
private theorem pd_rhs (u v : S) :
    pderiv (some none) (rhs (ι := ι) d u v) = 0 := by
  unfold rhs
  generalize MvPolynomial.map (algebraMap k S) d.quotientPoly = p
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, pderiv_mul, hp]
    fin_cases i <;> simp

theorem jacobian_chart (u v w : S) (i j : ι) :
    jacobian (c.system u v) (c.start w) (some i) (some j) =
      algebraMap k S (aeval c.p (pderiv j (c.P i))) := by
  rw [jacobian_apply, system, map_sub, pd_embed, map_sub, c.eval_start]
  split_ifs <;> simp [pderiv_X]

theorem jacobian_cross (u v w : S) (i : ι) :
    jacobian (c.system u v) (c.start w) (some i) none = 0 := by
  rw [jacobian_apply, system, map_sub, pd_embed_w]
  split_ifs <;> simp [pderiv_X]

theorem jacobian_last (u v w : S) :
    jacobian (c.system u v) (c.start w) none none =
      algebraMap k S d.a₀ * (d.r * w ^ (d.r-1)) := by
  rw [jacobian_apply, system, map_sub, pderiv_mul, pd_embed_w, pd_rhs, pderiv_pow,
    pderiv_X_self, zero_mul, zero_add, mul_one, sub_zero, map_mul, c.eval_start, c.a_init,
    map_mul, map_natCast, map_pow, aeval_X]
  rfl

/-- Solve the chart rows first, then the scalar w row. -/
theorem jacobian_onto [CharZero S] (u v : S) {w : S} (hw : w ≠ 0) :
    Function.Surjective (jacobian (c.system u v) (c.start w)).mulVec := by
  let M := Matrix.of fun i j => aeval c.p (pderiv j (c.P i))
  let J := jacobian (c.system u v) (c.start w)
  have hM : Function.Surjective (M.map (algebraMap k S)).mulVec := by
    rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
    change IsUnit ((algebraMap k S).mapMatrix M).det
    rw [← RingHom.map_det]
    exact (isUnit_iff_ne_zero.mpr c.etale).map _
  intro f
  obtain ⟨q,hq⟩ := hM (f ∘ some)
  have hJ : J none none ≠ 0 := by
    rw [show J none none = _ from c.jacobian_last u v w]
    have hr : (d.r : S) ≠ 0 := Nat.cast_ne_zero.mpr (by have := d.ram; omega)
    exact mul_ne_zero ((map_ne_zero _).mpr d.unit) (mul_ne_zero hr (pow_ne_zero _ hw))
  let z := (f none - ∑ i, J none (some i) * q i) / J none none
  refine ⟨fun i => i.elim z q, ?_⟩
  funext i
  change J.mulVec _ i = _
  rw [Matrix.mulVec, dotProduct, Fintype.sum_option]
  cases i with
  | none =>
    change J none none * z + (∑ i, J none (some i) * q i) = f none
    rw [show J none none * z = _ from mul_div_cancel₀ _ hJ, sub_add_cancel]
  | some i =>
    rw [show J (some i) none = 0 from c.jacobian_cross u v w i, zero_mul, zero_add]
    simp only [J, c.jacobian_chart, Option.elim_some]
    exact congrFun hq i

open PowerSeries (constantCoeff)

/-- The formal point on this edge reduces to the prescribed sheet. -/
structure Lift (u v w : S) where
  s : ι → PowerSeries S
  root : PowerSeries S
  red : ∀ i, constantCoeff (s i) = algebraMap k S (c.p i)
  redRoot : constantCoeff root = w
  solves : ∀ i, i ≠ c.y → i ≠ c.W → aeval s (c.P i) = 0
  hx : aeval s c.x = d.left PowerSeries.X (PowerSeries.C u)
  hy : s c.y = d.right PowerSeries.X (PowerSeries.C v)
  hW : s c.W = PowerSeries.X * root

private theorem unit_at {s : ι → PowerSeries S}
    (hs : ∀ i, constantCoeff (s i) = algebraMap k S (c.p i)) (u : S)
    (hy : s c.y = d.right PowerSeries.X (PowerSeries.C u)) (v : S) :
    IsUnit (d.secX (aeval s c.x) (d.left PowerSeries.X (PowerSeries.C v)) (s c.y)) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  have hx : constantCoeff (aeval s c.x) = algebraMap k S d.x₀ := by
    rw [constantCoeff_aeval hs, ← c.x_init]
    change _ = (Algebra.ofId k S) _
    rw [comp_aeval_apply]
    rfl
  rw [Branch.secX, constantCoeff_aeval (x := ![algebraMap k S d.x₀, algebraMap k S d.y₀,
    algebraMap k S d.x₀, algebraMap k S d.y₀])]
  · exact d.secX_unit
  · intro i
    have hr : d.r ≠ 0 := by have := d.ram; omega
    fin_cases i <;> simp [hx, hy, Branch.left, Branch.right, PowerSeries.algebraMap_apply, zero_pow hr]

theorem exists_lift [CharZero S] {u v w : S} (hw : w ^ d.r = u - v) (hne : w ≠ 0) :
    Nonempty (c.Lift u v w) := by
  obtain ⟨z,hz,he⟩ := lift (c.system u v) (c.start w) (c.zero_system hw) (c.jacobian_onto u v hne)
  let s := fun i => z (some i)
  have hs (i) : constantCoeff (s i) = algebraMap k S (c.p i) := hz (some i)
  have ep (i : ι) := he (some i)
  simp only [system, map_sub, eval_embed, sub_eq_zero] at ep
  have hy : s c.y = d.right PowerSeries.X (PowerSeries.C v) := by
    have h := ep c.y
    rw [c.py, ite_eq_left rfl, map_sub, aeval_X, aeval_C, map_mul, aeval_C, map_pow, aeval_X,
      sub_eq_iff_eq_add] at h
    unfold s Branch.right
    rw [h]
    simp [PowerSeries.algebraMap_apply, mul_right_comm, add_comm]
  have hW : s c.W = PowerSeries.X * z none := by
    have h := ep c.W
    rw [c.pW, ite_eq_right c.ne.symm, ite_eq_left rfl, aeval_X, map_mul, aeval_X, aeval_X] at h
    exact h
  have hp (i) (hi : i ≠ c.y) (hj : i ≠ c.W) : aeval s (c.P i) = 0 := by
    have h := ep i
    rw [ite_eq_right hi, ite_eq_right hj, map_zero] at h
    exact h
  refine ⟨⟨s, z none, hs, hz none, hp, ?_, hy, hW⟩⟩
  have h := he none
  rw [system, map_sub, map_mul, eval_embed, map_pow, aeval_X, eval_rhs, sub_eq_zero] at h
  exact d.redundant (c.branch s hp) (c.unit_at hs v hy u) hy hW h

end Chart
end ES.Deform
