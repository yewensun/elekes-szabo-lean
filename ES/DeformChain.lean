import ES.DeformIndependent
import ES.DeformTransfer
import ES.RegularExists

/-!
# Section 6. The whole chain

On odd links the first coordinate is on the right. Multiplication by a
fixed r-th root of −1 reverses the orientation of the power equation.
Only the ramification coordinate W, not all coordinates of an auxiliary
cover, is needed to generate the residues.
-/
noncomputable section
namespace ES.Deform
open ES.Cuts IntermediateField MvPolynomial UniformBombieriLang.BirationalTypes
variable {k₀ k S K ι : Type} [Field k₀] [Field k] [Field S] [Field K]
    [Algebra k₀ K] [Algebra k₀ k] [Algebra k S] [Algebra k₀ S] [IsScalarTower k₀ k S]
    [Fintype ι] [DecidableEq ι] {d : Branch k₀} {L : ℕ}

def side (i : Vertex L) : Bool := decide (i.1.val % 2 = 0)
def first (e : Edge L) := if side (left e) then left e else right e
def second (e : Edge L) := if side (left e) then right e else left e

@[simp] theorem first_side (e : Edge L) : side (first e) = true := by
  unfold first
  split
  · assumption
  next h =>
    apply decide_eq_true
    have hn := of_decide_eq_false (Bool.eq_false_iff.mpr h)
    simp only [left, right, Fin.val_castSucc, Fin.val_succ] at *
    omega

@[simp] theorem second_side (e : Edge L) : side (second e) = false := by
  unfold second
  split
  next h =>
    apply decide_eq_false
    have hn := of_decide_eq_true h
    simp only [left, right, Fin.val_castSucc, Fin.val_succ] at *
    omega
  next h => exact Bool.eq_false_iff.mpr h

def scaled (d : Branch k₀) (u : Vertex L → S) (i : Vertex L) : PowerSeries S :=
  if side i then d.left PowerSeries.X (PowerSeries.C (u i))
  else d.right PowerSeries.X (PowerSeries.C (u i))

theorem scaled_eq (d : Branch k₀) (u : Vertex L → S) (i : Vertex L) :
    (scaled d u i : LaurentSeries S) =
      if side i then d.left (parameter S) (algebraMap S (LaurentSeries S) (u i))
      else d.right (parameter S) (algebraMap S (LaurentSeries S) (u i)) := by
  have he (a : k₀) : HahnSeries.ofPowerSeries ℤ S (algebraMap k₀ (PowerSeries S) a) =
      algebraMap k₀ (LaurentSeries S) a := rfl
  have hc : HahnSeries.ofPowerSeries ℤ S (PowerSeries.C (u i)) =
      algebraMap S (LaurentSeries S) (u i) := by
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply]
    rfl
  unfold scaled
  split <;> simp only [Branch.left, Branch.right, parameter, map_add, map_mul, map_pow, he, hc]

def boundaryField (k₀ : Type) [Field k₀] [Algebra k₀ K] (x : Vertex L → K) :=
  adjoin k₀ (Set.range (fun i : ↥(boundary (L := L)) => x i))

namespace Chart

/-- The embedding property of one color. A compatible chain of arcs through
the chosen chart point, generic on vertices, gives an embedding of the
function field of this component. The parent surface's rational function W
has to be respected on every edge. -/
def OnComponent (c : Chart d ι) (x : Vertex L → K) (W : Edge L → K) : Prop :=
  ∀ (S : Type) [Field S] [Algebra k₀ S] (v : Vertex L → PowerSeries S)
    (s : Edge L → ι → PowerSeries S),
    AlgebraicIndependent k₀ (fun i => (v i : LaurentSeries S)) →
    (∀ e i, PowerSeries.constantCoeff (s e i) = algebraMap k₀ S (c.p i)) →
    (∀ e i, i ≠ c.y → i ≠ c.W → aeval (s e) (c.P i) = 0) →
    (∀ e, aeval (s e) c.x = v (first e)) → (∀ e, s e c.y = v (second e)) →
    ∃ j : K →ₐ[k₀] LaurentSeries S, (∀ i, j (x i) = v i) ∧ ∀ e, j (W e) = s e c.W

private theorem base_scalar (a : k₀) :
    algebraMap k₀ (LaurentSeries S) a = algebraMap k (LaurentSeries S) (algebraMap k₀ k a) := by
  simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
    IsScalarTower.algebraMap_apply k₀ k S]

private theorem coe_scalar (a : k) :
    algebraMap S (LaurentSeries S) (algebraMap k S a) = algebraMap k (LaurentSeries S) a := by
  simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply]

theorem pins_mem (d : Branch k₀) (x : Vertex L → K) (u : Vertex L → S)
    (hu : ∀ i ∈ boundary, ∃ b : k, u i = algebraMap k S b)
    (j : K →ₐ[k₀] LaurentSeries S) (hj : ∀ i, j (x i) = scaled d u i)
    (b : boundaryField k₀ x) :
    j (algebraMap (boundaryField k₀ x) K b) ∈ adjoin k ({parameter S} : Set (LaurentSeries S)) := by
  let F := adjoin k ({parameter S} : Set (LaurentSeries S))
  have ht : parameter S ∈ F := mem_adjoin_simple_self _ _
  have hF (a : k₀) : algebraMap k₀ (LaurentSeries S) a ∈ F := by
    rw [base_scalar (k := k)]
    exact F.algebraMap_mem _
  suffices h : ∀ z ∈ boundaryField k₀ x, j z ∈ F from h b b.property
  intro z hz
  unfold boundaryField at hz
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    obtain ⟨a,ha⟩ := hu _ i.property
    rw [hj, scaled_eq, ha, coe_scalar]
    split <;> exact F.add_mem (hF _) (F.mul_mem (F.mul_mem (hF _) (pow_mem ht _)) (F.algebraMap_mem _))
  | algebraMap a => rw [j.commutes]; exact hF _
  | add a b _ _ ha hb => rw [map_add]; exact F.add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact F.mul_mem ha hb
  | inv a _ ha => rw [map_inv₀]; exact F.inv_mem ha

theorem unscale (d : Branch k₀) (x : Vertex L → K) (u : Vertex L → S)
    (j : K →ₐ[k₀] LaurentSeries S) (hj : ∀ i, j (x i) = scaled d u i)
    (i : Vertex L) :
    ((PowerSeries.C (u i) : PowerSeries S) : LaurentSeries S) ∈ total k j.toRingHom := by
  let F := total k j.toRingHom
  have ht : parameter S ∈ F := subset_adjoin k _ (.inr rfl)
  have hn : parameter S ≠ 0 := (ER.SeriesPlace.specialize_parameter
    (AlgHom.id k (LaurentSeries S)) (t := parameter S) rfl).1
  have hF (a : k₀) : algebraMap k₀ (LaurentSeries S) a ∈ F := by
    rw [base_scalar (k := k)]
    exact F.algebraMap_mem _
  have hv : j (x i) ∈ F := subset_adjoin k _ (.inl ⟨x i,rfl⟩)
  rw [hj, scaled_eq] at hv
  have h (a b : k₀) (hb : b ≠ 0)
      (hm : algebraMap k₀ (LaurentSeries S) a +
        algebraMap k₀ (LaurentSeries S) b * parameter S ^ d.r *
          algebraMap S (LaurentSeries S) (u i) ∈ F) :
      algebraMap S (LaurentSeries S) (u i) ∈ F := by
    have he := F.div_mem (F.sub_mem hm (hF a)) (F.mul_mem (hF b) (pow_mem ht d.r))
    have hn' := mul_ne_zero ((map_ne_zero (algebraMap k₀ (LaurentSeries S))).mpr hb)
      (pow_ne_zero d.r hn)
    rwa [add_sub_cancel_left, mul_div_cancel_left₀ _ hn'] at he
  change algebraMap S (LaurentSeries S) (u i) ∈ F
  split at hv
  · exact h d.x₀ d.α d.α_ne hv
  · exact h d.y₀ d.β d.β_ne hv

omit [Algebra k₀ k] [IsScalarTower k₀ k S] in
theorem recover {c : Chart d ι} {u v z : S} (f : c.Lift u v z)
    (j : K →ₐ[k₀] LaurentSeries S) (a : K) (hj : j a = f.s c.W) :
    (f.root : LaurentSeries S) ∈ total k j.toRingHom := by
  let F := total k j.toRingHom
  have ht : parameter S ∈ F := subset_adjoin k _ (.inr rfl)
  have hn : parameter S ≠ 0 := (ER.SeriesPlace.specialize_parameter
    (AlgHom.id k (LaurentSeries S)) (t := parameter S) rfl).1
  have h : j a ∈ F := subset_adjoin k _ (.inl ⟨a,rfl⟩)
  rw [hj, f.hW, map_mul] at h
  exact (mul_div_cancel_left₀ (f.root : LaurentSeries S) hn) ▸ F.div_mem h ht

end Chart

/-- Changing the orientation on odd links does not change the field generated. -/
theorem orient [IsAlgClosed k] {r : ℕ} (hr : 2 ≤ r) {u : Vertex L → S} {z : Edge L → S}
    (hz : ∀ e, z e ^ r = u (left e) - u (right e)) (hn : ∀ e, z e ≠ 0)
    (hg : adjoin k (Set.range u ∪ Set.range z) = ⊤) :
    ∃ w : Edge L → S, (∀ e, w e ^ r = u (first e) - u (second e)) ∧ (∀ e, w e ≠ 0) ∧
      adjoin k (Set.range u ∪ Set.range w) = ⊤ := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (show 0 < r by omega)
  have h : algebraMap k S a ^ r = -1 := by rw [← map_pow, ha, map_neg, map_one]
  have hne : algebraMap k S a ≠ 0 := by
    intro he
    rw [he, zero_pow (by omega)] at h
    exact (neg_ne_zero.mpr one_ne_zero) h.symm
  let w := fun e => if side (left e) then z e else algebraMap k S a * z e
  refine ⟨w, ?_, ?_, ?_⟩
  · intro e
    unfold first second w
    split
    · exact hz e
    · rw [mul_pow, h, hz]; ring
  · intro e
    unfold w
    split
    · exact hn e
    · exact mul_ne_zero hne (hn e)
  · let D := adjoin k (Set.range u ∪ Set.range w)
    apply top_unique
    rw [← hg]
    apply adjoin_le_iff.mpr
    rintro _ (⟨i,rfl⟩|⟨e,rfl⟩)
    · exact subset_adjoin k _ (.inl ⟨i,rfl⟩)
    have hw : w e ∈ D := subset_adjoin k _ (.inr ⟨e,rfl⟩)
    unfold w at hw
    split at hw
    · exact hw
    · have hm := D.div_mem hw (D.algebraMap_mem a)
      rwa [mul_div_cancel_left₀ _ hne] at hm

namespace Chart

theorem transfer_with_pins [CharZero k₀] [IsAlgClosed k]
    (spec : ER.SpecialGT) (desc : ER.DescendGT) (c : Chart d ι)
    (b : Vertex L → k)
    (hb : AlgebraicIndependent k₀ (fun i : ↥(boundary (L := L)) => b i))
    (x : Vertex L → K) (W : Edge L → K) (hc : c.OnComponent x W)
    (hf : (⊤ : IntermediateField (boundaryField k₀ x) K).FG)
    (hd : Algebra.trdeg (boundaryField k₀ x) K ≤ ↑(2*L)) :
    GeneralType (boundaryField k₀ x) K := by
  have : CharZero k := Algebra.charZero_of_charZero k₀ k
  have : CharZero (boundaryField k₀ x) := Algebra.charZero_of_charZero k₀ _
  have hi : Set.InjOn b ↑(boundary (L := L)) := by
    intro i hi j hj he
    exact congrArg Subtype.val (hb.injective (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) he)
  obtain ⟨M,_,_,u,z,he,ha,hz,hn,hg,hgt⟩ :=
    ES.Power.exists_generalType k b hi (fun _ => d.r) (fun _ => d.ram)
  let : Algebra k₀ M := (algebraMap k M).comp (algebraMap k₀ k) |>.toAlgebra
  have : IsScalarTower k₀ k M := .of_algebraMap_eq (fun _ => rfl)
  have : CharZero M := Algebra.charZero_of_charZero k M
  have hu (i) (hi : i ∈ boundary) : ∃ a : k, u i = algebraMap k M a := ⟨b i,he i hi⟩
  have hdim : Algebra.trdeg k M = ↑(2*L) := by
    have h := ES.Power.transcendence hu ha (r := fun _ => d.r) (fun _ => d.ram) hz hg
    simpa using h.cardinalMk_eq_trdeg.symm
  obtain ⟨w,hw,hw',hgen⟩ := orient d.ram hz hn hg
  let f := fun e => Classical.choice (c.exists_lift (hw e) (hw' e))
  have hind : AlgebraicIndependent k₀ (fun i => (scaled d u i : LaurentSeries M)) := by
    simp_rw [scaled_eq]
    exact rescale_independent d side u (vertex_independent b hb u he ha)
  obtain ⟨j,hj,hwj⟩ := hc M (scaled d u) (fun e => (f e).s) hind (fun e => (f e).red)
    (fun e => (f e).solves)
    (fun e => by simpa only [scaled,first_side, ↓reduceIte] using (f e).hx)
    (fun e => by simpa only [scaled,second_side, Bool.false_eq_true, ↓reduceIte] using (f e).hy)
  let p := Sum.elim (fun i => PowerSeries.C (u i)) (fun e => (f e).root)
  apply transfer_series spec desc j.toRingHom (pins_mem d x u hu j hj) hf
    (hd.trans hdim.ge) p _ _ hgt
  · rintro (i|e)
    · exact unscale d x u j hj i
    · exact recover (f e) j (W e) (hwj e)
  · have h : (fun i => PowerSeries.constantCoeff (p i)) = Sum.elim u w := by
      funext i
      cases i with
      | inl i => exact PowerSeries.constantCoeff_C _
      | inr e => exact (f e).redRoot
    rw [h, Set.Sum.elim_range]
    exact hgen
end Chart
end ES.Deform
