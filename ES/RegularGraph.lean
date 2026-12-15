import ES.Regular
import ES.Cuts

/-!
# From power equations to weighted graphs

The coordinates in the two end layers are distinct constants. No choice
of generators for the field extension is required beyond the vertex
and edge coordinates. In particular the arguments apply separately to
any component dominant over the interior coordinates.
-/

noncomputable section
namespace ES.Power

open Finset ES.Cuts ES.Tree ER.DiscreteOrder

variable {k K : Type} [Field k] [Field K] [Algebra k K] {L : ℕ}

/-- Interior vertices enumerate the transcendence coordinates. -/
def interior (L : ℕ) : Fin (2 * L) ≃ ↥(boundary (L := L))ᶜ :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, card_compl, card_vertex, card_boundary]
    omega)).symm

def coords (u : Vertex L → K) (i : Fin (2 * L)) : K := u (interior L i)

def diff (u : Vertex L → K) (e : Edge L) : K := u (left e) - u (right e)

theorem interior_exists {x : Vertex L} (hx : x ∉ boundary) :
    ∃ i, (interior L i).val = x := by
  obtain ⟨i,hi⟩ := (interior L).surjective ⟨x, mem_compl.mpr hx⟩
  exact ⟨i,congrArg Subtype.val hi⟩

theorem inj_vertices {u : Vertex L → K}
    (hb : ∀ x ∈ boundary, ∃ c : k, u x = algebraMap k K c)
    (hi : Set.InjOn u ↑(boundary (L := L))) (ha : AlgebraicIndependent k (coords u)) :
    Function.Injective u := by
  have hsep (x : Vertex L) (hx : x ∈ boundary) (i : Fin (2 * L)) :
      coords u i ≠ u x := by
    obtain ⟨c,hc⟩ := hb x hx
    intro heq
    apply ha.transcendental i
    rw [heq,hc]
    exact isAlgebraic_algebraMap _
  intro x y h
  by_cases hx : x ∈ boundary
  · by_cases hy : y ∈ boundary
    · exact hi hx hy h
    · obtain ⟨j,rfl⟩ := interior_exists hy
      exact (hsep _ hx j h.symm).elim
  obtain ⟨i,rfl⟩ := interior_exists hx
  by_cases hy : y ∈ boundary
  · exact (hsep _ hy i h).elim
  obtain ⟨j,rfl⟩ := interior_exists hy
  exact congrArg (fun i => (interior L i).val) (ha.injective h)

/-- Every root is algebraic over the polynomial algebra in the interior coordinates. -/
theorem transcendence {u : Vertex L → K} {z : Edge L → K} {r : Edge L → ℕ}
    (hb : ∀ x ∈ boundary, ∃ c : k, u x = algebraMap k K c)
    (ha : AlgebraicIndependent k (coords u))
    (hr : ∀ e, 2 ≤ r e) (hz : ∀ e, z e ^ r e = u (left e) - u (right e))
    (hg : IntermediateField.adjoin k (Set.range u ∪ Set.range z) = ⊤) :
    IsTranscendenceBasis k (coords u) := by
  let A := Algebra.adjoin k (Set.range (coords u))
  have hA (x : K) (hx : x ∈ A) : IsAlgebraic A x :=
    isAlgebraic_algebraMap (A := K) (⟨x,hx⟩ : A)
  have hu (x : Vertex L) : u x ∈ A := by
    by_cases hx : x ∈ boundary
    · obtain ⟨c,hc⟩ := hb x hx
      rw [hc]
      exact A.algebraMap_mem c
    · obtain ⟨i,rfl⟩ := interior_exists hx
      exact Algebra.subset_adjoin ⟨i,rfl⟩
  apply ha.isTranscendenceBasis_iff_isAlgebraic.mpr
  constructor
  intro x
  have hx : x ∈ IntermediateField.adjoin k (Set.range u ∪ Set.range z) := by
    rw [hg]
    trivial
  apply IntermediateField.adjoin_induction k (p := fun x _ => IsAlgebraic A x)
    _ (fun c => hA _ (A.algebraMap_mem c)) (fun _ _ _ _ a b => a.add b)
    (fun _ _ a => a.inv) (fun _ _ _ _ a b => a.mul b) hx
  rintro _ (⟨i,rfl⟩ | ⟨e,rfl⟩)
  · exact hA _ (hu i)
  · apply IsAlgebraic.of_pow (show 0 < r e from lt_of_lt_of_le (by decide) (hr e))
    rw [hz]
    exact hA _ (sub_mem (hu _) (hu _))

/-- Identification of the boundary in the graph. -/
def Joined (T : Finset (Edge L)) : Prop :=
  ∀ {C : Type} (f : Vertex L → C),
    (∀ x ∈ boundary, ∀ y ∈ boundary, f x = f y) →
    (∀ e ∈ T, f (left e) = f (right e)) → ∀ x y, f x = f y

/-- The incidence matrix of a spanning tree has nonzero constant determinant.
A vector in its left kernel would give a function constant along the edges
and zero at the root, hence zero at every vertex. -/
theorem tree_jacobian {T : Finset (Edge L)} (hT : Joined T)
    (t : Fin (2 * L) ≃ ↥T) {u : Vertex L → K}
    (hb : ∀ x ∈ boundary, ∃ c : k, u x = algebraMap k K c)
    {δ : Fin (2 * L) → Derivation k K K} (hδ : jacobian δ (coords u) = 1) :
    ∃ c : k, c ≠ 0 ∧
      (jacobian δ (fun i => diff u (t i))).det = algebraMap k K c := by
  let M := jacobian δ (fun i => diff u (t i))
  have hd (i : Fin (2 * L)) (x : Vertex L) (hx : x ∈ boundary) : δ i (u x) = 0 := by
    obtain ⟨c,hc⟩ := hb x hx
    rw [hc,Derivation.map_algebraMap]
  have hn : M.det ≠ 0 := by
    intro h
    obtain ⟨a,ha,hM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    let f := fun x => ∑ i, a i * δ i (u x)
    have hf (x : Vertex L) (hx : x ∈ boundary) : f x = 0 := by
      exact sum_eq_zero fun i _ => by rw [hd _ x hx,mul_zero]
    have hf' (e : Edge L) (he : e ∈ T) : f (left e) = f (right e) := by
      obtain ⟨j,hj⟩ := t.surjective ⟨e,he⟩
      have h := congrFun hM j
      change (∑ i, a i * δ i (diff u (t j))) = 0 at h
      simp only [hj,diff,map_sub,mul_sub,sum_sub_distrib] at h
      exact sub_eq_zero.mp h
    obtain ⟨y,hy⟩ := boundary_nonempty (L := L)
    apply ha
    funext j
    have h := hT f (fun x hx z hz => (hf x hx).trans (hf z hz).symm) hf' (interior L j) y
    rw [hf y hy] at h
    change (Matrix.vecMul a (jacobian δ (coords u))) j = 0 at h
    rwa [hδ, Matrix.vecMul_one] at h
  have hentry (i : Fin (2 * L)) (x : Vertex L) :
      ∃ c : k, δ i (u x) = algebraMap k K c := by
    by_cases hx : x ∈ boundary
    · exact ⟨0, (hd _ x hx).trans (map_zero _).symm⟩
    obtain ⟨j,rfl⟩ := interior_exists hx
    refine ⟨(1 : Matrix (Fin (2 * L)) (Fin (2 * L)) k) i j,?_⟩
    change jacobian δ (coords u) i j = _
    rw [hδ]
    simp [Matrix.one_apply, apply_ite]
  choose c hc using hentry
  let B := Matrix.of fun i j => c i (left (t j)) - c i (right (t j))
  have hM : M = (algebraMap k K).mapMatrix B := by
    ext i j
    change δ i (diff u (t j)) = algebraMap k K (B i j)
    simp [B,diff,hc]
  have heq : M.det = algebraMap k K B.det := by rw [hM,RingHom.map_det]
  exact ⟨B.det, fun h => hn (heq.trans (by rw [h,map_zero])), heq⟩

end ES.Power
