import ES.Pair

/-!
## The surviving auxiliary graph (§2)

Since the desired configurations are homomorphisms, include diagonal ordered
pairs in the auxiliary graph. This turns both factorial moments into ordinary
squares. Charge each pair its original degree plus a fixed penalty of
`8 * T^2`; minimize the number of vertices while the charge is less than
eight times the surviving edge count. Deleting one vertex proves both local
bounds at once.
-/

namespace ES
namespace Core

open Finset
open scoped Classical
noncomputable section

variable {α β : Type*}

private def degree (R : α → β → Prop) (Y : Finset β) (x : α) : ℕ :=
  (Y.filter (R x)).card

private def count (R : α → β → Prop) (X : Finset α) (Y : Finset β) : ℕ :=
  ∑ x ∈ X, degree R Y x

private theorem flip_count (R : α → β → Prop) (X : Finset α) (Y : Finset β) :
    count R X Y = count (fun y x => R x y) Y X := by
  simp only [count, degree, card_filter]
  exact sum_comm

private theorem local_charge (R : α → β → Prop) (X : Finset α) (Y : Finset β)
    (f : α → ℕ) (g : β → ℕ)
    (h : X.sum f + Y.sum g < 8 * count R X Y)
    (hmin : ∀ X' ⊆ X, X'.sum f + Y.sum g < 8 * count R X' Y → X.card ≤ X'.card)
    (x : α) (hx : x ∈ X) :
    f x < 8 * degree R Y x := by
  by_contra! hbad
  have heq : count R (X.erase x) Y + degree R Y x = count R X Y :=
    sum_erase_add X (degree R Y) hx
  have feq : (X.erase x).sum f + f x = X.sum f := sum_erase_add X f hx
  have hle := hmin (X.erase x) (erase_subset _ _) (by omega)
  exact (not_lt_of_ge hle) (card_erase_lt_of_mem hx)

private theorem prune (R : α → β → Prop) (X : Finset α) (Y : Finset β)
    (f : α → ℕ) (g : β → ℕ)
    (h : X.sum f + Y.sum g < 8 * count R X Y) :
    ∃ U ⊆ X, ∃ V ⊆ Y, V.Nonempty ∧ (∀ u ∈ U, f u < 8 * degree R V u) ∧
      (∀ v ∈ V, g v < 8 * degree (fun y x => R x y) U v) := by
  let P := fun n : ℕ => ∃ U ⊆ X, ∃ V ⊆ Y,
    U.card + V.card = n ∧ U.sum f + V.sum g < 8 * count R U V
  have hex : ∃ n, P n := ⟨_, X, Subset.rfl, Y, Subset.rfl, rfl, h⟩
  obtain ⟨U, hU, V, hV, hcard, hpos⟩ := Nat.find_spec hex
  have hpos' : V.sum g + U.sum f < 8 * count (fun y x => R x y) V U := by
    rw [add_comm, ← flip_count]
    exact hpos
  refine ⟨U, hU, V, hV, ?_, local_charge R U V f g hpos ?_,
    local_charge _ V U g f hpos' ?_⟩
  · by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hpos'
    simp [count] at hpos'
  · intro A hA hp
    have := Nat.find_min' hex (m := A.card + V.card)
      ⟨A, hA.trans hU, V, hV, rfl, hp⟩
    omega
  · intro B hB hp
    rw [add_comm, ← flip_count] at hp
    have := Nat.find_min' hex (m := U.card + B.card)
      ⟨U, hU, B, hB.trans hV, rfl, hp⟩
    omega

private def common (G : Finset (ℂ × ℂ)) (b : Bool) (Y : Finset ℂ) (p : ℂ × ℂ) :
    Finset ℂ :=
  Y.filter (fun y => ∀ x ∈ ({p.1,p.2} : Finset ℂ),
    (if b then (y,x) else (x,y)) ∈ G)

private theorem common_square (G : Finset (ℂ × ℂ)) (b : Bool) (Y : Finset ℂ)
    (p : ℂ × ℂ) :
    ((Y ×ˢ Y).filter (Step G b p)) = (common G b Y p) ×ˢ (common G b Y p) := by
  ext q
  simp [mem_product, Step, common]
  tauto

private theorem degree_sq (G : Finset (ℂ × ℂ)) (b : Bool) (Y : Finset ℂ)
    (p : ℂ × ℂ) :
    degree (Step G b) (Y ×ˢ Y) p = (common G b Y p).card ^ 2 := by
  rw [degree, common_square, card_product, sq]

private theorem reverse_step (G : Finset (ℂ × ℂ)) :
    (fun q p => Step G false p q) = Step G true := by
  funext q p
  apply propext
  exact ⟨fun h y hy x hx => h x hx y hy, fun h x hx y hy => h y hy x hx⟩

private theorem double_count {A B : Finset ℂ} {G : Finset (ℂ × ℂ)}
    (hG : G ⊆ A ×ˢ B) :
    G.card ^ 2 ≤ B.card * ∑ p ∈ A ×ˢ A, (common G false B p).card := by
  let f := fun y : ℂ => (A.filter fun x => (x,y) ∈ G).card
  have hsum : G.card = ∑ y ∈ B, f y := by
    calc
      G.card = ((A ×ˢ B).filter (· ∈ G)).card := by
        rw [filter_mem_eq_of_subset hG]
      _ = ∑ y ∈ B, f y := by
        simp only [f, card_filter, sum_product_right]
  have hm : (∑ p ∈ A ×ˢ A, (common G false B p).card) = ∑ y ∈ B, (f y)^2 := by
    simp only [common, card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← card_filter, show (f y)^2 = ((A.filter (fun x => (x,y) ∈ G)) ×ˢ
      (A.filter (fun x => (x,y) ∈ G))).card from by rw [card_product, sq]]
    congr 1
    ext p
    simp [mem_product]
    tauto
  rw [hsum, hm]
  simpa using sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℕ)) f

private def charge (R : α → β → Prop) (Y : Finset β) (T : ℕ) (x : α) : ℕ :=
  degree R Y x + 8 * T ^ 2

private theorem charge_sum (R : α → β → Prop) (Y : Finset β) (X : Finset α)
    (T : ℕ) :
    X.sum (charge R Y T) = count R X Y + X.card * (8 * T^2) := by
  unfold charge count
  rw [sum_add_distrib, sum_const, smul_eq_mul]

private theorem initial_charge {A B : Finset ℂ} {G : Finset (ℂ × ℂ)} {N T : ℕ}
    (hA : A.card ≤ N) (hB : B.card ≤ N) (hG : G ⊆ A ×ˢ B)
    (hd : 100 * N^3 * T < G.card^2) :
    (A ×ˢ A).sum (charge (Step G false) (B ×ˢ B) T) +
      (B ×ˢ B).sum (charge (fun q p => Step G false p q) (A ×ˢ A) T) <
      8 * count (Step G false) (A ×ˢ A) (B ×ˢ B) := by
  let f := fun p : ℂ × ℂ => (common G false B p).card
  have hsum : 100 * (N^2 * T) < ∑ p ∈ A ×ˢ A, f p := by
    apply Nat.lt_of_mul_lt_mul_left (a := N)
    calc
      N * (100 * (N ^ 2 * T)) = 100 * N ^ 3 * T := by ring
      _ < _ := hd
      _ ≤ _ := double_count hG
      _ ≤ _ := Nat.mul_le_mul_right _ hB
  have haux : 100 * (N^2 * T^2) < count (Step G false) (A ×ˢ A) (B ×ˢ B) := by
    apply Nat.lt_of_mul_lt_mul_left (a := N^2)
    calc
      _ ≤ (100 * (N^2 * T)) ^ 2 := by
        rw [show N^2 * (100 * (N^2 * T^2)) = 100 * (N^2 * T)^2 by ring, mul_pow (100 : ℕ)]
        exact Nat.mul_le_mul_right _ (by decide : 100 ≤ 100^2)
      _ < (∑ p ∈ A ×ˢ A, f p)^2 := Nat.pow_lt_pow_left hsum (by decide)
      _ ≤ (A ×ˢ A).card * ∑ p ∈ A ×ˢ A, (f p)^2 := by
        simpa using sum_mul_sq_le_sq_mul_sq (A ×ˢ A) (fun _ => (1 : ℕ)) f
      _ ≤ _ := by
        rw [card_product, sq N]
        apply Nat.mul_le_mul (Nat.mul_le_mul hA hA)
        apply sum_le_sum
        intro p _
        rw [degree_sq]
  have cost : ∀ n : ℕ, n ≤ N → n * n * (8 * T ^ 2) ≤ 8 * (N ^ 2 * T^2) := by
    intro n hn
    calc
      _ ≤ N * N * (8 * T ^ 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hn hn)
      _ = _ := by ring
  rw [charge_sum, charge_sum, ← flip_count (Step G false), card_product, card_product]
  have ha := cost _ hA
  have hb := cost _ hB
  omega

private theorem extract_square {G : Finset (ℂ × ℂ)} {b : Bool}
    {Y : Finset ℂ} {V : Finset (ℂ × ℂ)} {T : ℕ} {p : ℂ × ℂ}
    (hV : V ⊆ Y ×ˢ Y)
    (h : charge (Step G b) (Y ×ˢ Y) T p < 8 * degree (Step G b) V p) :
    ∃ U : Finset ℂ, T ≤ U.card ∧ U ⊆ Y ∧
      ∃ W : Finset (ℂ × ℂ), W ⊆ U ×ˢ U ∧ U.card^2 ≤ 8 * W.card ∧
        ∀ q ∈ W, q ∈ V ∧ Step G b p q := by
  rw [charge, degree_sq, degree] at h
  have hsub := Finset.filter_subset_filter (Step G b p) hV
  rw [common_square] at hsub
  have hcard := card_le_card hsub
  rw [card_product, ← sq] at hcard
  refine ⟨common G b Y p, ?_, filter_subset _ _, _, hsub, by omega, fun q hq =>
    mem_filter.mp hq⟩
  by_contra! hlt
  have := Nat.pow_le_pow_left hlt.le 2
  omega

end
end Core

open ES.Core

/-- A large bipartite graph has a nonempty pair core. Every surviving pair has
at least an eighth of a square of surviving neighbors, and that square has
side length at least `T`. -/
theorem dense_core' {A B : Finset ℂ} {G : Finset (ℂ × ℂ)} {N T : ℕ}
    (hA : A.card ≤ N) (hB : B.card ≤ N) (hG : G ⊆ A ×ˢ B)
    (_ht : 2 ≤ T) (hd : 100 * N^3 * T < G.card^2) :
    ∃ S : Bool → Finset (ℂ × ℂ), (S true).Nonempty ∧
      ∀ b p, p ∈ S b → ∃ U : Finset ℂ, T ≤ U.card ∧ U ⊆ (if b then A else B) ∧
        ∃ V : Finset (ℂ × ℂ), V ⊆ U ×ˢ U ∧ U.card^2 ≤ 8 * V.card ∧
          ∀ q ∈ V, q ∈ S (!b) ∧ Step G b p q := by
  obtain ⟨X, hX, Y, hY, hy, hx', hy'⟩ :=
    prune _ _ _ _ _ (initial_charge hA hB hG hd)
  rw [reverse_step] at hy'
  refine ⟨fun b => if b then Y else X, hy, ?_⟩
  intro b p hp
  cases b
  · exact extract_square hY (hx' p hp)
  · exact extract_square hX (hy' p hp)

/-- A convenient stronger hypothesis for the deterministic counting argument. -/
theorem dense_core {A B : Finset ℂ} {G : Finset (ℂ × ℂ)} {N T : ℕ}
    (hA : A.card ≤ N) (hB : B.card ≤ N) (hG : G ⊆ A ×ˢ B)
    (_ht : 2 ≤ T) (hd : 100 * N^3 * T^2 < G.card^2) :
    ∃ S : Bool → Finset (ℂ × ℂ), (S true).Nonempty ∧
      ∀ b p, p ∈ S b → ∃ U : Finset ℂ, T ≤ U.card ∧ U ⊆ (if b then A else B) ∧
        ∃ V : Finset (ℂ × ℂ), V ⊆ U ×ˢ U ∧ U.card^2 ≤ 8 * V.card ∧
          ∀ q ∈ V, q ∈ S (!b) ∧ Step G b p q := by
  apply dense_core' hA hB hG _ht
  exact (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) T)).trans_lt hd

end ES
