import ES.MixedLocal

/-! # Elimination of mixed divisors in the implicit slope -/

noncomputable section
namespace ES.Branch
open ER.DiscreteOrder MvPolynomial

variable {E : Type} [Field E] [Algebra ℂ E] {O : ValuationSubring E}
    [IsDiscreteValuationRing O] {x y z t : E} {D A B : Derivation ℂ E E}

/-- Any varying pair with a nonzero Jacobian has a nontrivial plane relation
in the residue field. If the place is unramified, it admits a simple one. -/
theorem CurvePlace.simple (hO : CurvePlace O) (hx : Varies O x) (hy : Varies O y)
    (hdx : D x = 0) (hdy : D y ≠ 0) (hr : ¬ Ramified O x y) : Simple O x y := by
  by_contra hn
  obtain ⟨P,hp,hq⟩ := hO.residue x hx y hy.1
  apply hr
  refine ⟨hx,hy,⟨P,?_⟩,hn⟩
  have h : aeval ![x,y] P ≠ 0 := by
    intro e
    have he := chain D x y P
    rw [hdx,zero_mul,zero_add,e,map_zero] at he
    exact mul_ne_zero hdy (O.valuation.ne_zero_iff.mp (hq.symm ▸ one_ne_zero)) he.symm
  exact (w_lt_zero_iff O h).mpr (O.mem_nonunits_iff.mpr hp)

/-- At a bounded place it is enough to test a derivation on a separating
residue parameter and on one function of nonzero weight. -/
theorem CurvePlace.regular (hO : CurvePlace O) (hx : Varies O x) (hd : D x ∈ O)
    (ht : w O t ≠ 0) (hdt : w O (D t / t) ≤ 1) : Regular O D := by
  obtain ⟨b,hb⟩ := hO.bounded D
  let S : Set ℤ := {m | ∃ u ∈ O, w O (D u) = m}
  have hne : S.Nonempty := ⟨_,0,O.zero_mem,rfl⟩
  have hbd : BddAbove S := by
    refine ⟨b,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact hb u hu
  obtain ⟨u,hu,he⟩ := Int.csSup_mem hne hbd
  suffices h : w O (D u) ≤ 0 by
    intro a ha
    rw [← w_nonpos_iff]
    exact (le_csSup hbd (show w O (D a) ∈ S from ⟨a,ha,rfl⟩)).trans (he ▸ h)
  by_contra! hp
  have hdu : D u ≠ 0 := fun h => by simp [h] at hp
  let δ := (D u)⁻¹ • D
  have hδ (a : E) : δ a = D a / D u := by
    simp [δ,Derivation.smul_apply,div_eq_mul_inv,mul_comm]
  have hreg : Regular O δ := by
    intro a ha
    rw [hδ]
    by_cases h : D a = 0
    · simp [h]
    rw [← w_le_iff_div_mem O h hdu,he]
    exact le_csSup hbd (show w O (D a) ∈ S from ⟨a,ha,rfl⟩)
  have hdx : O.valuation (δ x) < 1 := by
    rw [hδ]
    by_cases h : D x = 0
    · simp [h]
    rw [← O.mem_nonunits_iff, ← w_lt_iff_div_nonunit O h hdu]
    exact ((w_nonpos_iff O _).mpr hd).trans_lt hp
  rcases hreg.dichotomy hO with htan | htr
  · have h := hO.residue_zero hx hdx htan.small u hu
    simp [hδ, hdu] at h
  · have h := htr t ht
    rw [hδ,div_right_comm] at h
    by_cases hn : D t / t = 0
    · simp [hn] at h
    rw [w_div O hn hdu] at h
    omega

theorem shifted (hy : ¬ Varies O y) (hd : D y ≠ 0) :
    ∃ c : ℂ, w O (y - algebraMap ℂ E c) ≠ 0 := by
  by_cases hm : y ∈ O
  · obtain ⟨c,hc⟩ := not_forall.mp (fun h => hy ⟨hm,h⟩)
    have hn : y - algebraMap ℂ E c ≠ 0 := by
      intro e
      exact hd (by rw [sub_eq_zero.mp e,D.map_algebraMap])
    exact ⟨c, ((w_lt_zero_iff O hn).mpr (not_not.mp hc)).ne⟩
  · exact ⟨0, by simpa using ((w_pos_iff O y).mpr hm).ne'⟩

theorem CurvePlace.horizontal (hO : CurvePlace O) (hx : Varies O x) (hy : ¬ Varies O y)
    (ha : A x = 1) (ha' : A y = 0) (hb : B y ≠ 0) : Tangent O A := by
  obtain ⟨c,hc⟩ := shifted hy hb
  have h : A (y - algebraMap ℂ E c) = 0 := by rw [map_sub,ha',A.map_algebraMap,sub_zero]
  have hreg := hO.regular (D := A) hx (by rw [ha]; exact O.one_mem) hc (by simp [h])
  exact (hreg.dichotomy hO).resolve_right (fun hh => by simpa [h] using hh _ hc)

structure Transverse (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (D : Derivation ℂ E E) : Prop where
  reg : Regular O D
  slope : ∀ a : E, w O a ≠ 0 → w O (D a / a) = 1

theorem CurvePlace.transverse (hO : CurvePlace O) (hx : Varies O x) (hy : Varies O y)
    (hu : Simple O x y) (hdx : D x ∈ O) (hdy : D y ∈ O)
    (hz : ∃ a b, Varies O a ∧ b ∈ O ∧ D a = 0 ∧ D b = 1) : Transverse O D := by
  obtain ⟨P,hp⟩ := hu
  have he : D (aeval ![x,y] P) ∈ O := by
    rw [chain]
    exact O.add_mem _ _ (O.mul_mem _ _ hdx (hO.eval_mem hx.1 hy.1 _))
      (O.mul_mem _ _ hdy (hO.eval_mem hx.1 hy.1 _))
  have hn : aeval ![x,y] P ≠ 0 := fun h => by simp [h] at hp
  have hr := hO.regular hx hdx (show w O (aeval ![x,y] P) ≠ 0 by omega) (by
    by_cases hd : D (aeval ![x,y] P) = 0
    · simp [hd]
    rw [w_div O hd hn,hp]
    have := (w_nonpos_iff O _).mpr he
    omega)
  refine ⟨hr,(hr.dichotomy hO).resolve_left ?_⟩
  intro ht
  obtain ⟨a,b,ha,hb,hda,hdb⟩ := hz
  have := hO.residue_zero (D := D) ha (by simp [hda]) ht.small b hb
  simp [hdb] at this

theorem Transverse.unit (hO : CurvePlace O) (hD : Transverse O D) (hx : Varies O x)
    (hy : Varies O y) (hu : Simple O x y) (hdx : D x = 0) : w O (D y) = 0 := by
  obtain ⟨P,hp⟩ := hu
  have h := hD.slope _ (show w O (aeval ![x,y] P) ≠ 0 by omega)
  have hn : aeval ![x,y] P ≠ 0 := fun he => by simp [he] at hp
  have hd : D (aeval ![x,y] P) ≠ 0 := fun he => by simp [he] at h
  rw [w_div O hd hn,hp] at h
  by_contra he
  have hdy : D y ≠ 0 := fun e => he (by simp [e])
  have hm := (w_nonpos_iff O _).mpr (hD.reg _ hy.1)
  have hs := O.mem_nonunits_iff.mp ((w_lt_zero_iff O hdy).mp (lt_of_le_of_ne hm he))
  have hh := hO.small_chain (D := D) hx.1 hy.1 (by simp [hdx]) hs P
  have := (w_lt_zero_iff O hd).mpr (O.mem_nonunits_iff.mpr hh)
  omega

/-- The implicit slope is a unit at a mixed place. -/
theorem CurvePlace.slope_integral (hO : CurvePlace O) (hx : Varies O x)
    (hxy : ¬ Ramified O x y) (hxz : ¬ Ramified O x z) (hyz : ¬ Ramified O y z)
    (ha : A x = 1) (ha' : A y = 0) (hb : B x = 0) (hb' : B y = 1)
    (haz : A z ≠ 0) (hbz : B z ≠ 0) :
    A (A z / B z) / (A z / B z) ∈ O := by
  have hby : B y ≠ 0 := by rw [hb']; exact one_ne_zero
  by_cases hy : Varies O y
  · have hu := hO.simple hx hy hb hby hxy
    have ta := hO.transverse (D := A) hx hy hu (by simp [ha]) (by simp [ha'])
      ⟨y,x,hy,hx.1,ha',ha⟩
    have tb := hO.transverse (D := B) hx hy hu (by simp [hb]) (by simp [hb'])
      ⟨x,y,hx,hy.1,hb,hb'⟩
    have hw : w O (A z / B z) = 0 := by
      rw [w_div O haz hbz,sub_eq_zero]
      by_cases hz : Varies O z
      · rw [ta.unit hO hy hz (hO.simple hy hz ha' haz hyz) ha',
            tb.unit hO hx hz (hO.simple hx hz hb hbz hxz) hb]
      · obtain ⟨c,hc⟩ := shifted hz haz
        have hn : z - algebraMap ℂ E c ≠ 0 := fun he => hc (by simp [he])
        have h₁ := ta.slope _ hc
        have h₂ := tb.slope _ hc
        rw [map_sub,A.map_algebraMap,sub_zero,w_div O haz hn] at h₁
        rw [map_sub,B.map_algebraMap,sub_zero,w_div O hbz hn] at h₂
        omega
    rw [div_eq_mul_inv (A _)]
    apply O.mul_mem _ _ (ta.reg _ ((w_nonpos_iff O _).mp hw.le))
    rw [← w_nonpos_iff,w_inv,hw,neg_zero]
  · exact hO.horizontal hx hy ha ha' hby _

end ES.Branch
