import ES.GenericComplex
import ES.GenericReduction
import ES.Spine

/-! §8. The complex polynomial used on the chosen generic member is
related by a field embedding to the polynomial with coefficients in germs.
All samples in the conclusion retain their original coordinates. -/
noncomputable section
namespace ES
open Filter MvPolynomial

def constantSpine (F : Poly) : Spine Unit where
  U := pure ()
  emb := (Germ.coeRingHom _).comp (Pi.constRingHom Unit ℂ)
  c a _ := a
  rep _ := rfl
  F := F
  equation _ := F
  bound := F.totalDegree
  degree _ := le_rfl
  realizes := by
    refine ⟨F.map (Pi.constRingHom Unit ℂ), MvPolynomial.map_map _ _ _, ?_⟩
    intro i
    rw [MvPolynomial.map_map]
    exact MvPolynomial.map_id F

namespace Generic
open ER.JointlyGeneric
variable {d : ℕ} {F : ℕ → Poly}

theorem spanning (hg : Dense d F) (hd : ∀ i, (F i).totalDegree ≤ d)
    (e : Equiv.Perm (Fin 3)) :
    ∃ s : Spine (Index Empty), Tendsto Prod.fst (s.U : Filter (Index Empty)) atTop ∧
      s.F = rename e (complexPolynomial hg) ∧ ∀ i, s.equation i = rename e (F i.1) := by
  let u : Ultrafilter (Index Empty) :=
    Ultrafilter.of (Filter.map (fun i : ℕ => (i, fun _ => (0:ℂ))) atTop)
  have ht : Tendsto Prod.fst (u : Filter (Index Empty)) atTop := by
    apply tendsto_atTop.mpr
    intro n
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    exact eventually_map.mpr (eventually_ge_atTop n)
  let j := complexEmbedding hg ht
  have ex (a : ℂ) : ∃ f : Index Empty → ℂ, j a = Germ.ofFun f :=
    Germ.inductionOn (j a) (fun f => ⟨f,rfl⟩)
  choose c hc using ex
  refine ⟨⟨u,j,c,hc,rename e (complexPolynomial hg),fun i => rename e (F i.1),d,
    fun i => (totalDegree_rename_le e _).trans (hd i.1),?_⟩, ht,rfl,fun _ => rfl⟩
  refine ⟨rename e (family Empty d F), ?_, ?_⟩
  · rw [map_rename, map_rename, show j = complexEmbedding hg ht from rfl, map_complex]
    rfl
  · intro i
    rw [map_rename]
    exact congrArg (rename e) (family_specialize hd i)

end Generic
end ES
