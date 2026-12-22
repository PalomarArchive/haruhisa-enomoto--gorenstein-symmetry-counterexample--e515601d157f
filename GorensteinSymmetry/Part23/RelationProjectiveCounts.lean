module

public import GorensteinSymmetry.Part23.RelationPairCharacters
public import GorensteinSymmetry.Part23.RelationProjectiveSummands

/-! # Elementary multiplicities of relation projectives -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

abbrev RelationSpecFiber (S : ProjSpec) (i : Vertex × Vertex) := {s : S.Idx // relationSpecLabel S s = i}

private theorem relationPairCharacter_of_entry_right {S T : ProjSpec}
    (i : Vertex × Vertex) (M : ProjMat (relationVertexIdempotents k) S T) (s : S.Idx) (t : T.Idx)
    (h : relationSpecLabel T t ≠ i) : relationPairCharacter k i (M.entry s t) = 0 := by
  have he := relationPairCharacter_idem k i (relationSpecLabel T t)
  rw [ite_eq_right h.symm] at he
  calc
    _ = relationPairCharacter k i (M.entry s t * relationPairIdem k (relationSpecLabel T t)) :=
      congrArg (relationPairCharacter k i) (M.corner_right s t).symm
    _ = _ := by rw [map_mul, he, mul_zero]

/-- Apply a projective matrix at a fixed pair character. -/
def relationCountMap (i : Vertex × Vertex) {S T : ProjSpec}
    (M : ProjMat (relationVertexIdempotents k) S T) :
    (RelationSpecFiber S i → k) →ₗ[k] (RelationSpecFiber T i → k) where
  toFun x t := ∑ s : RelationSpecFiber S i, x s * relationPairCharacter k i (M.entry s.1 t.1)
  map_add' x y := by
    funext t
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    funext t
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, RingHom.id_apply]

private theorem relationCountMap_mul (i : Vertex × Vertex) {S T U : ProjSpec}
    (M : ProjMat (relationVertexIdempotents k) S T) (N : ProjMat (relationVertexIdempotents k) T U) :
    relationCountMap k i (M.mul N) = (relationCountMap k i N).comp (relationCountMap k i M) := by
  apply LinearMap.ext
  intro x
  funext u
  change (∑ s : RelationSpecFiber S i, x s * relationPairCharacter k i
      (∑ t : T.Idx, M.entry s.1 t * N.entry t u.1)) =
    ∑ t : RelationSpecFiber T i, (∑ s : RelationSpecFiber S i,
      x s * relationPairCharacter k i (M.entry s.1 t.1)) * relationPairCharacter k i (N.entry t.1 u.1)
  simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  let p (t : T.Idx) := relationSpecLabel T t = i
  let F (t : T.Idx) := ∑ s : RelationSpecFiber S i,
    x s * (relationPairCharacter k i (M.entry s.1 t) * relationPairCharacter k i (N.entry t u.1))
  have hf := Finset.sum_subtype (p := p) (F := inferInstanceAs (Fintype (RelationSpecFiber T i)))
    (Finset.univ.filter p) (fun t ↦ by simp) F
  change (∑ t, F t) = ∑ t : RelationSpecFiber T i, F t.1
  rw [← hf, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun t _ ↦ ?_)
  by_cases ht : relationSpecLabel T t = i
  · rw [ite_eq_left ht]
  · rw [ite_eq_right ht]
    apply Finset.sum_eq_zero
    intro s _
    rw [relationPairCharacter_of_entry_right k i M s.1 t ht, zero_mul, mul_zero]

private theorem relationCountMap_id (i : Vertex × Vertex) (S : ProjSpec) :
    relationCountMap k i (ProjMat.id (E := relationVertexIdempotents k) S) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext t
  change (∑ s : RelationSpecFiber S i, x s * relationPairCharacter k i
    (if s.1 = t.1 then relationPairIdem k (relationSpecLabel S s.1) else 0)) = x t
  rw [Finset.sum_eq_single t]
  · rw [ite_eq_left rfl, t.2, relationPairCharacter_idem, ite_eq_left rfl, mul_one]
  · intro s _ hs
    rw [ite_eq_right (fun h ↦ hs (Subtype.ext h)), map_zero, mul_zero]
  · simp

/-- An isomorphism of projective sums preserves each elementary multiplicity. -/
theorem relationProjBimod_count_eq {S T : ProjSpec}
    (e : ProjBimod (relationVertexIdempotents k) S ≃ₗ[relationEnv k]
      ProjBimod (relationVertexIdempotents k) T) (a b : Vertex) : S.countMatrix a b = T.countMatrix a b := by
  let i := (a, b)
  let M := ProjMat.ofLinearMap e.toLinearMap
  let N := ProjMat.ofLinearMap e.symm.toLinearMap
  have hMN : M.mul N = ProjMat.id S := by
    apply_fun ProjMat.toLinearMap using Function.LeftInverse.injective ProjMat.ofLinearMap_toLinearMap
    rw [ProjMat.toLinearMap_mul, ProjMat.toLinearMap_id, ProjMat.toLinearMap_ofLinearMap,
      ProjMat.toLinearMap_ofLinearMap, LinearEquiv.symm_comp]
  have hNM : N.mul M = ProjMat.id T := by
    apply_fun ProjMat.toLinearMap using Function.LeftInverse.injective ProjMat.ofLinearMap_toLinearMap
    rw [ProjMat.toLinearMap_mul, ProjMat.toLinearMap_id, ProjMat.toLinearMap_ofLinearMap,
      ProjMat.toLinearMap_ofLinearMap, LinearEquiv.comp_symm]
  let f : (RelationSpecFiber S i → k) ≃ₗ[k] (RelationSpecFiber T i → k) :=
    LinearEquiv.ofLinearMap (relationCountMap k i M) (relationCountMap k i N)
      (by rw [← relationCountMap_mul, hNM, relationCountMap_id])
      (by rw [← relationCountMap_mul, hMN, relationCountMap_id])
  have hcard : Fintype.card (RelationSpecFiber S i) = Fintype.card (RelationSpecFiber T i) := by
    have h := f.finrank_eq
    simpa only [Module.finrank_fintype_fun_eq_card] using h
  let eS : RelationSpecFiber S i ≃ {s : S.Idx // S.src s = a ∧ S.tgt s = b} :=
    Equiv.subtypeEquivRight (fun _ ↦ ⟨fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
      fun ⟨h₁, h₂⟩ ↦ Prod.ext h₁ h₂⟩)
  let eT : RelationSpecFiber T i ≃ {s : T.Idx // T.src s = a ∧ T.tgt s = b} :=
    Equiv.subtypeEquivRight (fun _ ↦ ⟨fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
      fun ⟨h₁, h₂⟩ ↦ Prod.ext h₁ h₂⟩)
  exact (Fintype.card_congr eS).symm.trans (hcard.trans (Fintype.card_congr eT))

end GorensteinSymmetry.Part23
