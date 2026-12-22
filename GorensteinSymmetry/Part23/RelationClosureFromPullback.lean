module

public import GorensteinSymmetry.Part23.RelationIdentityAnnihilators
public import GorensteinSymmetry.Part23.RelationBlockInput

/-! # The initial cycle inclusion from pullback modulo variations -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

abbrev RelationOrdinaryAssign :=
  ARelAssign k (relationRegularRep k).toCRep (relationDualRep k).toCRep

abbrev RelationSubstitutedAssign :=
  ARelAssign k (F'_obj k (relationRegularRep k).toCRep).toCRep (F'_obj k (relationDualRep k).toCRep).toCRep

/-- Part 1's surviving relation assignments descend modulo variations of
the arrows, with the descended assignment satisfying the ordinary identities. -/
@[expose] def RelationAssignmentPullback : Prop :=
  ∀ f : RelationSubstitutedAssign k, RespectsPart1Identities k f →
    ∃ g : RelationOrdinaryAssign k, RespectsPart1Identities k g ∧
      ∃ η : CVariation k (F'_obj k (relationRegularRep k).toCRep).toCRep
          (F'_obj k (relationDualRep k).toCRep).toCRep,
        f = substRelPullback k (relationRegularRep k).toCRep (relationDualRep k).toCRep g + varToRelAssign k η

private theorem relationGammaCycleDualRestrict_surjective : Function.Surjective (relationGammaCycleDualRestrict k) := by
  intro φ
  let V := (relationProjectiveGammaCycles k).restrictScalars k
  let φ' : Module.Dual k V := φ
  obtain ⟨f, hf⟩ := LinearMap.exists_extend φ'
  refine ⟨f.comp ((relationGammaLabels k).equiv (-2)).toLinearMap, ?_⟩
  apply LinearMap.ext
  intro x
  change f ((relationGammaLabels k).equiv (-2) (((relationGammaLabels k).equiv (-2)).symm x.1)) = φ x
  rw [LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun hf x

private theorem relationGammaCycleDualRestrict_variation
    (η : CVariation k (F'_obj k (relationRegularRep k).toCRep).toCRep (F'_obj k (relationDualRep k).toCRep).toCRep) :
    relationGammaCycleDualRestrict k ((relationGammaDualTwo k).symm (varToRelAssign k η)) = 0 := by
  let f := (relationGammaDualOne k).symm η
  let d := relationCellDInDegree k (relationGammaRep k) (relationGammaRep k) (-2) (-1) (by decide)
  have h := relationGammaDualTwo_differential k f
  rw [LinearEquiv.apply_symm_apply] at h
  have hv : (relationGammaDualTwo k).symm (varToRelAssign k η) = -(Module.Dual.transpose d f) := by
    apply (relationGammaDualTwo k).injective
    rw [map_neg, LinearEquiv.apply_symm_apply, h, neg_neg]
  rw [hv]
  apply LinearMap.ext
  intro x
  let e := (relationGammaLabels k).equiv (-2)
  let e' := (relationGammaLabels k).equiv (-1)
  let x' := e.symm x.1
  change -(f (d x')) = 0
  have hx := LinearMap.mem_ker.mp x.2
  have hd := relationProjectiveD_apply k (relationGammaLabels k) (-2) (-1) (by decide) x'
  change relationProjectiveGammaRelationD k (e x') = e' (d x') at hd
  rw [show e x' = x.1 from e.apply_symm_apply _, hx] at hd
  have hz : d x' = 0 := e'.injective (hd.symm.trans (map_zero _).symm)
  rw [hz, map_zero, neg_zero]

private theorem relationGammaCycleDualRestrict_pullback
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading (-2)))
    (x : relationProjectiveGammaCycles k) :
    relationGammaCycleDualRestrict k (relationReducedDualMapTwo k f) x =
      relationCycleDualRestrict k f (relationProjectiveCycleMap k x) := by
  let e := (relationGammaLabels k).equiv (-2)
  let e' := (relationDiagLabels k).equiv (-2)
  let x' := e.symm x.1
  change f (relationReducedMapInDegree k (-2) x') = f (e'.symm (relationProjectiveMap k (-2) x.1))
  apply congrArg f
  apply e'.injective
  refine (relationProjectiveMap_apply k (-2) x').symm.trans ?_
  rw [show e x' = x.1 from e.apply_symm_apply _, LinearEquiv.apply_symm_apply]

/-- Pullback of raw assignments modulo variations gives the exact inclusion
used to start the identity closure on relation cycles. -/
theorem relationIdentityInclusion_of_pullback (h : RelationAssignmentPullback k) : RelationIdentityInclusion k := by
  let m := (relationProjectiveCycleMap k).restrictScalars k
  let J := (relationIdentitySubmodule k).restrictScalars k
  let K := (relationGammaCycleSubmodule k (relationIdentitySubmodule k)).restrictScalars k
  have hi : J.comap m ≤ K := by
    refine @comap_le_of_dual_pullback k (relationProjectiveGammaCycles k) (relationProjectiveCycles k)
      _ _ _ _ _ m J K ?_
    intro φ hφ
    obtain ⟨f, rfl⟩ := relationGammaCycleDualRestrict_surjective k φ
    obtain ⟨g, hg, η, hη⟩ := h (relationGammaDualTwo k f) (relationGammaCycleDualRestrict_respects k f hφ)
    let f₀ := (relationReducedDualTwo k).symm g
    have hg₀ : relationReducedDualTwo k f₀ = g := (relationReducedDualTwo k).apply_symm_apply g
    refine ⟨relationCycleDualRestrict k f₀, relationCycleDualRestrict_mem_dualAnnihilator k f₀ (by rw [hg₀]; exact hg), ?_⟩
    have he : f = relationReducedDualMapTwo k f₀ + (relationGammaDualTwo k).symm (varToRelAssign k η) := by
      apply (relationGammaDualTwo k).injective
      rw [map_add, relationGammaDualTwo_map, hg₀, LinearEquiv.apply_symm_apply, hη]
    apply LinearMap.ext
    intro x
    have hadd : relationGammaCycleDualRestrict k f x =
        relationGammaCycleDualRestrict k (relationReducedDualMapTwo k f₀) x +
          relationGammaCycleDualRestrict k ((relationGammaDualTwo k).symm (varToRelAssign k η)) x := by
      rw [he]
      rfl
    rw [hadd, relationGammaCycleDualRestrict_variation, LinearMap.zero_apply, add_zero]
    exact relationGammaCycleDualRestrict_pullback k f₀ x
  exact hi

end GorensteinSymmetry.Part23
