module

public import GorensteinSymmetry.Part23.ReducedGammaDerivative
public import GorensteinSymmetry.Part23.ReducedKernelComparison

/-! # Surjectivity on reduced relation cycles -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

/-- The ordinary reduced differential on the relation term. -/
abbrev relationReducedRelationD :=
  relationCellDInDegree k (relationReducedRep k) (relationReducedRep k) (-2) (-1) (by decide)

/-- The differential on the substituted relation term. -/
abbrev relationGammaRelationD :=
  relationCellDInDegree k (relationGammaRep k) (relationGammaRep k) (-2) (-1) (by decide)

private theorem relationReducedMapInDegree_comm :
    (relationReducedRelationD k).comp (relationReducedMapInDegree k (-2)) =
      (relationReducedMapInDegree k (-1)).comp (relationGammaRelationD k) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact ((relationMatrixSubst k).diagComparisonLin_cellTotalD (relationQuotHom k) (relationQuotHom k) x.1).symm

theorem relationReducedMapInDegree_cycle
    (x : (cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading (-2))
    (hx : x ∈ LinearMap.ker (relationGammaRelationD k)) :
    relationReducedMapInDegree k (-2) x ∈ LinearMap.ker (relationReducedRelationD k) := by
  rw [LinearMap.mem_ker] at hx ⊢
  change ((relationReducedRelationD k).comp (relationReducedMapInDegree k (-2))) x = 0
  rw [relationReducedMapInDegree_comm, LinearMap.comp_apply, hx, map_zero]

/-- Comparison on the kernels of the reduced relation differentials. -/
@[expose] def relationReducedRelationCycleMap :
    LinearMap.ker (relationGammaRelationD k) →ₗ[k] LinearMap.ker (relationReducedRelationD k) :=
  restrictComparisonToKernels (relationGammaRelationD k) (relationReducedRelationD k)
    (relationReducedMapInDegree k (-2)) (relationReducedMapInDegree_cycle k)

theorem relationReducedRelationCycleMap_val (x : LinearMap.ker (relationGammaRelationD k)) :
    (relationReducedRelationCycleMap k x).1 = relationReducedMapInDegree k (-2) x.1 := rfl

/-- The reduced comparison is surjective on relation cycles. -/
theorem relationReducedRelationCycleMap_surjective :
    Function.Surjective (relationReducedRelationCycleMap k) := by
  apply restrictComparisonToKernels_surjective
  intro f hf
  obtain ⟨g, hg⟩ := hf
  let X := relationRegularRep k
  let Y := relationDualRep k
  let P := substRelPullback k X.toCRep Y.toCRep
  let f' := relationReducedDualTwo k f
  have hneg : - varToRelAssign k (relationGammaDualOne k g) = P f' := by
    have hg' : Module.Dual.transpose (relationGammaRelationD k) g = relationReducedDualMapTwo k f := by
      simp only [relationReducedDualMapTwo, Module.Dual.transpose_apply]
      simpa only [LinearMap.dualMap_apply'] using hg
    have h' := congrArg (relationGammaDualTwo k) hg'
    rw [relationGammaDualTwo_differential, relationGammaDualTwo_map] at h'
    exact h'
  have hv : varToRelAssign k (relationGammaDualOne k g) = P (-f') := by
    rw [map_neg, ← hneg, neg_neg]
  obtain ⟨η, hη⟩ := exists_variation_of_substRelPullback k (X := X) (Y := Y)
    (-f') (relationGammaDualOne k g) hv
  refine ⟨(relationReducedDualOne k).symm η, ?_⟩
  apply (relationReducedDualTwo k).injective
  rw [LinearMap.dualMap_apply', ← Module.Dual.transpose_apply,
    relationReducedDualTwo_differential, LinearEquiv.apply_symm_apply, hη, neg_neg]

end GorensteinSymmetry.Part23
