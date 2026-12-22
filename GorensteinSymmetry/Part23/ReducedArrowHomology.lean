module

public import GorensteinSymmetry.Part23.ReducedGammaVertex
public import GorensteinSymmetry.Part23.ReducedHomologyComparison

/-! # The comparison on homology at the arrow cells -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

local notation "X₀" => relationRegularRep k
local notation "Y₀" => relationDualRep k
local notation "X₁" => F'_obj k (A'Rep.toCRep (ARep.toA'Rep X₀))
local notation "Y₁" => F'_obj k (A'Rep.toCRep (ARep.toA'Rep Y₀))

theorem reducedArrowChain (x : _) : relationReducedArrowD k (relationReducedRelationD k x) = 0 := by
  apply Subtype.ext
  exact LinearMap.congr_fun (cellTotalD_sq (relationReducedRep k) (relationReducedRep k)) x.1

theorem gammaArrowChain (x : _) : relationGammaArrowD k (relationGammaRelationD k x) = 0 := by
  apply Subtype.ext
  exact LinearMap.congr_fun (cellTotalD_sq (relationGammaRep k) (relationGammaRep k)) x.1

private theorem reducedArrowCycles (x : _) (hx : x ∈ LinearMap.ker (relationGammaArrowD k)) :
    relationReducedMapInDegree k (-1) x ∈ LinearMap.ker (relationReducedArrowD k) := by
  rw [LinearMap.mem_ker] at hx ⊢
  have h : relationReducedArrowD k (relationReducedMapInDegree k (-1) x) =
      relationReducedMapInDegree k 0 (relationGammaArrowD k x) := by
    apply Subtype.ext
    exact ((relationMatrixSubst k).diagComparisonLin_cellTotalD (relationQuotHom k) (relationQuotHom k) x.1).symm
  rw [h, hx, map_zero]

private theorem reducedArrowBoundaries (x : _) :
    relationReducedMapInDegree k (-1) (relationGammaRelationD k x) ∈ LinearMap.range (relationReducedRelationD k) :=
  ⟨relationReducedMapInDegree k (-2) x, Subtype.ext
    ((relationMatrixSubst k).diagComparisonLin_cellTotalD (relationQuotHom k) (relationQuotHom k) x.1).symm⟩

/-- The natural map on homology at the arrow terms of the reduced diagonals. -/
def relationReducedArrowHomologyMap :=
  quotientCycleComparison (relationReducedRelationD k) (relationReducedArrowD k) (reducedArrowChain k)
    (relationGammaRelationD k) (relationGammaArrowD k) (gammaArrowChain k)
    (relationReducedMapInDegree k (-1)) (reducedArrowCycles k) (reducedArrowBoundaries k)

private theorem relationReducedArrowCocycle
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading (-1))) :
    (∀ x, f (relationReducedRelationD k x) = 0) ↔ varToRelAssign k (relationReducedDualOne k f) = 0 :=
  vanishes_on_boundaries_iff (relationReducedRelationD k) (relationReducedDualTwo k) f
    (relationReducedDualTwo_differential k f)

private theorem relationGammaArrowCocycle
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading (-1))) :
    (∀ x, f (relationGammaRelationD k x) = 0) ↔ varToRelAssign k (relationGammaDualOne k f) = 0 :=
  vanishes_on_boundaries_iff (relationGammaRelationD k) (relationGammaDualTwo k) f
    (relationGammaDualTwo_differential k f)

/-- The comparison on arrow homology is an isomorphism. -/
theorem relationReducedArrowHomologyMap_bijective : Function.Bijective (relationReducedArrowHomologyMap k) := by
  exact quotientCycleComparison_bijective_of_dual_coordinates
    (relationReducedDualZero k) (relationGammaDualZero k)
    (relationReducedDualOne k) (relationGammaDualOne k)
    (CVertexMap.coboundaryLM k (X₀).toCRep (Y₀).toCRep)
    (CVertexMap.coboundaryLM k (X₁).toCRep (Y₁).toCRep)
    (F'_variationFunLM k (X₀).toCRep (Y₀).toCRep)
    (fun η ↦ varToRelAssign k η = 0) (fun ξ ↦ varToRelAssign k ξ = 0)
    (relationReducedDualOne_differential k) (relationGammaDualOne_differential k)
    (relationGammaDualOne_map k) (relationReducedArrowCocycle k) (relationGammaArrowCocycle k)
    (exists_variation_of_substituted_cocycle k (X := X₀) (Y := Y₀))
    (exists_vertexMap_of_substituted_coboundary k)

theorem relationReducedArrowHomology_lift (y : _) (hy : relationReducedArrowD k y = 0) :
    ∃ x, relationGammaArrowD k x = 0 ∧ ∃ z,
      relationReducedRelationD k z + relationReducedMapInDegree k (-1) x = y := by
  have h := (relationReducedArrowHomologyMap_bijective k).surjective
  unfold relationReducedArrowHomologyMap at h
  exact quotientCycleComparison_lift _ _ _ _ _ _ _ _ _ h y hy

theorem relationReducedArrowHomology_reflects_boundary (x : _) (hx : relationGammaArrowD k x = 0)
    (h : relationReducedMapInDegree k (-1) x ∈ LinearMap.range (relationReducedRelationD k)) :
    x ∈ LinearMap.range (relationGammaRelationD k) := by
  have hi := (relationReducedArrowHomologyMap_bijective k).injective
  unfold relationReducedArrowHomologyMap at hi
  exact quotientCycleComparison_reflects_boundary _ _ _ _ _ _ _ _ _ hi x hx h

end GorensteinSymmetry.Part23
