module

public import GorensteinSymmetry.Part23.ReducedArrowHomology

/-! # The comparison on homology at the vertex cells -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

local notation "X₀" => relationRegularRep k
local notation "Y₀" => relationDualRep k
local notation "X₁" => F'_obj k (A'Rep.toCRep (ARep.toA'Rep X₀))
local notation "Y₁" => F'_obj k (A'Rep.toCRep (ARep.toA'Rep Y₀))

private theorem vertexComparison_boundary (x : _) :
    relationReducedMapInDegree k 0 (relationGammaArrowD k x) ∈ LinearMap.range (relationReducedArrowD k) :=
  ⟨relationReducedMapInDegree k (-1) x, Subtype.ext
    ((relationMatrixSubst k).diagComparisonLin_cellTotalD (relationQuotHom k) (relationQuotHom k) x.1).symm⟩

/-- The comparison on zero homology, with outgoing differential zero. -/
def relationReducedVertexHomologyMap :=
  quotientCycleComparison (relationReducedArrowD k) 0 (fun _ ↦ LinearMap.zero_apply _)
    (relationGammaArrowD k) 0 (fun _ ↦ LinearMap.zero_apply _)
    (C := ((cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading 0))
    (C' := ((cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading 0))
    (relationReducedMapInDegree k 0) (fun _ _ ↦ LinearMap.mem_ker.mpr (LinearMap.zero_apply _))
    (vertexComparison_boundary k)

private theorem relationReducedVertexCocycle
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading 0)) :
    (∀ x, f (relationReducedArrowD k x) = 0) ↔ @Eq (CVariation k (X₀).toCRep (Y₀).toCRep)
      (CVertexMap.coboundaryLM k (X₀).toCRep (Y₀).toCRep (relationReducedDualZero k f)) 0 :=
  vanishes_on_boundaries_iff (relationReducedArrowD k) (relationReducedDualOne k) f
    (relationReducedDualOne_differential k f)

private theorem relationGammaVertexCocycle
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading 0)) :
    (∀ x, f (relationGammaArrowD k x) = 0) ↔ @Eq (CVariation k (X₁).toCRep (Y₁).toCRep)
      (CVertexMap.coboundaryLM k (X₁).toCRep (Y₁).toCRep (relationGammaDualZero k f)) 0 :=
  vanishes_on_boundaries_iff (relationGammaArrowD k) (relationGammaDualOne k) f
    (relationGammaDualOne_differential k f)

private def homOfVertexCocycle {U V : CRep k m₀} (φ : CVertexMap k U V)
    (h : @Eq (CVariation k U V) (CVertexMap.coboundaryLM k U V φ) 0) : CRepHom U V where
  toFun := φ
  comm {v w} g := (sub_eq_zero.mp (congrFun (congrFun (congrFun h v) w) g)).symm

private theorem hom_vertexCocycle {U V : CRep k m₀} (f : CRepHom U V) :
    @Eq (CVariation k U V) (CVertexMap.coboundaryLM k U V f.toFun) 0 := by
  funext v w g
  exact sub_eq_zero.mpr (f.comm g).symm

/-- The comparison is an isomorphism on vertex homology. -/
theorem relationReducedVertexHomologyMap_bijective : Function.Bijective (relationReducedVertexHomologyMap k) := by
  unfold relationReducedVertexHomologyMap
  constructor
  · apply quotientCycleComparison_injective
    intro f' hf'
    let g := homOfVertexCocycle k (relationGammaDualZero k f') ((relationGammaVertexCocycle k f').mp hf')
    obtain ⟨f₀, h⟩ := (F'_fullFaithful k (X₀).toCRep (Y₀).toCRep).surjective g
    let f := (relationReducedDualZero k).symm f₀.toFun
    have hf : ∀ x, f (relationReducedArrowD k x) = 0 := by
      apply (relationReducedVertexCocycle k f).mpr
      rw [LinearEquiv.apply_symm_apply]
      exact hom_vertexCocycle k f₀
    have hmap : Module.Dual.transpose (relationReducedMapInDegree k 0) f = f' := by
      apply (relationGammaDualZero k).injective
      rw [relationGammaDualZero_map, LinearEquiv.apply_symm_apply]
      funext v
      rw [← F'_fullFaithful_apply_vertex, h]
      rfl
    refine ⟨f, 0, hf, fun x ↦ ?_⟩
    rw [LinearMap.zero_apply, zero_add]
    exact LinearMap.congr_fun hmap x
  · apply quotientCycleComparison_surjective
    intro f hf ⟨g, hg⟩
    have hmap : Module.Dual.transpose (relationReducedMapInDegree k 0) f = 0 := by
      apply LinearMap.ext
      intro x
      exact (hg x).trans (by rw [LinearMap.zero_apply, map_zero, LinearMap.zero_apply])
    let f₀ := homOfVertexCocycle k (relationReducedDualZero k f) ((relationReducedVertexCocycle k f).mp hf)
    have h : F'_fullFaithful k (X₀).toCRep (Y₀).toCRep f₀ = 0 := by
      apply CRepHom.ext
      intro v
      change _ = 0
      rw [F'_fullFaithful_apply_vertex]
      exact congrFun ((relationGammaDualZero_map k f).symm.trans (by rw [hmap, map_zero])) v
    have hz : f₀ = 0 := (F'_fullFaithful k (X₀).toCRep (Y₀).toCRep).injective (h.trans (map_zero _).symm)
    have hf₀ : f = 0 := by
      apply (relationReducedDualZero k).injective
      rw [map_zero]
      exact congrArg CRepHom.toFun hz
    exact ⟨0, by intro x; rw [hf₀, LinearMap.zero_apply, LinearMap.zero_apply]⟩

theorem relationReducedVertexHomology_lift
    (y : (cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading 0) :
    ∃ x z, relationReducedArrowD k z + relationReducedMapInDegree k 0 x = y := by
  have h := (relationReducedVertexHomologyMap_bijective k).surjective
  unfold relationReducedVertexHomologyMap at h
  obtain ⟨x, _, z, hz⟩ := quotientCycleComparison_lift _ _ _ _ _ _ _ _ _ h y (LinearMap.zero_apply _)
  exact ⟨x, z, hz⟩

theorem relationReducedVertexHomology_reflects_boundary (x : _)
    (h : relationReducedMapInDegree k 0 x ∈ LinearMap.range (relationReducedArrowD k)) :
    x ∈ LinearMap.range (relationGammaArrowD k) := by
  have hi := (relationReducedVertexHomologyMap_bijective k).injective
  unfold relationReducedVertexHomologyMap at hi
  exact quotientCycleComparison_reflects_boundary _ _ _ _ _ _ _ _ _ hi x (LinearMap.zero_apply _) h

end GorensteinSymmetry.Part23
