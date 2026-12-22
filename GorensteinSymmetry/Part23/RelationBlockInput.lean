module

public import GorensteinSymmetry.Part23.BlockInput
public import GorensteinSymmetry.Part23.RelationIdentitySubmodule
public import GorensteinSymmetry.Part23.RelationSidePaths
public import Mathlib.RingTheory.Noetherian.Basic

/-! # Block elimination data from the initial identity inclusion -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

set_option synthInstance.maxHeartbeats 80000

/-- The initial inverse-image inclusion needed to stabilize the identities. -/
@[expose] def RelationIdentityInclusion : Prop :=
  (relationIdentitySubmodule k).comap (relationProjectiveCycleMap k) ≤
    relationGammaCycleSubmodule k (relationIdentitySubmodule k)

theorem relationCycles_noetherian : IsNoetherian (relationEnv k) (relationProjectiveCycles k) := by
  let : Module.Finite k (RelationH0 k)ᵐᵒᵖ := Module.Finite.of_surjective
    (MulOpposite.opLinearEquiv k).toLinearMap (MulOpposite.opLinearEquiv k).surjective
  let : Module.Finite k (relationEnv k) := Module.Finite.tensorProduct k (RelationH0 k) (RelationH0 k)ᵐᵒᵖ
  let : Module.Finite k (relationProjectiveCycles k) := Module.Finite.of_injective
    ((relationProjectiveCycles k).subtype.restrictScalars k) (relationProjectiveCycles k).injective_subtype
  exact isNoetherian_of_tower k (isNoetherian_of_isNoetherianRing_of_finite k (relationProjectiveCycles k))

/-- The stabilized relation-cycle submodule from the initial identities. -/
theorem relationIdentityClosure (h : RelationIdentityInclusion k) :
    ∃ J : Submodule (relationEnv k) (relationProjectiveCycles k),
      relationIdentitySubmodule k ≤ J ∧
      J.comap (relationProjectiveCycleMap k) = relationGammaCycleSubmodule k J ∧
      ∀ I : Submodule (relationEnv k) (relationProjectiveCycles k),
        relationIdentitySubmodule k ≤ I →
        I.comap (relationProjectiveCycleMap k) = relationGammaCycleSubmodule k I → J ≤ I := by
  let := relationCycles_noetherian k
  unfold RelationIdentityInclusion at h
  change _ ≤ relationGammaCycleSubmoduleOrderHom k (relationIdentitySubmodule k) at h
  exact @exists_least_identity_closure (relationEnv k) (relationProjectiveGammaCycles k)
    (relationProjectiveCycles k) _ _ _ _ _ (relationCycles_noetherian k)
    (relationProjectiveCycleMap k) (relationProjectiveCycleMap_surjective k)
    (relationGammaCycleSubmoduleOrderHom k) (relationIdentitySubmodule k) h

/-- Assemble the data for the concrete ordinary algebra from the stabilized
submodule, a split comparison, and its elementary discrepancy. -/
@[expose] def relationBlockElimInputOfClosure
    (J : Submodule (relationEnv k) (relationProjectiveCycles k))
    (hJ : J.comap (relationProjectiveCycleMap k) = relationGammaCycleSubmodule k J)
    (U S : ProjSpec)
    (e : relationProjectiveDiscrepancy k ≃ₗ[relationEnv k] ProjBimod (relationVertexIdempotents k) U)
    (q : relationProjectiveGammaCycles k ≃ₗ[relationEnv k]
      relationProjectiveDiscrepancy k × relationProjectiveCycles k)
    (hq : ∀ x, (q x).2 = relationProjectiveCycleMap k x)
    (p : ProjBimod (relationVertexIdempotents k) S →ₗ[relationEnv k] J) (hp : Function.Surjective p) :
    BlockElimInput k := by
  let E := relationVertexIdempotents k
  let eqv := q.trans (e.prodCongr (LinearEquiv.refl (relationEnv k) (relationProjectiveCycles k)))
  refine {
    A := RelationH0 k
    idemp := E
    m := m₀
    hm := m₀_pos
    coords := relationSpecialCoords
    subst := relationOrdinarySubst k
    ArrowIdx := RelationArrowIdx
    arrowSrc := relationArrowSrc
    arrowTgt := relationArrowTgt
    arrowVal := relationArrowVal k
    arrowVal_corner := relationArrowVal_corner k
    corner_span := relationCorner_span k
    unitFromP := fun v hv i α ↦ relationH0Poly k (fromPUnit k v hv i α)
    unitFromP_corner := fun v hv i α ↦ relationH0Poly_corner k (fromPUnit k v hv i α)
    F_unitFromP := relationFromPUnit_subst k
    unitToT := fun v hv i α ↦ relationH0Poly k (toTUnit k v hv i α)
    unitToT_corner := fun v hv i α ↦ relationH0Poly_corner k (toTUnit k v hv i α)
    F_unitToT := relationToTUnit_subst k
    qArrow := fun a ↦ relationH0Poly k (qPath k a.2.2)
    qArrow_corner := fun a ↦ relationH0Poly_corner k (qPath k a.2.2)
    F_qArrow := relationQPath_subst k
    exists_l := fun a f hf ↦ ?_
    exists_r := fun a f hf ↦ ?_
    V := relationProjectiveCycles k
    J := J
    S_U := U
    W₀ := relationEulerPositive k
    H₀ := relationEulerNegative k
    E₁ := relationEulerCount k
    hE₁ := relationEulerCount_difference k
    hU := relationProjectiveDiscrepancy_countMatrix k U e
    gammaToUJ := fun φ ↦ eqv.toLinearMap.comp (relationGammaCycleLift k (J.subtype.comp φ))
    gammaToUJ_mem := fun φ x ↦ ?_
    gammaToUJ_comp := fun φ ψ ↦ ?_
    S_J := S
    pJ := p
    gammaToUJ_pJ_surj := fun u j ↦ ?_
  }
  · have hf' : ∀ d, f d ∈ RelationAllowed k := fun d ↦ by rw [relationAllowed_eq]; exact hf d
    simpa only [E, relationVertexIdempotents_e, relationH0Poly_ePath, SpecialCoords.bLIdx, SpecialCoords.bRIdx,
      SpecialCoords.sLIdx, SpecialCoords.bLCoord, SpecialCoords.bRCoord, SpecialCoords.sLCoord,
      relationSpecialCoords, spBSelf, spBOther, spSSelf, idxAtC, spBL, spBR, spSL, cVtx, cVertex]
      using relationExistsSidePath k .L a f hf'
  · have hf' : ∀ d, f d ∈ RelationAllowed k := fun d ↦ by rw [relationAllowed_eq]; exact hf d
    simpa only [E, relationVertexIdempotents_e, relationH0Poly_ePath, SpecialCoords.bLIdx, SpecialCoords.bRIdx,
      SpecialCoords.sRIdx, SpecialCoords.bLCoord, SpecialCoords.bRCoord, SpecialCoords.sRCoord,
      relationSpecialCoords, spBSelf, spBOther, spSSelf, idxAtC, spBL, spBR, spSR, cVtx, cVertex]
      using relationExistsSidePath k .R a f hf'
  · change (q (relationGammaCycleLift k (J.subtype.comp φ) x)).2 ∈ J
    rw [hq]
    change relationGammaCycleLift k (J.subtype.comp φ) x ∈ J.comap (relationProjectiveCycleMap k)
    rw [hJ]
    exact relationGammaCycleLift_mem k φ x
  · rw [← LinearMap.comp_assoc ψ φ J.subtype, relationGammaCycleLift_comp, LinearMap.comp_assoc]
  · let y := eqv.symm (u, j.1)
    have hy : y ∈ J.comap (relationProjectiveCycleMap k) := by
      change relationProjectiveCycleMap k y ∈ J
      rw [← hq y]
      exact (congrArg Prod.snd (eqv.apply_symm_apply (u, j.1))).symm ▸ j.2
    rw [hJ, relationGammaCycleSubmodule_eq_range k p hp] at hy
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, (congrArg eqv hx).trans (eqv.apply_symm_apply (u, j.1))⟩

/-- The Part 3 input exists once the initial inverse-image inclusion holds. -/
theorem relationBlockElimInput_nonempty (h : RelationIdentityInclusion k) : Nonempty (BlockElimInput k) := by
  obtain ⟨J, _, hJ, _⟩ := relationIdentityClosure k h
  obtain ⟨U, ⟨e⟩⟩ := relationProjectiveDiscrepancy_decompose k
  obtain ⟨q, hq⟩ := relationProjectiveCycleMap_split k
  let : Module.Finite (relationEnv k) J := .of_fg (isNoetherian_def.mp (relationCycles_noetherian k) J)
  let : AddCommGroup J := @Submodule.addCommGroup (relationEnv k) (relationProjectiveCycles k) _ _ _ J
  let : Module (relationEnv k) J := @Submodule.module (relationEnv k) (relationProjectiveCycles k) _ _ _ J
  obtain ⟨S, p, hp⟩ := ProjBimod.exists_surjective (relationVertexIdempotents k) (↥J)
  exact ⟨relationBlockElimInputOfClosure k J hJ U S e q hq p hp⟩

end GorensteinSymmetry.Part23
