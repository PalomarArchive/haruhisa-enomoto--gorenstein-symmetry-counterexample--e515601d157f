module

public import GorensteinSymmetry.Part23.RelationGammaIdentityCells

/-! # Relation identities detected by reduced cochains -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1
open scoped TensorProduct BigOperators

universe u

variable (k : Type u) [Field k]

private abbrev R := relationReducedRep
private abbrev G := relationGammaRep
private abbrev X := relationRegularRep
private abbrev Y := relationDualRep

/-- Restrict an ordinary relation cochain to ordinary projective cycles. -/
@[expose] def relationCycleDualRestrict
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading (-2))) :
    Module.Dual k (relationProjectiveCycles k) :=
  f.comp ((relationDiagLabels k).equiv (-2)).symm.toLinearMap |>.comp ((relationProjectiveCycles k).subtype.restrictScalars k)

/-- Restrict a substituted relation cochain to substituted projective cycles. -/
@[expose] def relationGammaCycleDualRestrict
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading (-2))) :
    Module.Dual k (relationProjectiveGammaCycles k) :=
  f.comp ((relationGammaLabels k).equiv (-2)).symm.toLinearMap |>.comp ((relationProjectiveGammaCycles k).subtype.restrictScalars k)

private theorem relationCycleDualRestrict_identity_smul
    (f : Module.Dual k ((cellRightModule (relationDGA k) (R k) (R k)).grading (-2)))
    (hf : RespectsPart1Identities k (relationReducedDualTwo k f))
    (i : Part1IdentityIdx k) (z : relationEnv k) :
    relationCycleDualRestrict k f (z • relationIdentityCycle k i) = 0 := by
  let j := part1IdentityExpr k i
  let E := relationVertexIdempotents k
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [add_smul, map_add, hx, hy, add_zero]
  | tmul a b =>
    let A : (X k).X j.1 := ⟨a * E.e j.1, (mem_relationVertexSpace k (RelationH0 k) j.1 _).mpr (by
      change (a * E.e j.1) * E.e j.1 = a * E.e j.1
      rw [mul_assoc, E.e_mul_self])⟩
    let B : leftRegularVertexSpace E j.2.1 := ⟨E.e j.2.1 * b.unop, (mem_leftRegularVertexSpace E j.2.1 _).mpr (by
      rw [← mul_assoc, E.e_mul_self])⟩
    have hz : (A.1 ⊗ₜ[k] MulOpposite.op B.1 : relationEnv k) = (a ⊗ₜ[k] b) * E.ePair j.1 j.2.1 := by
      rw [VertexIdempotents.ePair, Algebra.TensorProduct.tmul_mul_tmul]
      rfl
    have hs : E.ePair j.1 j.2.1 • relationIdentityCycle k i = relationIdentityCycle k i :=
      relationExprProjectiveCycle_support k j.2.2 (part1IdentityExpr_evalPoly_eq_zero k i)
    have he : (a ⊗ₜ[k] b : relationEnv k) • relationIdentityCycle k i =
        (A.1 ⊗ₜ[k] MulOpposite.op B.1 : relationEnv k) • relationIdentityCycle k i := by
      rw [hz, mul_smul (a ⊗ₜ[k] b : relationEnv k) (E.ePair j.1 j.2.1) (relationIdentityCycle k i), hs]
    rw [he]
    change f (((relationDiagLabels k).equiv (-2)).symm
      (((A.1 ⊗ₜ[k] MulOpposite.op B.1 : relationEnv k) • relationIdentityCycle k i).1)) = 0
    rw [relationIdentityCycle, relationExprProjectiveCycle_smul, LinearEquiv.symm_apply_apply, relationExprCell_pair]
    have h := hf i
    change RelExpr.evalAssign k (relationReducedDualTwo k f) j.2.2 = 0 at h
    rw [h, LinearMap.zero_apply]
    exact LinearMap.zero_apply _

/-- A cochain satisfying the ordinary identities vanishes on their
generated cycle submodule. -/
theorem relationCycleDualRestrict_mem_dualAnnihilator
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading (-2)))
    (hf : RespectsPart1Identities k (relationReducedDualTwo k f)) :
    relationCycleDualRestrict k f ∈ ((relationIdentitySubmodule k).restrictScalars k).dualAnnihilator := by
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro v hv
  obtain ⟨x, rfl⟩ := (show v ∈ LinearMap.range (relationIdentityPresentation k) from hv)
  conv_lhs => rw [ProjBimod.eq_sum_basisGen x]
  simp only [map_sum, map_smul, relationIdentityPresentation_basisGen]
  exact Finset.sum_eq_zero fun i _ ↦ relationCycleDualRestrict_identity_smul k f hf i (x i).1

/-- A substituted cochain vanishing on the substituted identity submodule
satisfies all the substituted raw identities. -/
theorem relationGammaCycleDualRestrict_respects
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading (-2)))
    (hf : relationGammaCycleDualRestrict k f ∈
      ((relationGammaCycleSubmodule k (relationIdentitySubmodule k)).restrictScalars k).dualAnnihilator) :
    RespectsPart1Identities k (relationGammaDualTwo k f) := by
  intro i
  let j := part1IdentityExpr k i
  let eqv := relationBlockEquiv (X k).toCRep (Y k).toCRep j.1 j.2.1
  apply eqv.injective
  apply funext
  intro α
  apply funext
  intro β
  apply LinearMap.ext
  intro a
  change eqv (RelExpr.evalAssign k (relationGammaDualTwo k f) j.2.2) α β a = eqv 0 α β a
  rw [map_zero]
  change eqv (RelExpr.evalAssign k (relationGammaDualTwo k f) j.2.2) α β a = 0
  apply (relationDualVertexEquiv k β.1).injective
  apply LinearMap.ext
  intro b
  rw [relationDualVertexEquiv_apply, map_zero, LinearMap.zero_apply, ← relationGammaIdentityCell_pair]
  let x := ProjBimod.basisGen (E := relationVertexIdempotents k) ((relationIdentitySpec k).gamma m₀)
    ⟨i, α.1, β.1, relationCoord _ α, relationCoord _ β⟩
  let γ := relationGammaCycleLift k (relationIdentityPresentation k)
  let z : relationEnv k := a.1 ⊗ₜ[k] MulOpposite.op b.1
  have hx : z • γ x ∈ relationGammaCycleSubmodule k (relationIdentitySubmodule k) := by
    rw [relationGammaIdentitySubmodule_eq_range]
    exact ⟨z • x, map_smul γ z x⟩
  have hz := (Submodule.mem_dualAnnihilator _).mp hf (z • γ x) hx
  let c := relationGammaIdentityCell k α β j.2.2
  let hc := cellOuterAct_mem k (G k) (G k) (-2) a.1 b.1 c
  rw [relationInDegreeFunctional_apply_of_mem k (G k) (G k) (-2) f _ hc]
  change f (((relationGammaLabels k).equiv (-2)).symm ((z • γ x).1)) = 0 at hz
  have hcell := relationGammaIdentityPresentation_basisGen k i α β
  change f (((relationGammaLabels k).equiv (-2)).symm (z • (γ x).1)) = 0 at hz
  rw [show (γ x).1 = (relationGammaLabels k).equiv (-2) c from hcell,
    ← (relationGammaLabels k).equiv_smul, LinearEquiv.symm_apply_apply] at hz
  exact hz

end GorensteinSymmetry.Part23
