module

public import GorensteinSymmetry.Part23.GammaSubmodules
public import GorensteinSymmetry.Part23.RelationGammaDifferential
public import GorensteinSymmetry.Part23.IdentityClosure

/-! # Substituted submodules of the relation cycles -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

/-- Apply ordinary projective substitution to a map into the relation
cycles and take its values in the substituted cycles. -/
@[expose] def relationGammaCycleLift {S : ProjSpec}
    (f : ProjBimod (relationVertexIdempotents k) S →ₗ[relationEnv k] relationProjectiveCycles k) :
    ProjBimod (relationVertexIdempotents k) (S.gamma m₀) →ₗ[relationEnv k] relationProjectiveGammaCycles k := by
  let F := relationOrdinarySubst k
  let C := (relationProjectiveCycles k).subtype
  let e₁ := relationGammaProjReindex k (-1)
  let e₂ := relationGammaProjReindex k (-2)
  let g := F.gammaMap (C.comp f)
  refine (e₂.symm.toLinearMap.comp g).codRestrict _ (fun x ↦ ?_)
  change relationProjectiveGammaRelationD k (e₂.symm (g x)) = 0
  apply e₁.injective
  have hd := LinearMap.congr_fun (relationGammaProjectiveRelationD_eq_gamma k) (g x)
  change F.gammaMap (relationProjectiveRelationD k) (g x) = e₁ (relationProjectiveGammaRelationD k (e₂.symm (g x))) at hd
  have hzero : (relationProjectiveRelationD k).comp (C.comp f) = 0 :=
    LinearMap.ext fun a ↦ LinearMap.mem_ker.mp (f a).2
  refine hd.symm.trans (Eq.trans ?_ (map_zero e₁).symm)
  change ((F.gammaMap (relationProjectiveRelationD k)).comp (F.gammaMap (C.comp f))) x = 0
  rw [← F.gammaMap_comp, hzero, F.gammaMap_zero, LinearMap.zero_apply]

/-- The substituted lift is natural in the source projective. -/
theorem relationGammaCycleLift_comp {S T : ProjSpec}
    (f : ProjBimod (relationVertexIdempotents k) T →ₗ[relationEnv k] relationProjectiveCycles k)
    (g : ProjBimod (relationVertexIdempotents k) S →ₗ[relationEnv k] ProjBimod (relationVertexIdempotents k) T) :
    relationGammaCycleLift k (f.comp g) = (relationGammaCycleLift k f).comp ((relationOrdinarySubst k).gammaMap g) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let C := (relationProjectiveCycles k).subtype
  let F := relationOrdinarySubst k
  let e := relationGammaProjReindex k (-2)
  change e.symm (F.gammaMap (C.comp (f.comp g)) x) = e.symm (F.gammaMap (C.comp f) (F.gammaMap g x))
  apply congrArg e.symm
  rw [← LinearMap.comp_assoc, F.gammaMap_comp, LinearMap.comp_apply]

/-- The image of a submodule of ordinary relation cycles in the substituted
cycles, computed by projective presentations. -/
def relationGammaCycleSubmodule (J : Submodule (relationEnv k) (relationProjectiveCycles k)) :
    Submodule (relationEnv k) (relationProjectiveGammaCycles k) :=
  ⨆ (S : ProjSpec) (f : ProjBimod (relationVertexIdempotents k) S →ₗ[relationEnv k] J),
    LinearMap.range (relationGammaCycleLift k (J.subtype.comp f))

/-- The substituted image contains the image of every projective map into the submodule. -/
theorem relationGammaCycleLift_mem {J : Submodule (relationEnv k) (relationProjectiveCycles k)}
    {S : ProjSpec} (f : ProjBimod (relationVertexIdempotents k) S →ₗ[relationEnv k] J)
    (x : ProjBimod (relationVertexIdempotents k) (S.gamma m₀)) :
    relationGammaCycleLift k (J.subtype.comp f) x ∈ relationGammaCycleSubmodule k J := by
  unfold relationGammaCycleSubmodule
  exact Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem f
    (LinearMap.mem_range_self (relationGammaCycleLift k (J.subtype.comp f)) x))

/-- These substituted submodules form an order-preserving family. -/
@[expose] def relationGammaCycleSubmoduleOrderHom : Submodule (relationEnv k) (relationProjectiveCycles k) →o
    Submodule (relationEnv k) (relationProjectiveGammaCycles k) where
  toFun := relationGammaCycleSubmodule k
  monotone' := by
    intro J L h
    unfold relationGammaCycleSubmodule
    refine iSup_le fun S ↦ iSup_le fun f ↦ ?_
    have e : L.subtype.comp ((Submodule.inclusion h).comp f) = J.subtype.comp f := rfl
    rw [← e]
    exact le_iSup_of_le S
      (le_iSup (fun g : ProjBimod (relationVertexIdempotents k) S →ₗ[relationEnv k] L ↦
        LinearMap.range (relationGammaCycleLift k (L.subtype.comp g))) _)

/-- Any finite projective presentation computes the substituted image of a
relation-cycle submodule. -/
theorem relationGammaCycleSubmodule_eq_range {J : Submodule (relationEnv k) (relationProjectiveCycles k)}
    {S : ProjSpec} (p : ProjBimod (relationVertexIdempotents k) S →ₗ[relationEnv k] J)
    (hp : Function.Surjective p) :
    relationGammaCycleSubmodule k J = LinearMap.range (relationGammaCycleLift k (J.subtype.comp p)) := by
  unfold relationGammaCycleSubmodule
  refine le_antisymm (iSup_le fun T ↦ iSup_le fun f ↦ ?_) (le_iSup_of_le S
    (le_iSup (fun g : ProjBimod (relationVertexIdempotents k) S →ₗ[relationEnv k] J ↦
      LinearMap.range (relationGammaCycleLift k (J.subtype.comp g))) p))
  obtain ⟨g, hg⟩ := ProjBimod.lift_surj p hp f
  rw [← hg, ← LinearMap.comp_assoc, relationGammaCycleLift_comp]
  exact LinearMap.range_comp_le_range _ _

end GorensteinSymmetry.Part23
