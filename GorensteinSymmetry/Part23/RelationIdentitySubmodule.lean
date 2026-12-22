module

public import GorensteinSymmetry.Part23.RelationGammaClosure
public import GorensteinSymmetry.Part23.RelationIdentityCycles

/-! # The finite projective presentation of the initial identities -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1
open scoped BigOperators

universe u

variable (k : Type u) [Field k]

/-- One elementary projective with the endpoints of each generating identity. -/
@[expose, reducible] def relationIdentitySpec : ProjSpec where
  Idx := Part1IdentityIdx k
  decEqIdx := Classical.decEq _
  src i := (part1IdentityExpr k i).1
  tgt i := (part1IdentityExpr k i).2.1

/-- The cycle given by an identity at its endpoint idempotents. -/
@[expose] def relationIdentityCycle (i : Part1IdentityIdx k) : relationProjectiveCycles k :=
  relationExprProjectiveCycle k (part1IdentityExpr k i).2.2 (part1IdentityExpr_evalPoly_eq_zero k i)

/-- The elementary projective presentation on the generating identities. -/
def relationIdentityPresentation :
    ProjBimod (relationVertexIdempotents k) (relationIdentitySpec k) →ₗ[relationEnv k]
      relationProjectiveCycles k where
  toFun x := ∑ i, (x i).1 • relationIdentityCycle k i
  map_add' x y := by
    simp only [Pi.add_apply, Submodule.coe_add, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, SetLike.val_smul, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_smul r (x i).1 (relationIdentityCycle k i)

theorem relationIdentityPresentation_basisGen (i : Part1IdentityIdx k) :
    relationIdentityPresentation k (ProjBimod.basisGen (relationIdentitySpec k) i) =
      relationIdentityCycle k i := by
  classical
  change (∑ j : (relationIdentitySpec k).Idx,
    (ProjBimod.basisGen (E := relationVertexIdempotents k) (relationIdentitySpec k) i j).1 •
      relationIdentityCycle k j) = relationIdentityCycle k i
  rw [Finset.sum_eq_single i]
  · simp only [ProjBimod.basisGen, ↓reduceDIte, VertexIdempotents.elemProjGen]
    rw [relationIdentityCycle]
    exact relationExprProjectiveCycle_support k (part1IdentityExpr k i).2.2
      (part1IdentityExpr_evalPoly_eq_zero k i)
  · intro j _ hji
    simp only [ProjBimod.basisGen, hji, ↓reduceDIte, Submodule.coe_zero]
    exact zero_smul (relationEnv k) (relationIdentityCycle k j)
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

/-- The initial ordinary submodule of relation cycles. -/
@[expose] def relationIdentitySubmodule : Submodule (relationEnv k) (relationProjectiveCycles k) :=
  LinearMap.range (relationIdentityPresentation k)

/-- The image of the initial submodule under ordinary projective substitution. -/
theorem relationGammaIdentitySubmodule_eq_range :
    relationGammaCycleSubmodule k (relationIdentitySubmodule k) =
      LinearMap.range (relationGammaCycleLift k (relationIdentityPresentation k)) := by
  let p := (relationIdentityPresentation k).rangeRestrict
  have hp : Function.Surjective p := by
    rintro ⟨x, y, hy⟩
    exact ⟨y, Subtype.ext hy⟩
  exact relationGammaCycleSubmodule_eq_range k p hp

end GorensteinSymmetry.Part23
