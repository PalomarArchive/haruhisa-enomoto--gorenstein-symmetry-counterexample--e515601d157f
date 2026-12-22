module

public import GorensteinSymmetry.Part23.BlockElimination
public import GorensteinSymmetry.Part23.FinalAlgebraFF
public import GorensteinSymmetry.Part23.RelationPullbackProof

/-! # Block data for the relation algebra

Block data exist unconditionally: the identity closure, the splitting of the
projective cycles, a projective cover of the closure, and the abstract block
elimination. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

/-- Block data whose closure contains the identity submodule. -/
theorem exists_relationBlockData : ∃ D : RelationBlockData k, relationIdentitySubmodule k ≤ D.J := by
  obtain ⟨J, hJle, hJ, _⟩ := relationIdentityClosure k (relationIdentityInclusion k)
  obtain ⟨U, ⟨e⟩⟩ := relationProjectiveDiscrepancy_decompose k
  obtain ⟨q, hq⟩ := relationProjectiveCycleMap_split k
  let : Module.Finite (relationEnv k) J := .of_fg (isNoetherian_def.mp (relationCycles_noetherian k) J)
  let : AddCommGroup J := @Submodule.addCommGroup (relationEnv k) (relationProjectiveCycles k) _ _ _ J
  let : Module (relationEnv k) J := @Submodule.module (relationEnv k) (relationProjectiveCycles k) _ _ _ J
  obtain ⟨S, p, hp⟩ := ProjBimod.exists_surjective (relationVertexIdempotents k) (↥J)
  exact ⟨⟨J, hJ, U, S, e, q, hq, p, hp, constructBlockElimination _⟩, hJle⟩

theorem relationBlockData_nonempty : Nonempty (RelationBlockData k) :=
  ⟨(exists_relationBlockData k).choose⟩

end GorensteinSymmetry.Part23
