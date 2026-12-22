module

public import GorensteinSymmetry.Part1.OrdinaryAssignmentIdentities
public import GorensteinSymmetry.Part23.RelationClosureFromPullback

/-! # The relation assignment pullback and the block-elimination input -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

/-- Every substituted relation assignment satisfying the Part 1 identities
descends, modulo arrow variations, to an ordinary assignment satisfying them. -/
theorem relationAssignmentPullback : RelationAssignmentPullback k := by
  unfold RelationAssignmentPullback
  intro f hf
  let Φ : ARelAssign k (F_obj k (relationRegularRep k)).toCRep (F_obj k (relationDualRep k)).toCRep := f
  obtain ⟨η, h⟩ := exists_structuralClean_variation k (Φ := Φ) hf
  let Ψ : ARelAssign k (F_obj k (relationRegularRep k)).toCRep (F_obj k (relationDualRep k)).toCRep :=
    Φ - varToRelAssign k η
  have he : Φ = (show ARelAssign k (F_obj k (relationRegularRep k)).toCRep (F_obj k (relationDualRep k)).toCRep from
      substRelPullback k (relationRegularRep k).toCRep (relationDualRep k).toCRep
        (readOrdinaryAssignment k (Φ := Ψ))) + varToRelAssign k η :=
    eq_add_of_sub_eq (structuralClean_eq_subst_read k h)
  exact ⟨readOrdinaryAssignment k (Φ := Ψ), readOrdinaryAssignment_respects k h, η, he⟩

theorem relationIdentityInclusion : RelationIdentityInclusion k :=
  relationIdentityInclusion_of_pullback k (relationAssignmentPullback k)

theorem blockElimInput_nonempty : Nonempty (BlockElimInput k) :=
  relationBlockElimInput_nonempty k (relationIdentityInclusion k)

end GorensteinSymmetry.Part23
