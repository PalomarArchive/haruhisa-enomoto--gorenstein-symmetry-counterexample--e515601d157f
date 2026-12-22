module

public import GorensteinSymmetry.Part1.LineInternalRead
public import GorensteinSymmetry.Part1.LineKTripleValues
public import GorensteinSymmetry.Part1.LineShortRowRead
public import GorensteinSymmetry.Part1.LineExtraOverlapIdentity

/-! # The recovered ordinary assignment respects every Part 1 identity -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

/-- After structural normalization the recovered ordinary assignment
satisfies all Part 1 identities. -/
theorem readOrdinaryAssignment_respects (hΦ : IsStructuralClean k X Y Φ) :
    RespectsPart1Identities k (readOrdinaryAssignment k (Φ := Φ)) := by
  intro ι
  cases ι with
  | kAssoc u v w z huv hvw hwz e₃ e₂ e₁ =>
    exact readOrdinaryAssignment_kAssoc k hΦ u v w z huv hvw hwz e₃ e₂ e₁
  | lineInternal a b i =>
    exact readOrdinaryAssignment_lineInternal k hΦ a b _ (lineIdentityBasis k a b i).2
  | inExtraPrecomp a e y => exact readOrdinaryAssignment_inExtraPrecomp k hΦ a e y
  | inConstPrecomp a i α h κ e => exact readOrdinaryAssignment_inConstPrecomp k hΦ a i α h κ e
  | outExtraPostcomp a e y => exact readOrdinaryAssignment_outExtraPostcomp k hΦ a e y
  | extraInOutOverlap a v w y => exact readOrdinaryAssignment_extraOverlap k hΦ a v w y
  | constExtraOutOverlap a base h w κ => exact readOrdinaryAssignment_constExtraOutOverlap k hΦ a base h w κ
  | lineOnExtraIn r v => exact readOrdinaryAssignment_lineOnExtraIn k hΦ r v
  | lineOnExtraOut r w => exact readOrdinaryAssignment_lineOnExtraOut k hΦ r w
  | shortConstOnInCommon I s base h => exact readOrdinaryAssignment_shortConstOnInCommon k hΦ I s base h

end GorensteinSymmetry.Part1
