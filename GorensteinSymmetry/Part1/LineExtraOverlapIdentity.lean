module

public import GorensteinSymmetry.Part1.LineScalarEntryActions

/-! # Descent of the overlap of the incoming and outgoing extra equations -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

/-- Putting the step between the two extra units yields the same value
from either of the extra step tests. -/
theorem extraStep_overlap_value (hΦ : IsPreLineClean k X Y Φ)
    (a : Fin 12) (v : InOutsideVertex) (w : OutOutsideVertex) :
    HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagScalar (.extraOut a.succ w))))
      (longOp k Φ (ExtraStepTest.incoming a v).slot) =
    HomOp.rmul (longOp k Φ (ExtraStepTest.outgoing a w).slot)
      (X.toCRep.evalCommonOp (substTagOp k (tagScalar (.extraIn v a.castSucc)))) := by
  have hi := HasVal.extraStepTest k (Φ := Φ) (.incoming a v) [tagScalar (.extraOut a.succ w)] [] (by simp)
  have ho := HasVal.extraStepTest k (Φ := Φ) (.outgoing a w) [] [tagScalar (.extraIn v a.castSucc)] (by simp)
  simp only [ExtraStepTest.tags, List.nil_append, List.append_nil, List.cons_append,
    evalTagList_nil, evalTagList_cons, mul_one, HomOp.rmul_one, HomOp.one_lmul] at hi ho
  exact hi.eq_of_same_poly hΦ ho

/-- The ordinary extra-input/extra-output overlap identity descends from the
common-block test values. -/
theorem readOrdinaryAssignment_extraOverlap (hΦ : IsStructuralClean k X Y Φ)
    (a : Fin 12) (v : InOutsideVertex) (w : OutOutsideVertex) (y : Tag m₀) :
    RelExpr.evalAssign k (readOrdinaryAssignment k (Φ := Φ)) (extraInOutOverlapExpr k a v w y) = 0 := by
  let si := ScalarArrowIdx.extraIn v a.castSucc
  let so := ScalarArrowIdx.extraOut a.succ w
  let p := posZero m₀_pos
  let q := slotOnlyPosVec a y
  have h := extraStep_overlap_value k hΦ.toIsPreLineClean a v w
  have he := congrArg (fun M : HomOp k X.X Y.X ↦ M v.1 w.1 p q) h
  change HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagScalar so)))
        (longOp k Φ (ExtraStepTest.incoming a v).slot) v.1 so.tgt p q =
    HomOp.rmul (longOp k Φ (ExtraStepTest.outgoing a w).slot)
        (X.toCRep.evalCommonOp (substTagOp k (tagScalar si))) si.src w.1 p q at he
  rw [HomOp.scalar_lmul_apply k, HomOp.rmul_scalar_apply k] at he
  unfold extraInOutOverlapExpr
  rw [map_sub, RelExpr.evalAssign_single, RelExpr.evalAssign_single]
  simp only [CPath.single, CRep.evalPath, LinearMap.comp_id, LinearMap.id_comp]
  exact sub_eq_zero.mpr he

end GorensteinSymmetry.Part1
