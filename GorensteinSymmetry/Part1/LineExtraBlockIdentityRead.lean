module

public import GorensteinSymmetry.Part1.LineExtraBlockEntries

/-! # Descent of the incoming and outgoing extra line identities -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000
set_option maxHeartbeats 700000

/-- A line relation after an incoming extra unit is read by splitting at its
first step and using the original coefficients of the relation. -/
theorem readOrdinaryAssignment_lineOnExtraIn (hΦ : IsStructuralClean k X Y Φ)
    (r : LineRelIdx) (v : InOutsideVertex) :
    RelExpr.evalAssign k (readOrdinaryAssignment k (Φ := Φ)) (lineOnExtraInExpr k r v) = 0 := by
  let I := r.block
  let a := r.interval.start
  let s := ScalarArrowIdx.extraIn v a.castSucc
  let Q := tagBlockQ I r.blockCoord.1
  let B := splitLater I.asMulti I.firstCut
  let t := ExtraStepTest.incoming a v
  let x := posZero m₀_pos
  let z := slotOnlyPosVec a r.blockCoord.2
  let M := HomOp.lmul (evalTagList k Y.toCRep [tagStep B]) (longOp k Φ t.slot)
  have hc := r.blockReadCond
  have h := lineBlock_extraIncoming_value k hΦ I r.blockCoord.1 v
  have h₁ : evalTagList k Y.toCRep [Q, tagStep B] =
      evalTagList k Y.toCRep [Q] * evalTagList k Y.toCRep [tagStep B] :=
    evalTagList_append k Y.toCRep [Q] [tagStep B]
  change HomOp.rmul (longOp k Φ (lineBlockTestSlot I r.blockCoord.1))
      (X.toCRep.evalCommonOp (substTagOp k (tagScalar s))) =
    HomOp.lmul (evalTagList k Y.toCRep [Q, tagStep B]) (longOp k Φ t.slot) at h
  rw [h₁, HomOp.lmul_assoc] at h
  have he := congrArg (fun N : HomOp k X.X Y.X ↦ N s.src r.interval.tgt x z) h
  change HomOp.rmul (longOp k Φ (lineBlockTestSlot I r.blockCoord.1))
      (X.toCRep.evalCommonOp (substTagOp k (tagScalar s))) s.src r.interval.tgt x z =
    HomOp.lmul (evalTagList k Y.toCRep [Q]) M v.1 r.interval.tgt x z at he
  have hs (y : PosVec m₀) (hn : M v.1 r.interval.tgt x y ≠ 0) : r.interval.Supports x y := by
    have hh := extraIncoming_splitEntry k hΦ I v x y
    change M v.1 r.interval.tgt x y = _ at hh
    by_contra hno
    rw [ite_eq_right hno] at hh
    exact hn hh
  rw [HomOp.rmul_scalar_apply k] at he
  have he' := (HomOp.blockQ_wordSum k M r v.1 r.interval.tgt x z hc.1 hc.2 hs)
  rw [he'] at he
  have hentries (w : Fin r.interval.len → Tag m₀) :
      M v.1 r.interval.tgt x (wordToPos r.interval x w) =
        (Y.toCRep.evalPath (wordPathTail r.interval w)).comp
          (readExtraStepRelation k (Φ := Φ) t (w ⟨0, r.interval.hpos⟩)) := by
    have hsupport : r.interval.Supports x (wordToPos r.interval x w) :=
      ⟨fun _ _ ↦ rfl, fun p hp ↦ wordToPos_apply_off r.interval x w hp⟩
    have hh := extraIncoming_splitEntry k hΦ I v x (wordToPos r.interval x w)
    change M v.1 r.interval.tgt x (wordToPos r.interval x w) = _ at hh
    rw [ite_eq_left hsupport, posToWord_wordToPos] at hh
    exact hh
  simp_rw [hentries] at he
  change (longOp k Φ (lineBlockTestSlot r.block r.blockCoord.1) r.interval.src r.interval.tgt
        (posZero m₀_pos) (slotOnlyPosVec r.interval.start r.blockCoord.2)).comp _ = _ at he
  rw [← readLineRelation_blockEntry k (Φ := Φ) r] at he
  unfold lineOnExtraInExpr
  rw [map_sub, map_sum, RelExpr.evalAssign_single]
  simp only [map_smul, RelExpr.evalAssign_single, CPath.single, CRep.evalPath, LinearMap.comp_id]
  apply sub_eq_zero.mpr
  cases r <;>
    simpa only [LineRelIdx.toARel, LineRelIdx.interval, CRep.evalPath, LinearMap.comp_id,
      LinearMap.id_comp, readOrdinaryAssignment] using! he

private theorem eval_castUnit_comp (Z : ARep k) {A : Type u} [AddCommGroup A] [Module k A]
    {i j l : Vertex} (h : i = j) (hlt : i.level < l.level) (e : KUnit m₀ i l)
    (f : (r : Vertex) → A →ₗ[k] Z.X r) :
    (Z.toCRep.arrowMap (.kUnit hlt e)).comp (f i) =
      (Z.toCRep.arrowMap (.kUnit (h ▸ hlt) (h ▸ e))).comp (f j) := by
  cases h
  rfl

/-- A line relation before an outgoing extra unit is read by splitting at
its last step and using the original coefficients of the relation. -/
theorem readOrdinaryAssignment_lineOnExtraOut (hΦ : IsStructuralClean k X Y Φ)
    (r : LineRelIdx) (w : OutOutsideVertex) :
    RelExpr.evalAssign k (readOrdinaryAssignment k (Φ := Φ)) (lineOnExtraOutExpr k r w) = 0 := by
  let I := r.block
  let s := ScalarArrowIdx.extraOut I.lastStep.succ w
  let Q := tagBlockQ I r.blockCoord.1
  let A := splitEarlier I.asMulti I.lastCut
  let t := ExtraStepTest.outgoing I.lastStep w
  let x := posZero m₀_pos
  let z := slotOnlyPosVec r.interval.start r.blockCoord.2
  let M := HomOp.rmul (longOp k Φ t.slot) (evalTagList k X.toCRep [tagStep A])
  have hc := r.blockReadCond
  have h := lineBlock_extraOutgoing_value k hΦ I r.blockCoord.1 w
  have he := congrArg (fun N : HomOp k X.X Y.X ↦ N r.interval.src s.tgt x z) h
  change HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagScalar s)))
      (longOp k Φ (lineBlockTestSlot I r.blockCoord.1)) r.interval.src s.tgt x z =
    HomOp.lmul (evalTagList k Y.toCRep [Q]) M r.interval.src w.1 x z at he
  have hs (y : PosVec m₀) (hn : M r.interval.src w.1 x y ≠ 0) : r.interval.Supports x y := by
    have hh := extraOutgoing_splitEntry k hΦ I w x y
    change M r.interval.src w.1 x y = _ at hh
    by_contra hno
    rw [ite_eq_right hno] at hh
    exact hn hh
  rw [HomOp.scalar_lmul_apply k] at he
  have he' := HomOp.blockQ_wordSum k M r r.interval.src w.1 x z hc.1 hc.2 hs
  rw [he'] at he
  have hentries (word : Fin r.interval.len → Tag m₀) :
      M r.interval.src w.1 x (wordToPos r.interval x word) =
        (readExtraStepRelation k (Φ := Φ) t (word ⟨r.interval.len - 1, by have := r.interval.hpos; omega⟩)).comp
          (X.toCRep.evalPath (wordPathInit r.interval word)) := by
    have hsupport : r.interval.Supports x (wordToPos r.interval x word) :=
      ⟨fun _ _ ↦ rfl, fun p hp ↦ wordToPos_apply_off r.interval x word hp⟩
    have hh := extraOutgoing_splitEntry k hΦ I w x (wordToPos r.interval x word)
    change M r.interval.src w.1 x (wordToPos r.interval x word) = _ at hh
    rw [ite_eq_left hsupport, posToWord_wordToPos] at hh
    exact hh
  simp_rw [hentries] at he
  let ht : s.src = r.interval.tgt := I.lastStep_tgt
  have hcast := eval_castUnit_comp k Y ht s.level_lt (s.toKUnit m₀)
    (fun j ↦ longOp k Φ (lineBlockTestSlot I r.blockCoord.1) r.interval.src j x z)
  have he := hcast.symm.trans he
  change (Y.toCRep.arrowMap (.kUnit (ht ▸ s.level_lt) (ht ▸ s.toKUnit m₀))).comp
      (longOp k Φ (lineBlockTestSlot r.block r.blockCoord.1) r.interval.src r.interval.tgt
        (posZero m₀_pos) (slotOnlyPosVec r.interval.start r.blockCoord.2)) = _ at he
  rw [← readLineRelation_blockEntry k (Φ := Φ) r] at he
  unfold lineOnExtraOutExpr
  rw [map_sub, map_sum, RelExpr.evalAssign_single]
  simp only [map_smul, RelExpr.evalAssign_single, CPath.single, CRep.evalPath, LinearMap.comp_id, LinearMap.id_comp]
  apply sub_eq_zero.mpr
  cases r <;>
    simpa only [LineRelIdx.toARel, LineRelIdx.interval, CRep.evalPath, LinearMap.comp_id,
      LinearMap.id_comp, readOrdinaryAssignment] using! he

end GorensteinSymmetry.Part1
