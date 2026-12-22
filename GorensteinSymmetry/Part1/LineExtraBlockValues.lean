module

public import GorensteinSymmetry.Part1.LineConstantIncomingRead

/-! # Splitting line-block test values at their first or last step -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

/-- Any line block admits a cut just after its first slot. -/
abbrev LineInterval.asMulti (I : LineInterval) : MultiInterval :=
  ⟨I.1, by rcases I.2 with h | h <;> omega⟩

@[expose] def LineInterval.firstCut (I : LineInterval) : Fin (I.asMulti.1.len - 1) :=
  ⟨0, by have h := I.asMulti.2; omega⟩

@[expose] def LineInterval.lastCut (I : LineInterval) : Fin (I.asMulti.1.len - 1) :=
  ⟨I.1.len - 2, by have h := I.asMulti.2; change I.1.len - 2 < I.1.len - 1; change 2 ≤ I.1.len at h; omega⟩

@[expose] def LineInterval.lastStep (I : LineInterval) : Fin 12 :=
  ⟨I.1.start.val + I.1.len - 1, by have := I.1.hbound; have := I.1.hpos; omega⟩

theorem LineInterval.firstCut_earlier (I : LineInterval) :
    splitEarlier I.asMulti I.firstCut = .singleton I.1.start := by
  apply StepInterval.eq_of_start_len <;> rfl

theorem LineInterval.lastCut_later (I : LineInterval) :
    splitLater I.asMulti I.lastCut = .singleton I.lastStep := by
  have h := I.asMulti.2
  apply StepInterval.eq_of_start_len
  · apply Fin.ext
    change I.1.start.val + (I.1.len - 2) + 1 = I.1.start.val + I.1.len - 1
    omega
  · change I.1.len - (I.1.len - 2 + 1) = 1
    omega

/-- Acting on an incoming extra arrow can be evaluated by splitting off the
first step, applying the incoming test, and doing the rest of the block. -/
theorem lineBlock_extraIncoming_value (hΦ : IsStructuralClean k X Y Φ)
    (I : LineInterval) (r : Fin b₀) (v : InOutsideVertex) :
    HomOp.rmul (longOp k Φ (lineBlockTestSlot I r))
        (X.toCRep.evalCommonOp (substTagOp k (tagScalar (.extraIn v I.1.start.castSucc)))) =
      HomOp.lmul (evalTagList k Y.toCRep [tagBlockQ I r, tagStep (splitLater I.asMulti I.firstCut)])
        (longOp k Φ (ExtraStepTest.incoming I.1.start v).slot) := by
  let s := tagScalar (.extraIn v I.1.start.castSucc)
  let Q := tagBlockQ I r
  let B := tagStep (splitLater I.asMulti I.firstCut)
  have h₁ := HasVal.lineBlockTest k (Φ := Φ) I r [] [s] (by simp)
  have h₂ := HasVal.stepSplitZero k hΦ I.asMulti I.firstCut [Q] [s] (by simp)
  have h₃ := HasVal.extraStepTest k (Φ := Φ) (.incoming I.1.start v) [Q, B] [] (by simp)
  rw [LineInterval.firstCut_earlier] at h₂
  simp only [LineInterval.asMulti, ExtraStepTest.tags, List.nil_append, List.append_nil, List.cons_append,
    evalTagList_cons, evalTagList_nil, mul_one, HomOp.one_lmul, HomOp.rmul_one, Q, B, s] at h₁ h₂ h₃ ⊢
  exact h₁.eq_of_sub_zero hΦ.toIsPreLineClean h₃ h₂

/-- Acting by an outgoing extra arrow can be evaluated by splitting off the
last step and commuting the arrow past the block extractor. -/
theorem lineBlock_extraOutgoing_value (hΦ : IsStructuralClean k X Y Φ)
    (I : LineInterval) (r : Fin b₀) (w : OutOutsideVertex) :
    HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagScalar (.extraOut I.lastStep.succ w))))
        (longOp k Φ (lineBlockTestSlot I r)) =
      HomOp.lmul (evalTagList k Y.toCRep [tagBlockQ I r])
        (HomOp.rmul (longOp k Φ (ExtraStepTest.outgoing I.lastStep w).slot)
          (evalTagList k X.toCRep [tagStep (splitEarlier I.asMulti I.lastCut)])) := by
  let u := ScalarArrowIdx.extraOut I.lastStep.succ w
  let s := tagScalar u
  let Q := tagBlockQ I r
  let B := tagStep (splitEarlier I.asMulti I.lastCut)
  have h₁ := HasVal.lineBlockTest k (Φ := Φ) I r [s] [] (by simp)
  have h₂ := CommutesWithZeroValue.of_value_zero k (Φ := Φ) s Q
    (blockCommSlot (.inl u) I r .blockQ) (blockCommPoly k (.inl u) I r .blockQ trivial)
    (hΦ.long_zero k _) [] [tagStep I.1] (by simp)
  have h₃ := HasVal.stepSplitZero k hΦ I.asMulti I.lastCut [Q, s] [] (by simp)
  have h₄ := HasVal.extraStepTest k (Φ := Φ) (.outgoing I.lastStep w) [Q] [B] (by simp)
  rw [LineInterval.lastCut_later] at h₃
  simp only [LineInterval.asMulti, ExtraStepTest.tags, List.nil_append, List.append_nil, List.cons_append,
    evalTagList_cons, evalTagList_nil, mul_one, HomOp.rmul_one, Q, B, s] at h₁ h₂ h₃ h₄ ⊢
  have h := h₂.trans h₃
  rw [add_zero] at h
  exact h₁.eq_of_sub_zero hΦ.toIsPreLineClean h₄ h

end GorensteinSymmetry.Part1
