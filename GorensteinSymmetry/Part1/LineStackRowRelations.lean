module

public import GorensteinSymmetry.Part1.LineStackTestValues

/-! # Row dependencies of the stacked line-block values -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

/-- Applying the minor inverse to the stack gives a common input for all
its block extractors. -/
def stackInputValue (J : MultiInterval) : HomOp k X.X Y.X :=
  ∑ w : StackSub J × Fin b₀, HomOp.lmul (evalTagList k Y.toCRep [tagMinor J w.1 w.2 .M])
    (stackTestValue k (Φ := Φ) w.1 w.2)

theorem evalBlockQ (Z : ARep k) (I : LineInterval) (r : Fin b₀) :
    evalTagList k Z.toCRep [tagBlockQ I r] = EndOp.ofUniformPosMat (blockQMat k I r) := by
  rw [evalTagList_cons, evalTagList_nil, mul_one, substTagOp_of_isConst k (isConstTag_tagBlockQ I r)]
  simp only [tagBlockQ, constPosMat_tagBlock, blockKindMat]
  exact evalCommonOp_ofUniformPosMat Z.toCRep _

/-- Each block value in the stack is its ordinary matrix applied to one
common input map. -/
theorem stackTestValue_apply (hΦ : IsStructuralClean k X Y Φ) {J : MultiInterval}
    (I : StackSub J) (r : Fin b₀) (i j : Vertex) (x z : PosVec m₀) :
    stackTestValue k (Φ := Φ) I r i j x z =
      ∑ y : PosVec m₀, blockQMat k I.1 r z y • stackInputValue k (Φ := Φ) J i j x y := by
  have h := stackTestValue_minor k hΦ I r
  have he (w : StackSub J × Fin b₀) :
      evalTagList k Y.toCRep [tagBlockQ I.1 r, tagMinor J w.1 w.2 .M] =
        evalTagList k Y.toCRep [tagBlockQ I.1 r] * evalTagList k Y.toCRep [tagMinor J w.1 w.2 .M] :=
    evalTagList_append k Y.toCRep [_] [_]
  simp_rw [he, HomOp.lmul_assoc] at h
  rw [← HomOp.lmul_sum, evalBlockQ k Y] at h
  rw [h]
  change HomOp.lmul (EndOp.ofUniformPosMat (blockQMat k I.1 r)) (stackInputValue k (Φ := Φ) J) i j x z = _
  unfold EndOp.ofUniformPosMat
  rw [HomOp.ofPosMat_lmul]

/-- Every row dependency of the block stack also annihilates the stack of
relation values, in each input coordinate and pair of labels. -/
theorem stackTestValue_rowRelation (hΦ : IsStructuralClean k X Y Φ) (J : MultiInterval)
    (c : (StackSub J × Fin b₀) × PosVec m₀ → k)
    (hc : ∀ y : PosVec m₀, ∑ p : (StackSub J × Fin b₀) × PosVec m₀,
      c p * blockQMat k p.1.1.1 p.1.2 p.2 y = 0)
    (i j : Vertex) (x : PosVec m₀) :
    ∑ p : (StackSub J × Fin b₀) × PosVec m₀,
      c p • stackTestValue k (Φ := Φ) p.1.1 p.1.2 i j x p.2 = 0 := by
  simp_rw [stackTestValue_apply k hΦ, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro y _
  rw [← Finset.sum_smul, hc, zero_smul]

private def sameStack (I : LineInterval) : MultiInterval :=
  ⟨I.1, by rcases I.2 with h | h <;> omega⟩

private def sameStackBlock (I : LineInterval) : StackSub (sameStack I) :=
  ⟨I, by
    change I.1.isSubinterval I.1 = true
    simp [StepInterval.isSubinterval]⟩

private theorem stackTestValue_same (I : LineInterval) (r : Fin b₀) :
    stackTestValue k (Φ := Φ) (sameStackBlock I) r = longOp k Φ (lineBlockTestSlot I r) := by
  have h₁ : (sameStackBlock I).before = none := (sameStackBlock I).before_eq_none rfl
  have h₂ : (sameStackBlock I).after = none := (sameStackBlock I).after_eq_none rfl
  rw [stackTestValue, h₁, h₂]
  simp only [StackSub.factorWord, Option.toList_none, List.map_nil, evalTagList_nil,
    HomOp.one_lmul, HomOp.rmul_one]
  rfl

/-- A zero row of the block matrix gives zero on the block test value. -/
theorem lineBlockTestValue_rowZero (hΦ : IsStructuralClean k X Y Φ) (I : LineInterval)
    (r : Fin b₀) (z : PosVec m₀) (hz : ∀ y, blockQMat k I r z y = 0)
    (i j : Vertex) (x : PosVec m₀) :
    longOp k Φ (lineBlockTestSlot I r) i j x z = 0 := by
  rw [← stackTestValue_same k I r, stackTestValue_apply k hΦ]
  change ∑ y : PosVec m₀, blockQMat k I r z y • stackInputValue k (Φ := Φ) (sameStack I) i j x y = 0
  simp only [hz, zero_smul, Finset.sum_const_zero]

/-- Output slots beyond the first slot of a block contribute no rows. -/
theorem lineBlockTestValue_outputZero (hΦ : IsStructuralClean k X Y Φ) (I : LineInterval) (r : Fin b₀)
    (z : PosVec m₀) {p : Fin 26} (hp : p ∈ I.1.activePos)
    (hp₁ : p ≠ slotPos1 I.1.start) (hp₂ : p ≠ slotPos2 I.1.start) (hz : z p ≠ positionZero)
    (i j : Vertex) (x : PosVec m₀) :
    longOp k Φ (lineBlockTestSlot I r) i j x z = 0 := by
  apply lineBlockTestValue_rowZero k hΦ
  intro y
  have h : ¬ ∀ p ∈ I.1.activePos, p ≠ slotPos1 I.1.start → p ≠ slotPos2 I.1.start → z p = positionZero :=
    fun h ↦ hz (h p hp hp₁ hp₂)
  simp only [blockQMat, Matrix.sub_apply, ulzrMat_apply, h, false_and, and_false, ite_false, sub_zero]

/-- A tag outside the row decoder for its block gives zero test value. -/
theorem lineBlockTestValue_unusedRow (hΦ : IsStructuralClean k X Y Φ) (I : LineInterval) (r : Fin b₀)
    (z : PosVec m₀)
    (hs : I.1.len = 2 → decodeShortRow r (rowTagOfPos I z) = none)
    (hl : I.1.len = 6 → decodeLongRow r (rowTagOfPos I z) = none)
    (i j : Vertex) (x : PosVec m₀) :
    longOp k Φ (lineBlockTestSlot I r) i j x z = 0 := by
  apply lineBlockTestValue_rowZero k hΦ
  intro y
  let w := Function.update (Function.update y auxPos1 (z (slotPos1 I.1.start))) auxPos2 (z (slotPos2 I.1.start))
  have hw : posToAuxTag w = rowTagOfPos I z := by
    simp [w, posToAuxTag, rowTagOfPos, Function.update_of_ne auxPos1_ne_auxPos2]
  have hm (s : Bool) : lineMask I r s w = false := by
    unfold lineMask
    split
    · rename_i h
      unfold shortMask
      rw [hw, hs h]
    · rename_i h
      unfold longMask
      rw [hw, hl (I.2.resolve_left h)]
  dsimp only [w] at hm
  simp only [blockQMat, Matrix.sub_apply, ulzrMat_apply, hm true, hm false, Bool.false_eq_true,
    and_false, ite_false, sub_zero]

end GorensteinSymmetry.Part1
