module

public import GorensteinSymmetry.Part1.LineStackRowRelations
public import GorensteinSymmetry.Part1.LineTestCoordinates

/-! # Reading the entries of the line-block tests -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000
set_option maxHeartbeats 700000

theorem evalTagLabelProj (Z : ARep k) (v : Vertex) :
    Z.toCRep.evalCommonOp (substTagOp k (tagLabelProj v)) =
      EndOp.ofPosMat (fun i ↦ if v = i then 1 else 0) := by
  rw [substTagOp_tagLabelProj, evalCommonOp_ofPosMat]

theorem evalTagProj_mask (Z : ARep k) (P : ProjTag) :
    Z.toCRep.evalCommonOp (substTagOp k (tagProj P)) =
      EndOp.ofUniformPosMat (diagMask (fun x : PosVec m₀ ↦ decide (∀ p ∈ P.support, x p = positionZero))) := by
  have hm : projZeroSet (k := k) m₀_pos P.support =
      diagMask (fun x : PosVec m₀ ↦ decide (∀ p ∈ P.support, x p = positionZero)) := by
    unfold projZeroSet diagMask
    apply congrArg (Matrix.diagonal : (PosVec m₀ → k) → PosMat k m₀)
    funext x
    simp only [decide_eq_true_eq]
  rw [substTagOp_tagProj, evalCommonOp_ofUniformPosMat, hm]

private theorem slotPos1_mem_active (J : StepInterval) : slotPos1 J.start ∈ J.activePos := by
  have := J.hpos
  simp [StepInterval.activePos, slotPos1]
  omega

private theorem slotPos2_mem_active (J : StepInterval) : slotPos2 J.start ∈ J.activePos := by
  have := J.hpos
  simp [StepInterval.activePos, slotPos2]
  omega

private theorem activePos_mem_slot (J : StepInterval) (p : Fin 26) (hp : p ∈ J.activePos) :
    ∃ a : Fin 12, J.hasSlot a = true ∧ p ∈ (ProjTag.slot a).support := by
  rw [StepInterval.activePos, Finset.mem_filter] at hp
  have hp' := hp.2
  have hb := J.hbound
  let a : Fin 12 := ⟨p.val / 2, by omega⟩
  refine ⟨a, ?_, ?_⟩
  · change decide (J.start.val ≤ p.val / 2 ∧ p.val / 2 < J.start.val + J.len) = true
    exact decide_eq_true (by omega)
  · simp only [ProjTag.support, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, slotPos1, slotPos2, a]
    omega

private theorem lineBlockTest_input_zeroCoord (hΦ : IsStructuralClean k X Y Φ) (I : LineInterval)
    (r : Fin b₀) (i j : Vertex) (x z : PosVec m₀) (hn : longOp k Φ (lineBlockTestSlot I r) i j x z ≠ 0)
    {p : Fin 26} (hp : p ∈ I.1.activePos) : x p = positionZero := by
  obtain ⟨a, ha, hap⟩ := activePos_mem_slot I.1 p hp
  have h := lineBlockTest_inputSupport k I r hΦ a ha
  dsimp only at h
  rw [evalTagProj_mask k X] at h
  have he := congrArg (fun M : HomOp k X.X Y.X ↦ M i j x z) h
  rw [HomOp.rmul_diagMask] at he
  by_contra hx
  have hz : ¬ ∀ q ∈ (ProjTag.slot a).support, x q = positionZero := fun hh ↦ hx (hh p hap)
  simp only [hz, decide_false, Bool.false_eq_true, ite_false, zero_smul] at he
  exact hn he.symm

private theorem lineBlockTest_aux_zeroCoords (hΦ : IsStructuralClean k X Y Φ) (I : LineInterval)
    (r : Fin b₀) (i j : Vertex) (x z : PosVec m₀) (hn : longOp k Φ (lineBlockTestSlot I r) i j x z ≠ 0) :
    x auxPos1 = positionZero ∧ x auxPos2 = positionZero ∧ z auxPos1 = positionZero ∧ z auxPos2 = positionZero := by
  obtain ⟨hl, hr⟩ := lineBlockTest_auxSupport k I r hΦ
  dsimp only at hl hr
  rw [evalTagProj_mask k Y] at hl
  rw [evalTagProj_mask k X] at hr
  have hl' := congrArg (fun M : HomOp k X.X Y.X ↦ M i j x z) hl
  have hr' := congrArg (fun M : HomOp k X.X Y.X ↦ M i j x z) hr
  rw [HomOp.diagMask_lmul] at hl'
  rw [HomOp.rmul_diagMask] at hr'
  have h (w : PosVec m₀)
      (he : (if decide (∀ p ∈ ProjTag.aux.support, w p = positionZero) then (1 : k) else 0) •
        longOp k Φ (lineBlockTestSlot I r) i j x z = longOp k Φ (lineBlockTestSlot I r) i j x z) :
      w auxPos1 = positionZero ∧ w auxPos2 = positionZero := by
    by_contra hc
    have hz : ¬ ∀ p ∈ ProjTag.aux.support, w p = positionZero := by
      intro hf
      exact hc ⟨hf _ (by simp [ProjTag.support]), hf _ (by simp [ProjTag.support])⟩
    simp only [hz, decide_false, Bool.false_eq_true, ite_false, zero_smul] at he
    exact hn he.symm
  exact ⟨(h x hr').1, (h x hr').2, (h z hl').1, (h z hl').2⟩

theorem HomOp.entry_labels (M : HomOp k X.X Y.X) (v w : Vertex)
    (hl : HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagLabelProj w))) M = M)
    (hr : HomOp.rmul M (X.toCRep.evalCommonOp (substTagOp k (tagLabelProj v))) = M)
    (i j : Vertex) (x z : PosVec m₀) (hn : M i j x z ≠ 0) : i = v ∧ j = w := by
  rw [evalTagLabelProj k Y] at hl
  rw [evalTagLabelProj k X] at hr
  constructor
  · by_contra hi
    have h := congrArg (fun M : HomOp k X.X Y.X ↦ M i j x z) hr
    rw [HomOp.rmul_ofPosMat] at h
    simp only [ite_eq_right (Ne.symm hi), Matrix.zero_apply, zero_smul, Finset.sum_const_zero] at h
    exact hn h.symm
  · by_contra hj
    have h := congrArg (fun M : HomOp k X.X Y.X ↦ M i j x z) hl
    rw [HomOp.ofPosMat_lmul] at h
    simp only [ite_eq_right (Ne.symm hj), Matrix.zero_apply, zero_smul, Finset.sum_const_zero] at h
    exact hn h.symm

private theorem lineBlockTest_labels (hΦ : IsStructuralClean k X Y Φ) (I : LineInterval)
    (r : Fin b₀) (i j : Vertex) (x z : PosVec m₀) (hn : longOp k Φ (lineBlockTestSlot I r) i j x z ≠ 0) :
    i = I.1.src ∧ j = I.1.tgt := by
  obtain ⟨hl, hr⟩ := lineBlockTest_labelSupport k I r hΦ
  exact HomOp.entry_labels k _ _ _ hl hr i j x z hn

/-- All nonzero entries of the block test lie in the support of the
substitution array. -/
theorem lineBlockTest_entry_support (hΦ : IsStructuralClean k X Y Φ) (I : LineInterval) (r : Fin b₀)
    (i j : Vertex) (x z : PosVec m₀) (hn : longOp k Φ (lineBlockTestSlot I r) i j x z ≠ 0) :
    i = I.1.src ∧ j = I.1.tgt ∧ lineBlockCond I x z := by
  obtain ⟨hi, hj⟩ := lineBlockTest_labels k hΦ I r i j x z hn
  obtain ⟨hx₁, hx₂, hz₁, hz₂⟩ := lineBlockTest_aux_zeroCoords k hΦ I r i j x z hn
  refine ⟨hi, hj, fun p hp ↦ lineBlockTest_input_zeroCoord k hΦ I r i j x z hn hp,
    hx₁, hx₂, hz₁, hz₂, ?_, ?_⟩
  · intro p hp
    by_cases hp₁ : p = auxPos1
    · rw [hp₁, hz₁, hx₁]
    by_cases hp₂ : p = auxPos2
    · rw [hp₂, hz₂, hx₂]
    by_contra hne
    exact hn (lineBlockTest_offPosition_zero k hΦ I r p ⟨hp, hp₁, hp₂⟩ i j x z (Ne.symm hne))
  · intro p hp hp₁ hp₂
    by_contra hne
    exact hn (lineBlockTestValue_outputZero k hΦ I r z hp hp₁ hp₂ hne i j x)

/-- One map per decoded row determines the entries throughout its block. -/
theorem lineBlockTest_entry_read (hΦ : IsStructuralClean k X Y Φ) (I : LineInterval) (r : Fin b₀)
    (i j : Vertex) (x z : PosVec m₀) (h : lineBlockCond I x z) :
    longOp k Φ (lineBlockTestSlot I r) i j x z =
      longOp k Φ (lineBlockTestSlot I r) i j (posZero m₀_pos)
        (slotOnlyPosVec I.1.start (rowTagOfPos I z)) := by
  obtain ⟨hIn, hXA₁, hXA₂, hZA₁, hZA₂, hOff, hOut⟩ := h
  let S := Finset.univ.filter fun p : Fin 26 ↦ p ∉ I.1.activePos ∧ p ≠ auxPos1 ∧ p ≠ auxPos2
  have hS (p : Fin 26) (hp : p ∈ S) : p ∉ I.1.activePos ∧ p ≠ auxPos1 ∧ p ≠ auxPos2 :=
    (Finset.mem_filter.mp hp).2
  rw [lineBlockTest_offPositions_read k hΦ I r S hS i j x z (fun p hp ↦ (hOff p (hS p hp).1).symm)]
  have hx : (fun p ↦ if p ∈ S then positionZero else x p) = posZero m₀_pos := by
    funext p
    change (if p ∈ S then positionZero else x p) = positionZero
    by_cases ha : p ∈ I.1.activePos
    · rw [ite_eq_right (fun hp ↦ (hS p hp).1 ha)]
      exact hIn p ha
    by_cases h₁ : p = auxPos1
    · subst p
      rw [ite_eq_right (fun hp ↦ (hS auxPos1 hp).2.1 rfl)]
      exact hXA₁
    by_cases h₂ : p = auxPos2
    · subst p
      rw [ite_eq_right (fun hp ↦ (hS auxPos2 hp).2.2 rfl)]
      exact hXA₂
    exact ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, h₁, h₂⟩)
  have hz : (fun p ↦ if p ∈ S then positionZero else z p) = slotOnlyPosVec I.1.start (rowTagOfPos I z) := by
    funext p
    by_cases h₁ : p = slotPos1 I.1.start
    · subst p
      rw [ite_eq_right (fun hp ↦ (hS _ hp).1 (slotPos1_mem_active I.1))]
      simp [slotOnlyPosVec, rowTagOfPos, Function.update_of_ne (slotPos1_ne_slotPos2 _ _)]
    by_cases h₂ : p = slotPos2 I.1.start
    · subst p
      rw [ite_eq_right (fun hp ↦ (hS _ hp).1 (slotPos2_mem_active I.1))]
      simp [slotOnlyPosVec, rowTagOfPos]
    rw [slotOnlyPosVec, Function.update_of_ne h₂, Function.update_of_ne h₁]
    change (if p ∈ S then positionZero else z p) = positionZero
    by_cases ha : p ∈ I.1.activePos
    · rw [ite_eq_right (fun hp ↦ (hS p hp).1 ha)]
      exact hOut p ha h₁ h₂
    by_cases h₁' : p = auxPos1
    · subst p
      rw [ite_eq_right (fun hp ↦ (hS auxPos1 hp).2.1 rfl)]
      exact hZA₁
    by_cases h₂' : p = auxPos2
    · subst p
      rw [ite_eq_right (fun hp ↦ (hS auxPos2 hp).2.2 rfl)]
      exact hZA₂
    exact ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, h₁', h₂'⟩)
  rw [hx, hz]

end GorensteinSymmetry.Part1
