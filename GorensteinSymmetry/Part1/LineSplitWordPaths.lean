module

public import GorensteinSymmetry.Part1.LineSplitEntryActions

/-! # Ordinary path segments at the endpoints of a line block -/

public noncomputable section

namespace GorensteinSymmetry.Part1

set_option maxRecDepth 12000

theorem splitEarlier_posToWord (J : MultiInterval) (c : Fin (J.1.len - 1)) (z : PosVec m₀) :
    posToWord (splitEarlier J c) (splitMiddlePos (splitLater J c) z) =
      fun i ↦ posToWord J.1 z ⟨i.val, by have := i.isLt; have := c.isLt; simp [splitEarlier] at *; omega⟩ := by
  funext i
  let a : Fin 12 := ⟨J.1.start.val + i.val, by
    have hi := i.isLt
    have hc := c.isLt
    have hb := J.1.hbound
    change i.val < c.val + 1 at hi
    omega⟩
  have ha₁ : slotPos1 a ∈ (splitEarlier J c).activePos := by
    rw [StepInterval.activePos, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have := i.isLt
    change i.val < c.val + 1 at this
    change 2 * J.1.start.val ≤ 2 * (J.1.start.val + i.val) ∧
      2 * (J.1.start.val + i.val) < 2 * (J.1.start.val + (c.val + 1))
    omega
  have ha₂ : slotPos2 a ∈ (splitEarlier J c).activePos := by
    rw [StepInterval.activePos, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have := i.isLt
    change i.val < c.val + 1 at this
    change 2 * J.1.start.val ≤ 2 * (J.1.start.val + i.val) + 1 ∧
      2 * (J.1.start.val + i.val) + 1 < 2 * (J.1.start.val + (c.val + 1))
    omega
  have hd := Finset.disjoint_left.mp (split_activePos_disjoint J c)
  change (splitMiddlePos (splitLater J c) z (slotPos1 a), splitMiddlePos (splitLater J c) z (slotPos2 a)) =
    (z (slotPos1 a), z (slotPos2 a))
  simp only [splitMiddlePos, ite_eq_right (hd ha₁), ite_eq_right (hd ha₂)]

theorem splitLater_posToWord (J : MultiInterval) (c : Fin (J.1.len - 1)) (z : PosVec m₀) :
    posToWord (splitLater J c) z = fun i ↦
      posToWord J.1 z ⟨c.val + 1 + i.val, by
        have hi := i.isLt
        change i.val < J.1.len - (c.val + 1) at hi
        omega⟩ := by
  funext i
  simp only [posToWord]
  have ha : (⟨(splitLater J c).start.val + i.val, by
      have := (splitLater J c).hbound; have := i.isLt; omega⟩ : Fin 12) =
    ⟨J.1.start.val + (c.val + 1 + i.val), by
      have := c.isLt; have := i.isLt; have := J.1.hbound
      simp only [splitLater] at *; omega⟩ := by
    apply Fin.ext
    change J.1.start.val + c.val + 1 + i.val = J.1.start.val + (c.val + 1 + i.val)
    omega
  rw [ha]

theorem LineInterval.firstLater_src (I : LineInterval) :
    (splitLater I.asMulti I.firstCut).src = .line I.1.start.succ := by
  rw [splitLater_src, LineInterval.firstCut_earlier]
  simp only [StepInterval.singleton, StepInterval.tgt]
  exact congrArg Vertex.line (Fin.ext rfl)

theorem LineInterval.lastEarlier_tgt (I : LineInterval) :
    (splitEarlier I.asMulti I.lastCut).tgt = .line I.lastStep.castSucc := by
  rw [← splitLater_src, LineInterval.lastCut_later]
  simp only [StepInterval.singleton, StepInterval.src]
  exact congrArg Vertex.line (Fin.ext rfl)

theorem LineInterval.lastStep_tgt (I : LineInterval) : Vertex.line I.lastStep.succ = I.1.tgt := by
  have h := splitLater_tgt I.asMulti I.lastCut
  rw [I.lastCut_later] at h
  exact (congrArg Vertex.line (Fin.ext rfl)).trans h

private theorem CPath.castTgt_heq {m : ℕ} {u v w : Vertex} (h : v = w) (p : CPath m u v) :
    HEq p (CPath.castTgt h p) := by cases h; exact HEq.rfl

theorem LineInterval.firstLater_wordPath (I : LineInterval) (z : PosVec m₀) :
    let B := splitLater I.asMulti I.firstCut
    HEq (B.wordPath (posToWord B z)) (wordPathTail I.1 (posToWord I.1 z)) := by
  dsimp only
  rw [splitLater_posToWord]
  unfold wordPathTail
  simp only [StepInterval.wordPath, splitLater, LineInterval.asMulti, LineInterval.firstCut, Nat.add_zero]
  apply HEq.trans _ (CPath.castTgt_heq _ _)
  congr 2
  funext i
  congr 1
  apply Fin.ext
  dsimp
  omega

private theorem wordPathAux_heq_len {m : ℕ} (s l l' : ℕ) (h : l = l')
    (hb : s + l ≤ 12) (hb' : s + l' ≤ 12) (w : Fin l → Tag m) (w' : Fin l' → Tag m)
    (hw : ∀ i : Fin l, w i = w' ⟨i.val, by rw [← h]; exact i.isLt⟩) :
    HEq (StepInterval.wordPathAux s l hb w) (StepInterval.wordPathAux s l' hb' w') := by
  cases h
  rw [funext hw]

theorem LineInterval.lastEarlier_wordPath (I : LineInterval) (z : PosVec m₀) :
    let A := splitEarlier I.asMulti I.lastCut
    let B := splitLater I.asMulti I.lastCut
    HEq (A.wordPath (posToWord A (splitMiddlePos B z))) (wordPathInit I.1 (posToWord I.1 z)) := by
  dsimp only
  rw [splitEarlier_posToWord]
  unfold wordPathInit
  refine HEq.trans ?_ (CPath.castTgt_heq _ _)
  simp only [StepInterval.wordPath, splitEarlier, LineInterval.asMulti]
  apply wordPathAux_heq_len
  · intro i
    rfl
  · have h := I.asMulti.2
    change 2 ≤ I.1.len at h
    change I.1.len - 2 + 1 = I.1.len - 1
    omega

theorem LineInterval.firstEntryTag (I : LineInterval) (z : PosVec m₀) :
    let B := splitLater I.asMulti I.firstCut
    let y := splitMiddlePos B z
    (y (slotPos1 I.1.start), y (slotPos2 I.1.start)) = posToWord I.1 z ⟨0, I.1.hpos⟩ := by
  have h := congrFun (splitEarlier_posToWord I.asMulti I.firstCut z) ⟨0, by simp [splitEarlier]⟩
  simpa only [posToWord, splitEarlier, LineInterval.asMulti, Nat.add_zero] using h

theorem LineInterval.lastEntryTag (I : LineInterval) (z : PosVec m₀) :
    (z (slotPos1 I.lastStep), z (slotPos2 I.lastStep)) =
      posToWord I.1 z ⟨I.1.len - 1, by have := I.1.hpos; omega⟩ := by
  apply Prod.ext
  · apply congrArg (fun a ↦ z (slotPos1 a))
    apply Fin.ext
    change I.1.start.val + I.1.len - 1 = I.1.start.val + (I.1.len - 1)
    have := I.1.hpos
    omega
  · apply congrArg (fun a ↦ z (slotPos2 a))
    apply Fin.ext
    change I.1.start.val + I.1.len - 1 = I.1.start.val + (I.1.len - 1)
    have := I.1.hpos
    omega

end GorensteinSymmetry.Part1
