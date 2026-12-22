module

public import GorensteinSymmetry.Part1.LineStackWordFrames

/-! # A framed block row as a polynomial in its central words -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

set_option maxRecDepth 12000

theorem StepInterval.eq_on_active_of_posToWord_eq (J : StepInterval) {x y : PosVec m₀}
    (h : posToWord J x = posToWord J y) (p : Fin 26) (hp : p ∈ J.activePos) : x p = y p := by
  have hx := wordToPos_posToWord J (x := x) (y := x) (fun _ _ ↦ rfl)
  have hy := wordToPos_posToWord J (x := y) (y := y) (fun _ _ ↦ rfl)
  rw [← congrFun hx p, ← congrFun hy p, h]
  rw [StepInterval.activePos, Finset.mem_filter] at hp
  unfold wordToPos
  rw [dite_eq_left hp.2, dite_eq_left hp.2]

/-- A row tag occupies the first slot, and all subsequent central tags
are zero. -/
@[expose] def StepInterval.rowWord (J : StepInterval) (t : Tag m₀) : Fin J.len → Tag m₀ :=
  fun i ↦ if i.val = 0 then t else (positionZero, positionZero)

theorem StepInterval.posToWord_slotOnly (J : StepInterval) (t : Tag m₀) :
    posToWord J (slotOnlyPosVec J.start t) = J.rowWord t := by
  funext i
  let a : Fin 12 := ⟨J.start.val + i.val, by have := J.hbound; have := i.isLt; omega⟩
  change (slotOnlyPosVec J.start t (slotPos1 a), slotOnlyPosVec J.start t (slotPos2 a)) =
    if i.val = 0 then t else (positionZero, positionZero)
  by_cases hi : i.val = 0
  · have ha : a = J.start := Fin.ext (by simp [a, hi])
    rw [ha, ite_eq_left hi]
    apply Prod.ext <;> simp [slotOnlyPosVec, slotPos1_ne_slotPos2]
  · have h₁ : slotPos1 a ≠ slotPos1 J.start := by
      intro h
      have h := congrArg Fin.val h
      simp only [slotPos1, a] at h
      omega
    have h₂ : slotPos2 a ≠ slotPos2 J.start := by
      intro h
      have h := congrArg Fin.val h
      simp only [slotPos2, a] at h
      omega
    rw [ite_eq_right hi]
    apply Prod.ext <;> simp [slotOnlyPosVec, h₁, h₂, slotPos1_ne_slotPos2, posZero, positionZero,
      Ne.symm (slotPos1_ne_slotPos2 J.start a)]

namespace StackWordFrame

variable {J : MultiInterval} {I : StackSub J} (f : StackWordFrame I)

@[expose] def rowPos (t : Tag m₀) : PosVec m₀ := f.pos (I.1.1.rowWord t)

theorem rowPos_eq_slotOnly (t : Tag m₀) (p : Fin 26) (hp : p ∈ I.1.1.activePos) :
    f.rowPos t p = slotOnlyPosVec I.1.1.start t p := by
  apply I.1.1.eq_on_active_of_posToWord_eq _ p hp
  rw [rowPos, f.posToWord_center, StepInterval.posToWord_slotOnly]

theorem rowTagOfPos_rowPos (t : Tag m₀) :
    rowTagOfPos I.1 (f.rowPos t) = t := by
  have h := congrFun (f.posToWord_center (I.1.1.rowWord t)) ⟨0, I.1.1.hpos⟩
  simpa only [rowTagOfPos, posToWord, rowPos, StepInterval.rowWord, Nat.add_zero, ite_true] using h

theorem rowPosCond (t : Tag m₀) :
    lineBlockCond I.1 (splitMiddlePos I.1.1 (f.rowPos t)) (f.rowPos t) := by
  let z := f.rowPos t
  have h₁ := J.1.auxPos1_notMem_active
  have h₂ := J.1.auxPos2_notMem_active
  have hz₁ : z auxPos1 = positionZero := f.pos_off _ _ h₁
  have hz₂ : z auxPos2 = positionZero := f.pos_off _ _ h₂
  refine ⟨fun p hp ↦ ?_, ?_, ?_, hz₁, hz₂, fun p hp ↦ ?_, fun p hp hp₁ hp₂ ↦ ?_⟩
  · exact ite_eq_left hp
  · rw [splitMiddlePos, ite_eq_right (fun hp ↦ h₁ (I.activePos_subset hp))]
    exact hz₁
  · rw [splitMiddlePos, ite_eq_right (fun hp ↦ h₂ (I.activePos_subset hp))]
    exact hz₂
  · exact (ite_eq_right hp).symm
  · rw [f.rowPos_eq_slotOnly t p hp]
    simp [slotOnlyPosVec, hp₁, hp₂, posZero]

end StackWordFrame

theorem blockQMat_zero_of_off (I : LineInterval) (r : Fin b₀) (z y : PosVec m₀)
    (h : ¬ ∀ p ∉ I.1.activePos, z p = y p) :
    blockQMat k I r z y = 0 := by
  rw [blockQMat, Matrix.sub_apply, ulzrMat_apply, ulzrMat_apply]
  split_ifs with hp hn hn
  · exact False.elim (h hp.2.2.2.2.1)
  · exact False.elim (h hp.2.2.2.2.1)
  · exact False.elim (h hn.2.2.2.2.1)
  · exact sub_zero _

/-- The row indexed by a frame is the polynomial of the block with that
frame inserted around each of its words. -/
theorem StackWordFrame.blockQMat_row {J : MultiInterval} (r : LineRelIdx)
    (hsub : r.block.1.isSubinterval J.1 = true)
    (f : StackWordFrame (⟨r.block, hsub⟩ : StackSub J)) (y : PosVec m₀) :
    blockQMat k r.block r.blockCoord.1 (f.rowPos r.blockCoord.2) y =
      ∑ w : Fin r.interval.len → Tag m₀,
        (r.wordLaw w).toField k * (if f.pos w = y then 1 else 0) := by
  let I : StackSub J := ⟨r.block, hsub⟩
  let z := f.rowPos r.blockCoord.2
  let x := splitMiddlePos I.1.1 z
  let c := posToWord I.1.1 y
  have hf (w : Fin I.1.1.len → Tag m₀) (p : Fin 26) (hp : p ∉ I.1.1.activePos) :
      f.pos w p = z p := by
    rw [← f.pos_replace (I.1.1.rowWord r.blockCoord.2) w]
    exact wordToPos_apply_off I.1.1 z w hp
  by_cases hy : ∀ p ∉ I.1.1.activePos, z p = y p
  · have hc : f.pos c = y := by
      rw [← f.pos_replace (I.1.1.rowWord r.blockCoord.2) c]
      exact wordToPos_posToWord I.1.1 (fun p hp ↦ (hy p hp).symm)
    have hcond := f.rowPosCond r.blockCoord.2
    have hrow := f.rowTagOfPos_rowPos r.blockCoord.2
    rw [r.blockQMat_wordEntry k x y z hcond hrow (fun p hp ↦ by
      change y p = (if p ∈ I.1.1.activePos then positionZero else z p)
      rw [ite_eq_right hp]
      exact (hy p hp).symm)]
    rw [Finset.sum_eq_single c]
    · simp only [hc, ite_true, mul_one]
      rfl
    · intro w _ hne
      have hn : f.pos w ≠ y := fun he ↦ hne (by rw [← f.posToWord_center w, he])
      simp only [hn, ite_false, mul_zero]
    · simp
  · rw [blockQMat_zero_of_off k _ _ _ _ hy]
    symm
    apply Finset.sum_eq_zero
    intro w _
    have hn : f.pos w ≠ y := fun he ↦ hy (fun p hp ↦ (hf w p hp).symm.trans (congrFun he p))
    simp only [hn, ite_false, mul_zero]

end GorensteinSymmetry.Part1
