module

public import GorensteinSymmetry.Part1.LineExtraBlockValues

/-! # The coefficients of line-block matrices in word coordinates -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

theorem StepInterval.auxPos1_notMem_active (J : StepInterval) : auxPos1 ∉ J.activePos := by
  simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and, auxPos1]
  have := J.hbound
  omega

theorem StepInterval.auxPos2_notMem_active (J : StepInterval) : auxPos2 ∉ J.activePos := by
  simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and, auxPos2]
  have := J.hbound
  omega

/-- The vectors that agree away from an interval are indexed by its words. -/
theorem StepInterval.sum_wordToPos {M : Type*} [AddCommMonoid M]
    (J : StepInterval) (x : PosVec m₀) (f : PosVec m₀ → M)
    (hf : ∀ y, (¬ ∀ p ∉ J.activePos, y p = x p) → f y = 0) :
    (∑ y : PosVec m₀, f y) = ∑ w : Fin J.len → Tag m₀, f (wordToPos J x w) := by
  rw [← Finset.sum_filter_of_ne (p := fun y : PosVec m₀ ↦ ∀ p ∉ J.activePos, y p = x p)]
  · refine Finset.sum_bij (fun y _ ↦ posToWord J y) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro y₁ hy₁ y₂ hy₂ he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      rw [← wordToPos_posToWord J hy₁, ← wordToPos_posToWord J hy₂, he]
    · intro w _
      refine ⟨wordToPos J x w, ?_, posToWord_wordToPos J x w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun p hp ↦ wordToPos_apply_off J x w hp
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [wordToPos_posToWord J hy]
  · intro y _ hn
    by_contra hh
    exact hn (hf y hh)

abbrev LineRelIdx.block (r : LineRelIdx) : LineInterval :=
  ⟨r.interval, by cases r with
    | short I _ => exact Or.inl I.2
    | longStruct I _ | longTest I _ => exact Or.inr I.2⟩

@[expose] def LineRelIdx.blockCoord : LineRelIdx → Fin b₀ × Tag m₀
  | .short _ s => shortLawEmb s
  | .longStruct _ s => longLawEmb (.inl s)
  | .longTest _ s => longLawEmb (.inr s)

theorem readLineRelation_blockEntry (r : LineRelIdx) :
    readLineRelation k (Φ := Φ) r =
      longOp k Φ (lineBlockTestSlot r.block r.blockCoord.1) r.interval.src r.interval.tgt
        (posZero m₀_pos) (slotOnlyPosVec r.interval.start r.blockCoord.2) := by
  cases r <;> rfl

private theorem auxWords (J : StepInterval) (y : PosVec m₀) (q : Tag m₀) :
    let y' := Function.update (Function.update y auxPos1 q.1) auxPos2 q.2
    posToAuxTag y' = q ∧ posToWord J y' = posToWord J y := by
  dsimp only
  constructor
  · apply Prod.ext <;> simp [posToAuxTag, auxPos1_ne_auxPos2]
  · funext a
    simp only [posToWord]
    simp only [Function.update_of_ne (slotPos1_ne_auxPos2 _), Function.update_of_ne (slotPos1_ne_auxPos1 _),
      Function.update_of_ne (slotPos2_ne_auxPos2 _), Function.update_of_ne (slotPos2_ne_auxPos1 _)]

private theorem castWordLaw_apply (n d : ℕ) (h : n = d) (L : WordLaw d m₀) (w : Fin n → Tag m₀) :
    (h.symm ▸ L : WordLaw n m₀) w = L (fun j ↦ w ⟨j.val, h.symm ▸ j.isLt⟩) := by
  cases h
  rfl

private theorem mask_long_word (I : LongInterval) (r : LongLawSlot b₀ m₀) (s : Bool) (y : PosVec m₀)
    (hy : posToAuxTag y = (longLawEmb r).2) :
    lineMask ⟨I.1, Or.inr I.2⟩ (longLawEmb r).1 s y =
      let c := (I.2.symm ▸ longLawWord r : WordLaw I.1.len m₀) (posToWord I.1 y)
      if s then c.isPos else c.isNeg := by
  have he : I.1.len ≠ 2 := fun h ↦ by have := I.2; omega
  unfold lineMask
  rw [dite_eq_right he]
  unfold longMask
  rw [hy, decodeLongRow_longLawEmb, castWordLaw_apply _ _ I.2]

private theorem LineRelIdx.mask_word (r : LineRelIdx) (s : Bool) (y : PosVec m₀)
    (hy : posToAuxTag y = r.blockCoord.2) :
    lineMask r.block r.blockCoord.1 s y =
      if s then (r.wordLaw (posToWord r.interval y)).isPos else (r.wordLaw (posToWord r.interval y)).isNeg := by
  cases r with
  | short I r =>
    have he := I.2
    change posToAuxTag y = (shortLawEmb r).2 at hy
    simp only [LineRelIdx.block, LineRelIdx.interval, LineRelIdx.blockCoord, LineRelIdx.wordLaw, lineMask,
      dite_eq_left he, shortMask, hy, decodeShortRow_shortLawEmb]
    rw [castWordLaw_apply _ _ he]
  | longStruct I r => exact mask_long_word I (.inl r) s y hy
  | longTest I r => exact mask_long_word I (.inr r) s y hy

/-- At a supported output coordinate, the extractor returns the coefficient
of the input word in the selected ordinary line relation. -/
theorem LineRelIdx.blockQMat_wordEntry (r : LineRelIdx) (x y z : PosVec m₀)
    (hz : lineBlockCond r.block x z) (hr : rowTagOfPos r.block z = r.blockCoord.2)
    (hy : ∀ p ∉ r.interval.activePos, y p = x p) :
    blockQMat k r.block r.blockCoord.1 z y = (r.wordLaw (posToWord r.interval y)).toField k := by
  rcases hz with ⟨_, hx₁, hx₂, hz₁, hz₂, hzx, hzin⟩
  have hy₁ := (hy auxPos1 r.interval.auxPos1_notMem_active).trans hx₁
  have hy₂ := (hy auxPos2 r.interval.auxPos2_notMem_active).trans hx₂
  have hzy : ∀ p ∉ r.block.1.activePos, z p = y p := fun p hp ↦ (hzx p hp).trans (hy p hp).symm
  let q := rowTagOfPos r.block z
  let y' := Function.update (Function.update y auxPos1 q.1) auxPos2 q.2
  obtain ⟨haux, hword⟩ := auxWords r.interval y q
  have hm (s : Bool) : lineMask r.block r.blockCoord.1 s y' =
      if s then (r.wordLaw (posToWord r.interval y)).isPos else (r.wordLaw (posToWord r.interval y)).isNeg := by
    rw [r.mask_word s y' (haux.trans hr), hword]
  rw [blockQMat, Matrix.sub_apply, ulzrMat_apply, ulzrMat_apply]
  have hy' : y' = Function.update (Function.update y auxPos1 (z (slotPos1 r.block.1.start)))
      auxPos2 (z (slotPos2 r.block.1.start)) := rfl
  have hzy' : ∀ p ∉ r.interval.activePos, z p = y p := hzy
  have hzin' : ∀ p ∈ r.interval.activePos,
      p ≠ slotPos1 r.interval.start → p ≠ slotPos2 r.interval.start → z p = ⟨0, m₀_pos⟩ := hzin
  rw [← hy']
  simp only [hm, ite_true, hy₁, hy₂, hz₁, hz₂, true_and]
  cases r.wordLaw (posToWord r.interval y) <;> simp [SignedCoeff.toField, SignedCoeff.isPos, SignedCoeff.isNeg]
  all_goals exact ⟨hzy', hzin'⟩

/-- The first vector and the encoded row are supported coordinates of the
line-block array. -/
theorem LineRelIdx.blockReadCond (r : LineRelIdx) :
    let x := posZero m₀_pos
    let z := slotOnlyPosVec r.interval.start r.blockCoord.2
    lineBlockCond r.block x z ∧ rowTagOfPos r.block z = r.blockCoord.2 := by
  dsimp only
  have help (p : Fin 26) (h₁ : p ≠ slotPos1 r.interval.start) (h₂ : p ≠ slotPos2 r.interval.start) :
      slotOnlyPosVec r.interval.start r.blockCoord.2 p = positionZero := by
    simp [slotOnlyPosVec, h₁, h₂, posZero, positionZero]
  have hs₁ : slotPos1 r.interval.start ∈ r.interval.activePos := by
    simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and, slotPos1]
    have := r.interval.hpos
    omega
  have hs₂ : slotPos2 r.interval.start ∈ r.interval.activePos := by
    simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and, slotPos2]
    have := r.interval.hpos
    omega
  constructor
  · refine ⟨fun _ _ ↦ rfl, rfl, rfl,
      help _ (slotPos1_ne_auxPos1 _).symm (slotPos2_ne_auxPos1 _).symm,
      help _ (slotPos1_ne_auxPos2 _).symm (slotPos2_ne_auxPos2 _).symm,
      fun p hp ↦ help p (fun h ↦ hp (h.symm ▸ hs₁)) (fun h ↦ hp (h.symm ▸ hs₂)),
      fun p _ ↦ help p⟩
  · apply Prod.ext <;> simp [rowTagOfPos, LineRelIdx.block, slotOnlyPosVec, slotPos1_ne_slotPos2]

end GorensteinSymmetry.Part1
