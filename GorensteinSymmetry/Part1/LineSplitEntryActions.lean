module

public import GorensteinSymmetry.Part1.LineSplitEntryCoordinates

/-! # Evaluating two consecutive interval factors at one coordinate -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k}

set_option maxRecDepth 12000

/-- On its endpoint labels an interval has its ordinary path value. -/
theorem evalIntervalEntry_supported (Z : ARep k) (J : StepInterval) (x z : PosVec m₀)
    (h : J.Supports x z) :
    Z.toCRep.evalCommonOp (substTagOp k (tagStep J)) J.src J.tgt x z =
      Z.toCRep.evalPath (J.wordPath (posToWord J z)) := by
  rw [evalIntervalEntry, dite_eq_left rfl, dite_eq_left rfl, ite_eq_left h]

/-- A nonzero entry of an interval operator determines both endpoint labels
and the required position support. -/
theorem evalIntervalEntry_labels (Z : ARep k) (J : StepInterval) (i j : Vertex) (x z : PosVec m₀)
    (h : Z.toCRep.evalCommonOp (substTagOp k (tagStep J)) i j x z ≠ 0) :
    i = J.src ∧ j = J.tgt ∧ J.Supports x z := by
  rw [evalIntervalEntry] at h
  split at h
  · rename_i h₁
    split at h
    · rename_i h₂
      split at h
      · exact ⟨h₁, h₂, ‹J.Supports x z›⟩
      · exact False.elim (h rfl)
    · exact False.elim (h rfl)
  · exact False.elim (h rfl)

/-- Left action of the later factor of a split interval has a unique
intermediate label and position vector on the earlier factor's support. -/
theorem HomOp.lmul_splitEntry (M : HomOp k X.X Y.X) (J : MultiInterval) (c : Fin (J.1.len - 1))
    (i : Vertex) (x z : PosVec m₀)
    (hM : ∀ j y, M i j x y ≠ 0 → (splitEarlier J c).Supports x y) :
    let B := splitLater J c
    let y := splitMiddlePos B z
    let T := Y.toCRep.evalCommonOp (substTagOp k (tagStep B))
    HomOp.lmul T M i J.1.tgt x z =
      if J.1.Supports x z then
        (T B.src J.1.tgt y z).comp (M i B.src x y) else 0 := by
  dsimp only
  let B := splitLater J c
  let y := splitMiddlePos B z
  let T := Y.toCRep.evalCommonOp (substTagOp k (tagStep B))
  have hterm (j : Vertex) (y' : PosVec m₀) (h : (T j J.1.tgt y' z).comp (M i j x y') ≠ 0) :
      j = B.src ∧ J.1.Supports x z ∧ y' = y := by
    have hnT : T j J.1.tgt y' z ≠ 0 := fun h₀ ↦ h (by rw [h₀, LinearMap.zero_comp])
    have hnM : M i j x y' ≠ 0 := fun h₀ ↦ h (by rw [h₀, LinearMap.comp_zero])
    obtain ⟨hj, _, hy⟩ := evalIntervalEntry_labels k Y B j J.1.tgt y' z hnT
    exact ⟨hj, (split_supports J c x y' z).mp ⟨hM j y' hnM, hy⟩⟩
  change HomOp.lmul T M i J.1.tgt x z = _
  unfold HomOp.lmul
  rw [Finset.sum_eq_single B.src]
  · rw [Finset.sum_eq_single y]
    · by_cases hs : J.1.Supports x z
      · exact (ite_eq_left hs).symm
      · rw [ite_eq_right hs]
        by_contra h
        exact hs (hterm _ _ h).2.1
    · intro y' _ hn
      by_contra h
      exact hn (hterm _ _ h).2.2
    · simp
  · intro j _ hn
    apply Finset.sum_eq_zero
    intro y' _
    by_contra h
    exact hn (hterm _ _ h).1
  · simp

/-- Right action of the earlier factor of a split interval has a unique
intermediate label and position vector on the later factor's support. -/
theorem HomOp.rmul_splitEntry (M : HomOp k X.X Y.X) (J : MultiInterval) (c : Fin (J.1.len - 1))
    (j : Vertex) (x z : PosVec m₀)
    (hM : ∀ i y, M i j y z ≠ 0 → (splitLater J c).Supports y z) :
    let A := splitEarlier J c
    let y := splitMiddlePos (splitLater J c) z
    let T := X.toCRep.evalCommonOp (substTagOp k (tagStep A))
    HomOp.rmul M T J.1.src j x z =
      if J.1.Supports x z then
        (M A.tgt j y z).comp (T J.1.src A.tgt x y) else 0 := by
  dsimp only
  let A := splitEarlier J c
  let y := splitMiddlePos (splitLater J c) z
  let T := X.toCRep.evalCommonOp (substTagOp k (tagStep A))
  have hterm (i : Vertex) (y' : PosVec m₀) (h : (M i j y' z).comp (T J.1.src i x y') ≠ 0) :
      i = A.tgt ∧ J.1.Supports x z ∧ y' = y := by
    have hnT : T J.1.src i x y' ≠ 0 := fun h₀ ↦ h (by rw [h₀, LinearMap.comp_zero])
    have hnM : M i j y' z ≠ 0 := fun h₀ ↦ h (by rw [h₀, LinearMap.zero_comp])
    obtain ⟨_, hi, hy⟩ := evalIntervalEntry_labels k X A J.1.src i x y' hnT
    exact ⟨hi, (split_supports J c x y' z).mp ⟨hy, hM i y' hnM⟩⟩
  change HomOp.rmul M T J.1.src j x z = _
  unfold HomOp.rmul
  rw [Finset.sum_eq_single A.tgt]
  · rw [Finset.sum_eq_single y]
    · by_cases hs : J.1.Supports x z
      · exact (ite_eq_left hs).symm
      · rw [ite_eq_right hs]
        by_contra h
        exact hs (hterm _ _ h).2.1
    · intro y' _ hn
      by_contra h
      exact hn (hterm _ _ h).2.2
    · simp
  · intro i _ hn
    apply Finset.sum_eq_zero
    intro y' _
    by_contra h
    exact hn (hterm _ _ h).1
  · simp

end GorensteinSymmetry.Part1
