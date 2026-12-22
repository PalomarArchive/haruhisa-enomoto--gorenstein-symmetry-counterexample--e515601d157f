module

public import GorensteinSymmetry.Part1.FullPositionUnits

/-! # Comparing the values of consecutive splits of a line interval -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

/-- The structural slot for splitting a step interval at the indicated cut. -/
abbrev stepSplitSlot (J : MultiInterval) (i : Fin (J.1.len - 1)) : LongLawSlot b₀ m₀ :=
  Sum.inl (Sum.inr (.stepSplit J i))

theorem stepSplitWord (J : MultiInterval) (i : Fin (J.1.len - 1)) :
    wordLawUnpad k (longLawWord (stepSplitSlot J i)) = FreeWordAlg.word k [tagStep J.1] -
      FreeWordAlg.word k [tagStep (splitLater J i), tagStep (splitEarlier J i)] := by
  have hne : tagStep J.1 ≠ tagStep (splitLater J i) := by
    intro h
    have h' := NamedTagConst0.stepVar.inj (Sum.inl.inj (namedTagEmb.injective h))
    have hlen := congrArg StepInterval.len h'
    have hi := i.isLt
    have hJ := J.2
    simp only [splitLater] at hlen
    omega
  apply wordLawUnpad_sub_pad k _ _ (by simp) (by simp)
  intro h
  have he := congrFun h ⟨5, by decide⟩
  exact hne he

/-- The value on a split with fitting outside words. -/
theorem HasVal.stepSplit {X Y : ARep k}
    (Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep)
    (J : MultiInterval) (i : Fin (J.1.len - 1)) (l r : List (Tag m₀))
    (hcost : l.length + 6 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagStep J.1] ++ r) -
      FreeWordAlg.word k (l ++ [tagStep (splitLater J i), tagStep (splitEarlier J i)] ++ r))
      (HomOp.lmul (evalTagList k Y.toCRep l)
        (HomOp.rmul (longOp k Φ (stepSplitSlot J i)) (evalTagList k X.toCRep r))) := by
  have h := HasVal.ofLong (k := k) (Φ := Φ) l r (stepSplitSlot J i) hcost
  rw [stepSplitWord k J i, FreeWordAlg.wrap_sub, FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h
  exact h

theorem StepInterval.eq_of_start_len {I J : StepInterval} (hs : I.start = J.start) (hl : I.len = J.len) :
    I = J := by
  cases I
  cases J
  cases hs
  cases hl
  rfl

/-- Refining the two possible cuts gives the same three consecutive parts. -/
theorem split_refinement (J : MultiInterval) (i j : Fin (J.1.len - 1)) (hij : i < j) :
    ∃ (J₁₂ J₂₃ : MultiInterval) (a : Fin (J₁₂.1.len - 1)) (b : Fin (J₂₃.1.len - 1)),
      J₁₂.1 = splitEarlier J j ∧ J₂₃.1 = splitLater J i ∧
      splitEarlier J₁₂ a = splitEarlier J i ∧ splitLater J₁₂ a = splitEarlier J₂₃ b ∧
      splitLater J₂₃ b = splitLater J j ∧ J₁₂.1.len < J.1.len ∧ J₂₃.1.len < J.1.len := by
  have hi : i.val < j.val := hij
  have hj := j.isLt
  let J₁₂ : MultiInterval := ⟨splitEarlier J j, by simp only [splitEarlier]; omega⟩
  let J₂₃ : MultiInterval := ⟨splitLater J i, by simp only [splitLater]; omega⟩
  let a : Fin (J₁₂.1.len - 1) := ⟨i.val, by simp only [J₁₂, splitEarlier]; omega⟩
  let b : Fin (J₂₃.1.len - 1) := ⟨j.val - i.val - 1, by simp only [J₂₃, splitLater]; omega⟩
  refine ⟨J₁₂, J₂₃, a, b, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · apply StepInterval.eq_of_start_len
    · rfl
    · simp only [J₁₂, J₂₃, a, b, splitEarlier, splitLater]
      omega
  · apply StepInterval.eq_of_start_len
    · apply Fin.ext
      simp only [J₂₃, b, splitLater]
      omega
    · simp only [J₂₃, b, splitLater]
      omega
  · simp only [J₁₂, splitEarlier]
    omega
  · simp only [J₂₃, splitLater]
    omega

/-- Once shorter splits have value zero, all cuts of a given interval have
the same value. -/
theorem stepSplitValue_eq {X Y : ARep k}
    {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}
    (hΦ : IsPreLineClean k X Y Φ) (J : MultiInterval)
    (hshort : ∀ I : MultiInterval, I.1.len < J.1.len → ∀ i, longOp k Φ (stepSplitSlot I i) = 0)
    (i j : Fin (J.1.len - 1)) : longOp k Φ (stepSplitSlot J i) = longOp k Φ (stepSplitSlot J j) := by
  suffices ordered : ∀ i j : Fin (J.1.len - 1), i < j →
      longOp k Φ (stepSplitSlot J i) = longOp k Φ (stepSplitSlot J j) by
    rcases lt_trichotomy i j with h | rfl | h
    · exact ordered i j h
    · rfl
    · exact (ordered j i h).symm
  intro i j hij
  obtain ⟨I, K, a, b, hI, hK, h1, h2, h3, hlenI, hlenK⟩ := split_refinement J i j hij
  let x := tagStep (splitEarlier J i)
  let y := tagStep (splitLater I a)
  let z := tagStep (splitLater J j)
  let W := FreeWordAlg.word k
  have hi : HasVal k Φ (W [tagStep J.1] - W [tagStep K.1, x]) (longOp k Φ (stepSplitSlot J i)) := by
    have h := HasVal.stepSplit k Φ J i [] [] (by simp)
    rw [← hK] at h
    simpa only [evalTagList_nil, HomOp.one_lmul, HomOp.rmul_one, List.nil_append, List.append_nil] using h
  have hj : HasVal k Φ (W [tagStep J.1] - W [z, tagStep I.1]) (longOp k Φ (stepSplitSlot J j)) := by
    have h := HasVal.stepSplit k Φ J j [] [] (by simp)
    rw [← hI] at h
    simpa only [evalTagList_nil, HomOp.one_lmul, HomOp.rmul_one, List.nil_append, List.append_nil] using h
  have hleft : HasVal k Φ (W [z, tagStep I.1] - W [z, y, x]) 0 := by
    have h := HasVal.stepSplit k Φ I a [z] [] (by simp)
    rw [hshort I hlenI a, HomOp.zero_rmul, HomOp.lmul_zero, h1] at h
    simpa only [List.append_nil, List.singleton_append] using h
  have hright : HasVal k Φ (W [tagStep K.1, x] - W [z, y, x]) 0 := by
    have h := HasVal.stepSplit k Φ K b [] [x] (by simp)
    rw [hshort K hlenK b, HomOp.zero_rmul, HomOp.lmul_zero, ← h2, h3] at h
    simpa only [List.nil_append, List.cons_append] using h
  have h := (hi.trans hright).eq_of_same_poly hΦ (hj.trans hleft)
  simpa only [add_zero] using h

/-- A position outside an interval is outside the earlier part of any split. -/
theorem splitEarlier_activePos_subset (J : MultiInterval) (i : Fin (J.1.len - 1)) :
    (splitEarlier J i).activePos ⊆ J.1.activePos := by
  intro p hp
  have hi := i.isLt
  rw [StepInterval.activePos, Finset.mem_filter] at hp ⊢
  refine ⟨Finset.mem_univ p, ?_⟩
  have h := hp.2
  change 2 * J.1.start.val ≤ p.val ∧ p.val < 2 * (J.1.start.val + (i.val + 1)) at h
  omega

/-- A position outside an interval is outside the later part of any split. -/
theorem splitLater_activePos_subset (J : MultiInterval) (i : Fin (J.1.len - 1)) :
    (splitLater J i).activePos ⊆ J.1.activePos := by
  intro p hp
  have hi := i.isLt
  rw [StepInterval.activePos, Finset.mem_filter] at hp ⊢
  refine ⟨Finset.mem_univ p, ?_⟩
  have h := hp.2
  change 2 * (J.1.start.val + i.val + 1) ≤ p.val ∧
    p.val < 2 * (J.1.start.val + i.val + 1 + (J.1.len - (i.val + 1))) at h
  omega

/-- Once position commutators have zero value, any split value intertwines
the position units outside the interval. -/
theorem stepSplitValue_comm_position {X Y : ARep k}
    {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}
    (hΦ : IsPreLineClean k X Y Φ) (hz : ∀ y p u, longOp k Φ (positionCommSlot y p u) = 0)
    (J : MultiInterval) (i : Fin (J.1.len - 1)) (p : Fin 26) (hp : p ∉ J.1.activePos) (u : PosUnitKind m₀) :
    HomOp.unitCommutator (positionUnitEval k X p u) (positionUnitEval k Y p u)
      (longOp k Φ (stepSplitSlot J i)) = 0 := by
  let x := tagStep (splitEarlier J i)
  let y := tagStep (splitLater J i)
  let z := tagStep J.1
  let b := tagPosUnit p u
  let W := FreeWordAlg.word k
  let d := longOp k Φ (stepSplitSlot J i)
  have h₁ : HasVal k Φ (W [z, b] - W [y, x, b]) (HomOp.rmul d (positionUnitEval k X p u)) := by
    simpa only [evalTagList_nil, evalTagList_cons, mul_one, HomOp.one_lmul, List.nil_append, List.cons_append] using
      HasVal.stepSplit k Φ J i [] [b] (by simp)
  have h₂ : HasVal k Φ (W [b, z] - W [b, y, x]) (HomOp.lmul (positionUnitEval k Y p u) d) := by
    simpa only [evalTagList_nil, evalTagList_cons, mul_one, HomOp.rmul_one, List.append_nil, List.cons_append, List.nil_append] using
      HasVal.stepSplit k Φ J i [b] [] (by simp)
  have zeroComm (I : StepInterval) (hI : p ∉ I.activePos) (l r : List (Tag m₀)) (hc : l.length + 6 + r.length ≤ 12) :
      HasVal k Φ (W (l ++ [tagStep I, b] ++ r) - W (l ++ [b, tagStep I] ++ r)) 0 := by
    have h := HasVal.positionComm k Φ (.inr I) p u hI l r hc
    rw [hz, HomOp.zero_rmul, HomOp.lmul_zero] at h
    exact h
  have h₃ : HasVal k Φ (W [z, b] - W [b, z]) 0 := by
    simpa only [List.nil_append, List.append_nil] using zeroComm J.1 hp [] [] (by simp)
  have h₄ : HasVal k Φ (W [y, x, b] - W [y, b, x]) 0 := by
    simpa only [List.cons_append, List.nil_append, List.append_nil] using zeroComm (splitEarlier J i)
      (fun h ↦ hp (splitEarlier_activePos_subset J i h)) [y] [] (by simp)
  have h₅ : HasVal k Φ (W [y, b, x] - W [b, y, x]) 0 := by
    simpa only [List.cons_append, List.nil_append] using zeroComm (splitLater J i)
      (fun h ↦ hp (splitLater_activePos_subset J i h)) [] [x] (by simp)
  have h₆ : HasVal k Φ (W [b, y, x] - W [y, x, b]) 0 := by
    simpa only [neg_sub, neg_zero, add_zero] using (h₄.trans h₅).neg
  have h := h₁.eq_of_same_poly hΦ ((h₃.trans h₂).trans h₆)
  simp only [zero_add, add_zero] at h
  exact sub_eq_zero.mpr h.symm

/-- The variation of a split is the change of its long letter minus the
Leibniz variation of the two shorter letters. -/
theorem stepSplitWord_variation {X Y : ARep k} (Δ : Tag m₀ → HomOp k X.X Y.X)
    (J : MultiInterval) (i : Fin (J.1.len - 1)) :
    evalFreeWordVariation k Δ (wordLawUnpad k (longLawWord (stepSplitSlot J i))) =
      Δ (tagStep J.1) -
        (HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagStep (splitLater J i)))) (Δ (tagStep (splitEarlier J i))) +
          HomOp.rmul (Δ (tagStep (splitLater J i))) (X.toCRep.evalCommonOp (substTagOp k (tagStep (splitEarlier J i))))) := by
  have ht (K : StepInterval) : isConstTag (tagStep K) = false := isConstTag_positionCommTag (.inr K)
  simp only [stepSplitWord, map_sub, evalFreeWordVariation_word, evalTagListVariation, evalTagList_cons, evalTagList_nil,
    ht, Bool.false_eq_true, ite_false, HomOp.lmul_zero, HomOp.rmul_one, zero_add, mul_one]

end GorensteinSymmetry.Part1
