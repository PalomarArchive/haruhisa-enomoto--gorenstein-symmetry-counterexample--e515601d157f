module

public import GorensteinSymmetry.Part1.LineBlockTestValues

/-! # Factoring an interval around a block in its stack -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

namespace StackSub

variable {J : MultiInterval} (I : StackSub J)

theorem bounds : J.1.start.val ≤ I.1.1.start.val ∧ I.1.1.start.val + I.1.1.len ≤ J.1.start.val + J.1.len :=
  of_decide_eq_true I.2

private theorem len_ge : 2 ≤ I.1.1.len := by
  rcases I.1.2 with h | h <;> omega

private def through : MultiInterval :=
  ⟨⟨J.1.start, I.1.1.start.val + I.1.1.len - J.1.start.val,
    by have := I.bounds; have := I.len_ge; omega,
    by have := I.bounds; have := J.1.hbound; omega⟩,
    by
      change 2 ≤ I.1.1.start.val + I.1.1.len - J.1.start.val
      have := I.bounds
      have := I.len_ge
      omega⟩

private def leftCut (h : J.1.start.val < I.1.1.start.val) : Fin (I.through.1.len - 1) :=
  ⟨I.1.1.start.val - J.1.start.val - 1, by have := I.bounds; have := I.len_ge; dsimp [through]; omega⟩

private def rightCut (h : I.1.1.start.val + I.1.1.len < J.1.start.val + J.1.len) : Fin (J.1.len - 1) :=
  ⟨I.1.1.start.val + I.1.1.len - J.1.start.val - 1, by have := I.bounds; have := I.len_ge; omega⟩

/-- The part of the stack interval earlier than the block, if nonempty. -/
def before : Option StepInterval :=
  if h : J.1.start.val < I.1.1.start.val then some (splitEarlier I.through (I.leftCut h)) else none

/-- The part of the stack interval later than the block, if nonempty. -/
def after : Option StepInterval :=
  if h : I.1.1.start.val + I.1.1.len < J.1.start.val + J.1.len then some (splitLater J (I.rightCut h)) else none

theorem before_eq_none (h : J.1.start = I.1.1.start) : I.before = none := by
  rw [before, dite_eq_right]
  rw [h]
  exact Nat.lt_irrefl _

theorem after_eq_none (h : I.1.1.start.val + I.1.1.len = J.1.start.val + J.1.len) : I.after = none := by
  rw [after, dite_eq_right]
  rw [h]
  exact Nat.lt_irrefl _

private theorem splitLater_leftCut (h : J.1.start.val < I.1.1.start.val) :
    splitLater I.through (I.leftCut h) = I.1.1 := by
  apply StepInterval.eq_of_start_len
  · apply Fin.ext
    simp only [splitLater, through, leftCut]
    omega
  · have := I.len_ge
    simp only [splitLater, through, leftCut]
    omega

private theorem splitEarlier_rightCut (h : I.1.1.start.val + I.1.1.len < J.1.start.val + J.1.len) :
    splitEarlier J (I.rightCut h) = I.through.1 := by
  apply StepInterval.eq_of_start_len
  · rfl
  · have := I.bounds
    have := I.len_ge
    simp only [splitEarlier, rightCut, through]
    omega

/-- A later factor, when present, is disjoint from the block. -/
theorem disjoint_after (K : StepInterval) (h : I.after = some K) : I.1.1.isDisjoint K = true := by
  unfold after at h
  split at h
  · obtain rfl := Option.some.inj h
    apply decide_eq_true
    left
    have := I.bounds
    have := I.len_ge
    simp only [splitLater, rightCut]
    omega
  · cases h

/-- The number of step slots before the block in its ambient interval. -/
@[expose] def beforeLength : ℕ := I.1.1.start.val - J.1.start.val

/-- The number of step slots after the block in its ambient interval. -/
@[expose] def afterLength : ℕ := J.1.start.val + J.1.len - (I.1.1.start.val + I.1.1.len)

theorem length_eq : I.beforeLength + I.1.1.len + I.afterLength = J.1.len := by
  have := I.bounds
  simp only [beforeLength, afterLength]
  omega

theorem before_some (K : StepInterval) (h : I.before = some K) :
    K.start = J.1.start ∧ K.len = I.beforeLength := by
  unfold before at h
  split at h
  · rename_i hl
    obtain rfl := Option.some.inj h
    simp only [splitEarlier, through, leftCut, beforeLength, true_and]
    omega
  · cases h

theorem before_none (h : I.before = none) : I.beforeLength = 0 := by
  unfold before at h
  split at h
  · cases h
  · simp only [beforeLength]
    omega

theorem after_some (K : StepInterval) (h : I.after = some K) :
    K.start.val = I.1.1.start.val + I.1.1.len ∧ K.len = I.afterLength := by
  unfold after at h
  split at h
  · obtain rfl := Option.some.inj h
    have := I.bounds
    have := I.len_ge
    simp only [splitLater, rightCut, afterLength]
    omega
  · cases h

theorem after_none (h : I.after = none) : I.afterLength = 0 := by
  unfold after at h
  split at h
  · cases h
  · simp only [afterLength]
    omega

/-- The active coordinates of a block are within those of its stack. -/
theorem activePos_subset : I.1.1.activePos ⊆ J.1.activePos := by
  intro p hp
  have := I.bounds
  simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  omega

/-- A possibly empty factor contributes at most one tag. -/
@[expose] def factorWord (K : Option StepInterval) : List (Tag m₀) := K.toList.map tagStep

theorem factorWord_length_le (K : Option StepInterval) : (factorWord K).length ≤ 1 := by
  cases K <;> simp [factorWord]

end StackSub

theorem HasVal.stepSplitZero (hΦ : IsStructuralClean k X Y Φ)
    (J : MultiInterval) (i : Fin (J.1.len - 1)) (l r : List (Tag m₀))
    (hc : l.length + 6 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagStep J.1] ++ r) -
      FreeWordAlg.word k (l ++ [tagStep (splitLater J i), tagStep (splitEarlier J i)] ++ r)) 0 := by
  have h := HasVal.stepSplit k Φ J i l r hc
  rwa [hΦ.long_zero k _, HomOp.zero_rmul, HomOp.lmul_zero] at h

private theorem HasVal.factorThroughBlock (hΦ : IsStructuralClean k X Y Φ)
    {J : MultiInterval} (I : StackSub J) (l r : List (Tag m₀)) (hc : l.length + 6 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagStep I.through.1] ++ r) -
      FreeWordAlg.word k (l ++ [tagStep I.1.1] ++ StackSub.factorWord I.before ++ r)) 0 := by
  by_cases h : J.1.start.val < I.1.1.start.val
  · have hh := HasVal.stepSplitZero k hΦ I.through (I.leftCut h) l r hc
    simpa only [I.splitLater_leftCut h, StackSub.before, dite_eq_left h, StackSub.factorWord,
      Option.toList_some, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append] using hh
  · have he : I.through.1 = I.1.1 := by
      have := I.bounds
      apply StepInterval.eq_of_start_len
      · apply Fin.ext
        simp only [StackSub.through]
        omega
      · simp only [StackSub.through]
        omega
    rw [he]
    simp only [StackSub.before, dite_eq_right h, StackSub.factorWord, Option.toList_none, List.map_nil,
      List.append_nil, sub_self]
    exact HasVal.zero

private theorem HasVal.factorAfterBlock (hΦ : IsStructuralClean k X Y Φ)
    {J : MultiInterval} (I : StackSub J) (l r : List (Tag m₀)) (hc : l.length + 6 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagStep J.1] ++ r) -
      FreeWordAlg.word k (l ++ StackSub.factorWord I.after ++ [tagStep I.through.1] ++ r)) 0 := by
  by_cases h : I.1.1.start.val + I.1.1.len < J.1.start.val + J.1.len
  · have hh := HasVal.stepSplitZero k hΦ J (I.rightCut h) l r hc
    simpa only [I.splitEarlier_rightCut h, StackSub.after, dite_eq_left h, StackSub.factorWord,
      Option.toList_some, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append] using hh
  · have he : I.through.1 = J.1 := by
      have := I.bounds
      apply StepInterval.eq_of_start_len
      · rfl
      · simp only [StackSub.through]
        omega
    rw [he]
    simp only [StackSub.after, dite_eq_right h, StackSub.factorWord, Option.toList_none, List.map_nil,
      List.append_nil, sub_self]
    exact HasVal.zero

/-- Two split equations factor the whole step through the chosen block. -/
theorem HasVal.factorStackStep (hΦ : IsStructuralClean k X Y Φ)
    {J : MultiInterval} (I : StackSub J) (l r : List (Tag m₀)) (hc : l.length + 7 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagStep J.1] ++ r) -
      FreeWordAlg.word k (l ++ StackSub.factorWord I.after ++ [tagStep I.1.1] ++ StackSub.factorWord I.before ++ r)) 0 := by
  have h₁ := HasVal.factorAfterBlock k hΦ I l r (by omega)
  have h₂ := HasVal.factorThroughBlock k hΦ I (l ++ StackSub.factorWord I.after) r (by
    have := StackSub.factorWord_length_le I.after
    rw [List.length_append]
    omega)
  simpa only [add_zero] using h₁.trans h₂

end GorensteinSymmetry.Part1
