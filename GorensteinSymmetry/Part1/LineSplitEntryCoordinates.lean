module

public import GorensteinSymmetry.Part1.LineExtraBlockValues

/-! # The intermediate coordinates of a split step -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

set_option maxRecDepth 12000

/-- An interval operator changes only its active positions, after requiring
the input on those positions to be zero. -/
@[expose] def StepInterval.Supports (J : StepInterval) (x z : PosVec m₀) : Prop :=
  (∀ p ∈ J.activePos, x p = positionZero) ∧ (∀ p ∉ J.activePos, z p = x p)

noncomputable instance (J : StepInterval) (x z : PosVec m₀) : Decidable (J.Supports x z) :=
  Classical.dec _

theorem ExtraStepTest.supports_interval (t : ExtraStepTest) (x z : PosVec m₀) :
    t.Supports x z ↔ t.interval.Supports x z := by
  rw [ExtraStepTest.Supports, StepInterval.Supports]

theorem evalIntervalEntry (Z : ARep k) (J : StepInterval) (i j : Vertex) (x z : PosVec m₀) :
    Z.toCRep.evalCommonOp (substTagOp k (tagStep J)) i j x z =
      if hi : i = J.src then
        if hj : j = J.tgt then
          if J.Supports x z then hi.symm ▸ hj.symm ▸
            Z.toCRep.evalPath (J.wordPath (posToWord J z)) else 0
        else 0
      else 0 := by
  rw [substTagOp_tagStep]
  change Z.toCRep.evalPoly (opStep k J i j x z) = _
  unfold opStep
  split
  · rename_i hi
    subst i
    split
    · rename_i hj
      subst j
      by_cases hs : J.Supports x z
      · have hs' : (∀ p ∈ J.activePos, x p = ⟨0, m₀_pos⟩) ∧ (∀ p ∉ J.activePos, z p = x p) := hs
        rw [ite_eq_left hs, ite_eq_left hs', CRep.evalPoly_ofPath]
      · have hs' : ¬ ((∀ p ∈ J.activePos, x p = ⟨0, m₀_pos⟩) ∧ (∀ p ∉ J.activePos, z p = x p)) := hs
        rw [ite_eq_right hs, ite_eq_right hs']
        simp
    · simp
  · simp

theorem splitEarlier_src (J : MultiInterval) (c : Fin (J.1.len - 1)) :
    (splitEarlier J c).src = J.1.src := by
  simp only [StepInterval.src, splitEarlier]

theorem splitLater_src (J : MultiInterval) (c : Fin (J.1.len - 1)) :
    (splitLater J c).src = (splitEarlier J c).tgt := by
  simp only [StepInterval.src, StepInterval.tgt, splitEarlier, splitLater]
  exact congrArg Vertex.line (Fin.ext (by simp; omega))

theorem splitLater_tgt (J : MultiInterval) (c : Fin (J.1.len - 1)) :
    (splitLater J c).tgt = J.1.tgt := by
  simp only [StepInterval.tgt, splitLater]
  apply congrArg Vertex.line
  apply Fin.ext
  have := c.isLt
  simp
  omega

theorem split_activePos_disjoint (J : MultiInterval) (c : Fin (J.1.len - 1)) :
    Disjoint (splitEarlier J c).activePos (splitLater J c).activePos := by
  rw [Finset.disjoint_left]
  intro p h₁ h₂
  rw [StepInterval.activePos, Finset.mem_filter] at h₁ h₂
  have h₁' : p.val < 2 * (J.1.start.val + (c.val + 1)) := h₁.2.2
  have h₂' : 2 * (J.1.start.val + c.val + 1) ≤ p.val := h₂.2.1
  omega

theorem split_activePos_union (J : MultiInterval) (c : Fin (J.1.len - 1)) :
    (splitEarlier J c).activePos ∪ (splitLater J c).activePos = J.1.activePos := by
  ext p
  rw [Finset.mem_union]
  simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and]
  change ((2 * J.1.start.val ≤ p.val ∧ p.val < 2 * (J.1.start.val + (c.val + 1))) ∨
      (2 * (J.1.start.val + c.val + 1) ≤ p.val ∧
        p.val < 2 * (J.1.start.val + c.val + 1 + (J.1.len - (c.val + 1))))) ↔
    (2 * J.1.start.val ≤ p.val ∧ p.val < 2 * (J.1.start.val + J.1.len))
  have := c.isLt
  omega

/-- The right interval must still have zero inputs at the time of the cut. -/
@[expose] def splitMiddlePos (B : StepInterval) (z : PosVec m₀) : PosVec m₀ :=
  fun p ↦ if p ∈ B.activePos then positionZero else z p

theorem StepInterval.supports_middle_eq (B : StepInterval) {y z : PosVec m₀}
    (hB : B.Supports y z) : y = splitMiddlePos B z := by
  funext p
  by_cases hp : p ∈ B.activePos
  · rw [splitMiddlePos, ite_eq_left hp, hB.1 p hp]
  · rw [splitMiddlePos, ite_eq_right hp, hB.2 p hp]

theorem split_supports (J : MultiInterval) (c : Fin (J.1.len - 1)) (x y z : PosVec m₀) :
    (splitEarlier J c).Supports x y ∧ (splitLater J c).Supports y z ↔
      J.1.Supports x z ∧ y = splitMiddlePos (splitLater J c) z := by
  let A := splitEarlier J c
  let B := splitLater J c
  have hd := split_activePos_disjoint J c
  have hu := split_activePos_union J c
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩, B.supports_middle_eq hb⟩
    · rw [← hu, Finset.mem_union] at hp
      rcases hp with hp | hp
      · exact ha.1 p hp
      · exact (ha.2 p (Finset.disjoint_right.mp hd hp)).symm.trans (hb.1 p hp)
    · have hpa : p ∉ A.activePos := fun h ↦ hp (hu ▸ Finset.mem_union_left _ h)
      have hpb : p ∉ B.activePos := fun h ↦ hp (hu ▸ Finset.mem_union_right _ h)
      exact (hb.2 p hpb).trans (ha.2 p hpa)
  · rintro ⟨hJ, rfl⟩
    refine ⟨⟨fun p hp ↦ hJ.1 p (hu ▸ Finset.mem_union_left _ hp), fun p hp ↦ ?_⟩,
      ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩⟩
    · by_cases hpb : p ∈ B.activePos
      · rw [splitMiddlePos, ite_eq_left hpb, hJ.1 p (hu ▸ Finset.mem_union_right _ hpb)]
      · rw [splitMiddlePos, ite_eq_right hpb]
        exact hJ.2 p (by rw [← hu, Finset.mem_union]; exact not_or.mpr ⟨hp, hpb⟩)
    · exact ite_eq_left hp
    · exact (ite_eq_right hp).symm

end GorensteinSymmetry.Part1
