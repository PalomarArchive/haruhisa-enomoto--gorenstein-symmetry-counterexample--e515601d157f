module

public import GorensteinSymmetry.Part1.LineExtraStepTestWords
public import GorensteinSymmetry.Part1.LineTestPullback

/-! # Reading the relation arrays of the two extra step tests -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000


/-- The nonzero position entries of either extra step-test array. -/
@[expose] def ExtraStepTest.Supports (t : ExtraStepTest) (x z : PosVec m₀) : Prop :=
  (∀ p ∈ t.interval.activePos, x p = positionZero) ∧
    (∀ p ∉ t.interval.activePos, z p = x p)

noncomputable instance (t : ExtraStepTest) (x z : PosVec m₀) : Decidable (t.Supports x z) := Classical.dec _

/-- The ordinary map corresponding to an output tag in an extra step test. -/
@[expose] def readExtraStepRelation (t : ExtraStepTest) (y : Tag m₀) : X.X t.src →ₗ[k] Y.X t.tgt :=
  longOp k Φ t.slot t.src t.tgt (posZero m₀_pos) (slotOnlyPosVec t.step y)

private theorem extraStep_entry_coords (hΦ : IsStructuralClean k X Y Φ) (t : ExtraStepTest)
    (i j : Vertex) (x z : PosVec m₀) (hn : longOp k Φ t.slot i j x z ≠ 0) : t.Supports x z := by
  constructor
  · have h := extraStepTest_inputSupport k hΦ t
    dsimp only at h
    rw [evalTagProj_mask k X] at h
    have he := congrArg (fun M : HomOp k X.X Y.X ↦ M i j x z) h
    rw [HomOp.rmul_diagMask] at he
    have hh : ∀ p ∈ (ProjTag.slot t.step).support, x p = positionZero := by
      by_contra hne
      simp only [hne, decide_false, Bool.false_eq_true, ite_false, zero_smul] at he
      exact hn he.symm
    rw [singleton_activePos_eq_support]
    exact hh
  · intro p hp
    by_contra he
    apply hn
    apply HomOp.entry_eq_zero_of_posD _ p _ i j x z (Ne.symm he)
    intro a
    have h := extraStepTest_positionComm k hΦ t p (.d a) hp
    simp only [positionDiagKind_eval, fullPositionEval, evalCommonOp_ofUniformPosMat, posD] at h ⊢
    exact h

private theorem extraStep_entry_read (hΦ : IsStructuralClean k X Y Φ) (t : ExtraStepTest)
    (x z : PosVec m₀) (h : t.Supports x z) :
    longOp k Φ t.slot t.src t.tgt x z =
      readExtraStepRelation k (Φ := Φ) t (z (slotPos1 t.step), z (slotPos2 t.step)) := by
  let S := Finset.univ \ t.interval.activePos
  have hs (p : Fin 26) : p ∈ S ↔ p ∉ t.interval.activePos := by simp [S]
  have hi (p : Fin 26) : p ∈ t.interval.activePos ↔ p = slotPos1 t.step ∨ p = slotPos2 t.step := by
    rw [singleton_activePos_eq_support]
    simp [ProjTag.support]
  have he := HomOp.entry_eq_zeroCoords_of_posColumns (longOp k Φ t.slot) S (by
    intro p hp a
    have h' := extraStepTest_positionComm k hΦ t p (positionColumnKind a) ((hs p).1 hp)
    simp only [positionColumnKind_eval, fullPositionEval, evalCommonOp_ofUniformPosMat] at h'
    exact h') t.src t.tgt x z (fun p hp ↦ (h.2 p ((hs p).1 hp)).symm)
  have hx : (fun p ↦ if p ∈ S then positionZero else x p) = posZero m₀_pos := by
    funext p
    change (if p ∈ S then positionZero else x p) = positionZero
    by_cases hp : p ∈ t.interval.activePos
    · rw [ite_eq_right (fun hS ↦ (hs p).1 hS hp)]
      exact h.1 _ hp
    · exact ite_eq_left ((hs p).2 hp)
  have hz : (fun p ↦ if p ∈ S then positionZero else z p) =
      slotOnlyPosVec t.step (z (slotPos1 t.step), z (slotPos2 t.step)) := by
    funext p
    by_cases hp : p ∈ t.interval.activePos
    · rw [ite_eq_right (fun hS ↦ (hs p).1 hS hp)]
      rcases (hi p).1 hp with rfl | rfl
      · simp [slotOnlyPosVec, Function.update_of_ne (slotPos1_ne_slotPos2 _ _)]
      · simp [slotOnlyPosVec]
    · rw [ite_eq_left ((hs p).2 hp), slotOnlyPosVec_apply_off t.step _ hp]
  rw [hx, hz] at he
  exact he

/-- Each extra step test is precisely the array of its recovered ordinary
maps. -/
theorem extraStepTest_read_array (hΦ : IsStructuralClean k X Y Φ) (t : ExtraStepTest)
    (i j : Vertex) (x z : PosVec m₀) :
    longOp k Φ t.slot i j x z =
      if hi : i = t.src then
        if hj : j = t.tgt then
          if t.Supports x z then hi.symm ▸ hj.symm ▸
            readExtraStepRelation k (Φ := Φ) t (z (slotPos1 t.step), z (slotPos2 t.step)) else 0
        else 0
      else 0 := by
  obtain ⟨hl, hr⟩ := extraStepTest_labelSupport k hΦ t
  have hlabel := HomOp.entry_labels k _ t.src t.tgt hl hr i j x z
  split
  · rename_i hi
    split
    · rename_i hj
      split
      · rename_i h
        subst i j
        exact extraStep_entry_read k hΦ t x z h
      · rename_i h
        by_contra hn
        exact h (extraStep_entry_coords k hΦ t i j x z hn)
    · rename_i hj
      by_contra hn
      exact hj (hlabel hn).2
  · rename_i hi
    by_contra hn
    exact hi (hlabel hn).1

/-- The ordinary relation represented by one output tag of an extra test. -/
@[expose] def ExtraStepTest.relation (t : ExtraStepTest) (y : Tag m₀) : ARel :=
  match t with
  | .incoming a v => .inl (.stepExtraIn a v y)
  | .outgoing a w => .inl (.stepExtraOut a w y)

theorem ExtraStepTest.relation_src (t : ExtraStepTest) (y : Tag m₀) : (t.relation y).src = t.src := by
  cases t <;> rfl

theorem ExtraStepTest.relation_tgt (t : ExtraStepTest) (y : Tag m₀) : (t.relation y).tgt = t.tgt := by
  cases t <;> rfl

private theorem relCommonOpOfExtraStep (t : ExtraStepTest) (i j : Vertex) (x z : PosVec m₀) :
    relCommonOpOfTest k t.testSlot i j x z =
      if hi : i = t.src then
        if hj : j = t.tgt then
          if t.Supports x z then
            hi.symm ▸ hj.symm ▸
              t.relation_src _ ▸ t.relation_tgt _ ▸
                RelPoly.single k (t.relation (z (slotPos1 t.step), z (slotPos2 t.step)))
          else 0
        else 0
      else 0 := by
  cases t with
  | incoming a v =>
    have he : (ExtraStepTest.incoming a v).Supports x z ↔
        (∀ p ∈ (StepInterval.singleton a).activePos, x p = ⟨0, m₀_pos⟩) ∧
          (∀ p ∉ (StepInterval.singleton a).activePos, z p = x p) := Iff.rfl
    by_cases hi : i = v.1 <;> by_cases hj : j = Vertex.line a.succ <;>
      simp only [ExtraStepTest.testSlot, ExtraStepTest.step, ExtraStepTest.relation,
        relCommonOpOfTest, he, hi, hj, dite_true, dite_false]
  | outgoing a w =>
    have he : (ExtraStepTest.outgoing a w).Supports x z ↔
        (∀ p ∈ (StepInterval.singleton a).activePos, x p = ⟨0, m₀_pos⟩) ∧
          (∀ p ∉ (StepInterval.singleton a).activePos, z p = x p) := Iff.rfl
    by_cases hi : i = Vertex.line a.castSucc <;> by_cases hj : j = w.1 <;>
      simp only [ExtraStepTest.testSlot, ExtraStepTest.step, ExtraStepTest.relation,
        relCommonOpOfTest, he, hi, hj, dite_true, dite_false]

/-- Agreement on the ordinary extra step relations gives agreement on both
extra step tests at every placement. -/
theorem extraStepTest_eq_substRelPullback (hΦ : IsStructuralClean k X Y Φ)
    (g : ARelAssign k X.toCRep Y.toCRep)
    (hg : ∀ (t : ExtraStepTest) (y : Tag m₀),
      t.relation_src y ▸ t.relation_tgt y ▸ g (t.relation y) = readExtraStepRelation k (Φ := Φ) t y)
    (t : ExtraStepTest) (P : LongInterval) :
    Φ (.inr (.longLineTest P t.testSlot)) = substRelPullback k X.toCRep Y.toCRep g (.inr (.longLineTest P t.testSlot)) := by
  apply test_eq_substRelPullback_of_array k hΦ.toIsPreLineClean
  funext i j x z
  rw [extraStepTest_read_array k hΦ t i j x z]
  unfold evalTestArray
  rw [relCommonOpOfExtraStep]
  split
  · rename_i hi
    subst i
    split
    · rename_i hj
      subst j
      by_cases h : t.Supports x z
      · simp only [ite_eq_left h, evalRelPoly_cast, evalRelPoly_single]
        exact (hg t (z (slotPos1 t.step), z (slotPos2 t.step))).symm
      · simp only [ite_eq_right h, evalRelPoly_zero]
    · simp only [evalRelPoly_zero]
  · simp only [evalRelPoly_zero]

end GorensteinSymmetry.Part1
