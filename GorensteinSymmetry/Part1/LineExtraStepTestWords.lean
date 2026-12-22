module

public import GorensteinSymmetry.Part1.LineKFamilySupports

/-! # Support and position commutations for the two extra step tests -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

/-- The two tests comparing a step with an adjacent extra matrix unit. -/
inductive ExtraStepTest
  | incoming (a : Fin 12) (v : InOutsideVertex)
  | outgoing (a : Fin 12) (w : OutOutsideVertex)

@[expose] def ExtraStepTest.step : ExtraStepTest → Fin 12
  | .incoming a _ | .outgoing a _ => a

abbrev ExtraStepTest.src : ExtraStepTest → Vertex
  | .incoming _ v => v.1
  | .outgoing a _ => .line a.castSucc

abbrev ExtraStepTest.tgt : ExtraStepTest → Vertex
  | .incoming a _ => .line a.succ
  | .outgoing _ w => w.1

abbrev ExtraStepTest.interval (t : ExtraStepTest) : StepInterval := .singleton t.step

@[expose] def ExtraStepTest.testSlot : ExtraStepTest → LongTestSlot b₀ m₀
  | .incoming a v => .inr (.testStepExtraIn a v)
  | .outgoing a w => .inr (.testStepExtraOut a w)

abbrev ExtraStepTest.slot (t : ExtraStepTest) : LongLawSlot b₀ m₀ := .inr t.testSlot

@[expose] def ExtraStepTest.tags : ExtraStepTest → List (Tag m₀)
  | .incoming a v => [tagStep (.singleton a), tagScalar (.extraIn v a.castSucc)]
  | .outgoing a w => [tagScalar (.extraOut a.succ w), tagStep (.singleton a)]

/-- The value of an extra step test in any fitting context. -/
theorem HasVal.extraStepTest (t : ExtraStepTest) (l r : List (Tag m₀)) (hc : l.length + 6 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ t.tags ++ r))
      (HomOp.lmul (evalTagList k Y.toCRep l)
        (HomOp.rmul (longOp k Φ t.slot) (evalTagList k X.toCRep r))) := by
  have hp : wordLawUnpad k (longLawWord t.slot) = FreeWordAlg.word k t.tags := by
    cases t <;> exact wordLawUnpad_singlePos_pad k _ (by simp)
  have h := HasVal.ofLong (k := k) (Φ := Φ) l r t.slot hc
  rwa [hp, FreeWordAlg.wrap_word] at h

private theorem HasVal.extraStepBase (t : ExtraStepTest) :
    HasVal k Φ (FreeWordAlg.word k t.tags) (longOp k Φ t.slot) := by
  simpa only [List.nil_append, List.append_nil, evalTagList_nil, HomOp.rmul_one, HomOp.one_lmul] using
    HasVal.extraStepTest k (Φ := Φ) t [] [] (by simp)

private theorem HasVal.extraStepLeft (t : ExtraStepTest) (y : Tag m₀) :
    HasVal k Φ (FreeWordAlg.word k ([y] ++ t.tags))
      (HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k y)) (longOp k Φ t.slot)) := by
  simpa only [List.append_nil, evalTagList_nil, evalTagList_cons, mul_one, HomOp.rmul_one] using
    HasVal.extraStepTest k (Φ := Φ) t [y] [] (by simp)

private theorem HasVal.extraStepRight (t : ExtraStepTest) (y : Tag m₀) :
    HasVal k Φ (FreeWordAlg.word k (t.tags ++ [y]))
      (HomOp.rmul (longOp k Φ t.slot) (X.toCRep.evalCommonOp (substTagOp k y))) := by
  simpa only [List.nil_append, evalTagList_nil, evalTagList_cons, mul_one, HomOp.one_lmul] using
    HasVal.extraStepTest k (Φ := Φ) t [] [y] (by simp)

/-- A singleton step absorbs its target label on the left. -/
theorem HasVal.singletonLabelLeft (hΦ : IsStructuralClean k X Y Φ) (a : Fin 12) (l r : List (Tag m₀))
    (hc : l.length + 8 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagLabelProj (.line a.succ), tagStep (.singleton a)] ++ r) -
      FreeWordAlg.word k (l ++ [tagStep (.singleton a)] ++ r)) 0 := by
  let S := LineSupportLaw.step a
  have hh := HasVal.supportAbsorbLeft k S.tag S.left S.right (HasVal.lineSupportZero k S (hΦ.long_zero k _)) l r hc
  simpa only [S, LineSupportLaw.tag, LineSupportLaw.left, LineSupportProj.tags, List.append_assoc,
    List.cons_append, List.nil_append, neg_sub, neg_zero] using hh.neg

/-- A singleton step absorbs its source label on the right. -/
theorem HasVal.singletonLabelRight (hΦ : IsStructuralClean k X Y Φ) (a : Fin 12) (l r : List (Tag m₀))
    (hc : l.length + 9 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagStep (.singleton a), tagLabelProj (.line a.castSucc)] ++ r) -
      FreeWordAlg.word k (l ++ [tagStep (.singleton a)] ++ r)) 0 := by
  let J := StepInterval.singleton a
  have h := HasVal.supportAbsorbRightFactor k (tagStep J) (tagLabelProj J.src) (.label J.tgt) (stepRightSupport J)
    (HasVal.stepSupportZero k J (fun b ↦ hΦ.long_zero k _) (fun {I} _ ↦ hΦ.long_zero k _))
    (HasVal.stepRightSupport_absorb_label k J) l r hc
  have hs : J.src = Vertex.line a.castSucc := congrArg Vertex.line (Fin.ext rfl)
  rw [hs] at h
  simpa only [J, neg_sub, neg_zero] using h.neg

/-- The old start and end labels support the two extra step tests. -/
theorem extraStepTest_labelSupport (hΦ : IsStructuralClean k X Y Φ) (t : ExtraStepTest) :
    let V := longOp k Φ t.slot
    HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagLabelProj t.tgt))) V = V ∧
      HomOp.rmul V (X.toCRep.evalCommonOp (substTagOp k (tagLabelProj t.src))) = V := by
  have h₀ := HasVal.extraStepBase k (Φ := Φ) t
  have h₁ := HasVal.extraStepLeft k (Φ := Φ) t (tagLabelProj t.tgt)
  have h₂ := HasVal.extraStepRight k (Φ := Φ) t (tagLabelProj t.src)
  refine ⟨h₁.eq_of_sub_zero hΦ.toIsPreLineClean h₀ ?_, h₂.eq_of_sub_zero hΦ.toIsPreLineClean h₀ ?_⟩
  · cases t with
    | incoming a v => exact HasVal.singletonLabelLeft k hΦ a [] [tagScalar (.extraIn v a.castSucc)] (by simp)
    | outgoing a w => exact HasVal.scalarLabelLeft k hΦ (.extraOut a.succ w) [] [tagStep (.singleton a)] (by simp)
  · cases t with
    | incoming a v => exact HasVal.scalarLabelRight k hΦ (.extraIn v a.castSucc) [tagStep (.singleton a)] [] (by simp)
    | outgoing a w => exact HasVal.singletonLabelRight k hΦ a [tagScalar (.extraOut a.succ w)] [] (by simp)

private theorem ExtraStepTest.length_tags (t : ExtraStepTest) : t.tags.length = 2 := by cases t <;> rfl

/-- Every position unit outside the step intertwines the value of the extra
step test. -/
theorem extraStepTest_positionComm (hΦ : IsStructuralClean k X Y Φ)
    (t : ExtraStepTest) (p : Fin 26) (u : PosUnitKind m₀) (hp : p ∉ t.interval.activePos) :
    HomOp.lmul (positionUnitEval k Y p u) (longOp k Φ t.slot) =
      HomOp.rmul (longOp k Φ t.slot) (positionUnitEval k X p u) := by
  let d := tagPosUnit p u
  have hm : ∀ y ∈ t.tags, CommutesWithZeroValue k Φ d y := by
    intro y hy
    have hs (s : ScalarArrowIdx) : CommutesWithZeroValue k Φ d (tagScalar s) := by
      intro l r hc
      have hh := CommutesWithZeroValue.positionUnit k (Φ := Φ) (fun t p u ↦ hΦ.long_zero k _) (.inl s) p u trivial l r hc
      simpa only [positionCommTag, neg_sub, neg_zero] using hh.neg
    have hG : CommutesWithZeroValue k Φ d (tagStep t.interval) := by
      intro l r hc
      have hh := CommutesWithZeroValue.positionUnit k (Φ := Φ) (fun t p u ↦ hΦ.long_zero k _) (.inr t.interval) p u hp l r hc
      simpa only [positionCommTag, neg_sub, neg_zero] using hh.neg
    cases t <;> simp only [ExtraStepTest.tags, List.mem_cons, List.not_mem_nil, or_false] at hy
    all_goals rcases hy with rfl | rfl
    all_goals first | exact hG | apply hs
  have h := HasVal.commuteWordZero k (Φ := Φ) d t.tags [] [] hm (by simp [t.length_tags])
  simp only [List.nil_append, List.append_nil] at h
  exact (HasVal.extraStepLeft k t d).eq_of_sub_zero hΦ.toIsPreLineClean (HasVal.extraStepRight k t d) h

/-- The extra step tests have first-vector input at their active slot. -/
theorem extraStepTest_inputSupport (hΦ : IsStructuralClean k X Y Φ) (t : ExtraStepTest) :
    let V := longOp k Φ t.slot
    HomOp.rmul V (X.toCRep.evalCommonOp (substTagOp k (tagProj (.slot t.step)))) = V := by
  have h₁ := HasVal.extraStepRight k (Φ := Φ) t (tagProj (.slot t.step))
  have h₂ := HasVal.extraStepBase k (Φ := Φ) t
  apply h₁.eq_of_sub_zero hΦ.toIsPreLineClean h₂
  have active (a : Fin 12) : (StepInterval.singleton a).hasSlot a = true := by
    simp [StepInterval.singleton, StepInterval.hasSlot]
  cases t with
  | incoming a v =>
    have hc := HasVal.scalarProjComm k hΦ (.extraIn v a.castSucc) (.slot a) [tagStep (.singleton a)] [] (by simp)
    have hi := HasVal.stepInputZero k (Φ := Φ) (.singleton a) a (active a) (fun b ↦ hΦ.long_zero k _)
      (fun {I} _ ↦ hΦ.long_zero k _) [] [tagScalar (.extraIn v a.castSucc)] (by simp)
    simp only [List.nil_append, List.append_nil, List.cons_append] at hc hi
    simpa only [ExtraStepTest.step, ExtraStepTest.tags, List.cons_append, List.nil_append, add_zero] using hc.trans hi
  | outgoing a w =>
    exact HasVal.stepInputZero k (.singleton a) a (active a) (fun b ↦ hΦ.long_zero k _)
      (fun {I} _ ↦ hΦ.long_zero k _) [tagScalar (.extraOut a.succ w)] [] (by simp)

end GorensteinSymmetry.Part1
