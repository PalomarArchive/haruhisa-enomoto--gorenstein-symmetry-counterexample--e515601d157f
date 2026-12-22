module

public import GorensteinSymmetry.Part1.LineExtraCompositionRead

/-! # Overlap between a common incoming column and an extra outgoing unit -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

/-- The two extractor letters at a step. -/
@[expose] def stepExtractors (a : Fin 12) (y : Tag m₀) : List (Tag m₀) :=
  [tagF (slotPos1 a) y.1, tagF (slotPos2 a) y.2]

theorem CommutesWithZeroValue.scalar_tagF (hΦ : IsStructuralClean k X Y Φ)
    (s : ScalarArrowIdx) (p : Fin 26) (y : Fin m₀) :
    CommutesWithZeroValue k Φ (tagScalar s) (tagF p y) := by
  rw [tagF_eq_posUnit]
  exact CommutesWithZeroValue.positionUnit k (fun t p u ↦ hΦ.long_zero k (.inl (t, p, u))) (.inl s) p (positionRowKind y) trivial

/-- The contribution from a product test on the right of a constant-action
test, using its zero, one-letter, or two-letter specialization. -/
@[expose] def constantStepRightValue (t : ConstantStepTest) (M : HomOp k X.X Y.X) : HomOp k X.X Y.X :=
  match t.right with
  | none => 0
  | some [_] => M
  | some _ => HomOp.rmul M (X.toCRep.evalCommonOp (substTagOp k t.tag.1))

/-- The two reductions of the word with an incoming column, a step, the
extractors and an extra outgoing unit agree. -/
theorem constantOutgoing_overlap_value (hΦ : IsStructuralClean k X Y Φ)
    (t : ConstantStepTest) (w : OutOutsideVertex) :
    let s := ScalarArrowIdx.extraOut t.step.succ w
    let K := TestKIdx.exOut_b t.step.succ w ⟨t.base, t.step.succ⟩ rfl
    HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagScalar s))) (longOp k Φ t.slot) +
        constantStepRightValue k t (longOp k Φ (testKSlot K)) =
      HomOp.lmul (evalTagList k Y.toCRep (stepExtractors t.step t.tag.1))
        (HomOp.rmul (longOp k Φ (ExtraStepTest.outgoing t.step w).slot)
          (X.toCRep.evalCommonOp (substTagOp k (tagRow ⟨t.base, t.step.castSucc⟩)))) := by
  dsimp only
  let s := ScalarArrowIdx.extraOut t.step.succ w
  let K := TestKIdx.exOut_b t.step.succ w ⟨t.base, t.step.succ⟩ rfl
  let F := stepExtractors t.step t.tag.1
  let G := tagStep (.singleton t.step)
  let B := tagRow ⟨t.base, t.step.castSucc⟩
  let W := FreeWordAlg.word k
  have hL := HasVal.constantStepTest k (Φ := Φ) t [tagScalar s] [] (by simp)
  have hR := HasVal.extraStepTest k (Φ := Φ) (.outgoing t.step w) F [B] (by simp [F, stepExtractors])
  have hmove := HasVal.commuteWordZero k (Φ := Φ) (tagScalar s) F [] [G, B]
    (by
      simp only [F, stepExtractors, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl) <;> exact CommutesWithZeroValue.scalar_tagF k hΦ _ _ _) (by simp [F, stepExtractors])
  have hleft : t.left = F ++ [G, B] := rfl
  simp only [hleft, List.nil_append, List.append_nil, List.cons_append, List.append_assoc, evalTagList_cons,
    evalTagList_nil, mul_one, HomOp.rmul_one] at hL hR hmove
  have hK : HasVal k Φ (t.right.elim 0 (fun u ↦ W (tagScalar s :: u)))
      (constantStepRightValue k t (longOp k Φ (testKSlot K))) := by
    cases hr : t.right with
    | none =>
      simp only [hr, constantStepRightValue, Option.elim]
      exact HasVal.zero
    | some r =>
      rcases t.right_shape r hr with rfl | rfl
      · have h := HasVal.testK k (Φ := Φ) K [] [] (by simp)
        simpa only [constantStepRightValue, hr, Option.elim, K, testKResultTag?, sub_zero, testKLeftTags, s,
          List.nil_append, List.append_nil, evalTagList_nil, HomOp.rmul_one, HomOp.one_lmul] using h
      · have h := HasVal.testK k (Φ := Φ) K [] [t.tag.1] (by simp)
        simpa only [constantStepRightValue, hr, Option.elim, K, testKResultTag?, sub_zero, testKLeftTags, s,
          List.nil_append, List.cons_append, evalTagList_cons, evalTagList_nil, mul_one, HomOp.one_lmul] using h
  have h := hL.add hK
  rw [sub_add_cancel] at h
  simp only [ExtraStepTest.tags, s, G, B, List.cons_append, List.nil_append] at hR hmove
  have hv := hmove.add hR
  rw [zero_add, sub_add_cancel] at hv
  exact h.eq_of_same_poly hΦ.toIsPreLineClean hv

end GorensteinSymmetry.Part1
