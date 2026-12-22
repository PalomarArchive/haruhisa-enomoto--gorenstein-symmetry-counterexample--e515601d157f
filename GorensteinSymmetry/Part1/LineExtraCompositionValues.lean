module

public import GorensteinSymmetry.Part1.LineExtraOverlapIdentity

/-! # Comparing the two reductions of an extra step and a scalar product -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

/-- The result tag of a zero scalar product is absent. -/
theorem testKResultTag_scalar_none (s₂ s₁ : ScalarArrowIdx) (h : s₁.tgt = s₂.src)
    (hc : (s₂.toKUnit m₀).comp? (h ▸ s₁.toKUnit m₀) = none) :
    testKResultTag? (.dd s₂ s₁ h) = none := by
  simp only [testKResultTag?, hc]

/-- The result tag of a nonzero scalar product is its ordinary product tag. -/
theorem testKResultTag_scalar_some (s₂ s₁ s : ScalarArrowIdx) (h : s₁.tgt = s₂.src)
    (hs : s.src = s₁.src) (ht : s.tgt = s₂.tgt)
    (hc : (s₂.toKUnit m₀).comp? (h ▸ s₁.toKUnit m₀) = some (hs ▸ ht ▸ s.toKUnit m₀)) :
    testKResultTag? (.dd s₂ s₁ h) = some (tagScalar s) := by
  simp only [testKResultTag?, hc, scalarTag?,
    KUnitClass.ofKUnit_transport hs ht _ s.level_lt, KUnitClass.ofKUnit_scalar]

/-- Incoming reduction on the three-letter word, with the optional last test
accounting for the product of the two scalars. -/
theorem extraIncoming_comp_value (hΦ : IsStructuralClean k X Y Φ) (a : Fin 12)
    (s : ScalarArrowIdx) (hs : s.tgt = .o) (v : InOutsideVertex) (P : Prop) [Decidable P]
    (hresult : testKResultTag? (.dd (.extraIn ⟨.o, Or.inr rfl⟩ a.castSucc) s hs) =
      if P then some (tagScalar (.extraIn v a.castSucc)) else none) :
    HomOp.rmul (longOp k Φ (ExtraStepTest.incoming a ⟨.o, Or.inr rfl⟩).slot)
        (X.toCRep.evalCommonOp (substTagOp k (tagScalar s))) =
      HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagStep (.singleton a))))
        (longOp k Φ (testKSlot (.dd (.extraIn ⟨.o, Or.inr rfl⟩ a.castSucc) s hs))) +
      (if P then longOp k Φ (ExtraStepTest.incoming a v).slot else 0) := by
  let o : InOutsideVertex := ⟨.o, Or.inr rfl⟩
  let t : TestKIdx := .dd (.extraIn o a.castSucc) s hs
  let g := tagStep (.singleton a)
  have hl := HasVal.extraStepTest k (Φ := Φ) (.incoming a o) [] [tagScalar s] (by simp)
  have hr := HasVal.testK k (Φ := Φ) t [g] [] (by simp)
  have hb := HasVal.extraStepTest k (Φ := Φ) (.incoming a v) [] [] (by simp)
  change testKResultTag? t = _ at hresult
  rw [hresult] at hr
  simp only [ExtraStepTest.tags, testKLeftTags, o, t, g, List.nil_append, List.append_nil, List.cons_append,
    evalTagList_nil, evalTagList_cons, mul_one, HomOp.rmul_one, HomOp.one_lmul] at hl hr hb
  by_cases he : P
  · simp only [he, ite_true, Option.elim] at hr ⊢
    have hv := hr.add hb
    rw [sub_add_cancel] at hv
    exact hl.eq_of_same_poly hΦ.toIsPreLineClean hv
  · simp only [he, ite_false, Option.elim, sub_zero, add_zero] at hr ⊢
    exact hl.eq_of_same_poly hΦ.toIsPreLineClean hr

/-- Outgoing reduction on a scalar product followed by an extra step. -/
theorem extraOutgoing_comp_value (hΦ : IsStructuralClean k X Y Φ) (a : Fin 12)
    (s : ScalarArrowIdx) (hs : .q = s.src) (w : OutOutsideVertex) (P : Prop) [Decidable P]
    (hresult : testKResultTag? (.dd s (.extraOut a.succ ⟨.q, Or.inl rfl⟩) hs) =
      if P then some (tagScalar (.extraOut a.succ w)) else none) :
    HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagScalar s)))
        (longOp k Φ (ExtraStepTest.outgoing a ⟨.q, Or.inl rfl⟩).slot) =
      HomOp.rmul (longOp k Φ (testKSlot (.dd s (.extraOut a.succ ⟨.q, Or.inl rfl⟩) hs)))
        (X.toCRep.evalCommonOp (substTagOp k (tagStep (.singleton a)))) +
      (if P then longOp k Φ (ExtraStepTest.outgoing a w).slot else 0) := by
  let q : OutOutsideVertex := ⟨.q, Or.inl rfl⟩
  let t : TestKIdx := .dd s (.extraOut a.succ q) hs
  let g := tagStep (.singleton a)
  have hl := HasVal.extraStepTest k (Φ := Φ) (.outgoing a q) [tagScalar s] [] (by simp)
  have hr := HasVal.testK k (Φ := Φ) t [] [g] (by simp)
  have hb := HasVal.extraStepTest k (Φ := Φ) (.outgoing a w) [] [] (by simp)
  change testKResultTag? t = _ at hresult
  rw [hresult] at hr
  simp only [ExtraStepTest.tags, testKLeftTags, q, t, g, List.nil_append, List.append_nil, List.cons_append,
    evalTagList_nil, evalTagList_cons, mul_one, HomOp.rmul_one, HomOp.one_lmul] at hl hr hb
  by_cases he : P
  · simp only [he, ite_true, Option.elim] at hr ⊢
    have hv := hr.add hb
    rw [sub_add_cancel] at hv
    exact hl.eq_of_same_poly hΦ.toIsPreLineClean hv
  · simp only [he, ite_false, Option.elim, sub_zero, add_zero] at hr ⊢
    exact hl.eq_of_same_poly hΦ.toIsPreLineClean hr

end GorensteinSymmetry.Part1
