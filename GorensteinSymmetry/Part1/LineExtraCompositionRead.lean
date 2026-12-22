module

public import GorensteinSymmetry.Part1.LineExtraCompositionValues

/-! # Extracting ordinary equations from a step adjacent to a scalar product -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

/-- At the coordinates used to read a step, its evaluation is the ordinary
arrow with the displayed tag. -/
theorem evalStepEntry (Z : ARep k) (a : Fin 12) (y : Tag m₀) :
    Z.toCRep.evalCommonOp (substTagOp k (tagStep (.singleton a)))
      (.line a.castSucc) (.line a.succ) (posZero m₀_pos) (slotOnlyPosVec a y) =
    Z.toCRep.arrowMap (.step a y rfl rfl) := by
  rw [substTagOp_tagStep]
  change Z.toCRep.evalPoly (opStep k (.singleton a) (.line a.castSucc) (.line a.succ)
    (posZero m₀_pos) (slotOnlyPosVec a y)) = _
  rw [opStep_singleton_apply k a (posZero m₀_pos) (slotOnlyPosVec a y) (fun _ _ ↦ rfl) (fun p hp ↦ slotOnlyPosVec_apply_off a y hp),
    CRep.evalPoly_ofArrow]
  have htag : (slotOnlyPosVec a y (slotPos1 a), slotOnlyPosVec a y (slotPos2 a)) = y := by
    apply Prod.ext <;> simp [slotOnlyPosVec, slotPos1_ne_slotPos2]
  rw [htag]

theorem HomOp.lmul_scalarProduct_apply (hΦ : IsStructuralClean k X Y Φ)
    (T : EndOp k Y.X) (s₂ s₁ : ScalarArrowIdx) (h : s₁.tgt = s₂.src)
    (j : Vertex) (x z : PosVec m₀) :
    HomOp.lmul T (longOp k Φ (testKSlot (.dd s₂ s₁ h))) s₁.src j x z =
      (T s₂.tgt j x z).comp (readScalarProduct k (Φ := Φ) s₂ s₁ h) := by
  unfold HomOp.lmul
  rw [Finset.sum_eq_single s₂.tgt]
  · rw [Finset.sum_eq_single x]
    · simp only [testScalarScalar_read k hΦ, dite_true, ite_true]
    · intro y _ hn
      simp only [testScalarScalar_read k hΦ, dite_true, ite_eq_right (Ne.symm hn), LinearMap.comp_zero]
    · simp
  · intro i _ hn
    simp only [testScalarScalar_read k hΦ, dite_true, dite_eq_right hn, LinearMap.comp_zero, Finset.sum_const_zero]
  · simp

theorem HomOp.scalarProduct_rmul_apply (hΦ : IsStructuralClean k X Y Φ)
    (T : EndOp k X.X) (s₂ s₁ : ScalarArrowIdx) (h : s₁.tgt = s₂.src)
    (i : Vertex) (x z : PosVec m₀) :
    HomOp.rmul (longOp k Φ (testKSlot (.dd s₂ s₁ h))) T i s₂.tgt x z =
      (readScalarProduct k (Φ := Φ) s₂ s₁ h).comp (T i s₁.src x z) := by
  unfold HomOp.rmul
  rw [Finset.sum_eq_single s₁.src]
  · rw [Finset.sum_eq_single z]
    · simp only [testScalarScalar_read k hΦ, dite_true, ite_true]
    · intro y _ hn
      simp only [testScalarScalar_read k hΦ, dite_true, ite_eq_right hn, LinearMap.zero_comp]
    · simp
  · intro j _ hn
    simp only [testScalarScalar_read k hΦ, dite_eq_right hn, LinearMap.zero_comp, Finset.sum_const_zero]
  · simp

private theorem readCompoundScalar (s₂ s₁ : ScalarArrowIdx) (h : s₁.tgt = s₂.src) :
    readKComp k (Φ := Φ) (h ▸ s₁.level_lt) s₂.level_lt (s₂.toKUnit m₀) (h ▸ s₁.toKUnit m₀) =
      readScalarProduct k (Φ := Φ) s₂ s₁ h := by
  exact readKComp_of_pair k (Φ := Φ) (.scalar s₁) (.scalar s₂) h

/-- The ordinary incoming extra step equation with a preceding matrix unit. -/
theorem readOrdinaryAssignment_inExtraPrecomp (hΦ : IsStructuralClean k X Y Φ)
    (a : Fin 12) (e : KUnit m₀ .p .o) (y : Tag m₀) :
    RelExpr.evalAssign k (readOrdinaryAssignment k (Φ := Φ)) (inExtraPrecompExpr k a e y) = 0 := by
  let vp : InOutsideVertex := ⟨.p, Or.inl rfl⟩
  let vo : InOutsideVertex := ⟨.o, Or.inr rfl⟩
  let e₁ : ScalarArrowIdx := .outside ⟨.p, rfl⟩ ⟨.o, rfl⟩ (by decide) e.label
      ((outsideCoordEquiv m₀ rfl e.label).symm e.srcCoord)
      ((outsideCoordEquiv m₀ rfl e.label).symm e.dstCoord)
  let e₂ := ScalarArrowIdx.extraIn vo a.castSucc
  have he : e₁.toKUnit m₀ = e := by
    rcases e with ⟨i, α, β⟩
    simp [e₁, ScalarArrowIdx.toKUnit]
  let P := e = (KUnit.mk (.line a.castSucc) (.common ()) (.common ()) : KUnit m₀ .p .o)
  have hc := extraIn_o_comp?_iff a.castSucc e
  change (e₂.toKUnit m₀).comp? e = if P then some ((ScalarArrowIdx.extraIn vp a.castSucc).toKUnit m₀) else none at hc
  have hr : testKResultTag? (.dd e₂ e₁ rfl) =
      if P then some (tagScalar (.extraIn vp a.castSucc)) else none := by
    by_cases hP : P
    · rw [ite_eq_left hP] at hc ⊢
      exact testKResultTag_scalar_some e₂ e₁ (.extraIn vp a.castSucc) rfl rfl rfl (by simpa only [he] using hc)
    · rw [ite_eq_right hP] at hc ⊢
      exact testKResultTag_scalar_none e₂ e₁ rfl (by simpa only [he] using hc)
  have hv := extraIncoming_comp_value k hΦ a e₁ rfl vp P hr
  have h := congrArg (fun M : HomOp k X.X Y.X ↦ M .p (.line a.succ) (posZero m₀_pos) (slotOnlyPosVec a y)) hv
  let x := posZero m₀_pos
  let z := slotOnlyPosVec a y
  change HomOp.rmul (longOp k Φ (ExtraStepTest.incoming a vo).slot)
      (X.toCRep.evalCommonOp (substTagOp k (tagScalar e₁))) e₁.src (.line a.succ) x z =
    HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagStep (.singleton a))))
      (longOp k Φ (testKSlot (.dd e₂ e₁ rfl))) e₁.src (.line a.succ) x z +
    (if P then longOp k Φ (ExtraStepTest.incoming a vp).slot else 0) .p (.line a.succ) x z at h
  rw [HomOp.rmul_scalar_apply, HomOp.lmul_scalarProduct_apply k hΦ] at h
  change _ = (Y.toCRep.evalCommonOp (substTagOp k (tagStep (.singleton a)))
      (.line a.castSucc) (.line a.succ) (posZero m₀_pos) (slotOnlyPosVec a y)).comp _ + _ at h
  rw [evalStepEntry] at h
  rw [← readCompoundScalar k e₂ e₁ rfl, he] at h
  unfold inExtraPrecompExpr
  rw [map_sub, map_add, RelExpr.evalAssign_single, RelExpr.evalAssign_single]
  simp only [CPath.single, CRep.evalPath, LinearMap.comp_id, LinearMap.id_comp]
  apply sub_eq_zero.mpr
  by_cases hP : P
  · rw [ite_eq_left hP] at h ⊢
    simp only [RelExpr.evalAssign_single, CRep.evalPath, LinearMap.comp_id, LinearMap.id_comp]
    exact h
  · rw [ite_eq_right hP] at h ⊢
    simp only [map_zero, Pi.zero_apply, add_zero] at h ⊢
    exact h

/-- The ordinary outgoing extra step equation with a following matrix unit. -/
theorem readOrdinaryAssignment_outExtraPostcomp (hΦ : IsStructuralClean k X Y Φ)
    (a : Fin 12) (e : KUnit m₀ .q .t) (y : Tag m₀) :
    RelExpr.evalAssign k (readOrdinaryAssignment k (Φ := Φ)) (outExtraPostcompExpr k a e y) = 0 := by
  let wq : OutOutsideVertex := ⟨.q, Or.inl rfl⟩
  let wt : OutOutsideVertex := ⟨.t, Or.inr rfl⟩
  let e₂ : ScalarArrowIdx := .outside ⟨.q, rfl⟩ ⟨.t, rfl⟩ (by decide) e.label
      ((outsideCoordEquiv m₀ rfl e.label).symm e.srcCoord)
      ((outsideCoordEquiv m₀ rfl e.label).symm e.dstCoord)
  let e₁ := ScalarArrowIdx.extraOut a.succ wq
  have he : e₂.toKUnit m₀ = e := by
    rcases e with ⟨i, α, β⟩
    simp [e₂, ScalarArrowIdx.toKUnit]
  let P := e = (KUnit.mk (.line a.succ) (.common ()) (.common ()) : KUnit m₀ .q .t)
  have hc := extraOut_q_comp?_iff a.succ e
  change e.comp? (e₁.toKUnit m₀) = if P then some ((ScalarArrowIdx.extraOut a.succ wt).toKUnit m₀) else none at hc
  have hr : testKResultTag? (.dd e₂ e₁ rfl) =
      if P then some (tagScalar (.extraOut a.succ wt)) else none := by
    by_cases hP : P
    · rw [ite_eq_left hP] at hc ⊢
      exact testKResultTag_scalar_some e₂ e₁ (.extraOut a.succ wt) rfl rfl rfl (by simpa only [he] using hc)
    · rw [ite_eq_right hP] at hc ⊢
      exact testKResultTag_scalar_none e₂ e₁ rfl (by simpa only [he] using hc)
  have hv := extraOutgoing_comp_value k hΦ a e₂ rfl wt P hr
  have h := congrArg (fun M : HomOp k X.X Y.X ↦ M (.line a.castSucc) .t (posZero m₀_pos) (slotOnlyPosVec a y)) hv
  let x := posZero m₀_pos
  let z := slotOnlyPosVec a y
  change HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagScalar e₂)))
      (longOp k Φ (ExtraStepTest.outgoing a wq).slot) (.line a.castSucc) e₂.tgt x z =
    HomOp.rmul (longOp k Φ (testKSlot (.dd e₂ e₁ rfl)))
      (X.toCRep.evalCommonOp (substTagOp k (tagStep (.singleton a)))) (.line a.castSucc) e₂.tgt x z +
    (if P then longOp k Φ (ExtraStepTest.outgoing a wt).slot else 0) (.line a.castSucc) .t x z at h
  rw [HomOp.scalar_lmul_apply, HomOp.scalarProduct_rmul_apply k hΦ] at h
  change _ = LinearMap.comp _ (X.toCRep.evalCommonOp (substTagOp k (tagStep (.singleton a)))
      (.line a.castSucc) (.line a.succ) (posZero m₀_pos) (slotOnlyPosVec a y)) + _ at h
  rw [evalStepEntry] at h
  rw [← readCompoundScalar k e₂ e₁ rfl, he] at h
  unfold outExtraPostcompExpr
  rw [map_sub, map_add, RelExpr.evalAssign_single, RelExpr.evalAssign_single]
  simp only [CPath.single, CRep.evalPath, LinearMap.comp_id, LinearMap.id_comp]
  apply sub_eq_zero.mpr
  by_cases hP : P
  · rw [ite_eq_left hP] at h ⊢
    simp only [RelExpr.evalAssign_single, CRep.evalPath, LinearMap.comp_id, LinearMap.id_comp]
    exact h
  · rw [ite_eq_right hP] at h ⊢
    simp only [map_zero, Pi.zero_apply, add_zero] at h ⊢
    exact h

end GorensteinSymmetry.Part1
