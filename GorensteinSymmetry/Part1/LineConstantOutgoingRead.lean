module

public import GorensteinSymmetry.Part1.LineConstantOutgoingValues

/-! # Reading the ordinary common-input and extra-output overlap equation -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

/-- The extractor pair reads the entry at the given step tag. -/
theorem HomOp.extractors_lmul_apply (M : HomOp k X.X Y.X) (a : Fin 12) (y : Tag m₀)
    (i j : Vertex) (x : PosVec m₀) :
    HomOp.lmul (evalTagList k Y.toCRep (stepExtractors a y)) M i j x (posZero m₀_pos) =
      M i j x (slotOnlyPosVec a y) := by
  simp only [stepExtractors, evalTagList_cons, evalTagList_nil, mul_one]
  rw [HomOp.lmul_assoc, substTagOp_tagF, evalCommonOp_ofUniformPosMat, posF, HomOp.posUnit_lmul]
  rw [ite_eq_left (show posZero m₀_pos (slotPos1 a) = ⟨0, m₀_pos⟩ from rfl), substTagOp_tagF, evalCommonOp_ofUniformPosMat, posF, HomOp.posUnit_lmul]
  rw [ite_eq_left (by simp [Function.update_of_ne (Ne.symm (slotPos1_ne_slotPos2 a a)), posZero])]
  rfl

/-- An incoming row carries the ordinary input arrow at its first output
coordinate. -/
theorem evalRowEntry (Z : ARep k) (f : InFamIdx) (i j : Vertex) (x z : PosVec m₀) :
    Z.toCRep.evalCommonOp (substTagOp k (tagRow f)) i j x z =
      if hi : i = f.base.v.1 then
        if hj : j = .line f.a then
          if z = posZero m₀_pos then hi.symm ▸ hj.symm ▸
            Z.toCRep.arrowMap (.kUnit (f.base.v.level_lt_line f.a)
              (f.toKUnit m₀ ((hIdxEquivPos m₀).symm x))) else 0
        else 0
      else 0 := by
  rw [substTagOp_tagRow]
  change Z.toCRep.evalPoly (opRow k f i j x z) = _
  unfold opRow
  split
  · rename_i hi
    subst i
    split
    · rename_i hj
      subst j
      by_cases hz : z = posZero m₀_pos <;> simp [hz, CRep.evalPoly_ofArrow]
    · simp
  · simp

theorem HomOp.rmul_row_apply (M : HomOp k X.X Y.X) (f : InFamIdx) (j : Vertex)
    (h : HIdx m₀) (z : PosVec m₀) :
    HomOp.rmul M (X.toCRep.evalCommonOp (substTagOp k (tagRow f)))
        f.base.v.1 j (hIdxEquivPos m₀ h) z =
      (M (.line f.a) j (posZero m₀_pos) z).comp
        (X.toCRep.arrowMap (.kUnit (f.base.v.level_lt_line f.a) (f.toKUnit m₀ h))) := by
  unfold HomOp.rmul
  rw [Finset.sum_eq_single (.line f.a)]
  · rw [Finset.sum_eq_single (posZero m₀_pos)]
    · simp only [evalRowEntry, dite_true, ite_true, Equiv.symm_apply_apply]
    · intro x _ hx
      simp only [evalRowEntry, dite_true, ite_eq_right hx, LinearMap.comp_zero]
    · simp
  · intro v _ hv
    simp only [evalRowEntry, dite_true, dite_eq_right hv, LinearMap.comp_zero, Finset.sum_const_zero]
  · simp

/-- On a fixed input label, a constant letter acts by its old coefficient
matrix. -/
theorem HomOp.rmul_const_apply (M : HomOp k X.X Y.X) (κ : {y : Tag m₀ // isConstTag y = true})
    (i j : Vertex) (h : HIdx m₀) (z : PosVec m₀) :
    HomOp.rmul M (X.toCRep.evalCommonOp (substTagOp k κ.1)) i j (hIdxEquivPos m₀ h) z =
      ∑ h' : HIdx m₀, constAction k i κ.1 h' h • M i j (hIdxEquivPos m₀ h') z := by
  rw [substTagOp_of_isConst k κ.2, evalCommonOp_ofPosMat, HomOp.rmul_ofPosMat]
  symm
  exact Fintype.sum_equiv (hIdxEquivPos m₀) _ _ (fun h' ↦ by rw [constAction_apply])

/-- The right specialization of the constant test agrees at its original
input label with right multiplication by the constant letter. -/
theorem constantStepRightValue_apply (t : ConstantStepTest) (M : HomOp k X.X Y.X)
    (i j : Vertex) (h : HIdx m₀) (z : PosVec m₀) :
    constantStepRightValue k t M i j (hIdxEquivPos m₀ h) z =
      ∑ h' : HIdx m₀, constAction k t.base.label t.tag.1 h' h • M i j (hIdxEquivPos m₀ h') z := by
  cases hd : decodeTag t.tag.1 with
  | none =>
    simp only [constantStepRightValue, ConstantStepTest.right, hd, Pi.zero_apply, constAction_apply]
    have hz : constPosMat k t.base.label t.tag.1 = 0 := by
      unfold constPosMat
      rw [hd]
    simp only [hz, Matrix.zero_apply, zero_smul, Finset.sum_const_zero]
  | some n =>
    have hu (h' : isUniformConstTag t.tag.1 = true) :
        HomOp.rmul M (X.toCRep.evalCommonOp (substTagOp k t.tag.1)) i j (hIdxEquivPos m₀ h) z =
          ∑ h' : HIdx m₀, constAction k t.base.label t.tag.1 h' h •
            M i j (hIdxEquivPos m₀ h') z := by
      simp only [HomOp.rmul_const_apply k M t.tag i j h z, constAction_apply,
        constPosMat_uniform k i t.base.label h']
    have hc := t.tag.2
    unfold isConstTag at hc
    rw [hd] at hc
    rcases n with c | c
    · cases c
      all_goals try exact Bool.noConfusion hc
      all_goals try
        solve
        | simp only [constantStepRightValue, ConstantStepTest.right, hd]
          apply hu
          unfold isUniformConstTag
          rw [hd]
          exact hc
      case labelProj v =>
        have hm : constPosMat k t.base.label t.tag.1 = if v = t.base.label then 1 else 0 := by
          unfold constPosMat
          rw [hd]
          rfl
        simp only [constantStepRightValue, ConstantStepTest.right, hd, constAction_apply, hm]
        by_cases hv : v = t.base.label
        · simp only [hv, ite_true]
          rw [Finset.sum_eq_single h]
          · simp
          · intro h' _ hn
            have hh : hIdxEquivPos m₀ h' ≠ hIdxEquivPos m₀ h :=
              fun he ↦ hn ((hIdxEquivPos m₀).injective he)
            simp [hh]
          · simp
        · simp [hv]
    · simp only [constantStepRightValue, ConstantStepTest.right, hd]
      apply hu
      unfold isUniformConstTag
      rw [hd]
      exact hc

/-- The common-input/extra-output overlap identity holds for every
recovered ordinary assignment. -/
theorem readOrdinaryAssignment_constExtraOutOverlap (hΦ : IsStructuralClean k X Y Φ)
    (a : Fin 12) (base : InFamBase) (h : HIdx m₀) (w : OutOutsideVertex)
    (κ : {y : Tag m₀ // isConstTag y = true}) :
    RelExpr.evalAssign k (readOrdinaryAssignment k (Φ := Φ)) (constExtraOutOverlapExpr k a base h w κ) = 0 := by
  let t : ConstantStepTest := ⟨a, base, κ⟩
  let s := ScalarArrowIdx.extraOut a.succ w
  let b : InFamIdx := ⟨base, a.castSucc⟩
  let K : TestKIdx := .exOut_b a.succ w ⟨base, a.succ⟩ rfl
  let V := longOp k Φ (testKSlot K)
  let p := posZero m₀_pos
  let x := hIdxEquivPos m₀ h
  have hv := constantOutgoing_overlap_value k hΦ t w
  have he := congrArg (fun M : HomOp k X.X Y.X ↦ M base.v.1 w.1 x p) hv
  change HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagScalar s))) (longOp k Φ t.slot)
        base.v.1 s.tgt x p + constantStepRightValue k t V base.v.1 w.1 x p =
    HomOp.lmul (evalTagList k Y.toCRep (stepExtractors a κ.1))
      (HomOp.rmul (longOp k Φ (ExtraStepTest.outgoing a w).slot)
        (X.toCRep.evalCommonOp (substTagOp k (tagRow b)))) b.base.v.1 w.1 x p at he
  rw [HomOp.scalar_lmul_apply, constantStepRightValue_apply, HomOp.extractors_lmul_apply, HomOp.rmul_row_apply] at he
  have hread (h' : HIdx m₀) :
      V base.v.1 w.1 (hIdxEquivPos m₀ h') p =
        readKComp k (Φ := Φ) (base.v.level_lt_line a.succ) s.level_lt
          (s.toKUnit m₀) (InFamIdx.toKUnit m₀ ⟨base, a.succ⟩ h') := by
    exact (readKComp_of_pair k (Φ := Φ) (.inFam ⟨base, a.succ⟩ h') (.scalar s) rfl).symm
  change _ + (∑ h' : HIdx m₀, constAction k base.label κ.1 h' h •
      V base.v.1 w.1 (hIdxEquivPos m₀ h') p) = _ at he
  simp_rw [hread] at he
  unfold constExtraOutOverlapExpr
  rw [map_sub, map_add, RelExpr.evalAssign_single, RelExpr.evalAssign_single, map_sum]
  simp only [map_smul, RelExpr.evalAssign_single, CPath.single, CRep.evalPath, LinearMap.comp_id,
    LinearMap.id_comp, readOrdinaryAssignment]
  exact sub_eq_zero.mpr he

end GorensteinSymmetry.Part1
