module

public import GorensteinSymmetry.Part1.OrdinaryAssignmentRead

/-! # Reading scalar operators acting on common-block values -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k}

set_option maxRecDepth 12000

/-- A scalar tag evaluates the old matrix unit and preserves the position
coordinate. -/
theorem evalScalarEntry (Z : ARep k) (s : ScalarArrowIdx) (i j : Vertex) (x z : PosVec m₀) :
    Z.toCRep.evalCommonOp (substTagOp k (tagScalar s)) i j x z =
      if hi : i = s.src then
        if hj : j = s.tgt then
          if x = z then hi.symm ▸ hj.symm ▸
            Z.toCRep.arrowMap (.kUnit s.level_lt (s.toKUnit m₀)) else 0
        else 0
      else 0 := by
  rw [substTagOp_tagScalar]
  change Z.toCRep.evalPoly (opScalar k s i j x z) = _
  unfold opScalar
  split
  · rename_i hi
    subst i
    split
    · rename_i hj
      subst j
      by_cases h : x = z <;> simp [h, CRep.evalPoly_ofArrow]
    · simp
  · simp

/-- At its target label, a scalar acts on the value by the old arrow. -/
theorem HomOp.scalar_lmul_apply (M : HomOp k X.X Y.X) (s : ScalarArrowIdx) (i : Vertex)
    (x z : PosVec m₀) :
    HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagScalar s))) M i s.tgt x z =
      (Y.toCRep.arrowMap (.kUnit s.level_lt (s.toKUnit m₀))).comp (M i s.src x z) := by
  unfold HomOp.lmul
  rw [Finset.sum_eq_single s.src]
  · rw [Finset.sum_eq_single z]
    · simp only [evalScalarEntry, dite_true, ite_true]
    · intro y _ hn
      simp only [evalScalarEntry, dite_true, ite_eq_right hn, LinearMap.zero_comp]
    · simp
  · intro j _ hn
    simp only [evalScalarEntry, dite_eq_right hn, LinearMap.zero_comp, Finset.sum_const_zero]
  · simp

/-- At its source label, right multiplication by a scalar acts by the
old arrow and keeps the source position. -/
theorem HomOp.rmul_scalar_apply (M : HomOp k X.X Y.X) (s : ScalarArrowIdx) (j : Vertex)
    (x z : PosVec m₀) :
    HomOp.rmul M (X.toCRep.evalCommonOp (substTagOp k (tagScalar s))) s.src j x z =
      (M s.tgt j x z).comp (X.toCRep.arrowMap (.kUnit s.level_lt (s.toKUnit m₀))) := by
  unfold HomOp.rmul
  rw [Finset.sum_eq_single s.tgt]
  · rw [Finset.sum_eq_single x]
    · simp only [evalScalarEntry, dite_true, ite_true]
    · intro y _ hn
      simp only [evalScalarEntry, dite_true, ite_eq_right (Ne.symm hn), LinearMap.comp_zero]
    · simp
  · intro i _ hn
    simp only [evalScalarEntry, dite_true, dite_eq_right hn, LinearMap.comp_zero, Finset.sum_const_zero]
  · simp

end GorensteinSymmetry.Part1
