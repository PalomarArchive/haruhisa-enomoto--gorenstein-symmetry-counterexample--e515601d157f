module

public import GorensteinSymmetry.Part1.LineKFamilySupports

/-! # Reading all matrix-unit product-test entries -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

/-- Entries on the first output vector are the entire image of a value
absorbed on the left by the projection onto that vector. -/
theorem HomOp.entry_zero_of_leftStar (M : HomOp k X.X Y.X)
    (h : HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagProj .star))) M = M)
    (i j : Vertex) (x z : PosVec m₀) (hz : z ≠ posZero m₀_pos) : M i j x z = 0 := by
  rw [evalTagProj_mask k Y] at h
  have hh := congrArg (fun N : HomOp k X.X Y.X ↦ N i j x z) h
  rw [HomOp.diagMask_lmul] at hh
  have hn : ¬ ∀ p ∈ ProjTag.star.support, z p = positionZero := by
    intro h
    exact hz (funext fun p ↦ h p (Finset.mem_univ _))
  simp only [hn, decide_false, Bool.false_eq_true, ite_false, zero_smul] at hh
  exact hh.symm

/-- Entries on the first input vector determine a value absorbed on the
right by the projection onto that vector. -/
theorem HomOp.entry_zero_of_rightStar (M : HomOp k X.X Y.X)
    (h : HomOp.rmul M (X.toCRep.evalCommonOp (substTagOp k (tagProj .star))) = M)
    (i j : Vertex) (x z : PosVec m₀) (hx : x ≠ posZero m₀_pos) : M i j x z = 0 := by
  rw [evalTagProj_mask k X] at h
  have hh := congrArg (fun N : HomOp k X.X Y.X ↦ N i j x z) h
  rw [HomOp.rmul_diagMask] at hh
  have hn : ¬ ∀ p ∈ ProjTag.star.support, x p = positionZero := by
    intro h
    exact hx (funext fun p ↦ h p (Finset.mem_univ _))
  simp only [hn, decide_false, Bool.false_eq_true, ite_false, zero_smul] at hh
  exact hh.symm

/-- Position-coordinate restrictions of the six matrix-unit product families. -/
@[expose] def TestKIdx.supportsEntry (t : TestKIdx) (x z : PosVec m₀) : Prop :=
  match t with
  | .dd _ _ _ => x = z
  | .b_d _ _ _ | .exOut_b _ _ _ _ => z = posZero m₀_pos
  | .d_c _ _ _ | .c_exIn _ _ _ _ => x = posZero m₀_pos
  | .c_b _ _ _ => True

noncomputable instance (t : TestKIdx) (x z : PosVec m₀) : Decidable (t.supportsEntry x z) :=
  Classical.dec _

/-- The recovered map at a supported entry of a product test. -/
@[expose] def readKProduct (t : TestKIdx) (x z : PosVec m₀) : X.X t.sourceLabel →ₗ[k] Y.X t.targetLabel :=
  let x' := match t with
    | .dd _ _ _ | .d_c _ _ _ | .c_exIn _ _ _ _ => posZero m₀_pos
    | _ => x
  let z' := match t with
    | .dd _ _ _ | .b_d _ _ _ | .exOut_b _ _ _ _ => posZero m₀_pos
    | _ => z
  longOp k Φ (testKSlot t) t.sourceLabel t.targetLabel x' z'

/-- Every matrix-unit product test is determined by its old input and
output coordinates and the maps read from its supported entries. -/
theorem testKValue_read_array (hΦ : IsStructuralClean k X Y Φ) (t : TestKIdx)
    (i j : Vertex) (x z : PosVec m₀) :
    longOp k Φ (testKSlot t) i j x z =
      if hi : i = t.sourceLabel then
        if hj : j = t.targetLabel then
          if t.supportsEntry x z then hi.symm ▸ hj.symm ▸ readKProduct k (Φ := Φ) t x z else 0
        else 0
      else 0 := by
  obtain ⟨hl, hr⟩ := testKValue_labelSupport k hΦ t
  have hlabel := HomOp.entry_labels k _ t.sourceLabel t.targetLabel hl hr i j x z
  split
  · rename_i hi
    split
    · rename_i hj
      subst i j
      cases t with
      | dd s₂ s₁ h =>
        have h' := testScalarScalar_read k (Φ := Φ) hΦ s₂ s₁ h s₁.src s₂.tgt x z
        rw [dite_eq_left rfl, dite_eq_left rfl] at h'
        by_cases he : x = z
        · rw [ite_eq_left (show (TestKIdx.dd s₂ s₁ h).supportsEntry x z from he)]
          rw [ite_eq_left he] at h'
          exact h'
        · rw [ite_eq_right (show ¬ (TestKIdx.dd s₂ s₁ h).supportsEntry x z from he)]
          rw [ite_eq_right he] at h'
          exact h'
      | b_d f s h =>
        by_cases hz : z = posZero m₀_pos
        · subst z
          simp only [TestKIdx.supportsEntry, ite_true, readKProduct]
        · simp only [TestKIdx.supportsEntry, hz, ite_false]
          exact HomOp.entry_zero_of_leftStar k _ (testRowScalar_projLeft k hΦ f s h) _ _ x z hz
      | d_c s f h =>
        by_cases hx : x = posZero m₀_pos
        · subst x
          simp only [TestKIdx.supportsEntry, ite_true, readKProduct]
        · simp only [TestKIdx.supportsEntry, hx, ite_false]
          exact HomOp.entry_zero_of_rightStar k _ (testScalarCol_projRight k hΦ s f h) _ _ x z hx
      | c_b c f h =>
        rw [ite_eq_left (show (TestKIdx.c_b c f h).supportsEntry x z from trivial)]
        rfl
      | c_exIn f v a h =>
        by_cases hx : x = posZero m₀_pos
        · subst x
          simp only [TestKIdx.supportsEntry, ite_true, readKProduct]
        · simp only [TestKIdx.supportsEntry, hx, ite_false]
          exact HomOp.entry_zero_of_rightStar k _ (testColExtraIn_projRight k hΦ f v a h) _ _ x z hx
      | exOut_b a w f h =>
        by_cases hz : z = posZero m₀_pos
        · subst z
          simp only [TestKIdx.supportsEntry, ite_true, readKProduct]
        · simp only [TestKIdx.supportsEntry, hz, ite_false]
          exact HomOp.entry_zero_of_leftStar k _ (testExtraOutRow_projLeft k hΦ a w f h) _ _ x z hz
    · rename_i hj
      by_contra hn
      exact hj (hlabel hn).2
  · rename_i hi
    by_contra hn
    exact hi (hlabel hn).1

end GorensteinSymmetry.Part1
