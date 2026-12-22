module

public import GorensteinSymmetry.Part1.LineConstantStepSupportLaws
public import GorensteinSymmetry.Part1.LineTestPullback

/-! # Reading the constant step-action values -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

private theorem constantStepValue_absorb (hΦ : IsPreLineClean k X Y Φ) (t : ConstantStepTest)
    (l r : List (Tag m₀)) (hc : l.length + 6 + r.length ≤ 12)
    (hL : HasVal k Φ (FreeWordAlg.word k (l ++ t.left ++ r) - FreeWordAlg.word k t.left) 0)
    (hR : ∀ w, t.right = some w →
      HasVal k Φ (FreeWordAlg.word k (l ++ w ++ r) - FreeWordAlg.word k w) 0) :
    HomOp.lmul (evalTagList k Y.toCRep l)
      (HomOp.rmul (longOp k Φ t.slot) (evalTagList k X.toCRep r)) = longOp k Φ t.slot := by
  let W := FreeWordAlg.word k
  have h₁ := HasVal.constantStepTest k (Φ := Φ) t l r hc
  have h₂ := HasVal.constantStepTest k (Φ := Φ) t [] [] (by simp)
  simp only [List.nil_append, List.append_nil, evalTagList_nil, HomOp.rmul_one, HomOp.one_lmul] at h₂
  have hR' : HasVal k Φ (t.right.elim 0 (fun w ↦ W (l ++ w ++ r)) - t.right.elim 0 W) 0 := by
    cases h : t.right with
    | none =>
      simp only [Option.elim, sub_self]
      exact HasVal.zero
    | some w => exact hR w h
  have hh := hL.sub hR'
  rw [sub_zero] at hh
  have he : (W (l ++ t.left ++ r) - W t.left) -
      (t.right.elim 0 (fun w ↦ W (l ++ w ++ r)) - t.right.elim 0 W) =
      (W (l ++ t.left ++ r) - t.right.elim 0 (fun w ↦ W (l ++ w ++ r))) -
        (W t.left - t.right.elim 0 W) := by abel
  rw [he] at hh
  exact h₁.eq_of_sub_zero hΦ h₂ hh

private theorem ConstantStepTest.right_two_noLabel (t : ConstantStepTest)
    (h : t.right = some [tagRow ⟨t.base, t.step.succ⟩, t.tag.1]) (v : Vertex) :
    decodeTag t.tag.1 ≠ some (.inl (.labelProj v)) := by
  intro he
  simp only [ConstantStepTest.right, he] at h
  split at h
  · have hh := congrArg List.length (Option.some.inj h)
    simp at hh
  · cases h

theorem ConstantStepTest.right_two_uniform (t : ConstantStepTest)
    (h : t.right = some [tagRow ⟨t.base, t.step.succ⟩, t.tag.1]) :
    isUniformConstTag t.tag.1 = true := by
  cases hd : decodeTag t.tag.1 with
  | none =>
    unfold isUniformConstTag
    rw [hd]
  | some n =>
    have ht := t.tag.2
    unfold isConstTag at ht
    rw [hd] at ht
    unfold isUniformConstTag
    rw [hd]
    rcases n with c | c
    · cases c <;> first | exact ht | exact False.elim (t.right_two_noLabel h _ hd)
    · rfl

/-- The constant-action value has the input and output labels of the column
and step in its defining test. -/
theorem constantStepValue_labelSupport (hΦ : IsStructuralClean k X Y Φ) (t : ConstantStepTest) :
    let V := longOp k Φ t.slot
    HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagLabelProj (.line t.step.succ)))) V = V ∧
      HomOp.rmul V (X.toCRep.evalCommonOp (substTagOp k (tagLabelProj t.base.v.1))) = V := by
  constructor
  · have h := constantStepValue_absorb k hΦ.toIsPreLineClean t [tagLabelProj (.line t.step.succ)] [] (by simp)
      (by simpa only [List.append_nil] using HasVal.constantStep_leftLabel k hΦ t)
      (by
        intro w hw
        rcases t.right_shape w hw with rfl | rfl
        · exact HasVal.rowLabelLeft k hΦ ⟨t.base, t.step.succ⟩ [] [] (by simp)
        · exact HasVal.rowLabelLeft k hΦ ⟨t.base, t.step.succ⟩ [] [t.tag.1] (by simp))
    simpa only [evalTagList_cons, evalTagList_nil, mul_one, HomOp.rmul_one] using h
  · have h := constantStepValue_absorb k hΦ.toIsPreLineClean t [] [tagLabelProj t.base.v.1] (by simp)
      (by
        simp only [ConstantStepTest.left, List.nil_append]
        exact HasVal.rowLabelRight k hΦ ⟨t.base, t.step.castSucc⟩
          [tagF (slotPos1 t.step) t.tag.1.1, tagF (slotPos2 t.step) t.tag.1.2, tagStep (.singleton t.step)] [] (by simp))
      (by
        intro w hw
        rcases t.right_shape w hw with rfl | rfl
        · exact HasVal.rowLabelRight k hΦ ⟨t.base, t.step.succ⟩ [] [] (by simp)
        · have hn : tagLabelProj t.base.v.1 ≠ t.tag.1 := by
            intro he
            apply t.right_two_noLabel hw t.base.v.1
            rw [← he, tagLabelProj, decodeTag_namedTagEmb]
          have h₁ := (HasVal.labelCommUniformConst k Φ t.base.v.1 t.tag.1 (t.right_two_uniform hw) hn
            [tagRow ⟨t.base, t.step.succ⟩] [] (by simp)).neg
          have h₂ := HasVal.rowLabelRight k hΦ ⟨t.base, t.step.succ⟩ [] [t.tag.1] (by simp)
          simp only [neg_sub, neg_zero, List.nil_append, List.append_nil, List.cons_append] at h₁ h₂ ⊢
          simpa only [add_zero] using h₁.trans h₂)
    simpa only [evalTagList_cons, evalTagList_nil, mul_one, HomOp.one_lmul] using h

/-- Every first diagonal absorbs the value of the constant-action test. -/
theorem constantStepValue_outputSupport (hΦ : IsStructuralClean k X Y Φ) (t : ConstantStepTest) (p : Fin 26) :
    let V := longOp k Φ t.slot
    HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagD p positionZero))) V = V := by
  have h := constantStepValue_absorb k hΦ.toIsPreLineClean t [tagD p positionZero] [] (by simp)
    (by simpa only [List.append_nil] using HasVal.constantStep_leftDiag k hΦ t p)
    (by
      intro w hw
      rcases t.right_shape w hw with rfl | rfl
      · exact HasVal.rowFirstDiag k hΦ ⟨t.base, t.step.succ⟩ p [] [] (by simp)
      · exact HasVal.rowFirstDiag k hΦ ⟨t.base, t.step.succ⟩ p [] [t.tag.1] (by simp))
  simpa only [evalTagList_cons, evalTagList_nil, mul_one, HomOp.rmul_one] using h

/-- The old map read at a common incoming column. -/
@[expose] def readConstantStepRelation (t : ConstantStepTest) (h : HIdx m₀) : X.X t.base.v.1 →ₗ[k] Y.X (.line t.step.succ) :=
  longOp k Φ t.slot t.base.v.1 (.line t.step.succ) (hIdxEquivPos m₀ h) (posZero m₀_pos)

/-- Every constant step-action value is the array of its recovered maps
on incoming columns. -/
theorem constantStepTest_read_array (hΦ : IsStructuralClean k X Y Φ) (t : ConstantStepTest)
    (i j : Vertex) (x z : PosVec m₀) :
    longOp k Φ t.slot i j x z =
      if hi : i = t.base.v.1 then
        if hj : j = .line t.step.succ then
          if z = posZero m₀_pos then hi.symm ▸ hj.symm ▸
            readConstantStepRelation k (Φ := Φ) t ((hIdxEquivPos m₀).symm x) else 0
        else 0
      else 0 := by
  obtain ⟨hl, hr⟩ := constantStepValue_labelSupport k hΦ t
  have hlabel := HomOp.entry_labels k _ t.base.v.1 (.line t.step.succ) hl hr i j x z
  split
  · rename_i hi
    split
    · rename_i hj
      split
      · rename_i hz
        subst i j z
        rw [readConstantStepRelation, Equiv.apply_symm_apply]
      · rename_i hz
        obtain ⟨p, hp⟩ : ∃ p, z p ≠ positionZero := by
          by_contra hn
          push Not at hn
          exact hz (funext hn)
        have h := constantStepValue_outputSupport k hΦ t p
        dsimp only at h
        rw [diagEval k Y, posD] at h
        have he := congrArg (fun V : HomOp k X.X Y.X ↦ V i j x z) h
        rw [HomOp.posUnit_lmul, ite_eq_right hp] at he
        exact he.symm
    · rename_i hj
      by_contra hn
      exact hj (hlabel hn).2
  · rename_i hi
    by_contra hn
    exact hi (hlabel hn).1

/-- Agreement on the recovered common-column maps gives agreement on all
constant-action tests, including the inactive slots. -/
theorem constantStepTest_eq_substRelPullback (hΦ : IsStructuralClean k X Y Φ)
    (g : ARelAssign k X.toCRep Y.toCRep)
    (hg : ∀ (t : ConstantStepTest) (h : HIdx m₀),
      g (.inl (.constActionEq t.step t.base h t.tag)) = readConstantStepRelation k (Φ := Φ) t h)
    (P : LongInterval) (a : Fin 12) (b : InFamBase) (κ : Tag m₀) :
    Φ (.inr (.longLineTest P (.inl (a, b, κ)))) = substRelPullback k X.toCRep Y.toCRep g
      (.inr (.longLineTest P (.inl (a, b, κ)))) := by
  apply test_eq_substRelPullback_of_array k hΦ.toIsPreLineClean
  by_cases hc : isConstTag κ = true
  · let t : ConstantStepTest := ⟨a, b, ⟨κ, hc⟩⟩
    funext i j x z
    change longOp k Φ t.slot i j x z = _
    rw [constantStepTest_read_array k hΦ t]
    unfold evalTestArray relCommonOpOfTest
    simp only [dite_eq_left hc]
    by_cases hi : i = b.v.1
    · subst i
      by_cases hj : j = Vertex.line a.succ
      · subst j
        by_cases hz : z = posZero m₀_pos
        · simp only [t, dite_true, ite_eq_left hz, evalRelPoly_single]
          exact (hg t ((hIdxEquivPos m₀).symm x)).symm
        · simp only [t, dite_true, ite_eq_right hz, evalRelPoly_zero]
      · simp only [t, dite_true, dite_eq_right hj, evalRelPoly_zero]
    · simp only [t, dite_eq_right hi, evalRelPoly_zero]
  · have hz : longOp k Φ (.inr (.inl (a, b, κ))) = 0 := by
      apply longOp_eq_zero_of_zeroWordLaw k hΦ.toIsPreLineClean
      simp only [longLawWord, longTestLawWord, ite_eq_right hc]
    rw [hz]
    funext i j x z
    simp only [evalTestArray, relCommonOpOfTest, dite_eq_right hc, evalRelPoly_zero]
    rfl

end GorensteinSymmetry.Part1
