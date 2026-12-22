module

public import GorensteinSymmetry.Part1.LineKTestWords
public import GorensteinSymmetry.Part1.LineBlockTestRead

/-! # Reading the scalar matrix-unit product tests -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

theorem HasVal.scalarLabelLeft (hΦ : IsStructuralClean k X Y Φ) (s : ScalarArrowIdx)
    (l r : List (Tag m₀)) (hc : l.length + 8 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagLabelProj s.tgt, tagScalar s] ++ r) -
      FreeWordAlg.word k (l ++ [tagScalar s] ++ r)) 0 := by
  let S := LineSupportLaw.scalar s
  have hh := HasVal.supportAbsorbLeft k S.tag S.left S.right
    (HasVal.lineSupportZero k S (hΦ.long_zero k _)) l r hc
  simpa only [S, LineSupportLaw.tag, LineSupportLaw.left, LineSupportProj.tags, List.append_assoc,
    List.cons_append, List.nil_append, neg_sub, neg_zero] using hh.neg

theorem HasVal.scalarLabelRight (hΦ : IsStructuralClean k X Y Φ) (s : ScalarArrowIdx)
    (l r : List (Tag m₀)) (hc : l.length + 8 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagScalar s, tagLabelProj s.src] ++ r) -
      FreeWordAlg.word k (l ++ [tagScalar s] ++ r)) 0 := by
  let S := LineSupportLaw.scalar s
  have hh := HasVal.supportAbsorbRight k S.tag S.left S.right
    (HasVal.lineSupportZero k S (hΦ.long_zero k _)) l r hc
  simpa only [S, LineSupportLaw.tag, LineSupportLaw.right, LineSupportProj.tags, List.append_assoc,
    List.cons_append, List.nil_append, neg_sub, neg_zero] using hh.neg

/-- Left absorption of the two displayed parts of a product test gives
left absorption of the test value. -/
theorem testKValue_leftAbsorb (hΦ : IsPreLineClean k X Y Φ) (t : TestKIdx) (a : Tag m₀)
    (hp : HasVal k Φ (FreeWordAlg.word k [a, (testKLeftTags t).1, (testKLeftTags t).2] -
      FreeWordAlg.word k [(testKLeftTags t).1, (testKLeftTags t).2]) 0)
    (hr : ∀ b, testKResultTag? t = some b →
      HasVal k Φ (FreeWordAlg.word k [a, b] - FreeWordAlg.word k [b]) 0) :
    HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k a)) (longOp k Φ (testKSlot t)) = longOp k Φ (testKSlot t) := by
  let W := FreeWordAlg.word k
  let b := testKLeftTags t
  let R := testKResultTag? t
  have hL := HasVal.testK k (Φ := Φ) t [a] [] (by simp)
  have hB := HasVal.testK k (Φ := Φ) t [] [] (by simp)
  simp only [List.nil_append, List.append_nil, List.cons_append, evalTagList_nil, evalTagList_cons,
    mul_one, HomOp.rmul_one, HomOp.one_lmul] at hL hB
  have hR : HasVal k Φ (R.elim 0 (fun t ↦ W [a, t]) - R.elim 0 (fun t ↦ W [t])) 0 := by
    cases h : R with
    | none =>
      rw [Option.elim, Option.elim, sub_self]
      exact HasVal.zero
    | some b =>
      exact hr b h
  have h := hp.sub hR
  rw [sub_zero] at h
  have he : (W [a, b.1, b.2] - W [b.1, b.2]) -
    (R.elim 0 (fun t ↦ W [a, t]) - R.elim 0 (fun t ↦ W [t])) =
    (W [a, b.1, b.2] - R.elim 0 (fun t ↦ W [a, t])) -
      (W [b.1, b.2] - R.elim 0 (fun t ↦ W [t])) := by abel
  rw [he] at h
  exact hL.eq_of_sub_zero hΦ hB h

/-- Right absorption of the two displayed parts of a product test gives
right absorption of the test value. -/
theorem testKValue_rightAbsorb (hΦ : IsPreLineClean k X Y Φ) (t : TestKIdx) (a : Tag m₀)
    (hp : HasVal k Φ (FreeWordAlg.word k [(testKLeftTags t).1, (testKLeftTags t).2, a] -
      FreeWordAlg.word k [(testKLeftTags t).1, (testKLeftTags t).2]) 0)
    (hr : ∀ b, testKResultTag? t = some b →
      HasVal k Φ (FreeWordAlg.word k [b, a] - FreeWordAlg.word k [b]) 0) :
    HomOp.rmul (longOp k Φ (testKSlot t)) (X.toCRep.evalCommonOp (substTagOp k a)) = longOp k Φ (testKSlot t) := by
  let W := FreeWordAlg.word k
  let b := testKLeftTags t
  let R := testKResultTag? t
  have hL := HasVal.testK k (Φ := Φ) t [] [a] (by simp)
  have hB := HasVal.testK k (Φ := Φ) t [] [] (by simp)
  simp only [List.nil_append, List.append_nil, List.cons_append, evalTagList_nil, evalTagList_cons,
    mul_one, HomOp.rmul_one, HomOp.one_lmul] at hL hB
  have hR : HasVal k Φ (R.elim 0 (fun t ↦ W [t, a]) - R.elim 0 (fun t ↦ W [t])) 0 := by
    cases h : R with
    | none =>
      rw [Option.elim, Option.elim, sub_self]
      exact HasVal.zero
    | some b =>
      exact hr b h
  have h := hp.sub hR
  rw [sub_zero] at h
  have he : (W [b.1, b.2, a] - W [b.1, b.2]) -
    (R.elim 0 (fun t ↦ W [t, a]) - R.elim 0 (fun t ↦ W [t])) =
    (W [b.1, b.2, a] - R.elim 0 (fun t ↦ W [t, a])) -
      (W [b.1, b.2] - R.elim 0 (fun t ↦ W [t])) := by abel
  rw [he] at h
  exact hL.eq_of_sub_zero hΦ hB h

/-- The scalar product test has the old endpoint labels. -/
theorem testScalarScalar_labelSupport (hΦ : IsStructuralClean k X Y Φ) (s₂ s₁ : ScalarArrowIdx)
    (h : s₁.tgt = s₂.src) :
    let V := longOp k Φ (testKSlot (.dd s₂ s₁ h))
    HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagLabelProj s₂.tgt))) V = V ∧
      HomOp.rmul V (X.toCRep.evalCommonOp (substTagOp k (tagLabelProj s₁.src))) = V := by
  constructor
  · apply testKValue_leftAbsorb k hΦ.toIsPreLineClean
    · exact HasVal.scalarLabelLeft k hΦ s₂ [] [tagScalar s₁] (by simp)
    · intro t ht
      obtain ⟨s, rfl, _, hs₂⟩ := scalarScalar_result s₂ s₁ h t ht
      rw [← hs₂]
      exact HasVal.scalarLabelLeft k hΦ s [] [] (by simp)
  · apply testKValue_rightAbsorb k hΦ.toIsPreLineClean
    · exact HasVal.scalarLabelRight k hΦ s₁ [tagScalar s₂] [] (by simp)
    · intro t ht
      obtain ⟨s, rfl, hs₁, _⟩ := scalarScalar_result s₂ s₁ h t ht
      rw [← hs₁]
      exact HasVal.scalarLabelRight k hΦ s [] [] (by simp)

/-- The scalar test has one ordinary coefficient, read at the first
position vector and repeated on the matched position coordinates. -/
@[expose] def readScalarProduct (s₂ s₁ : ScalarArrowIdx) (h : s₁.tgt = s₂.src) : X.X s₁.src →ₗ[k] Y.X s₂.tgt :=
  longOp k Φ (testKSlot (.dd s₂ s₁ h)) s₁.src s₂.tgt (posZero m₀_pos) (posZero m₀_pos)

theorem testScalarScalar_read (hΦ : IsStructuralClean k X Y Φ) (s₂ s₁ : ScalarArrowIdx)
    (h : s₁.tgt = s₂.src) (i j : Vertex) (x z : PosVec m₀) :
    longOp k Φ (testKSlot (.dd s₂ s₁ h)) i j x z =
      if hi : i = s₁.src then
        if hj : j = s₂.tgt then
          if x = z then hi.symm ▸ hj.symm ▸ readScalarProduct k (Φ := Φ) s₂ s₁ h else 0
        else 0
      else 0 := by
  let V := longOp k Φ (testKSlot (.dd s₂ s₁ h))
  obtain ⟨hl, hr⟩ := testScalarScalar_labelSupport k hΦ s₂ s₁ h
  have hlabel := HomOp.entry_labels k V s₁.src s₂.tgt hl hr i j x z
  split
  · rename_i hi
    split
    · rename_i hj
      split
      · rename_i hxz
        subst i j z
        change V s₁.src s₂.tgt x x = V s₁.src s₂.tgt (posZero m₀_pos) (posZero m₀_pos)
        have hm := HomOp.entry_eq_zeroCoords_of_posColumns V Finset.univ (by
          intro p _ a
          have ht := testScalarScalar_valueComm k hΦ s₂ s₁ h p (positionColumnKind a)
          simp only [positionColumnKind_eval, fullPositionEval, evalCommonOp_ofUniformPosMat] at ht
          exact ht) s₁.src s₂.tgt x x (fun _ _ ↦ rfl)
        change V s₁.src s₂.tgt x x = V s₁.src s₂.tgt (fun _ ↦ positionZero) (fun _ ↦ positionZero)
        simpa only [Finset.mem_univ, ite_true] using hm
      · rename_i hne
        obtain ⟨p, hp⟩ : ∃ p, x p ≠ z p := by
          by_contra hn
          push Not at hn
          exact hne (funext hn)
        apply HomOp.entry_eq_zero_of_posD V p _ i j x z hp
        intro a
        have ht := testScalarScalar_valueComm k hΦ s₂ s₁ h p (.d a)
        simp only [positionDiagKind_eval, fullPositionEval, evalCommonOp_ofUniformPosMat, posD] at ht ⊢
        exact ht
    · by_contra hn
      exact ‹j ≠ s₂.tgt› (hlabel hn).2
  · by_contra hn
    exact ‹i ≠ s₁.src› (hlabel hn).1

end GorensteinSymmetry.Part1
