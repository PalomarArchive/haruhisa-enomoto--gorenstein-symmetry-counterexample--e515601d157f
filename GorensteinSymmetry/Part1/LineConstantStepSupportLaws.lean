module

public import GorensteinSymmetry.Part1.LineConstantStepWords
public import GorensteinSymmetry.Part1.LineExtraStepRead

/-! # The word reductions used to read a constant step test -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

theorem tagF_eq_posUnit (p : Fin 26) (a : Fin m₀) : tagF p a = tagPosUnit p (positionRowKind a) := by
  by_cases h : a.val = 0
  · rw [tagF, positionRowKind, dite_eq_left h, dite_eq_left h]
    rfl
  · rw [tagF, positionRowKind, dite_eq_right h, dite_eq_right h]
    rfl

private theorem label_ne_tagF (v : Vertex) (p : Fin 26) (a : Fin m₀) : tagLabelProj v ≠ tagF p a := by
  rw [tagF_eq_posUnit]
  intro h
  cases namedTagEmb.injective h

private theorem tagF_uniform (p : Fin 26) (a : Fin m₀) : isUniformConstTag (tagF p a) = true := by
  rw [tagF_eq_posUnit, isUniformConstTag_tagPosUnit]

/-- The first diagonal absorbs a selector at its position. -/
theorem HasVal.firstDiag_tagF (p : Fin 26) (a : Fin m₀) (l r : List (Tag m₀))
    (hc : l.length + 2 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagD p positionZero, tagF p a] ++ r) -
      FreeWordAlg.word k (l ++ [tagF p a] ++ r)) 0 := by
  have h := HasVal.posUnitProduct k Φ p (.d positionZero) (positionRowKind a) (some (positionRowKind a))
    (positionDiagZero_row_prod a) l r hc
  rw [tagF_eq_posUnit]
  exact h

private theorem HasVal.firstDiag_comm_tagF (p q : Fin 26) (a : Fin m₀) (hpq : p ≠ q)
    (l r : List (Tag m₀)) (hc : l.length + 2 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagD p positionZero, tagF q a] ++ r) -
      FreeWordAlg.word k (l ++ [tagF q a, tagD p positionZero] ++ r)) 0 := by
  rw [tagF_eq_posUnit]
  exact HasVal.posUnitComm k Φ p q hpq (.d positionZero) (positionRowKind a) l r hc

private theorem HasVal.firstDiag_star (p : Fin 26) (l r : List (Tag m₀)) (hc : l.length + 2 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagD p positionZero, tagProj .star] ++ r) -
      FreeWordAlg.word k (l ++ [tagProj .star] ++ r)) 0 := by
  have hP : tagProj .star ≠ tagU := by
    rw [tagU, ← namedTagEmb_u, tagProj]
    intro hh
    cases namedTagEmb.injective hh
  have hne := (word2_1_ne_word2_of_right (a := tagProj .star) (c := tagD p positionZero) hP.symm).symm
  have ha : (AllProjTag.support (.inl p) ⊆ AllProjTag.support (.inr .star)) ∧
      (Sum.inl p : AllProjTag) ≠ .inr .star := ⟨Finset.subset_univ _, by simp⟩
  have h := HasVal.ofShort (k := k) (Φ := Φ) l r (.inr (.inr (.projAbsorbR (.inl p) (.inr .star)))) hc
  simp only [shortLawWord, shortLawConstWord, ite_eq_left ha, tagAllProj, word2_eq_pad, word2_1_eq_pad] at h
  simp only [word2_eq_pad, word2_1_eq_pad] at hne
  rw [wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hne, FreeWordAlg.wrap_sub,
    FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h
  exact h

/-- Each first diagonal absorbs a row letter. -/
theorem HasVal.rowFirstDiag (hΦ : IsStructuralClean k X Y Φ) (f : InFamIdx)
    (p : Fin 26) (l r : List (Tag m₀)) (hc : l.length + 7 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagD p positionZero, tagRow f] ++ r) -
      FreeWordAlg.word k (l ++ [tagRow f] ++ r)) 0 := by
  let S := LineSupportLaw.row f
  apply HasVal.supportAbsorbLeftFactor k S.tag (tagD p positionZero) S.left S.right
    (HasVal.lineSupportZero k S (hΦ.long_zero k _)) _ l r hc
  intro l r h
  simp only [S, LineSupportLaw.left, LineSupportProj.tags, List.length_cons, List.length_nil] at h ⊢
  have h' := HasVal.firstDiag_star k (Φ := Φ) p l (tagLabelProj (.line f.a) :: r) (by simp; omega)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h'

/-- The left word of a constant-action test absorbs its target label. -/
theorem HasVal.constantStep_leftLabel (hΦ : IsStructuralClean k X Y Φ) (t : ConstantStepTest) :
    HasVal k Φ (FreeWordAlg.word k ([tagLabelProj (.line t.step.succ)] ++ t.left) -
      FreeWordAlg.word k t.left) 0 := by
  let v := Vertex.line t.step.succ
  let F₁ := tagF (slotPos1 t.step) t.tag.1.1
  let F₂ := tagF (slotPos2 t.step) t.tag.1.2
  let G := tagStep (.singleton t.step)
  let B := tagRow ⟨t.base, t.step.castSucc⟩
  have h₁ := HasVal.labelCommUniformConst k Φ v F₁ (tagF_uniform _ _) (label_ne_tagF _ _ _) [] [F₂, G, B] (by simp)
  have h₂ := HasVal.labelCommUniformConst k Φ v F₂ (tagF_uniform _ _) (label_ne_tagF _ _ _) [F₁] [G, B] (by simp)
  have h₃ := HasVal.singletonLabelLeft k hΦ t.step [F₁, F₂] [B] (by simp)
  simp only [List.nil_append, List.cons_append, v, F₁, F₂, G, B] at h₁ h₂ h₃
  simpa only [ConstantStepTest.left, List.singleton_append, add_zero] using (h₁.trans h₂).trans h₃

/-- Every first diagonal absorbs the left word of a constant-action test. -/
theorem HasVal.constantStep_leftDiag (hΦ : IsStructuralClean k X Y Φ) (t : ConstantStepTest) (p : Fin 26) :
    HasVal k Φ (FreeWordAlg.word k ([tagD p positionZero] ++ t.left) -
      FreeWordAlg.word k t.left) 0 := by
  let a := t.step
  let F₁ := tagF (slotPos1 a) t.tag.1.1
  let F₂ := tagF (slotPos2 a) t.tag.1.2
  let G := tagStep (.singleton a)
  let B := tagRow ⟨t.base, a.castSucc⟩
  by_cases h₁ : p = slotPos1 a
  · subst p
    exact HasVal.firstDiag_tagF k (slotPos1 a) t.tag.1.1 [] [F₂, G, B] (by simp)
  have hF₁ := HasVal.firstDiag_comm_tagF k (Φ := Φ) p (slotPos1 a) t.tag.1.1 h₁ [] [F₂, G, B] (by simp)
  by_cases h₂ : p = slotPos2 a
  · subst p
    have hF₂ := HasVal.firstDiag_tagF k (Φ := Φ) (slotPos2 a) t.tag.1.2 [F₁] [G, B] (by simp)
    simp only [List.nil_append, List.cons_append, F₁, F₂, G, B, a] at hF₁ hF₂
    simpa only [ConstantStepTest.left, List.singleton_append, add_zero] using hF₁.trans hF₂
  have hF₂ := HasVal.firstDiag_comm_tagF k (Φ := Φ) p (slotPos2 a) t.tag.1.2 h₂ [F₁] [G, B] (by simp)
  have hp : positionCommActive (.inr (.singleton a)) p := by
    change p ∉ (StepInterval.singleton a).activePos
    rw [singleton_activePos_eq_support]
    simp [ProjTag.support, h₁, h₂]
  have hG := (CommutesWithZeroValue.positionUnit k (Φ := Φ) (fun t p u ↦ hΦ.long_zero k _)
    (.inr (.singleton a)) p (.d positionZero) hp [F₁, F₂] [B] (by simp)).neg
  have hB := HasVal.rowFirstDiag k hΦ ⟨t.base, a.castSucc⟩ p [F₁, F₂, G] [] (by simp)
  simp only [neg_sub, neg_zero, List.nil_append, List.cons_append, List.append_nil, positionCommTag,
    a, F₁, F₂, G, B, tagD, tagPosUnit] at hF₁ hF₂ hG hB
  simpa only [ConstantStepTest.left, List.singleton_append, tagD, add_zero] using ((hF₁.trans hF₂).trans hG).trans hB

end GorensteinSymmetry.Part1
