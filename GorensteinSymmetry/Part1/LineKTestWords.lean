module

public import GorensteinSymmetry.Part1.LineTestCoordinates

/-! # The polynomials of the matrix-unit product tests -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

abbrev testKSlot (t : TestKIdx) : LongLawSlot b₀ m₀ := .inr (.inr (.testK t))

/-- A matrix-unit product test has its two-letter product and its optional
one-letter result. -/
theorem testKWordPoly (t : TestKIdx) :
    wordLawUnpad k (longLawWord (testKSlot t)) =
      FreeWordAlg.word k [(testKLeftTags t).1, (testKLeftTags t).2] -
        (testKResultTag? t).elim 0 (fun b ↦ FreeWordAlg.word k [b]) := by
  cases h : testKResultTag? t with
  | none =>
    simp only [longLawWord, longTestLawWord, h, Option.elim, sub_zero]
    exact wordLawUnpad_singlePos_pad k _ (by simp)
  | some b =>
    simp only [longLawWord, longTestLawWord, h, Option.elim]
    apply wordLawUnpad_sub_pad k _ _ (by simp) (by simp)
    intro he
    exact testKLeftTags_second_ne_padding t (congrFun he 4)

/-- A product-test polynomial in an allowed context acts on its common
value by evaluating the outside words. -/
theorem HasVal.testK (t : TestKIdx) (l r : List (Tag m₀)) (hc : l.length + 6 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [(testKLeftTags t).1, (testKLeftTags t).2] ++ r) -
      (testKResultTag? t).elim 0 (fun b ↦ FreeWordAlg.word k (l ++ [b] ++ r)))
      (HomOp.lmul (evalTagList k Y.toCRep l)
        (HomOp.rmul (longOp k Φ (testKSlot t)) (evalTagList k X.toCRep r))) := by
  have h := HasVal.ofLong (k := k) (Φ := Φ) l r (testKSlot t) hc
  rw [testKWordPoly, FreeWordAlg.wrap_sub, FreeWordAlg.wrap_word] at h
  cases hres : testKResultTag? t <;>
    simpa only [hres, Option.elim, FreeWordAlg.wrap_zero, FreeWordAlg.wrap_word] using h

/-- If a named unit commutes with each letter of the test, the test value
intertwines that unit. -/
theorem testKValue_comm (hΦ : IsPreLineClean k X Y Φ) (t : TestKIdx) (p : Fin 26) (u : PosUnitKind m₀)
    (h₁ : CommutesWithZeroValue k Φ (tagPosUnit p u) (testKLeftTags t).1)
    (h₂ : CommutesWithZeroValue k Φ (tagPosUnit p u) (testKLeftTags t).2)
    (hR : ∀ b, testKResultTag? t = some b → CommutesWithZeroValue k Φ (tagPosUnit p u) b) :
    HomOp.lmul (positionUnitEval k Y p u) (longOp k Φ (testKSlot t)) =
      HomOp.rmul (longOp k Φ (testKSlot t)) (positionUnitEval k X p u) := by
  let d := tagPosUnit p u
  let b := testKLeftTags t
  let W := FreeWordAlg.word k
  have hl := HasVal.testK k (Φ := Φ) t [d] [] (by simp)
  have hr := HasVal.testK k (Φ := Φ) t [] [d] (by simp)
  simp only [evalTagList_nil, evalTagList_cons, HomOp.rmul_one, HomOp.one_lmul, mul_one,
    List.append_nil, List.cons_append, List.nil_append] at hl hr
  have hp := HasVal.commuteWordZero k (Φ := Φ) d [b.1, b.2] [] [] (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact h₁
    · exact h₂) (by simp)
  simp only [List.append_nil, List.cons_append, List.nil_append] at hp
  have hq : HasVal k Φ
      ((testKResultTag? t).elim 0 (fun a ↦ W [d, a]) -
        (testKResultTag? t).elim 0 (fun a ↦ W [a, d])) 0 := by
    cases hh : testKResultTag? t with
    | none =>
      simp only [Option.elim, sub_self]
      exact HasVal.zero
    | some a =>
      simpa only [Option.elim, List.nil_append, List.append_nil] using hR a hh [] [] (by simp)
  have h := hp.sub hq
  rw [sub_zero] at h
  have he : (W [d, b.1, b.2] - (testKResultTag? t).elim 0 (fun a ↦ W [d, a])) -
      (W [b.1, b.2, d] - (testKResultTag? t).elim 0 (fun a ↦ W [a, d])) =
      (W [d, b.1, b.2] - W [b.1, b.2, d]) -
        ((testKResultTag? t).elim 0 (fun a ↦ W [d, a]) -
          (testKResultTag? t).elim 0 (fun a ↦ W [a, d])) := by abel
  rw [← he] at h
  exact hl.eq_of_sub_zero hΦ hr h

private theorem scalarWord_comm (hΦ : IsStructuralClean k X Y Φ)
    (s : ScalarArrowIdx) (p : Fin 26) (u : PosUnitKind m₀) :
    CommutesWithZeroValue k Φ (tagPosUnit p u) (tagScalar s) := by
  intro l r hc
  have h := CommutesWithZeroValue.positionUnit k (Φ := Φ) (fun t p u ↦ hΦ.long_zero k _)
    (.inl s) p u trivial l r hc
  simpa only [positionCommTag, neg_sub, neg_zero] using h.neg

theorem scalarScalar_result (s₂ s₁ : ScalarArrowIdx) (h : s₁.tgt = s₂.src)
    (t : Tag m₀) (ht : testKResultTag? (.dd s₂ s₁ h) = some t) :
    ∃ s : ScalarArrowIdx, t = tagScalar s ∧ s.src = s₁.src ∧ s.tgt = s₂.tgt := by
  simp only [testKResultTag?] at ht
  split at ht
  · cases ht
  · rename_i e he
    obtain ⟨s, hs, hsrc, htgt, _⟩ := scalarTag_comp h he
    exact ⟨s, Option.some.inj (ht.symm.trans hs), hsrc, htgt⟩

/-- A scalar product test intertwines every position unit. -/
theorem testScalarScalar_valueComm (hΦ : IsStructuralClean k X Y Φ) (s₂ s₁ : ScalarArrowIdx)
    (h : s₁.tgt = s₂.src) (p : Fin 26) (u : PosUnitKind m₀) :
    HomOp.lmul (positionUnitEval k Y p u) (longOp k Φ (testKSlot (.dd s₂ s₁ h))) =
      HomOp.rmul (longOp k Φ (testKSlot (.dd s₂ s₁ h))) (positionUnitEval k X p u) := by
  apply testKValue_comm k hΦ.toIsPreLineClean _ p u
  · exact scalarWord_comm k hΦ s₂ p u
  · exact scalarWord_comm k hΦ s₁ p u
  · intro b hb
    obtain ⟨s, rfl, _⟩ := scalarScalar_result s₂ s₁ h b hb
    exact scalarWord_comm k hΦ s p u

end GorensteinSymmetry.Part1
