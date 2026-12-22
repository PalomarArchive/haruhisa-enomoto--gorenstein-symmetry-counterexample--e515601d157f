module

public import GorensteinSymmetry.Part1.LineStructuralNormalization

/-! # Supports and commutations of line-block test values -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

/-- Structural cleanliness at the canonical placement kills the extracted
long structural value. -/
theorem IsStructuralClean.long_zero (hΦ : IsStructuralClean k X Y Φ) (s : LongStructSlot b₀ m₀) :
    longOp k Φ (.inl s) = 0 := by
  have h := embedLine_longOpAt k hΦ.toIsPreLineClean defaultLongInterval (.inl s)
  change _ = Φ (Sum.inl (.longLineStruct defaultLongInterval s)) at h
  rw [hΦ.struct_zero] at h
  exact HomOp.embedLine_injective _ _ (h.trans (HomOp.embedLine_zero _ _).symm)

variable {k} in
/-- Two values agree when their difference reduces with zero value. -/
theorem HasVal.eq_of_sub_zero (hΦ : IsPreLineClean k X Y Φ) {P Q M N}
    (hP : HasVal k Φ P M) (hQ : HasVal k Φ Q N) (hPQ : HasVal k Φ (P - Q) 0) : M = N :=
  sub_eq_zero.mp ((hP.sub hQ).eq_of_same_poly hΦ hPQ)

abbrev lineBlockTestSlot (I : LineInterval) (r : Fin b₀) : LongLawSlot b₀ m₀ :=
  .inr (.inr (.testLineBlock I r))

/-- The polynomial of the block test is the extractor times its interval step. -/
theorem lineBlockTestPoly (I : LineInterval) (r : Fin b₀) :
    wordLawUnpad k (longLawWord (lineBlockTestSlot I r)) =
      FreeWordAlg.word k [tagBlockQ I r, tagStep I.1] :=
  wordLawUnpad_singlePos_pad k _ (by simp)

/-- A line-block test induces the usual bimodule action on its value when
multiplied by words whose lengths fit the relation budget. -/
theorem HasVal.lineBlockTest (I : LineInterval) (r : Fin b₀) (l b : List (Tag m₀))
    (hc : l.length + 6 + b.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagBlockQ I r, tagStep I.1] ++ b))
      (HomOp.lmul (evalTagList k Y.toCRep l)
        (HomOp.rmul (longOp k Φ (lineBlockTestSlot I r)) (evalTagList k X.toCRep b))) := by
  have h := HasVal.ofLong (k := k) (Φ := Φ) l b (lineBlockTestSlot I r) hc
  rwa [lineBlockTestPoly, FreeWordAlg.wrap_word] at h

private theorem HasVal.blockQCommOff (I : LineInterval) (r : Fin b₀) (p : Fin 26)
    (u : PosUnitKind m₀) (hp : p ∉ I.1.activePos ∧ p ≠ auxPos1 ∧ p ≠ auxPos2)
    (l b : List (Tag m₀)) (hc : l.length + 2 + b.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagBlockQ I r, tagPosUnit p u] ++ b) -
      FreeWordAlg.word k (l ++ [tagPosUnit p u, tagBlockQ I r] ++ b)) 0 := by
  have h := HasVal.ofShort (k := k) (Φ := Φ) l b (.inr (.inl (.blockQCommOff I r p u))) hc
  have hne : tagBlockQ I r ≠ tagPosUnit p u := by
    intro he
    cases namedTagEmb.injective he
  have hw := word2_ne_of_left (b := tagPosUnit p u) (d := tagBlockQ I r) hne
  simp only [shortLawWord, shortLawLinMWord, ite_eq_left hp, word2_eq_pad] at h
  simp only [word2_eq_pad] at hw
  rwa [wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hw, FreeWordAlg.wrap_sub,
    FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h

private theorem HasVal.blockQ_aux (I : LineInterval) (r : Fin b₀) (left : Bool)
    (l b : List (Tag m₀)) (hc : l.length + 2 + b.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ (if left then [tagProj .aux, tagBlockQ I r]
      else [tagBlockQ I r, tagProj .aux]) ++ b) - FreeWordAlg.word k (l ++ [tagBlockQ I r] ++ b)) 0 := by
  have hQ : tagU ≠ tagBlockQ I r := (tagBlock_ne_padding I r .blockQ).symm
  have hA : tagU ≠ tagProj .aux := by
    rw [tagU, ← namedTagEmb_u, tagProj]
    intro h
    cases namedTagEmb.injective h
  cases left with
  | false =>
    have hw := (word2_1_ne_word2_of_right (a := tagBlockQ I r) (c := tagBlockQ I r) hA).symm
    have h := HasVal.ofShort (k := k) (Φ := Φ) l b (.inr (.inr (.qMulProjAux I r))) hc
    simp only [shortLawWord, shortLawConstWord, word2_eq_pad, word2_1_eq_pad] at hw h
    rw [wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hw, FreeWordAlg.wrap_sub,
      FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h
    exact h
  | true =>
    have hw := (word2_1_ne_word2_of_right (a := tagBlockQ I r) (c := tagProj .aux) hQ).symm
    have h := HasVal.ofShort (k := k) (Φ := Φ) l b (.inr (.inr (.projAuxMulQ I r))) hc
    simp only [shortLawWord, shortLawConstWord, word2_eq_pad, word2_1_eq_pad] at hw h
    rw [wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hw, FreeWordAlg.wrap_sub,
      FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h
    exact h

section BlockTest

variable (I : LineInterval) (r : Fin b₀)

local notation "Q" => tagBlockQ I r
local notation "G" => tagStep (Subtype.val I)
local notation "W" => FreeWordAlg.word k
local notation "V" => longOp k Φ (lineBlockTestSlot I r)
local notation "A" => tagProj ProjTag.aux
local notation "E" => fun (Z : ARep k) (t : Tag m₀) ↦ Z.toCRep.evalCommonOp (substTagOp k t)

private theorem HasVal.lineBlockTest_base : HasVal k Φ (W [Q, G]) V := by
  simpa only [List.nil_append, List.append_nil, evalTagList_nil, HomOp.rmul_one, HomOp.one_lmul] using
    HasVal.lineBlockTest k (Φ := Φ) I r [] [] (by simp)

private theorem HasVal.lineBlockTest_left (t : Tag m₀) :
    HasVal k Φ (W [t, Q, G]) (HomOp.lmul (E Y t) V) := by
  simpa only [List.nil_append, List.append_nil, List.cons_append, evalTagList_cons, evalTagList_nil,
    mul_one, HomOp.rmul_one] using HasVal.lineBlockTest k (Φ := Φ) I r [t] [] (by simp)

private theorem HasVal.lineBlockTest_right (t : Tag m₀) :
    HasVal k Φ (W [Q, G, t]) (HomOp.rmul V (E X t)) := by
  simpa only [List.nil_append, List.cons_append, evalTagList_cons, evalTagList_nil,
    mul_one, HomOp.one_lmul] using HasVal.lineBlockTest k (Φ := Φ) I r [] [t] (by simp)

private theorem stepOffAux (J : StepInterval) (p : Fin 26) (hp : p ∈ ProjTag.aux.support) :
    positionCommActive (.inr J) p := by
  change p ∉ J.activePos
  intro hJ
  rw [StepInterval.activePos, Finset.mem_filter] at hJ
  have hj := hJ.2.2
  have hb := J.hbound
  simp only [ProjTag.support, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · change 24 < _ at hj
    omega
  · change 25 < _ at hj
    omega

/-- The value of a block test is supported at the first auxiliary
coordinate on either side. -/
theorem lineBlockTest_auxSupport (hΦ : IsStructuralClean k X Y Φ) :
    HomOp.lmul (E Y A) V = V ∧ HomOp.rmul V (E X A) = V := by
  have hL := HasVal.blockQ_aux k (Φ := Φ) I r true [] [G] (by simp)
  have hR := HasVal.blockQ_aux k (Φ := Φ) I r false [] [G] (by simp)
  have hc := HasVal.projectionComm k Φ (.inr I.1) .aux (stepOffAux I.1) [Q] [] (by simp)
  rw [hΦ.long_zero k _, HomOp.zero_rmul, HomOp.lmul_zero] at hc
  simp only [ite_true, Bool.false_eq_true, ite_false, List.nil_append, List.append_nil,
    List.cons_append, positionCommTag] at hL hR hc
  have hr : HasVal k Φ (W [Q, G, A] - W [Q, G]) 0 := by simpa only [add_zero] using hc.trans hR
  exact ⟨(HasVal.lineBlockTest_left k I r A).eq_of_sub_zero hΦ.toIsPreLineClean
      (HasVal.lineBlockTest_base k I r) hL,
    (HasVal.lineBlockTest_right k I r A).eq_of_sub_zero hΦ.toIsPreLineClean
      (HasVal.lineBlockTest_base k I r) hr⟩

/-- The value intertwines every position unit away from the block and its
two auxiliary positions. -/
theorem lineBlockTest_positionComm (hΦ : IsStructuralClean k X Y Φ) (p : Fin 26)
    (u : PosUnitKind m₀) (hp : p ∉ I.1.activePos ∧ p ≠ auxPos1 ∧ p ≠ auxPos2) :
    HomOp.lmul (E Y (tagPosUnit p u)) V = HomOp.rmul V (E X (tagPosUnit p u)) := by
  have hQ := (HasVal.blockQCommOff k (Φ := Φ) I r p u hp [] [G] (by simp)).neg
  have hG := (HasVal.positionComm k Φ (.inr I.1) p u hp.1 [Q] [] (by simp)).neg
  rw [hΦ.long_zero k _, HomOp.zero_rmul, HomOp.lmul_zero] at hG
  simp only [neg_sub, neg_zero, List.nil_append, List.append_nil, List.cons_append, positionCommTag] at hQ hG
  have h := hQ.trans hG
  rw [add_zero] at h
  exact (HasVal.lineBlockTest_left k I r _).eq_of_sub_zero hΦ.toIsPreLineClean
    (HasVal.lineBlockTest_right k I r _) h

/-- First-vector input support of a line block at every slot in its interval. -/
theorem lineBlockTest_inputSupport (hΦ : IsStructuralClean k X Y Φ)
    (a : Fin 12) (ha : I.1.hasSlot a = true) : HomOp.rmul V (E X (tagProj (.slot a))) = V := by
  have h := HasVal.stepInputZero k (Φ := Φ) I.1 a ha (fun v ↦ hΦ.long_zero k _)
    (fun {J} _ ↦ hΦ.long_zero k _) [Q] [] (by simp)
  simp only [List.append_nil, List.cons_append, List.nil_append] at h
  exact (HasVal.lineBlockTest_right k I r _).eq_of_sub_zero hΦ.toIsPreLineClean
    (HasVal.lineBlockTest_base k I r) h

/-- A block test has the old source and target labels of its interval. -/
theorem lineBlockTest_labelSupport (hΦ : IsStructuralClean k X Y Φ) :
    HomOp.lmul (E Y (tagLabelProj I.1.tgt)) V = V ∧
      HomOp.rmul V (E X (tagLabelProj I.1.src)) = V := by
  have hs := HasVal.stepSupportZero k (Φ := Φ) I.1 (fun a ↦ hΦ.long_zero k _)
    (fun {J} _ ↦ hΦ.long_zero k _)
  have hl := HasVal.supportAbsorbLeft k G (.label I.1.tgt) (stepRightSupport I.1) hs [Q] [] (by simp)
  have hr := HasVal.supportAbsorbRightFactor k G (tagLabelProj I.1.src) (.label I.1.tgt)
    (stepRightSupport I.1) hs (HasVal.stepRightSupport_absorb_label k I.1) [Q] [] (by simp)
  have hu : isUniformConstTag Q = true := by
    unfold isUniformConstTag tagBlockQ tagBlock
    rw [decodeTag_namedTagEmb]
    rfl
  have hn : tagLabelProj I.1.tgt ≠ Q := by
    intro h
    cases namedTagEmb.injective h
  have hc := HasVal.labelCommUniformConst k Φ I.1.tgt Q hu hn [] [G] (by simp)
  have ht := hl.neg
  simp only [neg_sub, neg_zero, List.nil_append, List.append_nil, List.cons_append,
    LineSupportProj.tags] at ht hc
  have hz := hc.trans ht
  rw [add_zero] at hz
  have hsrc := hr.neg
  simp only [neg_sub, neg_zero, List.nil_append, List.append_nil, List.cons_append] at hsrc
  exact ⟨(HasVal.lineBlockTest_left k I r _).eq_of_sub_zero hΦ.toIsPreLineClean
      (HasVal.lineBlockTest_base k I r) hz,
    (HasVal.lineBlockTest_right k I r _).eq_of_sub_zero hΦ.toIsPreLineClean
      (HasVal.lineBlockTest_base k I r) hsrc⟩

end BlockTest

end GorensteinSymmetry.Part1
