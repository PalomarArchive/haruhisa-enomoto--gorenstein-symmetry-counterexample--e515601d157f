module

public import GorensteinSymmetry.Part1.LineStackFactors

/-! # The minor identity on the stacked line-block test values -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

/-- The block value acted on by the earlier and later remainders of the stack. -/
@[expose] def stackTestValue {J : MultiInterval} (I : StackSub J) (r : Fin b₀) : HomOp k X.X Y.X :=
  HomOp.lmul (evalTagList k Y.toCRep (StackSub.factorWord I.after))
    (HomOp.rmul (longOp k Φ (lineBlockTestSlot I.1 r))
      (evalTagList k X.toCRep (StackSub.factorWord I.before)))

private theorem HasVal.blockQ_afterComm (hΦ : IsStructuralClean k X Y Φ)
    {J : MultiInterval} (I : StackSub J) (r : Fin b₀) (l b : List (Tag m₀))
    (hc : l.length + 6 + b.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagBlockQ I.1 r] ++ StackSub.factorWord I.after ++ b) -
      FreeWordAlg.word k (l ++ StackSub.factorWord I.after ++ [tagBlockQ I.1 r] ++ b)) 0 := by
  cases h : I.after with
  | none =>
    simp only [StackSub.factorWord, Option.toList_none, List.map_nil, List.append_nil, sub_self]
    exact HasVal.zero
  | some K =>
    have hd := I.disjoint_after K h
    have hp := blockCommPoly k (.inr K) I.1 r .blockQ hd
    have h' := CommutesWithZeroValue.of_value_zero k (Φ := Φ) (tagStep K) (tagBlockQ I.1 r)
      (blockCommSlot (.inr K) I.1 r .blockQ) hp (hΦ.long_zero k _) l b hc
    simpa only [h, StackSub.factorWord, Option.toList_some, List.map_cons, List.map_nil,
      neg_sub, neg_zero, List.append_assoc, List.cons_append, List.nil_append] using h'.neg

/-- The block extractor followed by the whole stack has the value obtained by
splitting around that block and commuting the later factor past the extractor. -/
theorem HasVal.stackBlockTest (hΦ : IsStructuralClean k X Y Φ)
    {J : MultiInterval} (I : StackSub J) (r : Fin b₀) (l b : List (Tag m₀))
    (hc : l.length + 8 + b.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagBlockQ I.1 r, tagStep J.1] ++ b))
      (HomOp.lmul (evalTagList k Y.toCRep l)
        (HomOp.rmul (stackTestValue k (Φ := Φ) I r) (evalTagList k X.toCRep b))) := by
  let B := StackSub.factorWord I.before
  let A := StackSub.factorWord I.after
  let Q := tagBlockQ I.1 r
  have hb : B.length ≤ 1 := StackSub.factorWord_length_le _
  have ha : A.length ≤ 1 := StackSub.factorWord_length_le _
  have hf := HasVal.factorStackStep k hΦ I (l ++ [Q]) b (by simp; omega)
  have hq := HasVal.blockQ_afterComm k hΦ I r l ([tagStep I.1.1] ++ B ++ b) (by
    simp only [List.length_append, List.length_singleton]
    omega)
  have ht := HasVal.lineBlockTest k (Φ := Φ) I.1 r (l ++ A) (B ++ b) (by
    simp only [List.length_append]
    omega)
  rw [evalTagList_append, evalTagList_append, HomOp.lmul_assoc, HomOp.rmul_assoc] at ht
  have hv (M : HomOp k X.X Y.X) :
      HomOp.lmul (evalTagList k Y.toCRep A)
        (HomOp.rmul (HomOp.rmul M (evalTagList k X.toCRep B)) (evalTagList k X.toCRep b)) =
        HomOp.rmul (HomOp.lmul (evalTagList k Y.toCRep A)
          (HomOp.rmul M (evalTagList k X.toCRep B))) (evalTagList k X.toCRep b) :=
    HomOp.lmul_rmul_assoc _ _ _
  rw [hv] at ht
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hf hq ht ⊢
  have hz := hf.trans hq
  rw [add_zero] at hz
  dsimp only [A, B, Q] at hz ht
  simpa only [sub_add_cancel, zero_add, stackTestValue] using hz.add ht

private theorem HasVal.stackMinorQN {J : MultiInterval} (I : StackSub J) (r : Fin b₀) :
    HasVal k Φ (FreeWordAlg.word k [tagBlockQ I.1 r, tagMinorN J, tagStep J.1] -
      FreeWordAlg.word k [tagBlockQ I.1 r, tagStep J.1]) 0 := by
  have hn : tagU ≠ tagMinorN J := by
    rw [tagU, ← namedTagEmb_u, tagMinorN]
    intro h
    cases namedTagEmb.injective h
  have hw := (word2_1_ne_word2_of_right (a := tagBlockQ I.1 r) (c := tagBlockQ I.1 r) hn).symm
  have h := HasVal.ofShort (k := k) (Φ := Φ) [] [tagStep J.1] (.inr (.inr (.minorQN J I r))) (by simp)
  simp only [shortLawWord, shortLawConstWord, word2_eq_pad, word2_1_eq_pad] at h hw
  rw [wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hw, FreeWordAlg.wrap_sub,
    FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h
  exact h

private theorem HasVal.stackMinorMQ {J : MultiInterval} (I H : StackSub J) (r e : Fin b₀) :
    HasVal k Φ (FreeWordAlg.word k [tagBlockQ I.1 r, tagMinor J H e .MQ, tagStep J.1] -
      FreeWordAlg.word k [tagBlockQ I.1 r, tagMinor J H e .M, tagBlockQ H.1 e, tagStep J.1]) 0 := by
  let d : ShortLawSlot b₀ m₀ := .inr (.inr (.minorBlkDef J H e 5))
  have he := wordLawUnpad_binaryDefinition k d (tagMinor J H e .MQ) (tagMinor J H e .M)
    (tagBlockQ H.1 e) (tagBlock_ne_padding H.1 e .blockQ) rfl
  have h := HasVal.ofShort (k := k) (Φ := Φ) [tagBlockQ I.1 r] [tagStep J.1] d (by simp)
  rw [he, FreeWordAlg.wrap_sub, FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h
  exact h

private theorem HasVal.stackMinorExpansion {J : MultiInterval} (I : StackSub J) (r : Fin b₀) :
    HasVal k Φ (FreeWordAlg.word k [tagBlockQ I.1 r, tagStep J.1] -
      ∑ w : StackSub J × Fin b₀,
        FreeWordAlg.word k [tagBlockQ I.1 r, tagMinor J w.1 w.2 .M, tagBlockQ w.1.1 w.2, tagStep J.1]) 0 := by
  have hQN := (HasVal.stackMinorQN k (Φ := Φ) I r).neg
  rw [neg_sub, neg_zero] at hQN
  have hN := HasVal.ofShort (k := k) (Φ := Φ) [tagBlockQ I.1 r] [tagStep J.1]
    (.inr (.inr (.minorNDef J))) (by simp)
  simp only [minorNDefinitionPoly k J, FreeWordAlg.wrap_sub, FreeWordAlg.wrap_sum, FreeWordAlg.wrap_word,
    List.cons_append, List.nil_append] at hN
  have hMQ := HasVal.sum Finset.univ (fun w : StackSub J × Fin b₀ ↦
      FreeWordAlg.word k [tagBlockQ I.1 r, tagMinor J w.1 w.2 .MQ, tagStep J.1] -
      FreeWordAlg.word k [tagBlockQ I.1 r, tagMinor J w.1 w.2 .M, tagBlockQ w.1.1 w.2, tagStep J.1])
    (fun _ ↦ (0 : HomOp k X.X Y.X)) (fun w _ ↦ HasVal.stackMinorMQ k (Φ := Φ) I w.1 r w.2)
  simp only [Finset.sum_const_zero, Finset.sum_sub_distrib] at hMQ
  simpa only [add_zero] using (hQN.trans hN).trans hMQ

/-- The minor inverse identity acts as the identity on the stack of values.
The proof applies the short identity to the whole step and compares its
expansion against the value of each individual block. -/
theorem stackTestValue_minor (hΦ : IsStructuralClean k X Y Φ) {J : MultiInterval} (I : StackSub J) (r : Fin b₀) :
    stackTestValue k (Φ := Φ) I r =
      ∑ w : StackSub J × Fin b₀,
        HomOp.lmul (evalTagList k Y.toCRep [tagBlockQ I.1 r, tagMinor J w.1 w.2 .M])
          (stackTestValue k (Φ := Φ) w.1 w.2) := by
  have hL := HasVal.stackBlockTest k hΦ I r [] [] (by simp)
  simp only [List.nil_append, List.append_nil, evalTagList_nil, HomOp.one_lmul, HomOp.rmul_one] at hL
  have hR := HasVal.sum Finset.univ (fun w : StackSub J × Fin b₀ ↦
      FreeWordAlg.word k [tagBlockQ I.1 r, tagMinor J w.1 w.2 .M, tagBlockQ w.1.1 w.2, tagStep J.1])
    (fun w ↦ HomOp.lmul (evalTagList k Y.toCRep [tagBlockQ I.1 r, tagMinor J w.1 w.2 .M])
      (stackTestValue k (Φ := Φ) w.1 w.2))
    (by
      intro w _
      simpa only [List.cons_append, List.nil_append, List.append_nil, evalTagList_nil, HomOp.rmul_one] using
        HasVal.stackBlockTest k hΦ w.1 w.2 [tagBlockQ I.1 r, tagMinor J w.1 w.2 .M] [] (by simp))
  exact hL.eq_of_sub_zero hΦ.toIsPreLineClean hR (HasVal.stackMinorExpansion k I r)

end GorensteinSymmetry.Part1
