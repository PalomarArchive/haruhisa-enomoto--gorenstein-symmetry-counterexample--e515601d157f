module

public import GorensteinSymmetry.Part1.LineMinorMasks

/-! # Commutator values of the minor-inverse rows -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

private def evalUniform (Z : ARep k) : PosMat k m₀ →+* EndOp k Z.X :=
  Z.toCRep.evalCommonOp.comp (CommonOp.ofPosMatRingHom.comp (Pi.constRingHom Vertex (PosMat k m₀)))

private theorem evalMinor (Z : ARep k) (J : MultiInterval) (I : StackSub J) (r : Fin b₀) (b : MinorKind) :
    Z.toCRep.evalCommonOp (substTagOp k (tagMinor J I r b)) = evalUniform k Z (minorKindMat k J I r b) := by
  rw [substTagOp_of_isConst k (isConstTag_tagMinor J I r b)]
  simp only [constPosMat_tagMinor]
  rfl

private theorem evalMinorR0 (Z : ARep k) (J : MultiInterval) :
    Z.toCRep.evalCommonOp (substTagOp k (tagMinorR0 J)) = evalUniform k Z (diagMask (minorData k J).maskR0) := by
  rw [substTagOp_of_isConst k (isConstTag_tagMinorR0 J)]
  simp only [constPosMat_tagMinorR0]
  rfl

private theorem evalMinorR0_idem (Z : ARep k) (J : MultiInterval) :
    let R := Z.toCRep.evalCommonOp (substTagOp k (tagMinorR0 J))
    R * R = R := by
  dsimp only
  rw [evalMinorR0 k Z J, ← map_mul, diagMask_idem]

private theorem evalMinor_sum_products (Z : ARep k) (J : MultiInterval) :
    (∑ p : StackSub J × Fin b₀, Z.toCRep.evalCommonOp (substTagOp k (tagMinor J p.1 p.2 .M)) *
      Z.toCRep.evalCommonOp (substTagOp k (tagMinor J p.1 p.2 .C0))) = Z.toCRep.evalCommonOp (substTagOp k (tagMinorR0 J)) := by
  simp only [evalMinor k, evalMinorR0 k, ← map_mul, minorKindMat]
  rw [← map_sum]
  exact congrArg (evalUniform k Z) (by simp_rw [← (minorData k J).hMC]; exact (minorData k J).hSumMC)

private theorem minorR0_ne_padding (J : MultiInterval) : tagMinorR0 J ≠ tagU := by
  rw [tagMinorR0, tagU, ← namedTagEmb_u]
  intro h
  cases namedTagEmb.injective h

private theorem minorDefPoly (J : MultiInterval) (I : StackSub J) (r : Fin b₀) (i : Fin 6)
    (b a c : Tag m₀) (hc : c ≠ tagU)
    (h : shortLawWord (.inr (.inr (.minorBlkDef J I r i))) = WordLaw.sub (word2_1 b) (word2 a c)) :
    wordLawUnpad k (shortLawWord (.inr (.inr (.minorBlkDef J I r i)))) =
      FreeWordAlg.word k [b] - FreeWordAlg.word k [a, c] :=
  wordLawUnpad_binaryDefinition k _ b a c hc h

private theorem minorC0MCommutes (s : ScalarArrowIdx) (J : MultiInterval) (v w : StackSub J × Fin b₀)
    (hP : longOp k Φ (scalarMinorCommSlot s J v.1 v.2 .P) = 0) :
    HasVal k Φ (FreeWordAlg.word k [tagScalar s, tagMinor J v.1 v.2 .C0, tagMinor J w.1 w.2 .M] -
      FreeWordAlg.word k [tagMinor J v.1 v.2 .C0, tagMinor J w.1 w.2 .M, tagScalar s]) 0 := by
  classical
  let a := tagMinor J v.1 v.2 .C0
  let b := tagMinor J w.1 w.2 .M
  let t := tagScalar s
  let p := tagMinor J v.1 v.2 .P
  let d : ShortLawSlot b₀ m₀ := .inr (.inr (.minorC0M J v.1 v.2 w.1 w.2))
  have h₁ := HasVal.ofShort (k := k) (Φ := Φ) [t] [] d (by simp)
  have h₂ := HasVal.ofShort (k := k) (Φ := Φ) [] [t] d (by simp)
  by_cases h : v.1 = w.1 ∧ v.2 = w.2
  · have hd : wordLawUnpad k (shortLawWord d) = FreeWordAlg.word k [a, b] - FreeWordAlg.word k [p] := by
      have hne : word2 a b ≠ word2_1 p := (word2_1_ne_word2_of_right (tagMinor_ne_padding J w.1 w.2 .M).symm).symm
      simp only [d, shortLawWord, shortLawConstWord, ite_eq_left h, word2_eq_pad, word2_1_eq_pad] at hne ⊢
      exact wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hne
    have h₃ := HasVal.longComm k (Φ := Φ) t p (scalarMinorCommSlot s J v.1 v.2 .P)
      (scalarMinorCommPoly k s J v.1 v.2 .P) [] [] (by simp)
    rw [hP, HomOp.zero_rmul, HomOp.lmul_zero] at h₃
    simp only [hd, FreeWordAlg.wrap_sub, FreeWordAlg.wrap_word, List.nil_append, List.append_nil, List.cons_append] at h₁ h₂
    simp only [List.nil_append, List.append_nil] at h₃
    have h₄ := h₂.neg
    simp only [neg_sub, neg_zero] at h₄
    simpa only [add_zero] using (h₁.trans h₃).trans h₄
  · have hd : wordLawUnpad k (shortLawWord d) = FreeWordAlg.word k [a, b] := by
      simp only [d, shortLawWord, shortLawConstWord, ite_eq_right h, word2_eq_pad]
      exact wordLawUnpad_singlePos_pad k _ (by simp)
    simp only [hd, FreeWordAlg.wrap_word, List.nil_append, List.append_nil, List.cons_append] at h₁ h₂
    simpa only [sub_zero] using h₁.sub h₂

private theorem minorPQComm_zero (hΦ : IsPreLineClean k X Y Φ)
    (hpos : ∀ t p u, longOp k Φ (positionCommSlot t p u) = 0)
    (s : ScalarArrowIdx) (J : MultiInterval) (I : StackSub J) (r : Fin b₀) :
    longOp k Φ (scalarMinorCommSlot s J I r .PQ) = 0 ∧
      CommutesWithZeroValue k Φ (tagScalar s) (tagMinor J I r .PQ) := by
  have hp := minorMaskCommValue_zero k hΦ hpos s (.row J I r)
  have hq := (blockCommValue_zero k hΦ hpos (.inl s) I.1 r trivial .blockQ).2
  refine CommutesWithZeroValue.of_shortWord k hΦ (tagScalar s) (tagMinor J I r .PQ) (scalarMinorCommSlot s J I r .PQ)
    (.inr (.inr (.minorBlkDef J I r 0))) [tagMinor J I r .P, tagBlockQ I.1 r] (by simp)
    (scalarMinorCommPoly k s J I r .PQ)
    (minorDefPoly k J I r 0 _ _ _ (tagBlock_ne_padding I.1 r .blockQ) rfl) ?_
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact CommutesWithZeroValue.of_value_zero k _ _ _ (scalarMinorCommPoly k s J I r .P) hp
  · exact hq

private theorem minorC0Comm_zero (hΦ : IsPreLineClean k X Y Φ)
    (hpos : ∀ t p u, longOp k Φ (positionCommSlot t p u) = 0)
    (s : ScalarArrowIdx) (J : MultiInterval) (I : StackSub J) (r : Fin b₀) :
    longOp k Φ (scalarMinorCommSlot s J I r .C0) = 0 ∧
      CommutesWithZeroValue k Φ (tagScalar s) (tagMinor J I r .C0) := by
  have hr := minorMaskCommValue_zero k hΦ hpos s (.column J)
  refine CommutesWithZeroValue.of_shortWord k hΦ (tagScalar s) (tagMinor J I r .C0) (scalarMinorCommSlot s J I r .C0)
    (.inr (.inr (.minorBlkDef J I r 1))) [tagMinor J I r .PQ, tagMinorR0 J] (by simp)
    (scalarMinorCommPoly k s J I r .C0)
    (minorDefPoly k J I r 1 _ _ _ (minorR0_ne_padding J) rfl) ?_
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact (minorPQComm_zero k hΦ hpos s J I r).2
  · exact CommutesWithZeroValue.of_value_zero k _ _ _ (scalarConstCommPoly k s (.minorR0 J) rfl) hr

/-- The inverse row commutator is supported at the column mask and killed
by every extracted minor row. The minor inverse identity forces it to vanish. -/
theorem minorMCommValue_zero (hΦ : IsPreLineClean k X Y Φ)
    (hpos : ∀ t p u, longOp k Φ (positionCommSlot t p u) = 0)
    (s : ScalarArrowIdx) (J : MultiInterval) (v : StackSub J × Fin b₀) :
    longOp k Φ (scalarMinorCommSlot s J v.1 v.2 .M) = 0 := by
  let t := tagScalar s
  let R := tagMinorR0 J
  let dR := scalarConstCommSlot s (.minorR0 J)
  let a (v : StackSub J × Fin b₀) (b : MinorKind) := tagMinor J v.1 v.2 b
  let d (v : StackSub J × Fin b₀) (b : MinorKind) := scalarMinorCommSlot s J v.1 v.2 b
  let E (Z : ARep k) (b : Tag m₀) := Z.toCRep.evalCommonOp (substTagOp k b)
  have hR : longOp k Φ dR = 0 := minorMaskCommValue_zero k hΦ hpos s (.column J)
  have hP (v : StackSub J × Fin b₀) : longOp k Φ (d v .P) = 0 :=
    minorMaskCommValue_zero k hΦ hpos s (.row J v.1 v.2)
  have hC (v : StackSub J × Fin b₀) : longOp k Φ (d v .C0) = 0 :=
    (minorC0Comm_zero k hΦ hpos s J v.1 v.2).1
  let m := longOp k Φ (d v .M)
  let r := longOp k Φ (d v .RM)
  have hRm : r = HomOp.lmul (E Y R) m := by
    have h := longCommValue_of_binaryDefinition k hΦ t R (a v .M) (a v .RM) dR (d v .M) (d v .RM)
      (.inr (.inr (.minorBlkDef J v.1 v.2 2))) (scalarConstCommPoly k s (.minorR0 J) rfl)
      (scalarMinorCommPoly k s J v.1 v.2 .M) (scalarMinorCommPoly k s J v.1 v.2 .RM)
      (minorDefPoly k J v.1 v.2 2 _ _ _ (tagMinor_ne_padding J v.1 v.2 .M) rfl)
    rw [hR, HomOp.zero_rmul, zero_add] at h
    exact h
  have hMr : m = HomOp.rmul r (E X (a v .P)) := by
    have h := longCommValue_of_binaryDefinition k hΦ t (a v .RM) (a v .P) (a v .M) (d v .RM) (d v .P) (d v .M)
      (.inr (.inr (.minorBlkDef J v.1 v.2 3))) (scalarMinorCommPoly k s J v.1 v.2 .RM)
      (scalarMinorCommPoly k s J v.1 v.2 .P) (scalarMinorCommPoly k s J v.1 v.2 .M)
      (minorDefPoly k J v.1 v.2 3 _ _ _ (tagMinor_ne_padding J v.1 v.2 .P) rfl)
    rw [hP v, HomOp.lmul_zero, add_zero] at h
    exact h
  have hRr : HomOp.lmul (E Y R) r = r := by
    rw [hRm, ← HomOp.lmul_assoc, show E Y R * E Y R = E Y R from evalMinorR0_idem k Y J]
  have hm : HomOp.lmul (E Y R) m = m := by
    rw [hMr, HomOp.lmul_rmul_assoc, hRr]
  have hkill (w : StackSub J × Fin b₀) : HomOp.lmul (E Y (a w .C0)) m = 0 := by
    have h₁ := HasVal.longCommProduct k (Φ := Φ) t (a w .C0) (a v .M) (d w .C0) (d v .M)
      (scalarMinorCommPoly k s J w.1 w.2 .C0) (scalarMinorCommPoly k s J v.1 v.2 .M)
    rw [hC w, HomOp.zero_rmul, zero_add] at h₁
    exact h₁.eq_of_same_poly hΦ (minorC0MCommutes k s J w v (hP w))
  have hsum : ∑ w : StackSub J × Fin b₀, E Y (a w .M) * E Y (a w .C0) = E Y R := evalMinor_sum_products k Y J
  change m = 0
  rw [← hm, ← hsum, HomOp.sum_lmul]
  simp only [HomOp.lmul_assoc, hkill, HomOp.lmul_zero, Finset.sum_const_zero]

/-- Once the inverse row commutes, every minor block commutes by its
binary definition. -/
theorem minorBlockCommValue_zero (hΦ : IsPreLineClean k X Y Φ)
    (hpos : ∀ t p u, longOp k Φ (positionCommSlot t p u) = 0)
    (s : ScalarArrowIdx) (J : MultiInterval) (I : StackSub J) (r : Fin b₀) (b : MinorKind) :
    longOp k Φ (scalarMinorCommSlot s J I r b) = 0 := by
  let m := tagMinor J I r .M
  have hM : longOp k Φ (scalarMinorCommSlot s J I r .M) = 0 := minorMCommValue_zero k hΦ hpos s J (I, r)
  cases b with
  | P => exact minorMaskCommValue_zero k hΦ hpos s (.row J I r)
  | M => exact hM
  | PQ => exact (minorPQComm_zero k hΦ hpos s J I r).1
  | C0 => exact (minorC0Comm_zero k hΦ hpos s J I r).1
  | RM =>
    have h := longCommValue_of_binaryDefinition k hΦ (tagScalar s) (tagMinorR0 J) m (tagMinor J I r .RM)
      (scalarConstCommSlot s (.minorR0 J)) (scalarMinorCommSlot s J I r .M) (scalarMinorCommSlot s J I r .RM)
      (.inr (.inr (.minorBlkDef J I r 2))) (scalarConstCommPoly k s (.minorR0 J) rfl)
      (scalarMinorCommPoly k s J I r .M) (scalarMinorCommPoly k s J I r .RM)
      (minorDefPoly k J I r 2 _ _ _ (tagMinor_ne_padding J I r .M) rfl)
    rw [h, minorMaskCommValue_zero k hΦ hpos s (.column J), hM, HomOp.zero_rmul, HomOp.lmul_zero, add_zero]
  | MC =>
    have h := longCommValue_of_binaryDefinition k hΦ (tagScalar s) m (tagMinor J I r .C0) (tagMinor J I r .MC)
      (scalarMinorCommSlot s J I r .M) (scalarMinorCommSlot s J I r .C0) (scalarMinorCommSlot s J I r .MC)
      (.inr (.inr (.minorBlkDef J I r 4))) (scalarMinorCommPoly k s J I r .M)
      (scalarMinorCommPoly k s J I r .C0) (scalarMinorCommPoly k s J I r .MC)
      (minorDefPoly k J I r 4 _ _ _ (tagMinor_ne_padding J I r .C0) rfl)
    rw [h, hM, (minorC0Comm_zero k hΦ hpos s J I r).1, HomOp.zero_rmul, HomOp.lmul_zero, add_zero]
  | MQ =>
    have h := longCommValue_of_binaryDefinition k hΦ (tagScalar s) m (tagBlockQ I.1 r) (tagMinor J I r .MQ)
      (scalarMinorCommSlot s J I r .M) (blockCommSlot (.inl s) I.1 r .blockQ) (scalarMinorCommSlot s J I r .MQ)
      (.inr (.inr (.minorBlkDef J I r 5))) (scalarMinorCommPoly k s J I r .M)
      (blockCommPoly k (.inl s) I.1 r .blockQ trivial) (scalarMinorCommPoly k s J I r .MQ)
      (minorDefPoly k J I r 5 _ _ _ (tagBlock_ne_padding I.1 r .blockQ) rfl)
    rw [h, hM, (blockCommValue_zero k hΦ hpos (.inl s) I.1 r trivial .blockQ).1,
      HomOp.zero_rmul, HomOp.lmul_zero, add_zero]

theorem minorNDefinitionPoly (J : MultiInterval) :
    wordLawUnpad k (shortLawWord (.inr (.inr (.minorNDef J)))) =
      FreeWordAlg.word k [tagMinorN J] - ∑ p : StackSub J × Fin b₀, FreeWordAlg.word k [tagMinor J p.1 p.2 .MQ] := by
  classical
  have hinj : Function.Injective (fun p : StackSub J × Fin b₀ ↦ word2_1 (tagMinor J p.1 p.2 .MQ)) := by
    rintro ⟨I, r⟩ ⟨I', r'⟩ h
    cases namedTagEmb.injective (word2_1_injective h)
    rfl
  have hne (p : StackSub J × Fin b₀) : word2_1 (tagMinor J p.1 p.2 .MQ) ≠ word2_1 (tagMinorN J) := by
    intro h
    cases namedTagEmb.injective (word2_1_injective h)
  simp only [shortLawWord, shortLawConstWord, word2_1_eq_pad] at hinj hne ⊢
  exact wordLawUnpad_subSum_pad k _ _ (by simp) (by simp) hinj hne

/-- The total minor operator is the sum of the normalized `MQ` blocks. -/
theorem minorNCommValue_zero (hΦ : IsPreLineClean k X Y Φ)
    (hpos : ∀ t p u, longOp k Φ (positionCommSlot t p u) = 0)
    (s : ScalarArrowIdx) (J : MultiInterval) : longOp k Φ (scalarConstCommSlot s (.minorN J)) = 0 := by
  have hp (p : StackSub J × Fin b₀) : CommutesWithZeroValue k Φ (tagScalar s) (tagMinor J p.1 p.2 .MQ) :=
    CommutesWithZeroValue.of_value_zero k _ _ _ (scalarMinorCommPoly k s J p.1 p.2 .MQ)
      (minorBlockCommValue_zero k hΦ hpos s J p.1 p.2 .MQ)
  refine (CommutesWithZeroValue.of_long k hΦ (tagScalar s) (tagMinorN J) _ (scalarConstCommPoly k s (.minorN J) rfl) ?_).1
  apply HasVal.commuteShortDefinitionZero k _ _ (.inr (.inr (.minorNDef J))) _ (minorNDefinitionPoly k J)
  apply HasVal.commuteSumZero
  intro p _
  rw [FreeWordAlg.wrap_word, FreeWordAlg.wrap_word]
  exact hp p [] [] (by simp)

end GorensteinSymmetry.Part1
