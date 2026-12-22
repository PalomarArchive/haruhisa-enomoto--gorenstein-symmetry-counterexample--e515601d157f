module

public import GorensteinSymmetry.Part1.LineMaskCommutations

/-! # Commutation through the binary definitions of a line block -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

/-- The long commutation with a product of initial row operators. -/
abbrev opLPrefixCommSlot (t : ScalarArrowIdx ⊕ StepInterval) (I : LineInterval) (i : Fin (2 * I.1.len)) :
    LongLawSlot b₀ m₀ :=
  Sum.inl (Sum.inr (match t with
    | Sum.inl u => .scalarCommConst0 u (.opLPrefix I i)
    | Sum.inr J => .stepCommDisjLPre J I i))

private theorem opLPrefixCommPoly (t : ScalarArrowIdx ⊕ StepInterval) (I : LineInterval) (i : Fin (2 * I.1.len))
    (h : MaskCommActive t I) : wordLawUnpad k (longLawWord (opLPrefixCommSlot t I i)) =
      FreeWordAlg.word k [positionCommTag t, tagOpLPrefix I i] -
        FreeWordAlg.word k [tagOpLPrefix I i, positionCommTag t] := by
  have hne : positionCommTag t ≠ tagOpLPrefix I i := by
    cases t with
    | inl u => intro h; cases namedTagEmb.injective (show tagScalar u = tagOpLPrefix I i from h)
    | inr J => intro h; cases namedTagEmb.injective (show tagStep J = tagOpLPrefix I i from h)
  apply constantCommPoly k t _ _ hne
  cases t with
  | inl u => rfl
  | inr J =>
    have hJ : I.1.isDisjoint J = true := h
    simp only [longLawWord, longStructLawWord, hJ, ite_true, positionCommTag]

private def rowPosition (I : LineInterval) (i : Fin (2 * I.1.len)) : Fin 24 :=
  ⟨2 * I.1.start.val + i.val, by have := I.1.hbound; omega⟩

private theorem rowPosition_active (I : LineInterval) (i : Fin (2 * I.1.len)) :
    (⟨(rowPosition I i).val, by omega⟩ : Fin 26) ∈ I.1.activePos := by
  rw [StepInterval.activePos, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  change 2 * I.1.start.val ≤ 2 * I.1.start.val + i.val ∧
    2 * I.1.start.val + i.val < 2 * (I.1.start.val + I.1.len)
  omega

private theorem opLPrefixDef_zero (I : LineInterval) (i : Fin (2 * I.1.len)) (hi : i.val = 0) :
    wordLawUnpad k (shortLawWord (.inr (.inr (.opLPrefixDef I i)))) =
      FreeWordAlg.word k [tagOpLPrefix I i] - FreeWordAlg.word k [tagOpL (rowPosition I i)] := by
  have hne : word2_1 (tagOpLPrefix I i) ≠ word2_1 (tagOpL (rowPosition I i)) := by
    intro h
    cases namedTagEmb.injective (word2_1_injective h)
  have hpoly : shortLawWord (.inr (.inr (.opLPrefixDef I i))) =
      WordLaw.sub (word2_1 (tagOpLPrefix I i)) (word2_1 (tagOpL (rowPosition I i))) := by
    simp only [shortLawWord, shortLawConstWord, dite_eq_left hi, rowPosition]
  rw [hpoly]
  simp only [word2_1_eq_pad] at hne ⊢
  exact wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hne

private theorem opLPrefixDef_succ (I : LineInterval) (i : Fin (2 * I.1.len)) (hi : i.val ≠ 0) :
    wordLawUnpad k (shortLawWord (.inr (.inr (.opLPrefixDef I i)))) =
      FreeWordAlg.word k [tagOpLPrefix I i] - FreeWordAlg.word k
        [tagOpLPrefix I ⟨i.val - 1, by omega⟩, tagOpL (rowPosition I i)] := by
  apply wordLawUnpad_binaryDefinition k (.inr (.inr (.opLPrefixDef I i)))
  · rw [tagU, ← namedTagEmb_u, tagOpL]
    intro h
    cases namedTagEmb.injective h
  · simp only [shortLawWord, shortLawConstWord, dite_eq_right hi, rowPosition]

/-- The row products commute by their binary definitions. -/
theorem opLPrefixCommValue_zero (hΦ : IsPreLineClean k X Y Φ)
    (hpos : ∀ t p u, longOp k Φ (positionCommSlot t p u) = 0)
    (t : ScalarArrowIdx ⊕ StepInterval) (I : LineInterval) (hI : MaskCommActive t I) (i : Fin (2 * I.1.len)) :
    longOp k Φ (opLPrefixCommSlot t I i) = 0 ∧
      CommutesWithZeroValue k Φ (positionCommTag t) (tagOpLPrefix I i) := by
  let P (i : Fin (2 * I.1.len)) :=
    longOp k Φ (opLPrefixCommSlot t I i) = 0 ∧ CommutesWithZeroValue k Φ (positionCommTag t) (tagOpLPrefix I i)
  have go (n : ℕ) : ∀ j : Fin (2 * I.1.len), j.val < n → P j := by
    induction n with
    | zero => intro j h; omega
    | succ n ih =>
      intro j hj
      have ha : positionCommActive t ⟨(rowPosition I j).val, by omega⟩ :=
        maskCommActive_positions t I hI _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (rowPosition_active I j)))
      have hL := (opLCommValue_zero k hΦ hpos t (rowPosition I j) ha).2
      by_cases hz : j.val = 0
      · refine CommutesWithZeroValue.of_shortWord k hΦ _ _ (opLPrefixCommSlot t I j)
          (.inr (.inr (.opLPrefixDef I j))) [tagOpL (rowPosition I j)] (by simp)
          (opLPrefixCommPoly k t I j hI) (opLPrefixDef_zero k I j hz) ?_
        intro b hb
        simp only [List.mem_singleton] at hb
        simpa only [hb] using hL
      · let q : Fin (2 * I.1.len) := ⟨j.val - 1, by omega⟩
        have hP := (ih q (by dsimp only [q]; omega)).2
        refine CommutesWithZeroValue.of_shortWord k hΦ _ _ (opLPrefixCommSlot t I j)
          (.inr (.inr (.opLPrefixDef I j))) [tagOpLPrefix I q, tagOpL (rowPosition I j)] (by simp)
          (opLPrefixCommPoly k t I j hI) (opLPrefixDef_succ k I j hz) ?_
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact hP
        · exact hL
  exact go (i.val + 1) i (Nat.lt_succ_self _)

/-- The product of row operators on all active positions of an interval. -/
theorem opLInterval_commutes (hΦ : IsPreLineClean k X Y Φ)
    (hpos : ∀ t p u, longOp k Φ (positionCommSlot t p u) = 0)
    (t : ScalarArrowIdx ⊕ StepInterval) (I : LineInterval) (hI : MaskCommActive t I) :
    CommutesWithZeroValue k Φ (positionCommTag t) (tagOpLInterval I) :=
  (opLPrefixCommValue_zero k hΦ hpos t I hI ⟨2 * I.1.len - 1, by have := I.1.hpos; omega⟩).2

/-- The commutation of a scalar or step letter with any of the block names. -/
abbrev blockCommSlot (t : ScalarArrowIdx ⊕ StepInterval) (I : LineInterval) (r : Fin b₀) (b : BlockKind) :
    LongLawSlot b₀ m₀ :=
  Sum.inl (Sum.inr (match t with
    | Sum.inl u => .scalarCommBlock u (r, Sum.inl (I, b))
    | Sum.inr J => .stepCommDisjBlk J I r b))

theorem blockCommPoly (t : ScalarArrowIdx ⊕ StepInterval) (I : LineInterval) (r : Fin b₀) (b : BlockKind)
    (hI : MaskCommActive t I) : wordLawUnpad k (longLawWord (blockCommSlot t I r b)) =
      FreeWordAlg.word k [positionCommTag t, tagBlock I r b] - FreeWordAlg.word k [tagBlock I r b, positionCommTag t] := by
  have hne : positionCommTag t ≠ tagBlock I r b := by
    cases t with
    | inl u => intro h; cases namedTagEmb.injective (show tagScalar u = tagBlock I r b from h)
    | inr J => intro h; cases namedTagEmb.injective (show tagStep J = tagBlock I r b from h)
  apply constantCommPoly k t _ _ hne
  cases t with
  | inl u => rfl
  | inr J =>
    have hJ : I.1.isDisjoint J = true := hI
    simp only [longLawWord, longStructLawWord, hJ, ite_true, positionCommTag]

theorem tagBlock_ne_padding (I : LineInterval) (r : Fin b₀) (b : BlockKind) : tagBlock I r b ≠ tagU := by
  rw [tagBlock, tagU, ← namedTagEmb_u]
  intro h
  cases namedTagEmb.injective h

private theorem blockStartCommActive (t : ScalarArrowIdx ⊕ StepInterval) (I : LineInterval) (hI : MaskCommActive t I) :
    InputSlotCommActive t I.1.start := by
  cases t with
  | inl u => trivial
  | inr J =>
    have hd : I.1.start.val + I.1.len ≤ J.start.val ∨ J.start.val + J.len ≤ I.1.start.val := of_decide_eq_true hI
    change J.hasSlot I.1.start = false
    unfold StepInterval.hasSlot
    apply decide_eq_false_iff_not.mpr
    have hpos := I.1.hpos
    omega

private theorem blockQDefinitionPoly (I : LineInterval) (r : Fin b₀) :
    wordLawUnpad k (shortLawWord (.inr (.inr (.blockQDef I r)))) = FreeWordAlg.word k [tagBlockQ I r] -
      (FreeWordAlg.word k [tagBlock I r (.ulzr true)] - FreeWordAlg.word k [tagBlock I r (.ulzr false)]) := by
  classical
  let q := word2_1 (tagBlockQ I r)
  let p := word2_1 (tagBlock I r (.ulzr true))
  let n := word2_1 (tagBlock I r (.ulzr false))
  have hqp : q ≠ p := by
    intro h
    cases namedTagEmb.injective (word2_1_injective h)
  have hnp : n ≠ p := by
    intro h
    have he := namedTagEmb.injective (word2_1_injective h)
    cases he
  have hnq : n ≠ q := by
    intro h
    cases namedTagEmb.injective (word2_1_injective h)
  have coeff (w : Fin 2 → Tag m₀) :
      (shortLawWord (.inr (.inr (.blockQDef I r))) w).toField k =
        (if w = q then 1 else 0) - (if w = p then 1 else 0) + (if w = n then 1 else 0) := by
    change SignedCoeff.toField k (if w = q ∨ w = n then .pos else if w = p then .neg else .zero) = _
    by_cases h₁ : w = q
    · subst w
      simp [hqp, hnq.symm, SignedCoeff.toField]
    · by_cases h₂ : w = n
      · subst w
        simp [hnq, hnp, SignedCoeff.toField]
      · by_cases h₃ : w = p <;> simp [h₁, h₂, h₃, hqp.symm, hnp.symm, SignedCoeff.toField]
  unfold wordLawUnpad
  simp_rw [coeff, add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hw (a : Tag m₀) : Finsupp.single (unpadWord (word2_1 a)) (1 : k) = FreeWordAlg.word k [a] := by
    rw [word2_1_eq_pad, unpadWord_padRightWord _ _ (by simp)]
    rfl
  rw [show q = word2_1 (tagBlockQ I r) from rfl, show p = word2_1 (tagBlock I r (.ulzr true)) from rfl,
    show n = word2_1 (tagBlock I r (.ulzr false)) from rfl, hw, hw, hw]
  abel

/-- The block definitions propagate the Boolean-mask and auxiliary
commutations to every named line block. -/
theorem blockCommValue_zero (hΦ : IsPreLineClean k X Y Φ)
    (hpos : ∀ t p u, longOp k Φ (positionCommSlot t p u) = 0)
    (t : ScalarArrowIdx ⊕ StepInterval) (I : LineInterval) (r : Fin b₀) (hI : MaskCommActive t I) (b : BlockKind) :
    longOp k Φ (blockCommSlot t I r b) = 0 ∧ CommutesWithZeroValue k Φ (positionCommTag t) (tagBlock I r b) := by
  let v := positionCommTag t
  let Z := tagBlock I r
  let P (b : BlockKind) := longOp k Φ (blockCommSlot t I r b) = 0 ∧ CommutesWithZeroValue k Φ v (Z b)
  have hmask (s : Bool) : P (.maskZ s) := by
    have h := maskCommValue_zero k hΦ hpos t I r s hI
    exact ⟨h, CommutesWithZeroValue.of_value_zero k v (Z (.maskZ s)) _ (blockCommPoly k t I r _ hI) h⟩
  have hzr (s : Bool) : P (.zr s) := by
    have haux : tagOpRFull ≠ tagU := by
      rw [tagOpRFull, tagU, ← namedTagEmb_u]
      intro h
      cases namedTagEmb.injective h
    refine CommutesWithZeroValue.of_shortWord k hΦ v (Z (.zr s)) (blockCommSlot t I r (.zr s))
      (.inr (.inr (.zrDef I r s))) [Z (.maskZ s), tagOpRFull] (by simp) (blockCommPoly k t I r _ hI)
      (wordLawUnpad_binaryDefinition k _ _ _ _ haux rfl) ?_
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact (hmask s).2
    · exact (opRFullCommValue_zero k hΦ hpos t).2
  have hlzr (s : Bool) : P (.lzr s) := by
    refine CommutesWithZeroValue.of_shortWord k hΦ v (Z (.lzr s)) (blockCommSlot t I r (.lzr s))
      (.inr (.inr (.lzrDef I r s))) [tagOpLInterval I, Z (.zr s)] (by simp) (blockCommPoly k t I r _ hI)
      (wordLawUnpad_binaryDefinition k _ _ _ _ (tagBlock_ne_padding I r (.zr s)) rfl) ?_
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact opLInterval_commutes k hΦ hpos t I hI
    · exact (hzr s).2
  have hulzr (s : Bool) : P (.ulzr s) := by
    refine CommutesWithZeroValue.of_shortWord k hΦ v (Z (.ulzr s)) (blockCommSlot t I r (.ulzr s))
      (.inr (.inr (.ulzrDef I r s))) [tagOpUSlot I.1.start, Z (.lzr s)] (by simp) (blockCommPoly k t I r _ hI)
      (wordLawUnpad_binaryDefinition k _ _ _ _ (tagBlock_ne_padding I r (.lzr s)) rfl) ?_
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact (opUSlotCommValue_zero k hΦ hpos t I.1.start (blockStartCommActive t I hI)).2
    · exact (hlzr s).2
  cases b with
  | maskZ s => exact hmask s
  | zr s => exact hzr s
  | lzr s => exact hlzr s
  | ulzr s => exact hulzr s
  | blockQ =>
    apply CommutesWithZeroValue.of_long k hΦ v (Z .blockQ) _ (blockCommPoly k t I r _ hI)
    apply HasVal.commuteShortDefinitionZero k v (Z .blockQ) (.inr (.inr (.blockQDef I r))) _ (blockQDefinitionPoly k I r)
    simp only [FreeWordAlg.wrap_sub, FreeWordAlg.wrap_word, List.nil_append, List.append_nil, List.singleton_append]
    rw [sub_sub_sub_comm]
    have h₁ := (hulzr true).2 [] [] (by simp)
    have h₂ := (hulzr false).2 [] [] (by simp)
    simp only [List.nil_append, List.append_nil] at h₁ h₂
    simpa only [sub_zero] using h₁.sub h₂

end GorensteinSymmetry.Part1
