module

public import GorensteinSymmetry.Part1.LineConstantDefinitions

/-! # Commutation with the auxiliary position operators -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

theorem tagX_as_posUnit (p : Fin 26) (i : Fin m₀) : ∃ u, tagX p i = tagPosUnit p u := by
  unfold tagX
  split_ifs with hi
  · exact ⟨.d positionZero, rfl⟩
  · exact ⟨.x ⟨i, hi⟩, rfl⟩

private theorem tagF_as_posUnit (p : Fin 26) (i : Fin m₀) : ∃ u, tagF p i = tagPosUnit p u := by
  unfold tagF
  split_ifs with hi
  · exact ⟨.d positionZero, rfl⟩
  · exact ⟨.f ⟨i, hi⟩, rfl⟩

theorem constantCommPoly (t : ScalarArrowIdx ⊕ StepInterval) (b : Tag m₀)
    (s : LongLawSlot b₀ m₀) (hne : positionCommTag t ≠ b)
    (hs : longLawWord s = WordLaw.sub (word6 [positionCommTag t, b]) (word6 [b, positionCommTag t])) :
    wordLawUnpad k (longLawWord s) =
      FreeWordAlg.word k [positionCommTag t, b] - FreeWordAlg.word k [b, positionCommTag t] := by
  rw [hs]
  apply wordLawUnpad_sub_pad k _ _ (by simp) (by simp)
  intro h
  exact hne (congrFun h ⟨5, by decide⟩)

private theorem positionCommTag_ne_namedConst (t : ScalarArrowIdx ⊕ StepInterval) (c : NamedTagConst0)
    (hc : c.isConstant = true) : positionCommTag t ≠ namedTagEmb (Sum.inl c) := by
  intro h
  have h' := congrArg isConstTag h
  rw [isConstTag_positionCommTag, isConstTag_namedTagEmb] at h'
  change false = c.isConstant at h'
  simp [hc] at h'

/-- The commutator slot for a sum of named rows on one position. -/
abbrev opLCommSlot (t : ScalarArrowIdx ⊕ StepInterval) (j : Fin 24) : LongLawSlot b₀ m₀ :=
  Sum.inl (Sum.inr (match t with
    | Sum.inl s => .scalarCommConst0 s (.opL j)
    | Sum.inr J => .stepCommDisjL J j))

private theorem opLDefinitionPoly (j : Fin 24) :
    wordLawUnpad k (shortLawWord (.inr (.inr (.opLDef j)))) =
      FreeWordAlg.word k [tagOpL j] - ∑ i : Fin m₀, FreeWordAlg.word k [tagF ⟨j.val, by omega⟩ i] := by
  let p : Fin 26 := ⟨j.val, by omega⟩
  have hinj : Function.Injective (fun i : Fin m₀ ↦ word2_1 (tagF p i)) := word2_1_injective.comp (tagF_injective p)
  have hne (i : Fin m₀) : word2_1 (tagF p i) ≠ word2_1 (tagOpL j) := by
    intro h
    obtain ⟨u, hu⟩ := tagF_as_posUnit p i
    have h' := word2_1_injective h
    rw [hu] at h'
    cases namedTagEmb.injective h'
  simp only [shortLawWord, shortLawConstWord, word2_1_eq_pad] at hinj hne ⊢
  exact wordLawUnpad_subSum_pad k [tagOpL j] (fun i ↦ [tagF p i]) (by simp) (by simp) hinj hne

/-- The operator that sums row units commutes whenever its position is active
for the normalized commutations of the variable letter. -/
theorem opLCommValue_zero (hΦ : IsPreLineClean k X Y Φ)
    (hpos : ∀ t p u, longOp k Φ (positionCommSlot t p u) = 0)
    (t : ScalarArrowIdx ⊕ StepInterval) (j : Fin 24) (hj : positionCommActive t ⟨j.val, by omega⟩) :
    longOp k Φ (opLCommSlot t j) = 0 ∧ CommutesWithZeroValue k Φ (positionCommTag t) (tagOpL j) := by
  have hs : longLawWord (opLCommSlot t j) =
      WordLaw.sub (word6 [positionCommTag t, tagOpL j]) (word6 [tagOpL j, positionCommTag t]) := by
    cases t with
    | inl s => rfl
    | inr J =>
      have hJ : (⟨j.val, by omega⟩ : Fin 26) ∉ J.activePos := hj
      simp only [longLawWord, longStructLawWord, ite_eq_left hJ, positionCommTag]
  apply CommutesWithZeroValue.of_long k hΦ _ _ (opLCommSlot t j)
    (constantCommPoly k t (tagOpL j) _ (positionCommTag_ne_namedConst t (.opL j) rfl) hs)
  apply HasVal.commuteShortDefinitionZero k _ _ (.inr (.inr (.opLDef j))) _ (opLDefinitionPoly k j)
  apply HasVal.commuteSumZero
  intro i _
  obtain ⟨u, hu⟩ := tagF_as_posUnit ⟨j.val, by omega⟩ i
  rw [hu, FreeWordAlg.wrap_word, FreeWordAlg.wrap_word]
  exact CommutesWithZeroValue.positionUnit k hpos t ⟨j.val, by omega⟩ u hj [] [] (by simp)

private def opAuxPos (c : Fin 2) : Fin 26 := if c.val = 0 then auxPos1 else auxPos2

private theorem opAuxPos_active (t : ScalarArrowIdx ⊕ StepInterval) (c : Fin 2) : positionCommActive t (opAuxPos c) := by
  cases t with
  | inl s => trivial
  | inr J =>
    change opAuxPos c ∉ J.activePos
    intro h
    rw [StepInterval.activePos, Finset.mem_filter] at h
    have hb := J.hbound
    have hlt := h.2.2
    unfold opAuxPos at hlt
    split_ifs at hlt <;> simp only [auxPos1, auxPos2] at hlt <;> omega

/-- The commutator slot for a sum of columns at an auxiliary position. -/
abbrev opRCommSlot (t : ScalarArrowIdx ⊕ StepInterval) (c : Fin 2) : LongLawSlot b₀ m₀ :=
  Sum.inl (Sum.inr (match t with
    | Sum.inl s => .scalarCommConst0 s (.opR c)
    | Sum.inr J => .stepCommAuxR J (some c)))

private theorem opRDefinitionPoly (c : Fin 2) :
    wordLawUnpad k (shortLawWord (.inr (.inr (.opRDef c)))) =
      FreeWordAlg.word k [tagOpR c] - ∑ i : Fin m₀, FreeWordAlg.word k [tagX (opAuxPos c) i] := by
  have hinj : Function.Injective (fun i : Fin m₀ ↦ word2_1 (tagX (opAuxPos c) i)) :=
    word2_1_injective.comp (tagX_injective _)
  have hne (i : Fin m₀) : word2_1 (tagX (opAuxPos c) i) ≠ word2_1 (tagOpR c) := by
    intro h
    obtain ⟨u, hu⟩ := tagX_as_posUnit (opAuxPos c) i
    have h' := word2_1_injective h
    rw [hu] at h'
    cases namedTagEmb.injective h'
  simp only [shortLawWord, shortLawConstWord, word2_1_eq_pad] at hinj hne ⊢
  exact wordLawUnpad_subSum_pad k [tagOpR c] (fun i ↦ [tagX (opAuxPos c) i]) (by simp) (by simp) hinj hne

/-- Every step interval omits the auxiliary positions, so the column-sum
operator on either auxiliary position has zero commutator value. -/
theorem opRCommValue_zero (hΦ : IsPreLineClean k X Y Φ)
    (hpos : ∀ t p u, longOp k Φ (positionCommSlot t p u) = 0)
    (t : ScalarArrowIdx ⊕ StepInterval) (c : Fin 2) :
    longOp k Φ (opRCommSlot t c) = 0 ∧ CommutesWithZeroValue k Φ (positionCommTag t) (tagOpR c) := by
  have hs : longLawWord (opRCommSlot t c) =
      WordLaw.sub (word6 [positionCommTag t, tagOpR c]) (word6 [tagOpR c, positionCommTag t]) := by
    cases t <;> rfl
  apply CommutesWithZeroValue.of_long k hΦ _ _ (opRCommSlot t c)
    (constantCommPoly k t (tagOpR c) _ (positionCommTag_ne_namedConst t (.opR c) rfl) hs)
  apply HasVal.commuteShortDefinitionZero k _ _ (.inr (.inr (.opRDef c))) _ (opRDefinitionPoly k c)
  apply HasVal.commuteSumZero
  intro i _
  obtain ⟨u, hu⟩ := tagX_as_posUnit (opAuxPos c) i
  rw [hu, FreeWordAlg.wrap_word, FreeWordAlg.wrap_word]
  exact CommutesWithZeroValue.positionUnit k hpos t (opAuxPos c) u (opAuxPos_active t c) [] [] (by simp)

/-- The commutator slot for the product over both auxiliary positions. -/
abbrev opRFullCommSlot (t : ScalarArrowIdx ⊕ StepInterval) : LongLawSlot b₀ m₀ :=
  Sum.inl (Sum.inr (match t with
    | Sum.inl s => .scalarCommConst0 s .opRFull
    | Sum.inr J => .stepCommAuxR J none))

/-- The product of the column sums on the two auxiliary positions has the
same zero commutator value as its factors. -/
theorem opRFullCommValue_zero (hΦ : IsPreLineClean k X Y Φ)
    (hpos : ∀ t p u, longOp k Φ (positionCommSlot t p u) = 0)
    (t : ScalarArrowIdx ⊕ StepInterval) :
    longOp k Φ (opRFullCommSlot t) = 0 ∧ CommutesWithZeroValue k Φ (positionCommTag t) tagOpRFull := by
  have hs : longLawWord (opRFullCommSlot t) =
      WordLaw.sub (word6 [positionCommTag t, tagOpRFull]) (word6 [tagOpRFull, positionCommTag t]) := by
    cases t <;> rfl
  refine CommutesWithZeroValue.of_shortWord k hΦ _ _ (opRFullCommSlot t) (.inr (.inr .opRFullDef))
    [tagOpR 0, tagOpR 1] (by simp)
    (constantCommPoly k t tagOpRFull _ (positionCommTag_ne_namedConst t .opRFull rfl) hs) ?_ ?_
  · have hn : word2_1 tagOpRFull ≠ word2 (tagOpR 0) (tagOpR 1) := by
      apply word2_1_ne_word2_of_left
      intro h
      cases namedTagEmb.injective h
    simp only [shortLawWord, shortLawConstWord, word2_eq_pad, word2_1_eq_pad] at hn ⊢
    exact wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hn
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact (opRCommValue_zero k hΦ hpos t 0).2
    · exact (opRCommValue_zero k hΦ hpos t 1).2

private def opInputPos (a : Fin 12) (c : Fin 2) : Fin 26 := if c.val = 0 then slotPos1 a else slotPos2 a

/-- A slot is available for commutation when it is outside the step interval. -/
@[expose] def InputSlotCommActive (t : ScalarArrowIdx ⊕ StepInterval) (a : Fin 12) : Prop :=
  match t with
  | Sum.inl _ => True
  | Sum.inr J => J.hasSlot a = false

private theorem opInputPos_active (t : ScalarArrowIdx ⊕ StepInterval) (a : Fin 12) (c : Fin 2)
    (ha : InputSlotCommActive t a) : positionCommActive t (opInputPos a c) := by
  cases t with
  | inl u => trivial
  | inr J =>
    change J.hasSlot a = false at ha
    have hn : ¬(J.start.val ≤ a.val ∧ a.val < J.start.val + J.len) := of_decide_eq_false ha
    change opInputPos a c ∉ J.activePos
    intro h
    rw [StepInterval.activePos, Finset.mem_filter] at h
    have hh := h.2
    unfold opInputPos at hh
    apply hn
    split_ifs at hh <;> simp only [slotPos1, slotPos2] at hh <;> omega

/-- The commutator slot for an input operator and its corresponding auxiliary position. -/
abbrev opUCommSlot (t : ScalarArrowIdx ⊕ StepInterval) (a : Fin 12) (c : Fin 2) : LongLawSlot b₀ m₀ :=
  Sum.inl (Sum.inr (match t with
    | Sum.inl u => .scalarCommConst0 u (.opU a c)
    | Sum.inr J => .stepCommDisjU J a (some c)))

private theorem opUDefinitionPoly (a : Fin 12) (c : Fin 2) :
    wordLawUnpad k (shortLawWord (.inr (.inr (.opUDef a c)))) = FreeWordAlg.word k [tagOpU a c] -
      ∑ i : Fin m₀, FreeWordAlg.word k [tagX (opInputPos a c) i, tagF (opAuxPos c) i] := by
  have hinj : Function.Injective (fun i : Fin m₀ ↦ word2 (tagX (opInputPos a c) i) (tagF (opAuxPos c) i)) :=
    fun i j h ↦ tagX_injective _ (congrFun h ⟨1, by decide⟩)
  have hne (i : Fin m₀) : word2 (tagX (opInputPos a c) i) (tagF (opAuxPos c) i) ≠ word2_1 (tagOpU a c) :=
    fun h ↦ tagF_ne_tagU _ _ (congrFun h ⟨0, by decide⟩)
  simp only [shortLawWord, shortLawConstWord, word2_eq_pad, word2_1_eq_pad] at hinj hne ⊢
  exact wordLawUnpad_subSum_pad k [tagOpU a c] (fun i ↦ [tagX (opInputPos a c) i, tagF (opAuxPos c) i])
    (by simp) (by simp) hinj hne

/-- An input operator commutes with a variable letter when both of its
positions are active for position commutation. -/
theorem opUCommValue_zero (hΦ : IsPreLineClean k X Y Φ)
    (hpos : ∀ t p u, longOp k Φ (positionCommSlot t p u) = 0)
    (t : ScalarArrowIdx ⊕ StepInterval) (a : Fin 12) (c : Fin 2) (ha : InputSlotCommActive t a) :
    longOp k Φ (opUCommSlot t a c) = 0 ∧ CommutesWithZeroValue k Φ (positionCommTag t) (tagOpU a c) := by
  have hs : longLawWord (opUCommSlot t a c) =
      WordLaw.sub (word6 [positionCommTag t, tagOpU a c]) (word6 [tagOpU a c, positionCommTag t]) := by
    cases t with
    | inl u => rfl
    | inr J =>
      have hJ : J.hasSlot a = false := ha
      simp only [longLawWord, longStructLawWord, hJ, Bool.not_false, ite_true, positionCommTag]
  apply CommutesWithZeroValue.of_long k hΦ _ _ (opUCommSlot t a c)
    (constantCommPoly k t (tagOpU a c) _ (positionCommTag_ne_namedConst t (.opU a c) rfl) hs)
  apply HasVal.commuteShortDefinitionZero k _ _ (.inr (.inr (.opUDef a c))) _ (opUDefinitionPoly k a c)
  apply HasVal.commuteSumZero
  intro i _
  rw [FreeWordAlg.wrap_word, FreeWordAlg.wrap_word]
  apply HasVal.commuteWordZero k _ [tagX (opInputPos a c) i, tagF (opAuxPos c) i] [] [] _ (by simp)
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · obtain ⟨u, hu⟩ := tagX_as_posUnit (opInputPos a c) i
    rw [hu]
    exact CommutesWithZeroValue.positionUnit k hpos t (opInputPos a c) u (opInputPos_active t a c ha)
  · obtain ⟨u, hu⟩ := tagF_as_posUnit (opAuxPos c) i
    rw [hu]
    exact CommutesWithZeroValue.positionUnit k hpos t (opAuxPos c) u (opAuxPos_active t c)

/-- The commutation slot for the product of the input operators at a slot. -/
abbrev opUSlotCommSlot (t : ScalarArrowIdx ⊕ StepInterval) (a : Fin 12) : LongLawSlot b₀ m₀ :=
  Sum.inl (Sum.inr (match t with
    | Sum.inl u => .scalarCommConst0 u (.opUSlot a)
    | Sum.inr J => .stepCommDisjU J a none))

/-- The product of the two input operators has zero commutator value when
its slot is outside the varying step interval. -/
theorem opUSlotCommValue_zero (hΦ : IsPreLineClean k X Y Φ)
    (hpos : ∀ t p u, longOp k Φ (positionCommSlot t p u) = 0)
    (t : ScalarArrowIdx ⊕ StepInterval) (a : Fin 12) (ha : InputSlotCommActive t a) :
    longOp k Φ (opUSlotCommSlot t a) = 0 ∧ CommutesWithZeroValue k Φ (positionCommTag t) (tagOpUSlot a) := by
  have hs : longLawWord (opUSlotCommSlot t a) =
      WordLaw.sub (word6 [positionCommTag t, tagOpUSlot a]) (word6 [tagOpUSlot a, positionCommTag t]) := by
    cases t with
    | inl u => rfl
    | inr J =>
      have hJ : J.hasSlot a = false := ha
      simp only [longLawWord, longStructLawWord, hJ, Bool.not_false, ite_true, positionCommTag]
  refine CommutesWithZeroValue.of_shortWord k hΦ _ _ (opUSlotCommSlot t a) (.inr (.inr (.opUSlotDef a)))
    [tagOpU a 0, tagOpU a 1] (by simp)
    (constantCommPoly k t (tagOpUSlot a) _ (positionCommTag_ne_namedConst t (.opUSlot a) rfl) hs) ?_ ?_
  · have hn : word2_1 (tagOpUSlot a) ≠ word2 (tagOpU a 0) (tagOpU a 1) := by
      apply word2_1_ne_word2_of_left
      intro h
      cases namedTagEmb.injective h
    simp only [shortLawWord, shortLawConstWord, word2_eq_pad, word2_1_eq_pad] at hn ⊢
    exact wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hn
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact (opUCommValue_zero k hΦ hpos t a 0 ha).2
    · exact (opUCommValue_zero k hΦ hpos t a 1 ha).2

end GorensteinSymmetry.Part1
