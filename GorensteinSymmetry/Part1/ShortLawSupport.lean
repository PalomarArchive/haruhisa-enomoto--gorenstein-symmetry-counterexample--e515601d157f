module

public import GorensteinSymmetry.Part1.LineLaws

/-! # Tags occurring in short constant laws -/

@[expose] public section

namespace GorensteinSymmetry.Part1

universe u

lemma isConstTag_namedTagEmb (t : NamedTag b₀ m₀) :
    isConstTag (namedTagEmb t) = t.isConstant := by
  unfold isConstTag; rw [decodeTag_namedTagEmb]

lemma isUniformConstTag_tagProj (P : ProjTag) : isUniformConstTag (tagProj P) = true := by
  unfold isUniformConstTag tagProj
  rw [decodeTag_namedTagEmb]
  rfl

lemma isUniformConstTag_tagPosUnit (p : Fin 26) (u : PosUnitKind m₀) : isUniformConstTag (tagPosUnit p u) = true := by
  unfold isUniformConstTag tagPosUnit
  rw [decodeTag_namedTagEmb]
  rfl

lemma isConstTag_tagU : isConstTag tagU = true := by
  rw [tagU, ← namedTagEmb_u, isConstTag_namedTagEmb]; rfl

lemma isConstTag_tagPosUnit (p : Fin 26) (u : PosUnitKind m₀) : isConstTag (tagPosUnit p u) = true := by
  rw [tagPosUnit, isConstTag_namedTagEmb]; rfl

lemma isConstTag_tagD (p : Fin 26) (r : Fin m₀) : isConstTag (tagD p r) = true := by
  rw [tagD, isConstTag_namedTagEmb]; rfl

lemma isConstTag_tagX (p : Fin 26) (r : Fin m₀) : isConstTag (tagX p r) = true := by
  unfold tagX; split_ifs
  · exact isConstTag_tagD p _
  · rw [isConstTag_namedTagEmb]; rfl

lemma isConstTag_tagF (p : Fin 26) (r : Fin m₀) : isConstTag (tagF p r) = true := by
  unfold tagF; split_ifs
  · exact isConstTag_tagD p _
  · rw [isConstTag_namedTagEmb]; rfl

lemma isConstTag_tagProj (P : ProjTag) : isConstTag (tagProj P) = true := by
  rw [tagProj, isConstTag_namedTagEmb]; rfl

lemma isConstTag_tagAllProj (P : AllProjTag) : isConstTag (tagAllProj P) = true := by
  cases P with | inl p => exact isConstTag_tagD p _ | inr P => exact isConstTag_tagProj P

lemma isConstTag_tagBlock (I : LineInterval) (r : Fin b₀) (bk : BlockKind) :
    isConstTag (tagBlock I r bk) = true := by
  rw [tagBlock, isConstTag_namedTagEmb]; rfl

lemma isConstTag_tagMinor (J : MultiInterval) (sub : StackSub J) (r : Fin b₀) (mk : MinorKind) :
    isConstTag (tagMinor J sub r mk) = true := by
  rw [tagMinor, isConstTag_namedTagEmb]; rfl

/-- Whether a short-law slot involves only constant tags (all short laws except variable slides). -/
noncomputable def isShortConstLaw : ShortLawSlot b₀ m₀ → Bool
  | Sum.inl (.slide y) => isConstTag y
  | _ => true

lemma isConstTag_of_isUniformConstTag {y : Tag m₀} (hy : isUniformConstTag y = true) :
    isConstTag y = true := by
  unfold isUniformConstTag at hy
  unfold isConstTag
  cases h : decodeTag y with
  | none => rfl
  | some t =>
    rw [h] at hy
    cases t with
    | inl c =>
      cases c <;> simp [NamedTag.isUniformConst, NamedTagConst0.isUniformConst,
        NamedTag.isConstant, NamedTagConst0.isConstant] at hy ⊢
    | inr _ => rfl

lemma isConstTag_of_isUnusedTag {y : Tag m₀} (hy : isUnusedTag y = true) :
    isConstTag y = true := by
  unfold isUnusedTag at hy
  unfold isConstTag
  cases h : decodeTag y with
  | none => rfl
  | some _ => rw [h] at hy; simp at hy

lemma isConstTag_tagLabelProj (v : Vertex) : isConstTag (tagLabelProj v) = true := by
  rw [tagLabelProj, isConstTag_namedTagEmb]; rfl
lemma isConstTag_tagMoveOpPre (idx : Fin 22) (st : Fin 5) : isConstTag (tagMoveOpPre idx st) = true := by
  rw [tagMoveOpPre, isConstTag_namedTagEmb]; rfl
lemma isConstTag_tagOpL (j : Fin 24) : isConstTag (tagOpL j) = true := by
  rw [tagOpL, isConstTag_namedTagEmb]; rfl
lemma isConstTag_tagOpR (c : Fin 2) : isConstTag (tagOpR c) = true := by
  rw [tagOpR, isConstTag_namedTagEmb]; rfl
lemma isConstTag_tagOpRFull : isConstTag tagOpRFull = true := by
  rw [tagOpRFull, isConstTag_namedTagEmb]; rfl
lemma isConstTag_tagOpU (a : Fin 12) (c : Fin 2) : isConstTag (tagOpU a c) = true := by
  rw [tagOpU, isConstTag_namedTagEmb]; rfl
lemma isConstTag_tagOpUSlot (a : Fin 12) : isConstTag (tagOpUSlot a) = true := by
  rw [tagOpUSlot, isConstTag_namedTagEmb]; rfl
lemma isConstTag_tagOpLPrefix (I : LineInterval) (st : Fin (2 * I.1.len)) :
    isConstTag (tagOpLPrefix I st) = true := by
  rw [tagOpLPrefix, isConstTag_namedTagEmb]; rfl
lemma isConstTag_tagOpLInterval (I : LineInterval) : isConstTag (tagOpLInterval I) = true :=
  isConstTag_tagOpLPrefix I _
lemma isConstTag_tagMaskZ (I : LineInterval) (r : Fin b₀) (s : Bool) :
    isConstTag (tagMaskZ I r s) = true := isConstTag_tagBlock I r (.maskZ s)
lemma isConstTag_tagBlockQ (I : LineInterval) (r : Fin b₀) :
    isConstTag (tagBlockQ I r) = true := isConstTag_tagBlock I r .blockQ
lemma isConstTag_tagMinorR0 (J : MultiInterval) : isConstTag (tagMinorR0 J) = true := by
  rw [tagMinorR0, isConstTag_namedTagEmb]; rfl
lemma isConstTag_tagMinorN (J : MultiInterval) : isConstTag (tagMinorN J) = true := by
  rw [tagMinorN, isConstTag_namedTagEmb]; rfl

/-- A tag other than a label projection. -/
def notLabel (y : Tag m₀) : Prop := ∀ v, y ≠ tagLabelProj v

theorem notLabel_named {t : NamedTag b₀ m₀} (ht : ∀ v, t ≠ Sum.inl (.labelProj v)) :
    notLabel (namedTagEmb t) := fun v h ↦ ht v (namedTagEmb.injective h)

macro "not_label" : tactic => `(tactic| exact notLabel_named (fun v h ↦ by cases h))

theorem notLabel_tagU : notLabel (tagU : Tag m₀) := by
  rw [tagU, ← namedTagEmb_u]
  not_label
theorem notLabel_tagD (p : Fin 26) (i : Fin m₀) : notLabel (tagD p i) := by
  rw [tagD]; not_label
theorem notLabel_tagPosUnit (p : Fin 26) (u : PosUnitKind m₀) : notLabel (tagPosUnit p u) := by
  rw [tagPosUnit]; not_label
theorem notLabel_tagF (p : Fin 26) (i : Fin m₀) : notLabel (tagF p i) := by
  unfold tagF; split
  · exact notLabel_tagD p _
  · not_label
theorem notLabel_tagX (p : Fin 26) (i : Fin m₀) : notLabel (tagX p i) := by
  unfold tagX
  split
  · exact notLabel_tagD p _
  · not_label
theorem notLabel_tagProj (P : ProjTag) : notLabel (tagProj P : Tag m₀) := by
  rw [tagProj]; not_label
theorem notLabel_tagAllProj (P : AllProjTag) : notLabel (tagAllProj P : Tag m₀) := by
  cases P with
  | inl p => exact notLabel_tagD p _
  | inr P => exact notLabel_tagProj P
theorem notLabel_tagBlock (I : LineInterval) (r : Fin b₀) (b : BlockKind) :
    notLabel (tagBlock I r b : Tag m₀) := by
  rw [tagBlock]; not_label
theorem notLabel_tagMaskZ (I : LineInterval) (r : Fin b₀) (s : Bool) : notLabel (tagMaskZ I r s : Tag m₀) :=
  notLabel_tagBlock I r _
theorem notLabel_tagBlockQ (I : LineInterval) (r : Fin b₀) : notLabel (tagBlockQ I r : Tag m₀) :=
  notLabel_tagBlock I r _
theorem notLabel_tagMinor (J : MultiInterval) (sub : StackSub J) (r : Fin b₀) (b : MinorKind) :
    notLabel (tagMinor J sub r b : Tag m₀) := by
  rw [tagMinor]; not_label
theorem notLabel_tagMinorN (J : MultiInterval) : notLabel (tagMinorN J : Tag m₀) := by
  rw [tagMinorN]; not_label
theorem notLabel_tagMinorR0 (J : MultiInterval) : notLabel (tagMinorR0 J : Tag m₀) := by
  rw [tagMinorR0]; not_label
theorem notLabel_tagMoveOpPre (idx : Fin 22) (st : Fin 5) : notLabel (tagMoveOpPre idx st : Tag m₀) := by
  rw [tagMoveOpPre]; not_label
theorem notLabel_tagOpL (j : Fin 24) : notLabel (tagOpL j : Tag m₀) := by
  rw [tagOpL]; not_label
theorem notLabel_tagOpR (c : Fin 2) : notLabel (tagOpR c : Tag m₀) := by
  rw [tagOpR]; not_label
theorem notLabel_tagOpRFull : notLabel (tagOpRFull : Tag m₀) := by
  rw [tagOpRFull]; not_label
theorem notLabel_tagOpU (a : Fin 12) (c : Fin 2) : notLabel (tagOpU a c : Tag m₀) := by
  rw [tagOpU]; not_label
theorem notLabel_tagOpUSlot (a : Fin 12) : notLabel (tagOpUSlot a : Tag m₀) := by
  rw [tagOpUSlot]; not_label
theorem notLabel_tagOpLPrefix (I : LineInterval) (st : Fin (2 * I.1.len)) :
    notLabel (tagOpLPrefix I st : Tag m₀) := by
  rw [tagOpLPrefix]; not_label
theorem notLabel_tagOpLInterval (I : LineInterval) : notLabel (tagOpLInterval I : Tag m₀) :=
  notLabel_tagOpLPrefix I _

theorem notLabel_of_isUnusedTag {y : Tag m₀} (hy : isUnusedTag y = true) : notLabel y := by
  intro v h
  subst h
  simp [isUnusedTag, tagLabelProj, decodeTag_namedTagEmb] at hy

/-- The short laws whose words contain label projections. -/
def isLabelLaw : ShortLawSlot b₀ m₀ → Bool
  | Sum.inl (.slide _) => true
  | Sum.inl (.labelProjComm _ _) => true
  | Sum.inr (Sum.inr (.labelProjMul _ _)) => true
  | Sum.inr (Sum.inr .labelProjSum) => true
  | _ => false

section Support

/-- Testing the support of a short law reduces to testing its constituent words. -/
private def WordsHave (P : Tag m₀ → Prop) (W : WordLaw 2 m₀) : Prop :=
  ∀ ⦃w⦄, W w ≠ .zero → ∀ i, P (w i)

variable (P : Tag m₀ → Prop) (a b : Fin 2 → Tag m₀)

@[local simp] private lemma wordsHave_zero : WordsHave P (zeroWordLaw 2 m₀) :=
  fun _ h ↦ absurd rfl h

@[local simp] private lemma wordsHave_single :
    WordsHave P (WordLaw.singlePos a) ↔ ∀ i, P (a i) := by
  refine ⟨fun h ↦ h (w := a) (by simp [WordLaw.singlePos]), ?_⟩
  intro h w hw
  by_cases e : w = a
  · exact e.symm ▸ h
  · simp [WordLaw.singlePos, e] at hw

@[local simp] private lemma wordsHave_sub :
    WordsHave P (WordLaw.sub a b) ↔ (∀ i, P (a i)) ∧ ∀ i, P (b i) := by
  constructor
  · intro h
    exact ⟨h (w := a) (by simp [WordLaw.sub]),
      h (w := b) (by unfold WordLaw.sub; split <;> simp)⟩
  · rintro ⟨ha, hb⟩ w hw
    unfold WordLaw.sub at hw
    split_ifs at hw with e e
    · exact e.symm ▸ ha
    · exact e.symm ▸ hb
    · exact absurd rfl hw

@[local simp] private lemma wordsHave_sum {α : Type} [Fintype α] (f : α → Fin 2 → Tag m₀) :
    WordsHave P (WordLaw.subSum a f) ↔ (∀ i, P (a i)) ∧ ∀ j i, P (f j i) := by
  constructor
  · intro h
    refine ⟨h (w := a) (by simp [WordLaw.subSum, WordLaw.subPred]), fun j ↦ h (w := f j) ?_⟩
    unfold WordLaw.subSum WordLaw.subPred
    split
    · simp
    · rw [ite_eq_left ⟨j, rfl, rfl⟩]; simp
  · rintro ⟨ha, hf⟩ w hw
    unfold WordLaw.subSum WordLaw.subPred at hw
    split_ifs at hw with e e
    · exact e.symm ▸ ha
    · obtain ⟨j, _, rfl⟩ := e
      exact hf j
    · exact absurd rfl hw

@[local simp] private lemma word2_zero (x y : Tag m₀) : word2 x y 0 = y := rfl
@[local simp] private lemma word2_one (x y : Tag m₀) : word2 x y 1 = x := rfl
@[local simp] private lemma word2_1_zero (x : Tag m₀) : word2_1 x 0 = tagU := rfl
@[local simp] private lemma word2_1_one (x : Tag m₀) : word2_1 x 1 = x := rfl

attribute [local simp] isConstTag_tagLabelProj isConstTag_tagMoveOpPre isConstTag_tagOpL isConstTag_tagOpR
  isConstTag_tagOpRFull isConstTag_tagOpU isConstTag_tagOpUSlot isConstTag_tagOpLPrefix
  isConstTag_tagOpLInterval isConstTag_tagMaskZ isConstTag_tagBlockQ
  isConstTag_tagMinorR0 isConstTag_tagMinorN isConstTag_tagU isConstTag_tagPosUnit
  isConstTag_tagD isConstTag_tagX isConstTag_tagF isConstTag_tagProj
  isConstTag_tagAllProj isConstTag_tagBlock isConstTag_tagMinor notLabel_tagU
  notLabel_tagD notLabel_tagPosUnit notLabel_tagF notLabel_tagX notLabel_tagProj
  notLabel_tagAllProj notLabel_tagBlock notLabel_tagMaskZ notLabel_tagBlockQ
  notLabel_tagMinor notLabel_tagMinorN notLabel_tagMinorR0 notLabel_tagMoveOpPre
  notLabel_tagOpL notLabel_tagOpR notLabel_tagOpRFull notLabel_tagOpU
  notLabel_tagOpUSlot notLabel_tagOpLPrefix notLabel_tagOpLInterval

private lemma shortLaw_support (s : ShortLawSlot b₀ m₀) (hs : isShortConstLaw s = true) :
    WordsHave (fun y ↦ isConstTag y = true ∧ (isLabelLaw s = false → notLabel y))
      (shortLawWord s) := by
  rcases s with s | (s | s)
  · cases s <;> simp only [shortLawWord, shortLawM2Word, isShortConstLaw, isLabelLaw] at hs ⊢ <;>
      (try split) <;> simp_all [isConstTag_of_isUnusedTag, notLabel_of_isUnusedTag,
        isConstTag_of_isUniformConstTag]
  · cases s <;> simp only [shortLawWord, shortLawLinMWord, isLabelLaw] <;>
      (try split) <;> (try split_ifs) <;> simp
  · cases s <;> simp only [shortLawWord, shortLawConstWord, isLabelLaw] <;>
      (try split) <;> (try split_ifs) <;> simp
    case blockQDef =>
      intro w hw
      dsimp only at hw
      split_ifs at hw with h h
      · rcases h with rfl | rfl <;> simp
      · subst w; simp
      · exact absurd rfl hw

end Support

/-- Every word with nonzero coefficient in a short constant law consists solely of constant tags. -/
lemma shortLawWord_const_tags {s : ShortLawSlot b₀ m₀} (hs : isShortConstLaw s = true)
    {w : Fin 2 → Tag m₀} (hw : shortLawWord s w ≠ .zero) (i : Fin 2) :
    isConstTag (w i) = true :=
  (shortLaw_support s hs hw i).1

theorem shortLawWord_notLabel_tags {s : ShortLawSlot b₀ m₀} (hs : isShortConstLaw s = true)
    (hl : isLabelLaw s = false)
    {w : Fin 2 → Tag m₀} (hw : shortLawWord s w ≠ .zero) (i : Fin 2) :
    notLabel (w i) :=
  (shortLaw_support s hs hw i).2 hl

end GorensteinSymmetry.Part1
