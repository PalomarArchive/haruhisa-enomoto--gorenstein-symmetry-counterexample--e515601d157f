module

public import GorensteinSymmetry.Part1.LineExtraDefinitionOrder
public import GorensteinSymmetry.Part1.LineShortMaskWords

/-! # Tag support of the structural laws -/

public noncomputable section

namespace GorensteinSymmetry.Part1

set_option maxRecDepth 12000

/-- The long structural slots that define extra letters. -/
@[expose] def IsExtraDefinition : LongStructSlot b₀ m₀ → Prop
  | .inr (.extraDefLaw _) => True
  | _ => False

private abbrev NoExtra (w : Fin 6 → Tag m₀) := ∀ i, BeforeExtraRank 0 (w i)

private theorem zeroWordLaw_noExtra : (zeroWordLaw 6 m₀).OnSupport NoExtra := by
  intro w hw
  exact (hw rfl).elim

attribute [local simp] beforeExtraRank_u beforeExtraRank_proj beforeExtraRank_labelProj
  beforeExtraRank_scalar beforeExtraRank_row beforeExtraRank_col beforeExtraRank_step
  beforeExtraRank_moveOp beforeExtraRank_x beforeExtraRank_f

attribute [local simp] beforeExtraRank_const isConstTag_tagPosUnit isConstTag_tagD
  isConstTag_tagBlock isConstTag_tagMaskZ isConstTag_tagOpL isConstTag_tagOpR
  isConstTag_tagOpRFull isConstTag_tagOpU isConstTag_tagOpUSlot isConstTag_tagOpLPrefix

private theorem noExtra_uniformConst (c : NamedTagConst0) (hc : c.isUniformConst = true) :
    BeforeExtraRank 0 (namedTagEmb (.inl c)) := by
  apply beforeExtraRank_baseTag
  intro e he
  have he' := Sum.inl.inj (namedTagEmb.injective (show namedTagEmb (.inl c) = tagExtra e from he))
  subst c
  exact Bool.noConfusion hc

private theorem noExtra_blockTag (b : NamedTagBlock b₀) : BeforeExtraRank 0 (namedTagEmb (.inr (.inr b))) := by
  apply beforeExtraRank_baseTag
  intro e he
  cases namedTagEmb.injective he

/-- All the other structural laws use only ordinary tags and constants. -/
theorem longStructLawWord_noExtra (s : LongStructSlot b₀ m₀) (hs : ¬ IsExtraDefinition s) :
    (longStructLawWord s).OnSupport (fun w ↦ ∀ i, BeforeExtraRank 0 (w i)) := by
  rcases s with ⟨t, p, u⟩ | s
  · cases t with
    | inl u' =>
      apply WordLaw.OnSupport.sub <;> apply beforeExtraRank_word6 <;> simp
    | inr J =>
      by_cases h : p ∉ J.activePos
      · rw [longStructLawWord, ite_eq_left h]
        apply WordLaw.OnSupport.sub <;> apply beforeExtraRank_word6 <;> simp
      · rw [longStructLawWord, ite_eq_right h]
        exact zeroWordLaw_noExtra
  cases s with
  | scalarCommConst0 s c =>
    by_cases hc : c.isUniformConst = true
    · rw [longStructLawWord, ite_eq_left hc]
      apply WordLaw.OnSupport.sub <;> apply beforeExtraRank_word6 <;> simp [noExtra_uniformConst c hc]
    · rw [longStructLawWord, ite_eq_right hc]
      exact zeroWordLaw_noExtra
  | scalarCommBlock s b =>
    rcases b with ⟨r, b⟩
    apply WordLaw.OnSupport.sub <;> apply beforeExtraRank_word6 <;> simp [noExtra_blockTag]
  | stepMultiInput J a =>
    by_cases h : J.1.hasSlot a = true
    · rw [longStructLawWord, ite_eq_left h]
      apply WordLaw.OnSupport.sub <;> apply beforeExtraRank_word6 <;> simp
    · rw [longStructLawWord, ite_eq_right h]
      exact zeroWordLaw_noExtra
  | stepCommProj J p =>
    by_cases h : Disjoint p.support J.activePos
    · rw [longStructLawWord, ite_eq_left h]
      apply WordLaw.OnSupport.sub <;> apply beforeExtraRank_word6 <;> simp
    · rw [longStructLawWord, ite_eq_right h]
      exact zeroWordLaw_noExtra
  | stepCommAuxR J c =>
    cases c <;> apply WordLaw.OnSupport.sub <;> apply beforeExtraRank_word6 <;> simp
  | stepCommDisjL J j =>
    by_cases h : (⟨j.val, by omega⟩ : Fin 26) ∉ J.activePos
    · rw [longStructLawWord, ite_eq_left h]
      apply WordLaw.OnSupport.sub <;> apply beforeExtraRank_word6 <;> simp
    · rw [longStructLawWord, ite_eq_right h]
      exact zeroWordLaw_noExtra
  | stepCommDisjU J a c =>
    cases c <;> cases h : J.hasSlot a
    all_goals simp only [longStructLawWord, h, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
    all_goals first | exact zeroWordLaw_noExtra | (apply WordLaw.OnSupport.sub <;> apply beforeExtraRank_word6 <;> simp)
  | stepCommDisjLPre J I n =>
    by_cases h : I.1.isDisjoint J = true
    · rw [longStructLawWord, ite_eq_left h]
      apply WordLaw.OnSupport.sub <;> apply beforeExtraRank_word6 <;> simp
    · rw [longStructLawWord, ite_eq_right h]
      exact zeroWordLaw_noExtra
  | stepCommDisjBlk J I r b =>
    by_cases h : I.1.isDisjoint J = true
    · rw [longStructLawWord, ite_eq_left h]
      apply WordLaw.OnSupport.sub <;> apply beforeExtraRank_word6 <;> simp
    · rw [longStructLawWord, ite_eq_right h]
      exact zeroWordLaw_noExtra
  | shortMaskLaw4 I r s =>
    simp only [longStructLawWord]
    apply WordLaw.OnSupport.subPred
    · apply beforeExtraRank_word6
      simp
    · intro x _
      rw [shortLaw4Word]
      apply beforeExtraRank_word6
      simp
  | extraDefLaw e => exact (hs trivial).elim
  | scalarSupport s => apply WordLaw.OnSupport.sub <;> apply beforeExtraRank_word6 <;> simp
  | rowSupport f => apply WordLaw.OnSupport.sub <;> apply beforeExtraRank_word6 <;> simp
  | colSupport f => apply WordLaw.OnSupport.sub <;> apply beforeExtraRank_word6 <;> simp
  | stepSingSupport a => apply WordLaw.OnSupport.sub <;> apply beforeExtraRank_word6 <;> simp
  | stepSplit J i => apply WordLaw.OnSupport.sub <;> apply beforeExtraRank_word6 <;> simp
  | stepMultiEnd J => apply WordLaw.OnSupport.sub <;> apply beforeExtraRank_word6 <;> simp

end GorensteinSymmetry.Part1
