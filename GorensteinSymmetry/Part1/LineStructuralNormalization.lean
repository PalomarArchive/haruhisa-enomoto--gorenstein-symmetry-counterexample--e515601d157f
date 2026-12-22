module

public import GorensteinSymmetry.Part1.LineExtraDefinitionValues
public import GorensteinSymmetry.Part1.LineMinorInverseValues
public import GorensteinSymmetry.Part1.LineShortMaskValues
public import GorensteinSymmetry.Part1.LineStructuralTagSupport

/-! # Elimination of the structural values -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

private theorem scalarConstCommValue_zero (hΦ : IsPreLineClean k X Y Φ)
    (hpos : ∀ t p u, longOp k Φ (positionCommSlot t p u) = 0)
    (s : ScalarArrowIdx) (c : NamedTagConst0) :
    longOp k Φ (scalarConstCommSlot s c) = 0 := by
  by_cases h : c.isUniformConst = true
  · cases c with
    | u => exact scalarPaddingCommValue_zero k hΦ s
    | proj P => exact projectionCommValue_zero k hΦ hpos (.inl s) P (fun _ _ ↦ trivial)
    | moveOpPre i n => exact (scalarMoveOpCommValue_zero k hΦ hpos s i n).1
    | opL j => exact (opLCommValue_zero k hΦ hpos (.inl s) j trivial).1
    | opR c => exact (opRCommValue_zero k hΦ hpos (.inl s) c).1
    | opRFull => exact (opRFullCommValue_zero k hΦ hpos (.inl s)).1
    | opU a c => exact (opUCommValue_zero k hΦ hpos (.inl s) a c trivial).1
    | opUSlot a => exact (opUSlotCommValue_zero k hΦ hpos (.inl s) a trivial).1
    | opLPrefix I n => exact (opLPrefixCommValue_zero k hΦ hpos (.inl s) I trivial n).1
    | minorR0 J => exact minorMaskCommValue_zero k hΦ hpos s (.column J)
    | minorN J => exact minorNCommValue_zero k hΦ hpos s J
    | labelProj _ | scalarVar _ | rowVar _ | colVar _ | stepVar _ | extraDef _ => contradiction
  · apply longOp_eq_zero_of_zeroWordLaw k hΦ
    simp only [longLawWord, longStructLawWord, ite_eq_right h]

/-- Position, support and split normalization force every ordinary long
structural value to vanish. -/
theorem longStructuralValue_zero (hΦ : IsPreLineClean k X Y Φ)
    (hpos : ∀ t p u, longOp k Φ (positionCommSlot t p u) = 0)
    (hsupp : ∀ s : LineSupportLaw, longOp k Φ s.slot = 0)
    (hsplit : ∀ I i, longOp k Φ (stepSplitSlot I i) = 0)
    (s : LongStructSlot b₀ m₀) (hs : ¬ IsExtraDefinition s) :
    longOp k Φ (.inl s) = 0 := by
  rcases s with ⟨t, p, u⟩ | s
  · exact hpos t p u
  cases s with
  | scalarSupport s => exact hsupp (.scalar s)
  | rowSupport f => exact hsupp (.row f)
  | colSupport f => exact hsupp (.col f)
  | stepSingSupport a => exact hsupp (.step a)
  | stepSplit J i => exact hsplit J i
  | stepMultiEnd J => exact stepEndpointValue_zero k hΦ (fun a ↦ hsupp (.step a)) hsplit J
  | stepMultiInput J a => exact stepInputValue_zero k hΦ (fun a ↦ hsupp (.step a)) hsplit hpos J a
  | scalarCommConst0 s c => exact scalarConstCommValue_zero k hΦ hpos s c
  | scalarCommBlock s b =>
    rcases b with ⟨r, ⟨I, b⟩ | ⟨J, I, b⟩⟩
    · exact (blockCommValue_zero k hΦ hpos (.inl s) I r trivial b).1
    · exact minorBlockCommValue_zero k hΦ hpos s J I r b
  | stepCommProj J p =>
    by_cases h : Disjoint p.support J.activePos
    · exact projectionCommValue_zero k hΦ hpos (.inr J) p (fun x hx ↦ fun hJ ↦ Finset.disjoint_left.mp h hx hJ)
    · apply longOp_eq_zero_of_zeroWordLaw k hΦ
      simp only [longLawWord, longStructLawWord, ite_eq_right h]
  | stepCommAuxR J c =>
    cases c with
    | none => exact (opRFullCommValue_zero k hΦ hpos (.inr J)).1
    | some c => exact (opRCommValue_zero k hΦ hpos (.inr J) c).1
  | stepCommDisjL J j =>
    by_cases h : (⟨j.val, by omega⟩ : Fin 26) ∉ J.activePos
    · exact (opLCommValue_zero k hΦ hpos (.inr J) j h).1
    · apply longOp_eq_zero_of_zeroWordLaw k hΦ
      simp only [longLawWord, longStructLawWord, ite_eq_right h]
  | stepCommDisjU J a c =>
    cases h : J.hasSlot a
    · cases c with
      | none => exact (opUSlotCommValue_zero k hΦ hpos (.inr J) a h).1
      | some c => exact (opUCommValue_zero k hΦ hpos (.inr J) a c h).1
    · apply longOp_eq_zero_of_zeroWordLaw k hΦ
      cases c <;> simp only [longLawWord, longStructLawWord, h, Bool.not_true, Bool.false_eq_true, ite_false]
  | stepCommDisjLPre J I n =>
    by_cases h : I.1.isDisjoint J = true
    · exact (opLPrefixCommValue_zero k hΦ hpos (.inr J) I h n).1
    · apply longOp_eq_zero_of_zeroWordLaw k hΦ
      simp only [longLawWord, longStructLawWord, ite_eq_right h]
  | stepCommDisjBlk J I r b =>
    by_cases h : I.1.isDisjoint J = true
    · exact (blockCommValue_zero k hΦ hpos (.inr J) I r h b).1
    · apply longOp_eq_zero_of_zeroWordLaw k hΦ
      simp only [longLawWord, longStructLawWord, ite_eq_right h]
  | shortMaskLaw4 I r s => exact shortMaskValue_zero k I r s hΦ
  | extraDefLaw e => exact (hs trivial).elim

/-- The extra-letter variation leaves the other long structural values fixed. -/
theorem longStructuralValue_sub_extra (hΦ : IsPreLineClean k X Y Φ)
    (Δ : Tag m₀ → HomOp k X.X Y.X) (hΔ : ∀ t, BeforeExtraRank 0 t → Δ t = 0)
    (s : LongStructSlot b₀ m₀) (hs : ¬ IsExtraDefinition s) :
    longOp k (Φ - varToRelAssign k (mkVarLineStep k (fun _ ↦ Δ))) (.inl s) = longOp k Φ (.inl s) := by
  rw [longOp_sub_uniformLine k hΦ Δ, longLawWord]
  rw [evalFreeWordVariation_support_zero k Δ _ (fun w hw i ↦ hΔ _ (longStructLawWord_noExtra s hs w hw i)), sub_zero]

/-- A normalized assignment respects the identities, has common-block values
on the line, and vanishes on all structural relations at every placement. -/
structure IsStructuralClean (X Y : ARep k) (Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep) : Prop
    extends IsPreLineClean k X Y Φ where
  struct_zero : ∀ s : StructRel, Φ (.inl s) = 0

set_option maxHeartbeats 1000000 in
/-- Arrow variations kill every structural value of an assignment satisfying
the Part 1 identities. -/
theorem exists_structuralClean_variation (hΦ : RespectsPart1Identities k Φ) :
    ∃ η : CVariation k (F_obj k X).toCRep (F_obj k Y).toCRep,
      IsStructuralClean k X Y (Φ - varToRelAssign k η) := by
  obtain ⟨η₀, h₀, hK, hIn, hOut, hConst⟩ := exists_preLineClean_variation k Φ hΦ
  obtain ⟨δ₁, h₁, hp₁⟩ := exists_uniformLineVariation_zero_positionComm k h₀
  obtain ⟨δ₂, h₂, hs₂, hp₂⟩ := exists_uniformLineVariation_zero_support_and_position k h₁ hp₁
  obtain ⟨δ₃, h₃, hp₃, hs₃, hsplit₃⟩ := exists_uniformLineVariation_zero_splits k h₂ hp₂ hs₂
  obtain ⟨δ₄, hδ₄, h₄, hExtra⟩ := exists_uniformLineVariation_zero_extraDefs k h₃
  let V := CVariation k (F_obj k X).toCRep (F_obj k Y).toCRep
  let η₁ : V := mkVarLineStep k (fun _ ↦ δ₁)
  let η₂ : V := mkVarLineStep k (fun _ ↦ δ₂)
  let η₃ : V := mkVarLineStep k (fun _ ↦ δ₃)
  let η₄ : V := mkVarLineStep k (fun _ ↦ δ₄)
  let Ψ := Φ - varToRelAssign k η₀ - varToRelAssign k η₁ - varToRelAssign k η₂ - varToRelAssign k η₃
  let Θ := Ψ - varToRelAssign k η₄
  have hLong (s : LongStructSlot b₀ m₀) : longOp k Θ (.inl s) = 0 := by
    by_cases hs : IsExtraDefinition s
    · rcases s with s | s
      · exact False.elim hs
      cases s <;> simp only [IsExtraDefinition] at hs
      exact hExtra _
    · exact (longStructuralValue_sub_extra k h₃ δ₄ hδ₄ s hs).trans
        (longStructuralValue_zero k h₃ hp₃ hs₃ hsplit₃ s hs)
  refine ⟨η₀ + η₁ + η₂ + η₃ + η₄, ?_⟩
  simp only [varToRelAssign_add, ← sub_sub]
  change IsStructuralClean k X Y Θ
  refine ⟨h₄, fun s ↦ ?_⟩
  cases s with
  | kComp u v w huv hvw e₂ e₁ =>
    simp only [Θ, Ψ, η₁, η₂, η₃, η₄, Pi.sub_apply, varToRelAssign_mkVarLineStep_kComp, sub_zero]
    exact hK u v w huv hvw e₂ e₁
  | stepExtraIn a v y =>
    simp only [Θ, Ψ, η₁, η₂, η₃, η₄, Pi.sub_apply, varToRelAssign_mkVarLineStep_stepExtraIn, sub_zero]
    exact hIn a v y
  | stepExtraOut a w y =>
    simp only [Θ, Ψ, η₁, η₂, η₃, η₄, Pi.sub_apply, varToRelAssign_mkVarLineStep_stepExtraOut, sub_zero]
    exact hOut a w y
  | constActionEq a base h κ =>
    simp only [Θ, Ψ, η₁, η₂, η₃, η₄, Pi.sub_apply, varToRelAssign_mkVarLineStep_constActionEq, sub_zero]
    exact hConst a base h κ
  | shortLine I s => exact h₄.short_zero I s
  | longLineStruct I s =>
    have h := embedLine_longOpAt k h₄ I (.inl s)
    rw [longOpAt_eq_longOp k h₄, hLong s, HomOp.embedLine_zero] at h
    exact h.symm

end GorensteinSymmetry.Part1
