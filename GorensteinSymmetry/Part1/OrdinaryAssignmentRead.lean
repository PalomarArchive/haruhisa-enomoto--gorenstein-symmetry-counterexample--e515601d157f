module

public import GorensteinSymmetry.Part1.LineKTestPullback
public import GorensteinSymmetry.Part1.LineConstantStepValues

/-! # Reading the complete ordinary assignment after structural normalization -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

/-- Read each old relation from its corresponding common-block test. -/
@[expose] def readOrdinaryAssignment : ARelAssign k X.toCRep Y.toCRep
  | .inl (.kComp _ _ _ h₁ h₂ e₂ e₁) => readKComp k (Φ := Φ) h₁ h₂ e₂ e₁
  | .inl (.stepExtraIn a v y) => readExtraStepRelation k (Φ := Φ) (.incoming a v) y
  | .inl (.stepExtraOut a w y) => readExtraStepRelation k (Φ := Φ) (.outgoing a w) y
  | .inl (.constActionEq a base h κ) => readConstantStepRelation k (Φ := Φ) ⟨a, base, κ⟩ h
  | .inl (.shortLine I s) => readLineRelation k (Φ := Φ) (.short I s)
  | .inl (.longLineStruct I s) => readLineRelation k (Φ := Φ) (.longStruct I s)
  | .inr (.longLineTest I s) => readLineRelation k (Φ := Φ) (.longTest I s)

theorem readOrdinaryAssignment_kComp :
    AgreesWithKProducts k (Φ := Φ) (readOrdinaryAssignment k (Φ := Φ)) :=
  fun _ _ _ _ _ _ _ ↦ rfl

theorem readOrdinaryAssignment_extraStep (t : ExtraStepTest) (y : Tag m₀) :
    t.relation_src y ▸ t.relation_tgt y ▸ readOrdinaryAssignment k (Φ := Φ) (t.relation y) =
      readExtraStepRelation k (Φ := Φ) t y := by
  cases t <;> rfl

theorem readOrdinaryAssignment_line (t : LineRelIdx) :
    t.toARel_src ▸ t.toARel_tgt ▸ readOrdinaryAssignment k (Φ := Φ) t.toARel = readLineRelation k (Φ := Φ) t := by
  cases t <;> rfl

/-- Every structural coordinate of raw substitution is zero. -/
theorem substRelPullback_struct_zero (g : ARelAssign k X.toCRep Y.toCRep) (r : StructRel) :
    substRelPullback k X.toCRep Y.toCRep g (.inl r) = 0 := by
  apply LinearMap.ext
  intro f
  funext j β
  change (∑ i : Vertex, ∑ α : CoordIdx m₀ r.src i,
    evalRelPoly k g (0 : RelPoly k i j) (f i α)) = 0
  simp only [evalRelPoly_zero, LinearMap.zero_apply, Finset.sum_const_zero]

/-- After structural normalization the substituted recovered assignment
is exactly the normalized assignment. -/
theorem structuralClean_eq_subst_read (hΦ : IsStructuralClean k X Y Φ) :
    Φ = substRelPullback k X.toCRep Y.toCRep (readOrdinaryAssignment k (Φ := Φ)) := by
  funext r
  rcases r with r | ⟨I, s⟩
  · rw [hΦ.struct_zero, substRelPullback_struct_zero]
    rfl
  rcases s with ⟨a, base, κ⟩ | s
  · exact constantStepTest_eq_substRelPullback k hΦ _ (fun _ _ ↦ rfl) I a base κ
  cases s with
  | testK t => exact testK_eq_substRelPullback k hΦ _ (readOrdinaryAssignment_kComp k) t I
  | testStepExtraIn a v => exact extraStepTest_eq_substRelPullback k hΦ _ (readOrdinaryAssignment_extraStep k) (.incoming a v) I
  | testStepExtraOut a w => exact extraStepTest_eq_substRelPullback k hΦ _ (readOrdinaryAssignment_extraStep k) (.outgoing a w) I
  | testLineBlock J r => exact lineBlockTest_eq_substRelPullback k hΦ _ (readOrdinaryAssignment_line k) J r I

/-- Every assignment satisfying the Part 1 identities descends to a raw
ordinary assignment modulo arrow variations. -/
theorem exists_raw_assignment_pullback (hΦ : RespectsPart1Identities k Φ) :
    ∃ (g : ARelAssign k X.toCRep Y.toCRep) (η : CVariation k (F_obj k X).toCRep (F_obj k Y).toCRep),
      Φ = (show ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep from
          substRelPullback k X.toCRep Y.toCRep g) + varToRelAssign k η := by
  obtain ⟨η, h⟩ := exists_structuralClean_variation k hΦ
  exact ⟨_, η, eq_add_of_sub_eq (structuralClean_eq_subst_read k h)⟩

end GorensteinSymmetry.Part1
