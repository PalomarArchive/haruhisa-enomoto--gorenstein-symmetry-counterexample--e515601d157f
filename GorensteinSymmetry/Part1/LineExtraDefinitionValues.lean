module

public import GorensteinSymmetry.Part1.UniformLineVariations
public import GorensteinSymmetry.Part1.LineExtraDefinitionOrder

/-! # Successive variations of the extra-definition letters -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k}

set_option maxRecDepth 12000

/-- The derivative vanishes if all letters of the word have zero variation. -/
theorem evalTagListVariation_of_zero (Δ : Tag m₀ → HomOp k X.X Y.X) (l : List (Tag m₀))
    (h : ∀ t ∈ l, Δ t = 0) : evalTagListVariation k Δ l = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [evalTagListVariation, ih (fun y hy ↦ h y (List.mem_cons_of_mem t hy)), h t List.mem_cons_self]
    simp only [ite_self, HomOp.zero_rmul, HomOp.lmul_zero, add_zero]

private theorem evalTagListVariation_unpad_of_zero (Δ : Tag m₀ → HomOp k X.X Y.X)
    {n : ℕ} (w : Fin n → Tag m₀) (h : ∀ i, Δ (w i) = 0) :
    evalTagListVariation k Δ (unpadWord w) = 0 := by
  rw [unpadWord, evalTagListVariation_stripU]
  apply evalTagListVariation_of_zero
  intro t ht
  rw [toCompList, List.mem_ofFn] at ht
  obtain ⟨i, rfl⟩ := ht
  exact h _

private theorem evalFreeWordVariation_wordLaw {n : ℕ} (Δ : Tag m₀ → HomOp k X.X Y.X)
    (L : WordLaw n m₀) :
    evalFreeWordVariation k Δ (wordLawUnpad k L) =
      ∑ w : Fin n → Tag m₀, (L w).toField k • evalTagListVariation k Δ (unpadWord w) := by
  simp only [wordLawUnpad, map_sum, map_smul, evalFreeWordVariation, Finsupp.linearCombination_single, one_smul]

/-- A variation on no letter used by a law has zero derivative on that law. -/
theorem evalFreeWordVariation_support_zero {n : ℕ} (Δ : Tag m₀ → HomOp k X.X Y.X)
    (L : WordLaw n m₀) (h : L.OnSupport (fun w ↦ ∀ i, Δ (w i) = 0)) :
    evalFreeWordVariation k Δ (wordLawUnpad k L) = 0 := by
  rw [evalFreeWordVariation_wordLaw]
  apply Finset.sum_eq_zero
  intro w _
  by_cases hw : L w = .zero
  · simp [hw, SignedCoeff.toField]
  · rw [evalTagListVariation_unpad_of_zero k Δ w (h w hw), smul_zero]

/-- With earlier tags fixed, the derivative of an extra definition is the
variation of its left-hand letter. -/
theorem extraDefWord_variation (Δ : Tag m₀ → HomOp k X.X Y.X) (e : ExtraDefIdx)
    (hΔ : ∀ t, BeforeExtraRank e.rank t → Δ t = 0) :
    evalFreeWordVariation k Δ (wordLawUnpad k (extraDefWord e)) = Δ (tagExtra e) := by
  rw [evalFreeWordVariation_wordLaw, Finset.sum_eq_single (word6 [tagExtra e])]
  · rw [extraDefWord_head]
    simp only [SignedCoeff.toField, one_smul, word6, unpadWord_padRightWord 6 [tagExtra e] (by simp)]
    rw [evalTagListVariation_stripU]
    simp only [evalTagListVariation, isConstTag_tagExtra, Bool.false_eq_true, ite_false, HomOp.lmul_zero,
      evalTagList_nil, HomOp.rmul_one, zero_add]
  · intro w _ hw
    by_cases hz : extraDefWord e w = .zero
    · simp [hz, SignedCoeff.toField]
    · rcases extraDefWord_beforeRank e w hz with h | h
      · exact (hw h).elim
      · rw [evalTagListVariation_unpad_of_zero k Δ w (fun i ↦ hΔ _ (h i)), smul_zero]
  · simp

variable {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

/-- The long slot of the definition of the extra letter indexed by `e`. -/
abbrev extraDefSlot (e : ExtraDefIdx) : LongLawSlot b₀ m₀ := .inl (.inr (.extraDefLaw e))

private def extraRankVariation {k : Type u} [Field k] {X Y : ARep k}
    (n : ℕ) (M : ExtraDefIdx → HomOp k X.X Y.X) (t : Tag m₀) : HomOp k X.X Y.X :=
  if h : ∃ e : ExtraDefIdx, t = tagExtra e ∧ e.rank = n then M h.choose else 0

private theorem extraRankVariation_beforeRank (n : ℕ) (M : ExtraDefIdx → HomOp k X.X Y.X)
    (t : Tag m₀) (ht : BeforeExtraRank n t) : extraRankVariation n M t = 0 := by
  rw [extraRankVariation, dite_eq_right]
  rintro ⟨e, he, hr⟩
  have hlt := ht e he
  omega

private theorem extraRankVariation_tagExtra (n : ℕ) (M : ExtraDefIdx → HomOp k X.X Y.X)
    (e : ExtraDefIdx) (he : e.rank = n) : extraRankVariation n M (tagExtra e) = M e := by
  have h : ∃ f : ExtraDefIdx, tagExtra e = tagExtra f ∧ f.rank = n := ⟨e, rfl, he⟩
  rw [extraRankVariation, dite_eq_left h]
  exact congrArg M (tagExtra_injective h.choose_spec.1).symm

/-- One uniform variation, supported on the extra letters, kills all their
definition values in dependency order. -/
theorem exists_uniformLineVariation_zero_extraDefs (hΦ : IsPreLineClean k X Y Φ) :
    ∃ Δ : Tag m₀ → HomOp k X.X Y.X,
      (∀ t, BeforeExtraRank 0 t → Δ t = 0) ∧
      let Ψ := Φ - varToRelAssign k (mkVarLineStep k (fun _ ↦ Δ))
      IsPreLineClean k X Y Ψ ∧ ∀ e, longOp k Ψ (extraDefSlot e) = 0 := by
  have stage (n : ℕ) : ∃ Δ : Tag m₀ → HomOp k X.X Y.X,
      (∀ t, BeforeExtraRank 0 t → Δ t = 0) ∧
      let Ψ := Φ - varToRelAssign k (mkVarLineStep k (fun _ ↦ Δ))
      IsPreLineClean k X Y Ψ ∧ ∀ e, e.rank < n → longOp k Ψ (extraDefSlot e) = 0 := by
    induction n with
    | zero =>
      refine ⟨0, fun _ _ ↦ rfl, ?_⟩
      have hz : Φ - varToRelAssign k (mkVarLineStep k (fun _ ↦ (0 : Tag m₀ → HomOp k X.X Y.X))) = Φ := by
        rw [show @Eq (CVariation k (F_obj k X).toCRep (F_obj k Y).toCRep) (mkVarLineStep k (fun _ ↦ 0)) 0
          from mkVarLineStep_zero k, varToRelAssign_zero, sub_zero]
      rw [hz]
      exact ⟨hΦ, fun e he ↦ (Nat.not_lt_zero e.rank he).elim⟩
    | succ n ih =>
      obtain ⟨Δ, hΔ, hclean, hzero⟩ := ih
      let Ψ := Φ - varToRelAssign k (mkVarLineStep k (fun _ ↦ Δ))
      let δ := extraRankVariation n (fun e ↦ longOp k Ψ (extraDefSlot e))
      have hδ (t : Tag m₀) (ht : BeforeExtraRank n t) : δ t = 0 :=
        extraRankVariation_beforeRank k n _ t ht
      refine ⟨Δ + δ, fun t ht ↦ ?_, ?_⟩
      · change Δ t + δ t = 0
        rw [hΔ t ht, hδ t (beforeExtraRank_mono (Nat.zero_le _) ht), add_zero]
      have he : Φ - varToRelAssign k (mkVarLineStep k (fun _ ↦ Δ + δ)) =
          Ψ - varToRelAssign k (mkVarLineStep k (fun _ ↦ δ)) := by
        have ha : @Eq (CVariation k (F_obj k X).toCRep (F_obj k Y).toCRep)
            (mkVarLineStep k (fun _ ↦ Δ + δ)) (mkVarLineStep k (fun _ ↦ Δ) + mkVarLineStep k (fun _ ↦ δ)) :=
          mkVarLineStep_add k (fun _ ↦ Δ) (fun _ ↦ δ)
        rw [ha, varToRelAssign_add, sub_sub]
      rw [he]
      refine ⟨hclean.sub_uniformLine k δ, ?_⟩
      intro e he
      have hle : e.rank ≤ n := Nat.lt_succ_iff.mp he
      rw [longOp_sub_uniformLine k hclean δ]
      change longOp k Ψ (extraDefSlot e) - evalFreeWordVariation k δ (wordLawUnpad k (extraDefWord e)) = 0
      rw [extraDefWord_variation k δ e (fun t ht ↦ hδ t (beforeExtraRank_mono hle ht))]
      rcases lt_or_eq_of_le hle with hlt | heq
      · rw [hδ _ ((beforeExtraRank_tagExtra n e).2 hlt), sub_zero]
        exact hzero e hlt
      · apply sub_eq_zero.mpr
        exact (extraRankVariation_tagExtra k n (fun f ↦ longOp k Ψ (extraDefSlot f)) e heq).symm
  obtain ⟨Δ, hΔ, hclean, hzero⟩ := stage 29
  exact ⟨Δ, hΔ, hclean, fun e ↦ hzero e e.rank_lt⟩

end GorensteinSymmetry.Part1
