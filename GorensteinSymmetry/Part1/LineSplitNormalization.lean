module

public import GorensteinSymmetry.Part1.LineSplitValues
public import GorensteinSymmetry.Part1.LineSupportValues

/-! # Removing split values in increasing order of interval length -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

private theorem tagStep_injective : Function.Injective tagStep :=
  fun _ _ h ↦ NamedTagConst0.stepVar.inj (Sum.inl.inj (namedTagEmb.injective h))

private theorem supportTag_ne_multi (s : LineSupportLaw) (J : MultiInterval) : s.tag ≠ tagStep J.1 := by
  cases s <;> intro h <;> simp only [LineSupportLaw.tag, tagScalar, tagRow, tagCol, tagStep] at h
  all_goals
    have he := Sum.inl.inj (namedTagEmb.injective h)
    first
    | cases he
    | have he' := NamedTagConst0.stepVar.inj he
      have hlen := congrArg StepInterval.len he'
      have hJ := J.2
      simp only [StepInterval.singleton] at hlen
      omega

private theorem posScalarTag_ne_multi (s : ScalarArrowIdx) (J : MultiInterval) :
    positionCommTag (.inl s) ≠ tagStep J.1 := by
  intro h
  have he := namedTagEmb.injective (show tagScalar s = tagStep J.1 from h)
  cases he

private theorem stepSplit_earlier_short (J : MultiInterval) (i : Fin (J.1.len - 1)) :
    (splitEarlier J i).len < J.1.len := by
  have hi := i.isLt
  simp only [splitEarlier]
  omega

private theorem stepSplit_later_short (J : MultiInterval) (i : Fin (J.1.len - 1)) :
    (splitLater J i).len < J.1.len := by
  have hi := i.isLt
  simp only [splitLater]
  omega

private abbrev firstCut (J : MultiInterval) : Fin (J.1.len - 1) := ⟨0, by have := J.2; omega⟩

/-- At a fixed length, one uniform variation removes the split values of
all intervals of that length, preserving earlier normalizations. -/
theorem exists_uniformLineVariation_next_splits (hΦ : IsPreLineClean k X Y Φ)
    (hpos : ∀ y p u, longOp k Φ (positionCommSlot y p u) = 0)
    (hsupp : ∀ s : LineSupportLaw, longOp k Φ s.slot = 0)
    (n : ℕ) (hshort : ∀ I : MultiInterval, I.1.len < n → ∀ i, longOp k Φ (stepSplitSlot I i) = 0) :
    ∃ Δ : Tag m₀ → HomOp k X.X Y.X,
      let Ψ := Φ - varToRelAssign k (mkVarLineStep k (fun _ ↦ Δ))
      IsPreLineClean k X Y Ψ ∧ (∀ y p u, longOp k Ψ (positionCommSlot y p u) = 0) ∧
        (∀ s : LineSupportLaw, longOp k Ψ s.slot = 0) ∧
        ∀ I : MultiInterval, I.1.len ≤ n → ∀ i, longOp k Ψ (stepSplitSlot I i) = 0 := by
  classical
  let Δ (t : Tag m₀) := if h : ∃ I : MultiInterval, I.1.len = n ∧ tagStep I.1 = t then
      longOp k Φ (stepSplitSlot (Classical.choose h) (firstCut (Classical.choose h))) else 0
  have hΔ (I : MultiInterval) (hI : I.1.len = n) : Δ (tagStep I.1) = longOp k Φ (stepSplitSlot I (firstCut I)) := by
    let h : ∃ J : MultiInterval, J.1.len = n ∧ tagStep J.1 = tagStep I.1 := ⟨I, hI, rfl⟩
    dsimp only [Δ]
    rw [dite_eq_left h]
    have he : Classical.choose h = I := Subtype.ext (tagStep_injective (Classical.choose_spec h).2)
    exact congrArg (fun J : MultiInterval ↦ longOp k Φ (stepSplitSlot J (firstCut J))) he
  have hΔshort (I : StepInterval) (hi : I.len < n) : Δ (tagStep I) = 0 := by
    dsimp only [Δ]
    apply dite_eq_right
    rintro ⟨J, hlen, he⟩
    have h := congrArg StepInterval.len (tagStep_injective he)
    omega
  refine ⟨Δ, hΦ.sub_uniformLine k Δ, fun y p u ↦ ?_, fun s ↦ ?_, fun I hI i ↦ ?_⟩
  · rw [longOp_sub_uniformLine k hΦ Δ, hpos, zero_sub, neg_eq_zero]
    by_cases hp : positionCommActive y p
    · rw [positionCommWord_variation k Δ y p u hp, neg_eq_zero]
      by_cases ht : ∃ J : MultiInterval, J.1.len = n ∧ tagStep J.1 = positionCommTag y
      · obtain ⟨J, hlen, he⟩ := ht
        have hy : y = .inr J.1 := by
          apply positionCommTag_injective
          exact he.symm
        subst y
        change HomOp.unitCommutator (positionUnitEval k X p u) (positionUnitEval k Y p u) (Δ (tagStep J.1)) = 0
        rw [hΔ J hlen]
        exact stepSplitValue_comm_position k hΦ hpos J (firstCut J) p hp u
      · change HomOp.unitCommutator (positionUnitEval k X p u) (positionUnitEval k Y p u)
          (if h : ∃ I : MultiInterval, I.1.len = n ∧ tagStep I.1 = positionCommTag y then
            longOp k Φ (stepSplitSlot (Classical.choose h) (firstCut (Classical.choose h))) else 0) = 0
        rw [dite_eq_right ht]
        simp [HomOp.unitCommutator]
    · have hw : longLawWord (positionCommSlot y p u) = zeroWordLaw 6 m₀ := by
        cases y with
        | inl _ => exact (hp trivial).elim
        | inr J =>
          have hj : ¬p ∉ J.activePos := hp
          simp only [longLawWord, longStructLawWord, ite_eq_right hj]
      rw [hw, wordLawUnpad_zero, map_zero]
  · have h : Δ s.tag = 0 := by
      dsimp only [Δ]
      apply dite_eq_right
      rintro ⟨I, _, he⟩
      exact supportTag_ne_multi s I he.symm
    rw [longOp_sub_uniformLine k hΦ Δ, hsupp, lineSupportWord_variation k Δ, h,
      HomOp.zero_rmul, HomOp.lmul_zero, sub_zero, sub_zero]
  · have he := hΔshort (splitEarlier I i) (lt_of_lt_of_le (stepSplit_earlier_short I i) hI)
    have hl := hΔshort (splitLater I i) (lt_of_lt_of_le (stepSplit_later_short I i) hI)
    rw [longOp_sub_uniformLine k hΦ Δ, stepSplitWord_variation k Δ, he, hl,
      HomOp.lmul_zero, HomOp.zero_rmul, add_zero, sub_zero]
    rcases lt_or_eq_of_le hI with hi | hi
    · rw [hshort I hi i, hΔshort I.1 hi, sub_zero]
    · rw [hΔ I hi, stepSplitValue_eq k hΦ I (fun J hj ↦ hshort J (hi ▸ hj)) i (firstCut I), sub_self]

/-- A single uniform variation removes every split value, and leaves the
support and position commutation values zero. -/
theorem exists_uniformLineVariation_zero_splits (hΦ : IsPreLineClean k X Y Φ)
    (hpos : ∀ y p u, longOp k Φ (positionCommSlot y p u) = 0)
    (hsupp : ∀ s : LineSupportLaw, longOp k Φ s.slot = 0) :
    ∃ Δ : Tag m₀ → HomOp k X.X Y.X,
      let Ψ := Φ - varToRelAssign k (mkVarLineStep k (fun _ ↦ Δ))
      IsPreLineClean k X Y Ψ ∧ (∀ y p u, longOp k Ψ (positionCommSlot y p u) = 0) ∧
        (∀ s : LineSupportLaw, longOp k Ψ s.slot = 0) ∧ ∀ I i, longOp k Ψ (stepSplitSlot I i) = 0 := by
  have hstage (n : ℕ) : ∃ Δ : Tag m₀ → HomOp k X.X Y.X,
      let Ψ := Φ - varToRelAssign k (mkVarLineStep k (fun _ ↦ Δ))
      IsPreLineClean k X Y Ψ ∧ (∀ y p u, longOp k Ψ (positionCommSlot y p u) = 0) ∧
        (∀ s : LineSupportLaw, longOp k Ψ s.slot = 0) ∧
        ∀ I : MultiInterval, I.1.len ≤ n → ∀ i, longOp k Ψ (stepSplitSlot I i) = 0 := by
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      have hzero : Φ - varToRelAssign k (mkVarLineStep k (fun _ ↦ (0 : Tag m₀ → HomOp k X.X Y.X))) = Φ := by
        rw [show @Eq (CVariation k (F_obj k X).toCRep (F_obj k Y).toCRep) (mkVarLineStep k (fun _ ↦ 0)) 0
          from mkVarLineStep_zero k, varToRelAssign_zero, sub_zero]
      rw [hzero]
      exact ⟨hΦ, hpos, hsupp, fun I hI ↦ by have := I.2; omega⟩
    | succ n ih =>
      obtain ⟨Δ, hclean, hp, hs, hsplit⟩ := ih
      obtain ⟨δ, hclean', hp', hs', hsplit'⟩ := exists_uniformLineVariation_next_splits k hclean hp hs (n + 1)
        (fun I hI ↦ hsplit I (Nat.lt_succ_iff.mp hI))
      refine ⟨Δ + δ, ?_⟩
      have he : Φ - varToRelAssign k (mkVarLineStep k (fun _ ↦ Δ + δ)) =
          Φ - varToRelAssign k (mkVarLineStep k (fun _ ↦ Δ)) - varToRelAssign k (mkVarLineStep k (fun _ ↦ δ)) := by
        have ha : @Eq (CVariation k (F_obj k X).toCRep (F_obj k Y).toCRep)
            (mkVarLineStep k (fun _ ↦ Δ + δ)) (mkVarLineStep k (fun _ ↦ Δ) + mkVarLineStep k (fun _ ↦ δ)) :=
          mkVarLineStep_add k (fun _ ↦ Δ) (fun _ ↦ δ)
        rw [ha, varToRelAssign_add, sub_sub]
      rw [he]
      exact ⟨hclean', hp', hs', hsplit'⟩
  obtain ⟨Δ, hclean, hp, hs, hsplit⟩ := hstage 12
  exact ⟨Δ, hclean, hp, hs, fun I ↦ hsplit I (by have := I.1.hbound; omega)⟩

end GorensteinSymmetry.Part1
