module

public import GorensteinSymmetry.Part1.LineAuxiliaryCommutations
public import GorensteinSymmetry.Part1.LineDiagonalValues

/-! # Vanishing commutator values for diagonal line masks -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

theorem HasVal.maskIdem (I : LineInterval) (r : Fin b₀) (s : Bool)
    (l b : List (Tag m₀)) (hc : l.length + 2 + b.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagMaskZ I r s, tagMaskZ I r s] ++ b) -
      FreeWordAlg.word k (l ++ [tagMaskZ I r s] ++ b)) 0 := by
  have ht : tagU ≠ tagMaskZ I r s := by
    rw [tagU, ← namedTagEmb_u, tagMaskZ, tagBlock]
    intro h
    cases namedTagEmb.injective h
  have hn := (word2_1_ne_word2_of_right (a := tagMaskZ I r s) (c := tagMaskZ I r s) ht).symm
  have h := HasVal.ofShort (k := k) (Φ := Φ) l b (.inr (.inr (.maskZIdem I r s))) hc
  simp only [shortLawWord, shortLawConstWord, word2_eq_pad, word2_1_eq_pad] at h hn
  rw [wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hn, FreeWordAlg.wrap_sub,
    FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h
  exact h

theorem CommutesWithZeroValue.maskDiag (I : LineInterval) (r : Fin b₀) (s : Bool)
    (p : Fin 26) (a : Fin m₀) : CommutesWithZeroValue k Φ (tagMaskZ I r s) (tagD p a) := by
  intro l b hc
  have hne : tagMaskZ I r s ≠ tagD p a := by
    intro h
    cases namedTagEmb.injective h
  have hn := word2_ne_of_left (b := tagD p a) (d := tagMaskZ I r s) hne
  have h := HasVal.ofShort (k := k) (Φ := Φ) l b (.inr (.inl (.maskZCommD I r s p a))) (by omega)
  simp only [shortLawWord, shortLawLinMWord, word2_eq_pad] at h hn
  rw [wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hn, FreeWordAlg.wrap_sub,
    FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h
  exact h

theorem maskEval (Z : ARep k) (I : LineInterval) (r : Fin b₀) (s : Bool) :
    Z.toCRep.evalCommonOp (substTagOp k (tagMaskZ I r s)) = EndOp.ofUniformPosMat (diagMask (lineMask I r s)) := by
  rw [substTagOp_of_isConst k (isConstTag_tagMaskZ I r s)]
  simp only [tagMaskZ, constPosMat_tagBlock, blockKindMat, maskZMat]
  exact evalCommonOp_ofUniformPosMat Z.toCRep _

theorem diagEval (Z : ARep k) (p : Fin 26) (a : Fin m₀) :
    Z.toCRep.evalCommonOp (substTagOp k (tagD p a)) = EndOp.ofUniformPosMat (posD p a) := by
  change Z.toCRep.evalCommonOp (substTagOp k (tagPosUnit p (.d a))) = _
  rw [substTagOp_tagPosUnit]
  exact evalCommonOp_ofUniformPosMat Z.toCRep _

/-- The interval restriction for a step letter to commute with a line mask. -/
@[expose] def MaskCommActive (t : ScalarArrowIdx ⊕ StepInterval) (I : LineInterval) : Prop :=
  match t with
  | Sum.inl _ => True
  | Sum.inr J => I.1.isDisjoint J = true

/-- The positions on which a mask depends are active for every required
commutation with that mask. -/
theorem maskCommActive_positions (t : ScalarArrowIdx ⊕ StepInterval) (I : LineInterval)
    (h : MaskCommActive t I) :
    ∀ p ∈ insert auxPos1 (insert auxPos2 I.1.activePos), positionCommActive t p := by
  cases t with
  | inl u => intro p hp; trivial
  | inr J =>
    have hd : I.1.start.val + I.1.len ≤ J.start.val ∨ J.start.val + J.len ≤ I.1.start.val :=
      of_decide_eq_true h
    intro p hp hJ
    rw [StepInterval.activePos, Finset.mem_filter] at hJ
    have hh := hJ.2
    simp only [Finset.mem_insert] at hp
    rcases hp with he | he | hi
    · rw [he] at hh
      change 2 * J.start.val ≤ 24 ∧ 24 < 2 * (J.start.val + J.len) at hh
      have hb := J.hbound
      omega
    · rw [he] at hh
      change 2 * J.start.val ≤ 25 ∧ 25 < 2 * (J.start.val + J.len) at hh
      have hb := J.hbound
      omega
    · rw [StepInterval.activePos, Finset.mem_filter] at hi
      rcases hi.2 with ⟨hlo, hhi⟩
      omega

/-- The scalar or step commutation slot for the diagonal mask. -/
abbrev maskCommSlot (t : ScalarArrowIdx ⊕ StepInterval) (I : LineInterval) (r : Fin b₀) (s : Bool) :
    LongLawSlot b₀ m₀ :=
  Sum.inl (Sum.inr (match t with
    | Sum.inl u => .scalarCommBlock u (r, Sum.inl (I, .maskZ s))
    | Sum.inr J => .stepCommDisjBlk J I r (.maskZ s)))

private theorem maskCommPoly (t : ScalarArrowIdx ⊕ StepInterval) (I : LineInterval) (r : Fin b₀) (s : Bool)
    (h : MaskCommActive t I) :
    wordLawUnpad k (longLawWord (maskCommSlot t I r s)) =
      FreeWordAlg.word k [positionCommTag t, tagMaskZ I r s] - FreeWordAlg.word k [tagMaskZ I r s, positionCommTag t] := by
  have hne : positionCommTag t ≠ tagMaskZ I r s := by
    cases t with
    | inl u => intro h; cases namedTagEmb.injective (show tagScalar u = tagMaskZ I r s from h)
    | inr J => intro h; cases namedTagEmb.injective (show tagStep J = tagMaskZ I r s from h)
  apply constantCommPoly k t _ _ hne
  cases t with
  | inl u => rfl
  | inr J =>
    have hJ : I.1.isDisjoint J = true := h
    simp only [longLawWord, longStructLawWord, hJ, ite_true, tagMaskZ, positionCommTag]

/-- Position normalization forces the long commutator with a Boolean
diagonal mask to vanish. -/
theorem maskCommValue_zero (hΦ : IsPreLineClean k X Y Φ)
    (hpos : ∀ t p u, longOp k Φ (positionCommSlot t p u) = 0)
    (t : ScalarArrowIdx ⊕ StepInterval) (I : LineInterval) (r : Fin b₀) (s : Bool) (h : MaskCommActive t I) :
    longOp k Φ (maskCommSlot t I r s) = 0 := by
  let S := insert auxPos1 (insert auxPos2 I.1.activePos)
  let V := longOp k Φ (maskCommSlot t I r s)
  let Z := tagMaskZ I r s
  have hh := maskCommPoly k t I r s h
  have hD (p : Fin 26) (hp : p ∈ S) (a : Fin m₀) :
      HomOp.lmul (EndOp.ofUniformPosMat (posD p a)) V = HomOp.rmul V (EndOp.ofUniformPosMat (posD p a)) := by
    have h₁ := CommutesWithZeroValue.positionUnit k hpos t p (.d a) (maskCommActive_positions t I h p hp)
    have h₂ := CommutesWithZeroValue.maskDiag k (Φ := Φ) I r s p a
    have h₃ := longCommValue_intertwines k hΦ (positionCommTag t) Z (tagD p a) (maskCommSlot t I r s) hh h₁ h₂
    rw [diagEval k X p a, diagEval k Y p a] at h₃
    exact h₃
  have hZ := longCommValue_idem k hΦ (positionCommTag t) Z (maskCommSlot t I r s) hh
    (fun l b hl ↦ HasVal.maskIdem k (Φ := Φ) I r s l b (by omega))
  rw [maskEval k X I r s, maskEval k Y I r s] at hZ
  apply HomOp.eq_zero_of_diagMask V (lineMask I r s) S _ hD hZ
  apply mask_eq_of_eq_on_positions S m₀ (lineMask I r s)
  intro p hp x a
  simp only [S, Finset.mem_insert, not_or] at hp
  exact lineMask_indep I r s hp.2.2 hp.1 hp.2.1 x a

end GorensteinSymmetry.Part1
