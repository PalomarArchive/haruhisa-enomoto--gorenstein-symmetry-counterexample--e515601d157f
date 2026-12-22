module

public import GorensteinSymmetry.Part1.LineShortMaskWords

/-! # Vanishing values of the short-mask equations -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

section ShortMask

variable (I : ShortInterval) (r : Fin b₀) (s : Bool)

local notation "S" => shortMaskCoords I r s
local notation "L" => shortMaskLetters I
local notation "Z" => shortMaskTag I r s
local notation "law" => shortMaskLawSlot I r s
local notation "W" => FreeWordAlg.word k
local notation "T" => ∑ x ∈ S, W (L x)

private theorem HasVal.shortMaskDef (l b : List (Tag m₀))
    (hc : l.length + 6 + b.length ≤ 12) :
    HasVal k Φ (W (l ++ [Z] ++ b) - ∑ x ∈ S, W (l ++ L x ++ b))
      (HomOp.lmul (evalTagList k Y.toCRep l)
        (HomOp.rmul (longOp k Φ law) (evalTagList k X.toCRep b))) := by
  have h := HasVal.ofLong (k := k) (Φ := Φ) l b law hc
  simpa only [shortMaskLawPoly, FreeWordAlg.wrap_sub, FreeWordAlg.wrap_sum,
    FreeWordAlg.wrap_word] using h

private theorem HasVal.shortMaskSumIdem :
    HasVal k Φ ((∑ x ∈ S, ∑ y ∈ S, W (L x ++ L y)) - T) 0 := by
  rw [← Finset.sum_sub_distrib]
  have h (x : ShortMaskCoord) (hx : x ∈ S) :
      HasVal k Φ ((∑ y ∈ S, W (L x ++ L y)) - W (L x)) 0 := by
    have heq : ∑ y ∈ S, (if x = y then W (L x) else 0) = W (L x) := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy
        exact ite_eq_right (Ne.symm hy)
      · exact fun hn ↦ (hn hx).elim
    rw [← heq, ← Finset.sum_sub_distrib]
    simpa only [Finset.sum_const_zero] using HasVal.sum S
      (fun y ↦ W (L x ++ L y) - (if x = y then W (L x) else 0))
      (fun _ ↦ (0 : HomOp k X.X Y.X)) (fun y _ ↦ HasVal.shortMaskLettersProduct k I x y)
  simpa only [Finset.sum_const_zero] using HasVal.sum S
    (fun x ↦ (∑ y ∈ S, W (L x ++ L y)) - W (L x))
    (fun _ ↦ (0 : HomOp k X.X Y.X)) h

private theorem shortMaskValue_diag (hΦ : IsPreLineClean k X Y Φ)
    (p : Fin 26) (a : Fin m₀) :
    HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagD p a))) (longOp k Φ law) =
      HomOp.rmul (longOp k Φ law) (X.toCRep.evalCommonOp (substTagOp k (tagD p a))) := by
  let d := tagD p a
  have hl := HasVal.shortMaskDef k (Φ := Φ) I r s [d] [] (by simp)
  have hr := HasVal.shortMaskDef k (Φ := Φ) I r s [] [d] (by simp)
  simp only [List.nil_append, List.append_nil, List.cons_append, evalTagList_cons, evalTagList_nil,
    mul_one, HomOp.rmul_one, HomOp.one_lmul] at hl hr
  have hZ := CommutesWithZeroValue.maskDiag k (Φ := Φ) ⟨I.1, Or.inl I.2⟩ r s p a [] [] (by simp)
  simp only [List.nil_append, List.append_nil] at hZ
  have hT : HasVal k Φ ((∑ x ∈ S, W ([d] ++ L x)) - (∑ x ∈ S, W (L x ++ [d]))) 0 := by
    rw [← Finset.sum_sub_distrib]
    simpa only [Finset.sum_const_zero] using HasVal.sum S
      (fun x ↦ W ([d] ++ L x) - W (L x ++ [d]))
      (fun _ ↦ (0 : HomOp k X.X Y.X)) (fun x _ ↦ HasVal.shortMaskLettersComm k I x p a)
  have h := hl.sub hr
  have hz := hZ.neg.sub hT
  rw [neg_zero, sub_zero] at hz
  have heq : (W [d, Z] - ∑ x ∈ S, W ([d] ++ L x)) - (W [Z, d] - ∑ x ∈ S, W (L x ++ [d])) =
      -(W [Z, d] - W [d, Z]) - ((∑ x ∈ S, W ([d] ++ L x)) - ∑ x ∈ S, W (L x ++ [d])) := by abel
  have h' := h.eq_of_same_poly hΦ (heq ▸ hz)
  exact sub_eq_zero.mp h'

private theorem shortMaskValue_idem (hΦ : IsPreLineClean k X Y Φ) :
    longOp k Φ law =
      HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k Z)) (longOp k Φ law) +
      HomOp.rmul (longOp k Φ law) (X.toCRep.evalCommonOp (substTagOp k Z)) := by
  let V := longOp k Φ law
  have hZ := HasVal.maskIdem k (Φ := Φ) ⟨I.1, Or.inl I.2⟩ r s [] [] (by simp)
  simp only [List.nil_append, List.append_nil] at hZ
  change HasVal k Φ (W [Z, Z] - W [Z]) 0 at hZ
  have hT := HasVal.shortMaskSumIdem k (Φ := Φ) I r s
  have hZdef := HasVal.shortMaskDef k (Φ := Φ) I r s [Z] [] (by simp)
  simp only [List.nil_append, List.append_nil, List.cons_append, evalTagList_cons, evalTagList_nil,
    mul_one, HomOp.rmul_one] at hZdef
  have hTdef : HasVal k Φ ((∑ x ∈ S, W ([Z] ++ L x)) - ∑ x ∈ S, ∑ y ∈ S, W (L y ++ L x))
      (HomOp.rmul V (X.toCRep.evalCommonOp (substTagOp k Z))) := by
    have h := HasVal.sum S (fun x ↦ W ([Z] ++ L x) - ∑ y ∈ S, W (L y ++ L x))
      (fun x ↦ HomOp.rmul V (evalTagList k X.toCRep (L x))) (by
        intro x _
        have h := HasVal.shortMaskDef k (Φ := Φ) I r s [] (L x) (by simp)
        simpa only [List.nil_append, evalTagList_nil, HomOp.one_lmul] using h)
    rw [Finset.sum_sub_distrib, ← HomOp.rmul_sum, shortMask_evalSum] at h
    exact h
  rw [Finset.sum_comm (s := S) (t := S)] at hTdef
  have h := (hZdef.add hTdef).sub (hZ.sub hT)
  simp only [sub_zero, List.singleton_append] at h
  have heq : (W [Z, Z] - ∑ x ∈ S, W (Z :: L x)) +
        ((∑ x ∈ S, W (Z :: L x)) - ∑ x ∈ S, ∑ y ∈ S, W (L x ++ L y)) -
        ((W [Z, Z] - W [Z]) - ((∑ x ∈ S, ∑ y ∈ S, W (L x ++ L y)) - T)) = W [Z] - T := by abel
  rw [heq] at h
  have hdef := HasVal.shortMaskDef k (Φ := Φ) I r s [] [] (by simp)
  simp only [List.nil_append, List.append_nil, evalTagList_nil, HomOp.rmul_one, HomOp.one_lmul] at hdef
  exact hdef.eq_of_same_poly hΦ h

/-- The short-mask law has zero value in any pre-clean assignment. -/
theorem shortMaskValue_zero (hΦ : IsPreLineClean k X Y Φ) : longOp k Φ law = 0 := by
  let V := longOp k Φ law
  let P := insert auxPos1 (insert auxPos2 I.1.activePos)
  let mask := lineMask ⟨I.1, Or.inl I.2⟩ r s
  have hZ := shortMaskValue_idem k I r s hΦ
  rw [maskEval k X, maskEval k Y] at hZ
  apply HomOp.eq_zero_of_diagMask V mask P _ _ hZ
  · apply mask_eq_of_eq_on_positions P m₀ mask
    intro p hp x a
    simp only [P, Finset.mem_insert, not_or] at hp
    exact lineMask_indep ⟨I.1, Or.inl I.2⟩ r s hp.2.2 hp.1 hp.2.1 x a
  · intro p _ a
    have hd := shortMaskValue_diag k I r s hΦ p a
    rw [diagEval k X, diagEval k Y] at hd
    exact hd

end ShortMask

end GorensteinSymmetry.Part1
