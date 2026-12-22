module

public import GorensteinSymmetry.Part1.LinePreclean

/-! # Uniform variations on the line operators -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

section

variable {X Y : ARep k}

/-- The derivative of a word under one common-block variation per variable
letter. Constant letters have zero derivative. -/
@[expose] def evalTagListVariation (Δ : Tag m₀ → HomOp k X.X Y.X) : List (Tag m₀) → HomOp k X.X Y.X
  | [] => 0
  | y :: ys =>
      HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k y)) (evalTagListVariation Δ ys) +
        HomOp.rmul (if isConstTag y = true then 0 else Δ y) (evalTagList k X.toCRep ys)

private theorem toCompList_succ {n : ℕ} (w : Fin (n + 1) → Tag m₀) :
    toCompList w = w (Fin.last n) :: toCompList (fun i : Fin n ↦ w i.castSucc) := by
  apply List.ext_getElem
  · simp [toCompList]
  · intro i h₁ h₂
    cases i with
    | zero => simp [toCompList, Fin.last]
    | succ i =>
      simp only [toCompList, List.getElem_ofFn, List.getElem_cons_succ, Fin.castSucc_mk]
      congr 1
      apply Fin.ext
      dsimp only
      omega

set_option maxRecDepth 12000 in
/-- Applying the same common-block variation at every step differentiates
any line path by differentiating its unpadded operators in composition order. -/
theorem evalPathDeriv_uniformLine {X Y : ARep k} (Δ : Tag m₀ → HomOp k X.X Y.X)
    (s len : ℕ) (hb : s + len ≤ 12) (w : Fin len → Tag m₀) :
    evalPathDeriv k (F_obj k X).toCRep (F_obj k Y).toCRep (mkVarLineStep k (fun _ ↦ Δ))
      (StepInterval.wordPathAux s len hb w) =
      HomOp.embedLine ⟨s, by omega⟩ ⟨s + len, by omega⟩ (evalTagListVariation k Δ (toCompList w)) := by
  induction len with
  | zero =>
    simp [StepInterval.wordPathAux, evalPathDeriv, toCompList, evalTagListVariation, HomOp.embedLine_zero]
    rfl
  | succ n ih =>
    let a : Fin 13 := ⟨s, by omega⟩
    let b : Fin 12 := ⟨s + n, by omega⟩
    let y := w (Fin.last n)
    let v (i : Fin n) := w i.castSucc
    let p := StepInterval.wordPathAux s n (by omega) v
    let A := Y.toCRep.evalCommonOp (substTagOp k y)
    let B := if isConstTag y = true then 0 else Δ y
    let H := evalTagListVariation k Δ (toCompList v)
    let T := evalTagList k X.toCRep (toCompList v)
    let η : CVariation k (F_obj k X).toCRep (F_obj k Y).toCRep :=
      mkVarLineStep k (X := X) (Y := Y) (fun _ ↦ Δ)
    have h₁ : evalPathDeriv k (F_obj k X).toCRep (F_obj k Y).toCRep η p =
        HomOp.embedLine a b.castSucc H := ih (by omega) v
    rw [toCompList_succ, evalTagListVariation]
    rw [StepInterval.wordPathAux, evalPathDeriv]
    change ((F_obj k Y).toCRep.arrowMap (.step b y rfl rfl)).comp
        (evalPathDeriv k (F_obj k X).toCRep (F_obj k Y).toCRep η p) +
      (η (.step b y rfl rfl)).comp ((F_obj k X).toCRep.evalPath p) =
      HomOp.embedLine a b.succ (HomOp.lmul A H + HomOp.rmul B T)
    have harrow : (F_obj k Y).toCRep.arrowMap (.step b y rfl rfl) = EndOp.embedLine b.castSucc b.succ A :=
      F_obj_arrowMap_step k Y b y
    have hvar : η (.step b y rfl rfl) = HomOp.embedLine b.castSucc b.succ B :=
      mkVarLineStep_step k (fun _ ↦ Δ) b y
    have hleft := congrArg₂ (fun (l : MatrixSpace m₀ Y.X (.line b.castSucc) →ₗ[k] MatrixSpace m₀ Y.X (.line b.succ))
      (r : MatrixSpace m₀ X.X (.line a) →ₗ[k] MatrixSpace m₀ Y.X (.line b.castSucc)) ↦ l.comp r) harrow h₁
    have hright : (η (.step b y rfl rfl)).comp ((F_obj k X).toCRep.evalPath p) =
        HomOp.embedLine a b.succ (HomOp.rmul B T) := by
      refine (congrArg (fun l : MatrixSpace m₀ X.X (.line b.castSucc) →ₗ[k] MatrixSpace m₀ Y.X (.line b.succ) ↦
        l.comp ((F_obj k X).toCRep.evalPath p)) hvar).trans ?_
      cases n with
      | zero =>
        simp only [p, StepInterval.wordPathAux, CRep.evalPath, T, toCompList, List.ofFn_zero, evalTagList_nil]
        change (HomOp.embedLine a b.succ B).comp LinearMap.id = HomOp.embedLine a b.succ (HomOp.rmul B 1)
        rw [LinearMap.comp_id, HomOp.rmul_one]
      | succ n =>
        have hp : (F_obj k X).toCRep.evalPath p = EndOp.embedLine a b.castSucc T :=
          F_obj_evalPath_wordPathAux k X s (n + 1) (by omega) (by omega) v
        refine (congrArg (fun r : MatrixSpace m₀ X.X (.line a) →ₗ[k] MatrixSpace m₀ X.X (.line b.castSucc) ↦
          (HomOp.embedLine b.castSucc b.succ B).comp r) hp).trans (HomOp.embedLine_comp_right a b.castSucc b.succ B T)
    exact (congrArg₂ (fun l r : MatrixSpace m₀ X.X (.line a) →ₗ[k] MatrixSpace m₀ Y.X (.line b.succ) ↦ l + r)
      (hleft.trans (HomOp.embedLine_comp_left a b.castSucc b.succ A H)) hright).trans
      (HomOp.embedLine_add a b.succ _ _).symm

/-- Removing the padding letter preserves the derivative of a word. -/
theorem evalTagListVariation_stripU (Δ : Tag m₀ → HomOp k X.X Y.X) (w : List (Tag m₀)) :
    evalTagListVariation k Δ (stripU w) = evalTagListVariation k Δ w := by
  induction w with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : y = tagU
    · subst y
      simp only [stripU_cons, ite_true, evalTagListVariation, evalTagList_tagU,
        HomOp.one_lmul, isConstTag_tagU, HomOp.zero_rmul, add_zero]
      exact ih
    · simp only [stripU_cons, ite_eq_right h, evalTagListVariation, ih, evalTagList_stripU]

/-- The variation of a product of two words satisfies the Leibniz rule. -/
theorem evalTagListVariation_append (Δ : Tag m₀ → HomOp k X.X Y.X) (l r : List (Tag m₀)) :
    evalTagListVariation k Δ (l ++ r) =
      HomOp.rmul (evalTagListVariation k Δ l) (evalTagList k X.toCRep r) +
        HomOp.lmul (evalTagList k Y.toCRep l) (evalTagListVariation k Δ r) := by
  induction l with
  | nil => simp only [List.nil_append, evalTagListVariation, evalTagList_nil, HomOp.zero_rmul, HomOp.one_lmul, zero_add]
  | cons y l ih =>
    simp only [List.cons_append, evalTagListVariation, evalTagList_append, evalTagList_cons, ih,
      HomOp.rmul_assoc, HomOp.lmul_assoc, HomOp.lmul_add, HomOp.add_rmul, HomOp.lmul_rmul_assoc]
    abel

/-- The linear extension of uniform line variation to the unpadded word space. -/
@[expose] def evalFreeWordVariation (Δ : Tag m₀ → HomOp k X.X Y.X) : FreeWordAlg k →ₗ[k] HomOp k X.X Y.X :=
  Finsupp.linearCombination k (evalTagListVariation k Δ)

/-- A word differentiates by the letter formula, including when written with padding. -/
theorem evalFreeWordVariation_word (Δ : Tag m₀ → HomOp k X.X Y.X) (w : List (Tag m₀)) :
    evalFreeWordVariation k Δ (FreeWordAlg.word k w) = evalTagListVariation k Δ w := by
  rw [evalFreeWordVariation, FreeWordAlg.word, Finsupp.linearCombination_single, one_smul,
    evalTagListVariation_stripU]

/-- Uniformly varying the step copies differentiates each word law by the
same operator on the common block, independently of placement. -/
theorem evalWordLawPolyDeriv_uniformLine (Δ : Tag m₀ → HomOp k X.X Y.X)
    (J : StepInterval) (P : WordLaw J.len m₀) :
    evalPolyDeriv k (F_obj k X).toCRep (F_obj k Y).toCRep (mkVarLineStep k (fun _ ↦ Δ))
      (evalWordLawPoly k J P) =
      HomOp.embedLine J.start.castSucc ⟨J.start.val + J.len, by have := J.hbound; omega⟩
        (evalFreeWordVariation k Δ (wordLawUnpad k P)) := by
  rw [evalWordLawPoly, WordLaw.eval_eq_smul (k := k), evalPolyDeriv_poly_sum]
  unfold wordLawUnpad
  rw [map_sum, HomOp.embedLine_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [evalPolyDeriv_poly_smul, evalPolyDeriv_poly_ofPath, map_smul, HomOp.embedLine_smul]
  apply congrArg ((P w).toField k • ·)
  have h : evalFreeWordVariation k Δ (Finsupp.single (unpadWord w) 1) =
      evalTagListVariation k Δ (unpadWord w) := by
    unfold evalFreeWordVariation
    rw [Finsupp.linearCombination_single, one_smul]
  rw [h]
  change evalPathDeriv k (F_obj k X).toCRep (F_obj k Y).toCRep (mkVarLineStep k (fun _ ↦ Δ))
    (StepInterval.wordPathAux J.start.val J.len J.hbound w) =
    HomOp.embedLine J.start.castSucc ⟨J.start.val + J.len, by have := J.hbound; omega⟩
      (evalTagListVariation k Δ (stripU (toCompList w)))
  rw [evalTagListVariation_stripU]
  exact evalPathDeriv_uniformLine k Δ J.start.val J.len J.hbound w

theorem evalTagListVariation_const (Δ : Tag m₀ → HomOp k X.X Y.X)
    (w : List (Tag m₀)) (h : ∀ y ∈ w, isConstTag y = true) : evalTagListVariation k Δ w = 0 := by
  induction w with
  | nil => rfl
  | cons y ys ih =>
    rw [evalTagListVariation, ih (fun z hz ↦ h z (List.mem_cons_of_mem y hz)), h y (List.mem_cons_self)]
    simp only [ite_true, HomOp.lmul_zero, HomOp.zero_rmul, add_zero]

/-- Uniform variations preserve the short laws. On the constant laws every
word has derivative zero, while the slide derivative is a successive difference. -/
theorem varToRelAssign_uniformLine_short (Δ : Tag m₀ → HomOp k X.X Y.X)
    (I : ShortInterval) (s : ShortLawSlot b₀ m₀) :
    varToRelAssign k (mkVarLineStep k (fun _ ↦ Δ)) (Sum.inl (.shortLine I s)) = 0 := by
  by_cases hs : isShortConstLaw s = true
  · change evalPolyDeriv k (F_obj k X).toCRep (F_obj k Y).toCRep (mkVarLineStep k (fun _ ↦ Δ))
      (evalWordLawPoly k I.1 (I.2.symm ▸ shortLawWord s)) = 0
    rw [evalWordLawPolyDeriv_uniformLine]
    suffices h : evalFreeWordVariation k Δ (wordLawUnpad k (shortLawWord s)) = 0 by
      rcases I with ⟨⟨st, len, hp, hb⟩, hl⟩
      dsimp only at hl
      subst len
      rw [h, HomOp.embedLine_zero]
      rfl
    unfold wordLawUnpad evalFreeWordVariation
    simp only [map_sum, map_smul, Finsupp.linearCombination_single, one_smul]
    apply Finset.sum_eq_zero
    intro w _
    by_cases hw : shortLawWord s w = .zero
    · simp [hw, SignedCoeff.toField]
    · rw [show unpadWord w = stripU (toCompList w) from rfl, evalTagListVariation_stripU]
      rw [evalTagListVariation_const k Δ (toCompList w), smul_zero]
      intro y hy
      rw [toCompList, List.mem_ofFn] at hy
      obtain ⟨j, rfl⟩ := hy
      exact shortLawWord_const_tags hs hw _
  · rcases s with s | s | s
    · cases s with
      | slide y =>
        have hy : isConstTag y = false := Bool.eq_false_iff.mpr hs
        rw [varToRelAssign_mkVarLineStep_slide k (fun _ ↦ Δ) I y hy, sub_self, HomOp.embedLine_zero]
        rfl
      | unusedZero _ => exact absurd rfl hs
      | samePosProd _ _ _ => exact absurd rfl hs
      | diffPosComm _ _ _ => exact absurd rfl hs
      | labelProjComm _ _ => exact absurd rfl hs
    · exact absurd rfl hs
    · exact absurd rfl hs

/-- The derivative of any line relation under a uniform variation has
only a common block. -/
theorem varToRelAssign_uniformLine_embed (Δ : Tag m₀ → HomOp k X.X Y.X) (r : LineRelIdx) :
    varToRelAssign k (mkVarLineStep k (fun _ ↦ Δ)) r.toARel =
      r.toARel_src.symm ▸ r.toARel_tgt.symm ▸
        HomOp.embedLine r.interval.start.castSucc
          ⟨r.interval.start.val + r.interval.len, Nat.lt_succ_of_le r.interval.hbound⟩
          (evalFreeWordVariation k Δ (wordLawUnpad k r.wordLaw)) := by
  cases r <;> exact evalWordLawPolyDeriv_uniformLine k Δ _ _

/-- Subtracting a uniform variation preserves the hypotheses of the
unpadded rewrite theorem. -/
theorem IsPreLineClean.sub_uniformLine {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}
    (hΦ : IsPreLineClean k X Y Φ) (Δ : Tag m₀ → HomOp k X.X Y.X) :
    IsPreLineClean k X Y (Φ - varToRelAssign k (mkVarLineStep k (fun _ ↦ Δ))) := by
  constructor
  · exact hΦ.respects.sub k (RespectsPart1Identities.varToRelAssign k (mkVarLineStep k (fun _ ↦ Δ)))
  · intro I s
    rw [Pi.sub_apply, hΦ.short_zero, varToRelAssign_uniformLine_short, sub_zero]
  · intro r
    obtain ⟨M, hM⟩ := hΦ.line_no_extra r
    refine ⟨M - evalFreeWordVariation k Δ (wordLawUnpad k r.wordLaw), ?_⟩
    rw [Pi.sub_apply, hM, varToRelAssign_uniformLine_embed]
    cases r <;> exact (HomOp.embedLine_sub _ _ _ _).symm

/-- The change in the placement-independent value is the derivative of the
corresponding unpadded polynomial. -/
theorem longOp_sub_uniformLine {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}
    (hΦ : IsPreLineClean k X Y Φ) (Δ : Tag m₀ → HomOp k X.X Y.X) (s : LongLawSlot b₀ m₀) :
    longOp k (Φ - varToRelAssign k (mkVarLineStep k (fun _ ↦ Δ))) s =
      longOp k Φ s - evalFreeWordVariation k Δ (wordLawUnpad k (longLawWord s)) := by
  let η : CVariation k (F_obj k X).toCRep (F_obj k Y).toCRep :=
    mkVarLineStep k (X := X) (Y := Y) (fun _ ↦ Δ)
  let I := defaultLongInterval
  let a := I.1.start.castSucc
  let b : Fin 13 := ⟨I.1.start.val + I.1.len, Nat.lt_succ_of_le I.1.hbound⟩
  apply HomOp.embedLine_injective a b
  have h₁ := embedLine_longOpAt k (hΦ.sub_uniformLine k Δ) I s
  have h₂ := embedLine_longOpAt k hΦ I s
  change HomOp.embedLine a b (longOpAt k (Φ - varToRelAssign k η) I s) =
    HomOp.embedLine a b (longOpAt k Φ I s - evalFreeWordVariation k Δ (wordLawUnpad k (longLawWord s)))
  rw [HomOp.embedLine_sub, h₁, h₂]
  let V := MatrixSpace m₀ X.X (.line a) →ₗ[k] MatrixSpace m₀ Y.X (.line b)
  cases s with
  | inl s =>
    change (Φ - varToRelAssign k η) (Sum.inl (.longLineStruct I s)) =
      (show V from Φ (Sum.inl (.longLineStruct I s))) - HomOp.embedLine a b
        (evalFreeWordVariation k Δ (wordLawUnpad k (longStructLawWord s)))
    rw [Pi.sub_apply]
    exact congrArg (fun v : V ↦ (show V from Φ (Sum.inl (.longLineStruct I s))) - v)
      (varToRelAssign_uniformLine_embed k Δ (.longStruct I s))
  | inr s =>
    change (Φ - varToRelAssign k η) (Sum.inr (.longLineTest I s)) =
      (show V from Φ (Sum.inr (.longLineTest I s))) - HomOp.embedLine a b
        (evalFreeWordVariation k Δ (wordLawUnpad k (longTestLawWord s)))
    rw [Pi.sub_apply]
    exact congrArg (fun v : V ↦ (show V from Φ (Sum.inr (.longLineTest I s))) - v)
      (varToRelAssign_uniformLine_embed k Δ (.longTest I s))

end

end GorensteinSymmetry.Part1
