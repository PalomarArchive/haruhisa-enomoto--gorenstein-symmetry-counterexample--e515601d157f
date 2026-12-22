module

public import GorensteinSymmetry.Part1.LineShortRowLeftover

/-! # Descent of the short constant identity on a common incoming column -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

local notation "W" => FreeWordAlg.word k

theorem ConstantStepTest.rightTail_eq (t : ConstantStepTest) :
    t.rightTail = labelSpec t.base.label t.tag.1 := by
  unfold ConstantStepTest.rightTail ConstantStepTest.right labelSpec
  split <;> simp_all <;> split <;> simp_all

theorem ConstantStepTest.right_eq_spec (t : ConstantStepTest) :
    t.right = (labelSpec t.base.label t.tag.1).map (tagRow ⟨t.base, t.step.succ⟩ :: ·) := by
  rw [t.right_eq_tail, t.rightTail_eq]

theorem shortLeftover_eq (a b : Fin 12) (base : InFamBase) (κ₀ κ₁ : { y : Tag m₀ // isConstTag y = true })
    (w : Fin 2 → Tag m₀) (h0 : w 0 = κ₀.1) (h1 : w 1 = κ₁.1) :
    shortLeftover k ⟨a, base, κ₀⟩ ⟨b, base, κ₁⟩ = rowSpec k (tagRow ⟨base, b.succ⟩) base.label w := by
  unfold shortLeftover rowSpec
  rw [ConstantStepTest.rightTail_eq, ConstantStepTest.right_eq_spec, h0, h1]
  dsimp only
  cases labelSpec base.label κ₀.1 <;> cases labelSpec base.label κ₁.1 <;> rfl

/-- The two step tags of a short mask coordinate. -/
@[expose] def coordWord (x : Fin 4 → Fin m₀) : Fin 2 → Tag m₀ := ![(x 0, x 1), (x 2, x 3)]

/-- Short mask coordinates with a fixed auxiliary tag are words of two tags. -/
def coordWordEquiv : (Fin 4 → Fin m₀) ≃ (Fin 2 → Tag m₀) where
  toFun := coordWord
  invFun w := ![(w 0).1, (w 0).2, (w 1).1, (w 1).2]
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv w := by
    funext i
    fin_cases i <;> rfl

theorem shortMask_coord (I : ShortInterval) (row : Fin b₀) (y : Tag m₀) (s : ShortLawSlot b₀ m₀)
    (hs : decodeShortRow row y = some s) (b : Bool) (x : Fin 4 → Fin m₀) :
    shortMask I row b (shortLaw4PosVec I (x, ![y.1, y.2])) =
      if b then (shortLawWord s (coordWord x)).isPos else (shortLawWord s (coordWord x)).isNeg := by
  have hb := I.1.hbound
  have h2 := I.2
  have hst := I.start_le
  have haux : posToAuxTag (shortLaw4PosVec I (x, ![y.1, y.2])) = y := by
    unfold posToAuxTag
    have h1 : ¬ (2 * I.1.start.val ≤ auxPos1.val ∧ auxPos1.val < 2 * I.1.start.val + 4) := by
      change ¬ (2 * I.1.start.val ≤ 24 ∧ 24 < 2 * I.1.start.val + 4); omega
    have h2' : ¬ (2 * I.1.start.val ≤ auxPos2.val ∧ auxPos2.val < 2 * I.1.start.val + 4) := by
      change ¬ (2 * I.1.start.val ≤ 25 ∧ 25 < 2 * I.1.start.val + 4); omega
    rw [shortLaw4PosVec, dite_eq_right h1, ite_eq_left rfl, shortLaw4PosVec, dite_eq_right h2',
      ite_eq_right auxPos1_ne_auxPos2.symm, ite_eq_left rfl]
    rfl
  have hw : (fun j : Fin 2 ↦ posToWord I.1 (shortLaw4PosVec I (x, ![y.1, y.2])) ⟨j.val, by rw [I.2]; exact j.isLt⟩) =
      coordWord x := by
    funext j
    have hv (i : ℕ) (hi : i < 4) (p : Fin 26) (hp : p.val = 2 * I.1.start.val + i) :
        shortLaw4PosVec I (x, ![y.1, y.2]) p = x ⟨i, hi⟩ := by
      have h : 2 * I.1.start.val ≤ p.val ∧ p.val < 2 * I.1.start.val + 4 := by omega
      rw [shortLaw4PosVec, dite_eq_left h]
      exact congrArg x (Fin.ext (by simp only; omega))
    fin_cases j
    · simp only [posToWord, coordWord]
      rw [hv 0 (by decide) _ (by simp [slotPos1]), hv 1 (by decide) _ (by simp [slotPos2])]
      rfl
    · simp only [posToWord, coordWord]
      rw [hv 2 (by decide) _ (by simp [slotPos1]; omega), hv 3 (by decide) _ (by simp [slotPos2]; omega)]
      rfl
  unfold shortMask
  rw [haux, hs]
  dsimp only
  rw [hw]

/-- The signed short masks with a fixed auxiliary tag read the coefficients
of the short law. -/
theorem shortMask_coeff {M : Type*} [AddCommGroup M] [Module k M] (I : ShortInterval) (row : Fin b₀)
    (y : Tag m₀) (s : ShortLawSlot b₀ m₀) (hs : decodeShortRow row y = some s)
    (g : (Fin 2 → Tag m₀) → M) :
    (∑ x ∈ shortMaskCoords I row true, if y.1 = x.2 0 ∧ y.2 = x.2 1 then g (coordWord x.1) else 0) -
      (∑ x ∈ shortMaskCoords I row false, if y.1 = x.2 0 ∧ y.2 = x.2 1 then g (coordWord x.1) else 0) =
      ∑ w, (shortLawWord s w).toField k • g w := by
  unfold shortMaskCoords
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  have hz (x : Fin 4 → Fin m₀) :
      (∑ z : Fin 2 → Fin m₀,
        ((if shortMask I row true (shortLaw4PosVec I (x, z)) = true then
            (if y.1 = (x, z).2 0 ∧ y.2 = (x, z).2 1 then g (coordWord (x, z).1) else 0) else 0) -
          (if shortMask I row false (shortLaw4PosVec I (x, z)) = true then
            (if y.1 = (x, z).2 0 ∧ y.2 = (x, z).2 1 then g (coordWord (x, z).1) else 0) else 0))) =
        (shortLawWord s (coordWord x)).toField k • g (coordWord x) := by
    rw [Finset.sum_eq_single ![y.1, y.2]]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, and_self, ite_true]
      rw [shortMask_coord I row y s hs true x, shortMask_coord I row y s hs false x]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      rw [← SignedCoeff.mask_diff k, sub_smul]
      congr 1 <;> split <;> simp
    · intro z _ hz
      have hc : ¬ (y.1 = z 0 ∧ y.2 = z 1) := by
        rintro ⟨h0, h1⟩
        apply hz
        funext i
        fin_cases i
        · exact h0.symm
        · exact h1.symm
      simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl (fun x _ ↦ hz x)]
  exact Fintype.sum_equiv coordWordEquiv _ _ (fun _ ↦ rfl)

/-- The value of one word of a short constant law after the two step tests. -/
@[expose] def shortStepValue (I : ShortInterval) (base : InFamBase) (κ₀ κ₁ : { y : Tag m₀ // isConstTag y = true }) :
    HomOp k X.X Y.X :=
  HomOp.lmul (evalTagList k Y.toCRep (stepExtractors I.next κ₁.1 ++ [tagStep (.singleton I.next)]))
      (longOp k Φ (ConstantStepTest.slot ⟨I.1.start, base, κ₀⟩)) +
    constantStepRightValue k ⟨I.1.start, base, κ₀⟩ (longOp k Φ (ConstantStepTest.slot ⟨I.next, base, κ₁⟩))

/-- The coefficient sum of the step values of a short constant law. -/
@[expose] def shortLawValue (I : ShortInterval) (s : { s : ShortLawSlot b₀ m₀ // isShortConstLaw s = true })
    (base : InFamBase) : HomOp k X.X Y.X :=
  ∑ w : Fin 2 → Tag m₀,
    if hw : shortLawWord s.1 w ≠ .zero then
      (shortLawWord s.1 w).toField k • shortStepValue k (Φ := Φ) I base
        ⟨w 0, shortLawWord_const_tags s.2 hw 0⟩ ⟨w 1, shortLawWord_const_tags s.2 hw 1⟩
    else 0

/-- The short block test on a common incoming column has the coefficient
sum of the two step tests as value. -/
theorem shortRow_value_eq (hΦ : IsStructuralClean k X Y Φ) (I : ShortInterval)
    (s : { s : ShortLawSlot b₀ m₀ // isShortConstLaw s = true }) (base : InFamBase) :
    HomOp.lmul (evalTagList k Y.toCRep (stepExtractors I.1.start (shortLawEmb s.1).2))
        (HomOp.rmul (longOp k Φ (lineBlockTestSlot I.line (shortLawEmb s.1).1))
          (evalTagList k X.toCRep [tagRow ⟨base, I.1.start.castSucc⟩])) =
      shortLawValue k (Φ := Φ) I s base := by
  let row := (shortLawEmb s.1).1
  let y := (shortLawEmb s.1).2
  let B := tagRow ⟨base, I.1.start.castSucc⟩
  let R := tagRow ⟨base, I.next.succ⟩
  let ctx := [tagStep I.1, B]
  let g : (Fin 2 → Tag m₀) → FreeWordAlg k := fun w ↦
    W (stepExtractors I.1.start (w 0) ++ stepExtractors I.next (w 1) ++ [tagProj .aux, tagStep I.1, B])
  have hL := HasVal.lineBlockTest k (Φ := Φ) I.line row (stepExtractors I.1.start y) [B] (by simp [stepExtractors])
  have hE := ZEq.shortRowEq k Φ I row hΦ.toIsPreLineClean y ctx (by simp [ctx])
  have hsel : ∀ x : Fin 4 → Fin m₀, W (shortInputSelectors I x ++ [tagProj .aux] ++ ctx) = g (coordWord x) :=
    fun x ↦ rfl
  simp_rw [hsel] at hE
  rw [shortMask_coeff k I row y s.1 (decodeShortRow_shortLawEmb s.1) g] at hE
  have hw (w : Fin 2 → Tag m₀) : HasVal k Φ ((shortLawWord s.1 w).toField k • (g w - rowSpec k R base.label w))
      (if hw : shortLawWord s.1 w ≠ .zero then
        (shortLawWord s.1 w).toField k • shortStepValue k (Φ := Φ) I base
          ⟨w 0, shortLawWord_const_tags s.2 hw 0⟩ ⟨w 1, shortLawWord_const_tags s.2 hw 1⟩
      else 0) := by
    by_cases hz : shortLawWord s.1 w = .zero
    · rw [dif_neg (not_not.mpr hz), hz]
      simp only [SignedCoeff.toField, zero_smul]
      exact HasVal.zero
    · rw [dif_pos hz]
      apply HasVal.smul
      have h := shortRow_input_value k hΦ I base ⟨w 0, shortLawWord_const_tags s.2 hz 0⟩
        ⟨w 1, shortLawWord_const_tags s.2 hz 1⟩
      rw [shortLeftover_eq k _ _ base _ _ w rfl rfl] at h
      exact h
  have hsum := HasVal.sum Finset.univ _ _ (fun w _ ↦ hw w)
  have hadd := hsum.add (HasVal.rowSpecShort k Φ R base.label s.2)
  rw [← Finset.sum_add_distrib, add_zero] at hadd
  simp only [smul_sub, sub_add_cancel] at hadd
  exact HasVal.eq_of_sub_zero hΦ.toIsPreLineClean hL hadd hE

theorem HomOp.lmul_constantStep_apply (hΦ : IsStructuralClean k X Y Φ) (T : EndOp k Y.X) (t : ConstantStepTest)
    (j : Vertex) (x z : PosVec m₀) :
    HomOp.lmul T (longOp k Φ t.slot) t.base.v.1 j x z =
      (T (.line t.step.succ) j (posZero m₀_pos) z).comp
        (longOp k Φ t.slot t.base.v.1 (.line t.step.succ) x (posZero m₀_pos)) := by
  unfold HomOp.lmul
  rw [Finset.sum_eq_single (.line t.step.succ)]
  · rw [Finset.sum_eq_single (posZero m₀_pos)]
    · intro y _ hy
      rw [constantStepTest_read_array k hΦ t _ _ x y]
      simp [hy]
    · simp
  · intro v _ hv
    apply Finset.sum_eq_zero
    intro y _
    rw [constantStepTest_read_array k hΦ t _ _ x y]
    simp [hv]
  · simp

theorem shortStepValue_apply (hΦ : IsStructuralClean k X Y Φ) (I : ShortInterval) (base : InFamBase)
    (κ₀ κ₁ : { y : Tag m₀ // isConstTag y = true }) (h : HIdx m₀) :
    shortStepValue k (Φ := Φ) I base κ₀ κ₁ base.v.1 (.line I.next.succ) (hIdxEquivPos m₀ h) (posZero m₀_pos) =
      (Y.toCRep.arrowMap (.step I.next κ₁.1 rfl rfl)).comp
          (readConstantStepRelation k (Φ := Φ) ⟨I.1.start, base, κ₀⟩ h) +
        ∑ h₁ : HIdx m₀, constAction k base.label κ₀.1 h₁ h •
          readConstantStepRelation k (Φ := Φ) ⟨I.next, base, κ₁⟩ h₁ := by
  change HomOp.lmul _ _ base.v.1 _ _ _ + constantStepRightValue k _ _ base.v.1 _ _ _ = _
  rw [evalTagList_append, HomOp.lmul_assoc, HomOp.extractors_lmul_apply, constantStepRightValue_apply]
  simp only [evalTagList_cons, evalTagList_nil, mul_one]
  rw [HomOp.lmul_constantStep_apply k hΦ _ ⟨I.1.start, base, κ₀⟩, ← evalStepEntry k Y I.next κ₁.1]
  rfl

/-- The recovered ordinary assignment satisfies the short constant identity
on a common incoming column. -/
theorem readOrdinaryAssignment_shortConstOnInCommon (hΦ : IsStructuralClean k X Y Φ) (I : ShortInterval)
    (s : { s : ShortLawSlot b₀ m₀ // isShortConstLaw s = true }) (base : InFamBase) (h : HIdx m₀) :
    RelExpr.evalAssign k (readOrdinaryAssignment k (Φ := Φ)) (shortConstOnInCommonExpr k I s base h) = 0 := by
  have hv := shortRow_value_eq k hΦ I s base
  rcases I with ⟨⟨st, len, hpos, hb⟩, hlen⟩
  dsimp only at hlen
  subst hlen
  let I0 : ShortInterval := ⟨⟨st, 2, hpos, hb⟩, rfl⟩
  have he := congrArg (fun M : HomOp k X.X Y.X ↦ M base.v.1 (.line I0.next.succ) (hIdxEquivPos m₀ h)
    (posZero m₀_pos)) hv
  simp only at he
  rw [HomOp.extractors_lmul_apply] at he
  simp only [evalTagList_cons, evalTagList_nil, mul_one] at he
  rw [HomOp.rmul_row_apply] at he
  unfold shortLawValue at he
  simp only [Finset.sum_apply] at he
  unfold shortConstOnInCommonExpr
  rw [map_sub, map_sum, RelExpr.evalAssign_single]
  simp only [CPath.single, CRep.evalPath, LinearMap.comp_id, LinearMap.id_comp, readOrdinaryAssignment]
  rw [readLineRelation_blockEntry, sub_eq_zero]
  refine he.trans (Finset.sum_congr rfl fun w _ ↦ ?_)
  by_cases hz : shortLawWord s.1 w = .zero
  · rw [dif_neg (not_not.mpr hz), dif_neg (not_not.mpr hz), map_zero]
    rfl
  · rw [dif_pos hz, dif_pos hz, map_smul, map_add, map_sum, RelExpr.evalAssign_single]
    simp only [map_smul, RelExpr.evalAssign_single, CPath.single, CRep.evalPath, LinearMap.comp_id,
      LinearMap.id_comp, readOrdinaryAssignment]
    change (shortLawWord s.1 w).toField k • shortStepValue k (Φ := Φ) I0 base _ _ base.v.1 (.line I0.next.succ)
      (hIdxEquivPos m₀ h) (posZero m₀_pos) = _
    rw [shortStepValue_apply k hΦ I0]
    refine congrArg _ (congrArg₂ _ rfl (Finset.sum_congr rfl fun h₁ _ ↦ congrArg _ ?_))
    refine Eq.trans ?_ (RelExpr.evalAssign_single k _ _ _ _).symm
    simp only [CRep.evalPath, LinearMap.id_comp, LinearMap.comp_id, readOrdinaryAssignment]
    rfl

end GorensteinSymmetry.Part1
