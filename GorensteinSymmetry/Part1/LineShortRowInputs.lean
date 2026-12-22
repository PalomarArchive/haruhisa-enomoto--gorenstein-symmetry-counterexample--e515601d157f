module

public import GorensteinSymmetry.Part1.LineShortRowWords
public import GorensteinSymmetry.Part1.LineKTripleValues
public import GorensteinSymmetry.Part1.LineExtraBlockIdentityRead

/-! # The input side of the short-row comparison

After equation (6), the input selectors, the auxiliary projection, the step
of a short interval and a common incoming column reduce by two constant
step-action tests. -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

local notation "W" => FreeWordAlg.word k

private theorem HasVal.auxStar (l r : List (Tag m₀)) (hc : l.length + 2 + r.length ≤ 12) :
    HasVal k Φ (W (l ++ [tagProj .aux, tagProj .star] ++ r) - W (l ++ [tagProj .star] ++ r)) 0 := by
  have hP : tagProj .star ≠ tagU := by
    rw [tagU, ← namedTagEmb_u, tagProj]
    intro hh
    cases namedTagEmb.injective hh
  have hne := (word2_1_ne_word2_of_right (a := tagProj .star) (c := tagProj .aux) hP.symm).symm
  have ha : (AllProjTag.support (.inr .aux) ⊆ AllProjTag.support (.inr .star)) ∧
      (Sum.inr .aux : AllProjTag) ≠ .inr .star := ⟨Finset.subset_univ _, by simp⟩
  have h := HasVal.ofShort (k := k) (Φ := Φ) l r (.inr (.inr (.projAbsorbR (.inr .aux) (.inr .star)))) hc
  simp only [shortLawWord, shortLawConstWord, ite_eq_left ha, tagAllProj, word2_eq_pad, word2_1_eq_pad] at h
  simp only [word2_eq_pad, word2_1_eq_pad] at hne
  rw [wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hne, FreeWordAlg.wrap_sub,
    FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h
  exact h

/-- The auxiliary projection is absorbed by an incoming row. -/
theorem HasVal.rowAuxLeft (hΦ : IsStructuralClean k X Y Φ) (f : InFamIdx) (l r : List (Tag m₀))
    (hc : l.length + 7 + r.length ≤ 12) :
    HasVal k Φ (W (l ++ [tagProj .aux, tagRow f] ++ r) - W (l ++ [tagRow f] ++ r)) 0 := by
  let S := LineSupportLaw.row f
  apply HasVal.supportAbsorbLeftFactor k S.tag (tagProj .aux) S.left S.right
    (HasVal.lineSupportZero k S (hΦ.long_zero k _)) _ l r hc
  intro l r h
  simp only [S, LineSupportLaw.left, LineSupportProj.tags, List.length_cons, List.length_nil] at h ⊢
  have h' := HasVal.auxStar k (Φ := Φ) l (tagLabelProj (.line f.a) :: r) (by simp; omega)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h'

private theorem stepOffAux' (J : StepInterval) (p : Fin 26) (hp : p ∈ ProjTag.aux.support) :
    positionCommActive (.inr J) p := by
  change p ∉ J.activePos
  intro hJ
  rw [StepInterval.activePos, Finset.mem_filter] at hJ
  have hj := hJ.2.2
  have hb := J.hbound
  simp only [ProjTag.support, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · change 24 < _ at hj
    omega
  · change 25 < _ at hj
    omega

theorem ShortInterval.splitLater_first (I : ShortInterval) :
    splitLater I.line.asMulti I.line.firstCut = .singleton I.next := by
  have := I.2
  apply StepInterval.eq_of_start_len
  · rfl
  · change I.1.len - (0 + 1) = 1
    omega

theorem ShortInterval.splitEarlier_first (I : ShortInterval) :
    splitEarlier I.line.asMulti I.line.firstCut = .singleton I.1.start :=
  LineInterval.firstCut_earlier I.line

theorem ShortInterval.start_succ (I : ShortInterval) : I.1.start.succ = I.next.castSucc := Fin.ext rfl

/-- The part of a constant step test after its leading row. -/
abbrev ConstantStepTest.rightTail (t : ConstantStepTest) : Option (List (Tag m₀)) := t.right.map List.tail

theorem ConstantStepTest.right_eq_tail (t : ConstantStepTest) :
    t.right = t.rightTail.map (tagRow ⟨t.base, t.step.succ⟩ :: ·) := by
  cases h : t.right with
  | none => simp [ConstantStepTest.rightTail, h]
  | some w =>
    rcases t.right_shape w h with rfl | rfl <;> simp [ConstantStepTest.rightTail, h]

theorem ConstantStepTest.rightTail_length (t : ConstantStepTest) (r : List (Tag m₀))
    (h : t.rightTail = some r) : r.length ≤ 1 := by
  simp only [ConstantStepTest.rightTail, Option.map_eq_some_iff] at h
  obtain ⟨w, hw, rfl⟩ := h
  rcases t.right_shape w hw with rfl | rfl <;> simp

theorem constantStepRightValue_eq_tail (t : ConstantStepTest) (M : HomOp k X.X Y.X) :
    constantStepRightValue k t M = t.rightTail.elim 0 (fun r ↦ HomOp.rmul M (evalTagList k X.toCRep r)) := by
  cases h : t.right with
  | none => simp [constantStepRightValue, ConstantStepTest.rightTail, h]
  | some w =>
    rcases t.right_shape w h with rfl | rfl
    · simp [constantStepRightValue, ConstantStepTest.rightTail, h, evalTagList_nil]
    · simp [constantStepRightValue, ConstantStepTest.rightTail, h, evalTagList_cons, evalTagList_nil]

/-- The words left after the two constant step tests. -/
@[expose] def shortLeftover (t₀ t₁ : ConstantStepTest) : FreeWordAlg k :=
  t₀.rightTail.elim 0 (fun r₀ ↦ t₁.right.elim 0 (fun w₁ ↦ W (w₁ ++ r₀)))

/-- The input side of the short-row comparison for one pair of tags. -/
theorem shortRow_input_value (hΦ : IsStructuralClean k X Y Φ) (I : ShortInterval) (base : InFamBase)
    (κ₀ κ₁ : { y : Tag m₀ // isConstTag y = true }) :
    HasVal k Φ (W (stepExtractors I.1.start κ₀.1 ++ stepExtractors I.next κ₁.1 ++
        [tagProj .aux, tagStep I.1, tagRow ⟨base, I.1.start.castSucc⟩]) -
        shortLeftover k ⟨I.1.start, base, κ₀⟩ ⟨I.next, base, κ₁⟩)
      (HomOp.lmul (evalTagList k Y.toCRep (stepExtractors I.next κ₁.1 ++ [tagStep (.singleton I.next)]))
          (longOp k Φ (ConstantStepTest.slot ⟨I.1.start, base, κ₀⟩)) +
        constantStepRightValue k ⟨I.1.start, base, κ₀⟩ (longOp k Φ (ConstantStepTest.slot ⟨I.next, base, κ₁⟩))) := by
  let t₀ : ConstantStepTest := ⟨I.1.start, base, κ₀⟩
  let t₁ : ConstantStepTest := ⟨I.next, base, κ₁⟩
  let a := I.1.start
  let b := I.next
  let F0 := tagF (slotPos1 a) κ₀.1.1
  let F1 := tagF (slotPos2 a) κ₀.1.2
  let F2 := tagF (slotPos1 b) κ₁.1.1
  let F3 := tagF (slotPos2 b) κ₁.1.2
  let G := tagStep I.1
  let Ga := tagStep (.singleton a)
  let Gb := tagStep (.singleton b)
  let B := tagRow ⟨base, a.castSucc⟩
  let P : Tag m₀ := tagProj .aux
  have hs := I.start_le
  -- the projection passes the step and is absorbed by the row
  have h1 : ZEq k Φ (W ([F0, F1, F2, F3] ++ [P, G] ++ [B])) (W ([F0, F1, F2, F3] ++ [G, P] ++ [B])) := by
    have hc := HasVal.projectionComm k Φ (.inr I.1) .aux (stepOffAux' I.1) [F0, F1, F2, F3] [B] (by simp)
    rw [hΦ.long_zero k _, HomOp.zero_rmul, HomOp.lmul_zero] at hc
    exact ZEq.symm hc
  have h2 := HasVal.rowAuxLeft k hΦ ⟨base, a.castSucc⟩ [F0, F1, F2, F3, G] [] (by simp)
  -- split the step
  have h3 := HasVal.stepSplitZero k hΦ I.line.asMulti I.line.firstCut [F0, F1, F2, F3] [B] (by simp)
  rw [I.splitLater_first, I.splitEarlier_first] at h3
  -- move the first two selectors past the later step
  have hoff (p : Fin 26) (hp : p.val < 2 * a.val + 2) (u : PosUnitKind m₀) :
      CommutesWithZeroValue k Φ Gb (tagPosUnit p u) :=
    CommutesWithZeroValue.positionUnit k (fun t p u ↦ hΦ.long_zero k (.inl (t, p, u))) (.inr (.singleton b)) p u
      (by
        change p ∉ (StepInterval.singleton b).activePos
        rw [singleton_activePos_eq_support]
        simp only [ProjTag.support, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, slotPos1, slotPos2]
        change ¬ (p.val = 2 * (a.val + 1) ∨ p.val = 2 * (a.val + 1) + 1)
        omega)
  have hpc (p q : Fin 26) (hpq : p.val ≠ q.val) (u v : PosUnitKind m₀) (l r : List (Tag m₀))
      (hc : l.length + 2 + r.length ≤ 12) :=
    ZEq.unitComm k Φ l r p q (fun h ↦ hpq (congrArg Fin.val h)) u v hc
  have m1 := hpc (slotPos2 a) (slotPos1 b) (by simp [slotPos1, slotPos2, a, b, ShortInterval.next] <;> omega) (positionRowKind κ₀.1.2)
    (positionRowKind κ₁.1.1) [F0] [F3, Gb, Ga, B] (by simp)
  have m2 := hpc (slotPos2 a) (slotPos2 b) (by simp [slotPos1, slotPos2, a, b, ShortInterval.next] <;> omega) (positionRowKind κ₀.1.2)
    (positionRowKind κ₁.1.2) [F0, F2] [Gb, Ga, B] (by simp)
  have m3 := ZEq.symm (hoff (slotPos2 a) (by simp [slotPos2]) (positionRowKind κ₀.1.2) [F0, F2, F3] [Ga, B]
    (by simp))
  have m4 := hpc (slotPos1 a) (slotPos1 b) (by simp [slotPos1, slotPos2, a, b, ShortInterval.next] <;> omega) (positionRowKind κ₀.1.1)
    (positionRowKind κ₁.1.1) [] [F3, Gb, F1, Ga, B] (by simp)
  have m5 := hpc (slotPos1 a) (slotPos2 b) (by simp [slotPos1, slotPos2, a, b, ShortInterval.next] <;> omega) (positionRowKind κ₀.1.1)
    (positionRowKind κ₁.1.2) [F2] [Gb, F1, Ga, B] (by simp)
  have m6 := ZEq.symm (hoff (slotPos1 a) (by simp [slotPos1]) (positionRowKind κ₀.1.1) [F2, F3] [F1, Ga, B]
    (by simp))
  -- the two constant step tests
  have ht₀ := HasVal.constantStepTest k (Φ := Φ) t₀ [F2, F3, Gb] [] (by simp)
  have hrest : HasVal k Φ (t₀.right.elim 0 (fun w ↦ W ([F2, F3, Gb] ++ w ++ [])) - shortLeftover k t₀ t₁)
      (constantStepRightValue k t₀ (longOp k Φ t₁.slot)) := by
    rw [constantStepRightValue_eq_tail, ConstantStepTest.right_eq_tail]
    unfold shortLeftover
    cases hr : t₀.rightTail with
    | none =>
      simp only [Option.map_none, Option.elim, sub_zero]
      exact HasVal.zero
    | some r₀ =>
      have hl := t₀.rightTail_length r₀ hr
      have h := HasVal.constantStepTest k (Φ := Φ) t₁ [] r₀ (by simp; omega)
      simp only [Option.map_some, Option.elim, List.nil_append, evalTagList_nil, HomOp.one_lmul] at h ⊢
      have he : [F2, F3, Gb] ++ (tagRow ⟨t₀.base, t₀.step.succ⟩ :: r₀) ++ [] = t₁.left ++ r₀ := by
        simp only [List.append_nil, ConstantStepTest.left, List.cons_append, List.nil_append, t₀, t₁,
          I.start_succ, F2, F3, Gb, b]
      rw [he]
      exact h
  have hsum := ht₀.add hrest
  rw [sub_add_sub_cancel] at hsum
  simp only [List.cons_append, List.nil_append, List.append_assoc, List.append_nil,
    ← tagF_eq_posUnit] at h1 h2 h3 m1 m2 m3 m4 m5 m6 ⊢
  simp only [ConstantStepTest.left, List.cons_append, List.nil_append, List.append_nil, evalTagList_nil,
    HomOp.rmul_one] at hsum
  have hchain := (((((((((h1.trans h2).trans h3).trans m1).trans m2).trans m3).trans m4).trans m5).trans
    m6))
  have hfin := HasVal.trans hchain hsum
  simp only [zero_add] at hfin
  simpa only [stepExtractors, ConstantStepTest.left, evalTagList_append, List.cons_append, List.nil_append,
    t₀, F0, F1, F2, F3, Ga, Gb, B, G, P, a, b] using hfin

end GorensteinSymmetry.Part1
