module

public import GorensteinSymmetry.Part1.LineConstantOutgoingRead

/-! # A common incoming column preceded by a scalar matrix unit -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000
set_option maxHeartbeats 600000

/-- All decoded uniform constants commute with scalar letters after
structural normalization. -/
theorem CommutesWithZeroValue.scalar_uniform (hΦ : IsStructuralClean k X Y Φ)
    (s : ScalarArrowIdx) (y : Tag m₀) (hy : isUniformConstTag y = true)
    (hn : decodeTag y ≠ none) : CommutesWithZeroValue k Φ (tagScalar s) y := by
  cases hd : decodeTag y with
  | none => exact False.elim (hn hd)
  | some n =>
    have h := decodeTag_eq_some_iff.mp hd
    rw [← h]
    unfold isUniformConstTag at hy
    rw [hd] at hy
    rcases n with c | ⟨p, u⟩ | blk
    · exact CommutesWithZeroValue.of_value_zero k _ _
        (scalarConstCommSlot s c) (scalarConstCommPoly k s c hy) (hΦ.long_zero k _)
    · exact CommutesWithZeroValue.positionUnit k (fun t p u ↦ hΦ.long_zero k (.inl (t, p, u)))
        (.inl s) p u trivial
    · let b := namedTagEmb (Sum.inr (Sum.inr blk))
      have hne : positionCommTag (.inl s) ≠ b := by
        intro h
        have he := namedTagEmb.injective (show tagScalar s = b from h)
        cases he
      have hpoly : wordLawUnpad k (longLawWord (.inl (.inr (.scalarCommBlock s blk)))) =
          FreeWordAlg.word k [tagScalar s, b] - FreeWordAlg.word k [b, tagScalar s] :=
        constantCommPoly k (.inl s) _ _ hne rfl
      exact CommutesWithZeroValue.of_value_zero k _ _ _ hpoly (hΦ.long_zero k _)

/-- Specializing the matrix-unit product after the step produces the
difference of the two specialized words. -/
theorem HasVal.constantIncoming_right (hΦ : IsStructuralClean k X Y Φ)
    (t u : ConstantStepTest) (hlabel : t.base.label = u.base.label)
    (htag : t.tag = u.tag) (s : ScalarArrowIdx) (h : s.tgt = t.base.v.1)
    (P : Prop) [Decidable P]
    (hres : testKResultTag? (.b_d ⟨t.base, t.step.succ⟩ s h) =
      if P then some (tagRow ⟨u.base, u.step.succ⟩) else none) :
    HasVal k Φ (t.right.elim 0 (fun r ↦ FreeWordAlg.word k (r ++ [tagScalar s])) -
      (if P then u.right.elim 0 (FreeWordAlg.word k) else 0))
      (constantStepRightValue k t (longOp k Φ (testKSlot (.b_d ⟨t.base, t.step.succ⟩ s h)))) := by
  let K : TestKIdx := .b_d ⟨t.base, t.step.succ⟩ s h
  have hk := HasVal.testK k (Φ := Φ) K [] [] (by simp)
  have hκ := HasVal.testK k (Φ := Φ) K [] [t.tag.1] (by simp)
  change testKResultTag? K = _ at hres
  rw [hres] at hk hκ
  have hd' : decodeTag u.tag.1 = decodeTag t.tag.1 := congrArg (fun tag ↦ decodeTag tag.1) htag.symm
  cases hd : decodeTag t.tag.1 with
  | none =>
    simp only [constantStepRightValue, ConstantStepTest.right, hd, hd', Option.elim, ite_self, sub_zero]
    exact HasVal.zero
  | some n =>
    by_cases hn : ∃ v, n = .inl (.labelProj v)
    · obtain ⟨v, rfl⟩ := hn
      by_cases hv : v = t.base.label
      · have hu : v = u.base.label := hv.trans hlabel
        simp only [ConstantStepTest.right, hd, hd', ite_eq_left hv, ite_eq_left hu, constantStepRightValue, Option.elim,
          List.cons_append, List.nil_append]
        by_cases hp : P <;> simpa only [hp, ite_true, ite_false, Option.elim, K, testKLeftTags,
          List.nil_append, List.append_nil, evalTagList_nil, HomOp.rmul_one, HomOp.one_lmul] using hk
      · have hu : v ≠ u.base.label := fun he ↦ hv (he.trans hlabel.symm)
        simp only [ConstantStepTest.right, hd, hd', ite_eq_right hv, ite_eq_right hu, constantStepRightValue, Option.elim, ite_self, sub_zero]
        exact HasVal.zero
    · have ht : t.right = some [tagRow ⟨t.base, t.step.succ⟩, t.tag.1] := by
        unfold ConstantStepTest.right
        rw [hd]
        split
        · contradiction
        · rename_i v hv
          exact False.elim (hn ⟨v, Option.some.inj hv⟩)
        · rfl
      have hu : u.right = some [tagRow ⟨u.base, u.step.succ⟩, t.tag.1] := by
        unfold ConstantStepTest.right
        rw [hd', hd, htag]
        split
        · contradiction
        · rename_i v hv
          exact False.elim (hn ⟨v, Option.some.inj hv⟩)
        · rfl
      have hcomm := (CommutesWithZeroValue.scalar_uniform k hΦ s t.tag.1 (t.right_two_uniform ht)
        (by rw [hd]; exact Option.some_ne_none _)) [tagRow ⟨t.base, t.step.succ⟩] [] (by simp)
      have hrev := hcomm.neg
      simp only [ht, hu, constantStepRightValue, Option.elim, List.cons_append, List.nil_append, List.append_nil,
        neg_zero, neg_sub] at hrev ⊢
      have hk' : HasVal k Φ
          (FreeWordAlg.word k [tagRow ⟨t.base, t.step.succ⟩, tagScalar s, t.tag.1] -
            (if P then FreeWordAlg.word k [tagRow ⟨u.base, u.step.succ⟩, t.tag.1] else 0))
          (HomOp.rmul (longOp k Φ (testKSlot K))
            (X.toCRep.evalCommonOp (substTagOp k t.tag.1))) := by
        by_cases hp : P <;>
          simpa only [hp, ite_true, ite_false, Option.elim, K, testKLeftTags, List.nil_append, List.cons_append,
            evalTagList_cons, evalTagList_nil, mul_one, HomOp.one_lmul] using hκ
      simpa only [zero_add] using hrev.trans hk'

/-- Precomposition of a constant step test descends to precomposition on
its incoming column plus the corresponding two product-test values. -/
theorem constantIncoming_comp_value (hΦ : IsStructuralClean k X Y Φ)
    (a : Fin 12) (b b' : InFamBase) (hlabel : b.label = b'.label)
    (κ : {y : Tag m₀ // isConstTag y = true}) (s : ScalarArrowIdx) (h : s.tgt = b.v.1)
    (P : Prop) [Decidable P]
    (hres₀ : testKResultTag? (.b_d ⟨b, a.castSucc⟩ s h) =
      if P then some (tagRow ⟨b', a.castSucc⟩) else none)
    (hres₁ : testKResultTag? (.b_d ⟨b, a.succ⟩ s h) =
      if P then some (tagRow ⟨b', a.succ⟩) else none) :
    let t : ConstantStepTest := ⟨a, b, κ⟩
    let u : ConstantStepTest := ⟨a, b', κ⟩
    HomOp.rmul (longOp k Φ t.slot) (X.toCRep.evalCommonOp (substTagOp k (tagScalar s))) +
        constantStepRightValue k t (longOp k Φ (testKSlot (.b_d ⟨b, a.succ⟩ s h))) =
      HomOp.lmul (evalTagList k Y.toCRep (stepExtractors a κ.1 ++ [tagStep (.singleton a)]))
        (longOp k Φ (testKSlot (.b_d ⟨b, a.castSucc⟩ s h))) +
      (if P then longOp k Φ u.slot else 0) := by
  dsimp only
  let t : ConstantStepTest := ⟨a, b, κ⟩
  let u : ConstantStepTest := ⟨a, b', κ⟩
  let K : TestKIdx := .b_d ⟨b, a.castSucc⟩ s h
  let F := stepExtractors a κ.1 ++ [tagStep (.singleton a)]
  have hl := HasVal.constantStepTest k (Φ := Φ) t [] [tagScalar s] (by simp)
  have hr := HasVal.constantIncoming_right k hΦ t u hlabel rfl s h P hres₁
  have hp := HasVal.testK k (Φ := Φ) K F [] (by simp [F, stepExtractors])
  have hu := HasVal.constantStepTest k (Φ := Φ) u [] [] (by simp)
  change testKResultTag? K = _ at hres₀
  rw [hres₀] at hp
  have hlt : t.left = F ++ [tagRow ⟨b, a.castSucc⟩] := rfl
  have hlu : u.left = F ++ [tagRow ⟨b', a.castSucc⟩] := rfl
  simp only [hlt, hlu, K, testKLeftTags, List.append_assoc, List.nil_append, List.append_nil, List.cons_append,
    evalTagList_cons, evalTagList_nil, HomOp.rmul_one, HomOp.one_lmul, mul_one] at hl hp hu
  have hl' := hl.trans hr
  by_cases he : P
  · simp only [he, ite_true, Option.elim] at hp hl' ⊢
    exact hl'.eq_of_same_poly hΦ.toIsPreLineClean (hp.trans hu)
  · simp only [he, ite_false, Option.elim, sub_zero, add_zero] at hp hl' ⊢
    exact hl'.eq_of_same_poly hΦ.toIsPreLineClean hp

end GorensteinSymmetry.Part1
