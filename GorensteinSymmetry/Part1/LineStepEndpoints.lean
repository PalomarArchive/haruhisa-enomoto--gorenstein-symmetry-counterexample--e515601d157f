module

public import GorensteinSymmetry.Part1.LineSplitNormalization
public import GorensteinSymmetry.Part1.LineProjectionCommutations

/-! # Endpoint support on split step intervals -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

/-- A support relation whose value vanishes can be applied with outside words. -/
theorem HasVal.lineSupportZero (s : LineSupportLaw) (h : longOp k Φ s.slot = 0)
    (l r : List (Tag m₀)) (hc : l.length + 6 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [s.tag] ++ r) -
      FreeWordAlg.word k (l ++ s.left.tags ++ [s.tag] ++ s.right.tags ++ r)) 0 := by
  have h₀ := HasVal.ofLong_zero (k := k) (Φ := Φ) l r s.slot hc h
  rw [lineSupportWord, FreeWordAlg.wrap_sub, FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h₀
  simpa only [List.append_assoc] using h₀

private theorem labelList_len (P : LineSupportProj) : P.tags.length ≤ 2 := by
  cases P
  · change 1 ≤ 2
    decide
  · change 2 ≤ 2
    decide
  · change 2 ≤ 2
    decide

/-- A two-sided support equation of zero value gives the left absorption
equation by applying the idempotence of the left support. -/
theorem HasVal.supportAbsorbLeft (t : Tag m₀) (P Q : LineSupportProj)
    (h : ∀ l r : List (Tag m₀), l.length + 6 + r.length ≤ 12 →
      HasVal k Φ (FreeWordAlg.word k (l ++ [t] ++ r) -
        FreeWordAlg.word k (l ++ P.tags ++ [t] ++ Q.tags ++ r)) 0)
    (l r : List (Tag m₀)) (hc : l.length + 8 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [t] ++ r) - FreeWordAlg.word k (l ++ P.tags ++ [t] ++ r)) 0 := by
  have hp := labelList_len P
  have hq := labelList_len Q
  have h₁ := h l r (by omega)
  have h₂ := h (l ++ P.tags) r (by rw [List.length_append]; omega)
  have h₃ := HasVal.supportProj_idem k Φ P l ([t] ++ Q.tags ++ r) (by
    simp only [List.length_append, List.length_singleton]
    omega)
  simp only [List.append_assoc] at h₁ h₂ h₃
  have h₄ := (h₂.trans h₃).neg
  simp only [neg_sub, add_zero, neg_zero] at h₄
  simpa only [List.append_assoc, add_zero] using h₁.trans h₄

/-- A two-sided support equation of zero value gives right absorption. -/
theorem HasVal.supportAbsorbRight (t : Tag m₀) (P Q : LineSupportProj)
    (h : ∀ l r : List (Tag m₀), l.length + 6 + r.length ≤ 12 →
      HasVal k Φ (FreeWordAlg.word k (l ++ [t] ++ r) -
        FreeWordAlg.word k (l ++ P.tags ++ [t] ++ Q.tags ++ r)) 0)
    (l r : List (Tag m₀)) (hc : l.length + 8 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [t] ++ r) - FreeWordAlg.word k (l ++ [t] ++ Q.tags ++ r)) 0 := by
  have hp := labelList_len P
  have hq := labelList_len Q
  have h₁ := h l r (by omega)
  have h₂ := h l (Q.tags ++ r) (by rw [List.length_append]; omega)
  have h₃ := HasVal.supportProj_idem k Φ Q (l ++ P.tags ++ [t]) r (by
    simp only [List.length_append, List.length_singleton]
    omega)
  simp only [List.append_assoc] at h₁ h₂ h₃
  have h₄ := (h₂.trans h₃).neg
  simp only [neg_sub, add_zero, neg_zero] at h₄
  simpa only [List.append_assoc, add_zero] using h₁.trans h₄

/-- A factor absorbed by a right support is also absorbed by the variable
letter. The extra letter fits into the context of the support equation. -/
theorem HasVal.supportAbsorbRightFactor (t b : Tag m₀) (P Q : LineSupportProj)
    (h : ∀ l r : List (Tag m₀), l.length + 6 + r.length ≤ 12 →
      HasVal k Φ (FreeWordAlg.word k (l ++ [t] ++ r) -
        FreeWordAlg.word k (l ++ P.tags ++ [t] ++ Q.tags ++ r)) 0)
    (hQ : ∀ l r : List (Tag m₀), l.length + Q.tags.length + 1 + r.length ≤ 12 →
      HasVal k Φ (FreeWordAlg.word k (l ++ Q.tags ++ [b] ++ r) - FreeWordAlg.word k (l ++ Q.tags ++ r)) 0)
    (l r : List (Tag m₀)) (hc : l.length + 9 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [t] ++ r) - FreeWordAlg.word k (l ++ [t, b] ++ r)) 0 := by
  have hq := labelList_len Q
  have h₁ := HasVal.supportAbsorbRight k t P Q h l r (by omega)
  have h₂ := HasVal.supportAbsorbRight k t P Q h l ([b] ++ r) (by
    simp only [List.length_append, List.length_singleton]
    omega)
  have h₃ := hQ (l ++ [t]) r (by simp only [List.length_append, List.length_singleton]; omega)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂ h₃ ⊢
  have h₄ := (h₂.trans h₃).neg
  simp only [neg_sub, add_zero, neg_zero] at h₄
  simpa only [add_zero] using h₁.trans h₄

/-- The long slot for the endpoint support of a nonsingleton interval. -/
abbrev stepEndpointSlot (J : MultiInterval) : LongLawSlot b₀ m₀ :=
  Sum.inl (Sum.inr (.stepMultiEnd J))

private theorem stepEndpointWord (J : MultiInterval) :
    wordLawUnpad k (longLawWord (stepEndpointSlot J)) = FreeWordAlg.word k [tagStep J.1] -
      FreeWordAlg.word k [tagLabelProj J.1.tgt, tagStep J.1, tagLabelProj J.1.src] := by
  have hne : tagStep J.1 ≠ tagLabelProj J.1.tgt := by
    intro h
    cases namedTagEmb.injective h
  apply wordLawUnpad_sub_pad k _ _ (by simp) (by simp)
  intro h
  exact hne (congrFun h ⟨5, by decide⟩)

/-- The nonsingleton endpoint law with arbitrary fitting outside words. -/
theorem HasVal.stepEndpoints (J : MultiInterval) (l r : List (Tag m₀)) (hc : l.length + 6 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagStep J.1] ++ r) -
      FreeWordAlg.word k (l ++ [tagLabelProj J.1.tgt, tagStep J.1, tagLabelProj J.1.src] ++ r))
      (HomOp.lmul (evalTagList k Y.toCRep l)
        (HomOp.rmul (longOp k Φ (stepEndpointSlot J)) (evalTagList k X.toCRep r))) := by
  have h := HasVal.ofLong (k := k) (Φ := Φ) l r (stepEndpointSlot J) hc
  rw [stepEndpointWord k J, FreeWordAlg.wrap_sub, FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h
  exact h

private theorem StepInterval.eq_singleton_of_len_one (J : StepInterval) (h : J.len = 1) :
    J = StepInterval.singleton J.start := by
  rcases J with ⟨a, n, hp, hb⟩
  dsimp only at h
  subst n
  rfl

private theorem splitLater_tgt (J : MultiInterval) (i : Fin (J.1.len - 1)) : (splitLater J i).tgt = J.1.tgt := by
  have hi := i.isLt
  change Vertex.line _ = Vertex.line _
  apply congrArg Vertex.line
  apply Fin.ext
  simp only [splitLater]
  omega

private theorem splitEarlier_src (J : MultiInterval) (i : Fin (J.1.len - 1)) :
    (splitEarlier J i).src = J.1.src := rfl

/-- All step intervals have a target label projection. The original
singleton support also has an input slot projection. -/
def stepRightSupport (J : StepInterval) : LineSupportProj :=
  if J.len = 1 then .labelProj J.src (.slot J.start) else .label J.src

theorem HasVal.stepSupportZero (J : StepInterval)
    (hSingle : ∀ a, longOp k Φ (LineSupportLaw.step a).slot = 0)
    (hMulti : ∀ {I : MultiInterval}, I.1 = J → longOp k Φ (stepEndpointSlot I) = 0)
    (l r : List (Tag m₀)) (hc : l.length + 6 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagStep J] ++ r) -
      FreeWordAlg.word k (l ++ (LineSupportProj.label J.tgt).tags ++ [tagStep J] ++ (stepRightSupport J).tags ++ r)) 0 := by
  by_cases hJ : J.len = 1
  · have he := StepInterval.eq_singleton_of_len_one J hJ
    have h := HasVal.lineSupportZero k (.step J.start) (hSingle J.start) l r hc
    simp only [LineSupportLaw.tag, LineSupportLaw.left, LineSupportLaw.right, LineSupportProj.tags] at h ⊢
    rw [stepRightSupport, ite_eq_left hJ]
    rw [he]
    exact h
  · let I : MultiInterval := ⟨J, by have := J.hpos; omega⟩
    have h := HasVal.stepEndpoints k (Φ := Φ) I l r hc
    rw [hMulti (I := I) rfl, HomOp.zero_rmul, HomOp.lmul_zero] at h
    simpa only [I, stepRightSupport, ite_eq_right hJ, LineSupportProj.tags, List.append_assoc,
      List.cons_append, List.nil_append] using h

theorem HasVal.stepRightSupport_absorb_label (J : StepInterval)
    (l r : List (Tag m₀)) (hc : l.length + (stepRightSupport J).tags.length + 1 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ (stepRightSupport J).tags ++ [tagLabelProj J.src] ++ r) -
      FreeWordAlg.word k (l ++ (stepRightSupport J).tags ++ r)) 0 := by
  by_cases hJ : J.len = 1
  · simp only [stepRightSupport, ite_eq_left hJ, LineSupportProj.tags, List.length_cons, List.length_nil] at hc ⊢
    let a := tagLabelProj J.src
    let b := tagProj (.slot J.start)
    let W := FreeWordAlg.word k
    have hne : a ≠ b := by
      intro he
      cases namedTagEmb.injective (show tagLabelProj J.src = tagProj (.slot J.start) from he)
    have hc₁ : HasVal k Φ (W (l ++ [a, a, b] ++ r) - W (l ++ [a, b, a] ++ r)) 0 := by
      have h := HasVal.labelCommUniformConst k Φ J.src b (isUniformConstTag_tagProj _) hne (l ++ [a]) r (by simp; omega)
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
    have hc₂ : HasVal k Φ (W (l ++ [a, a, b] ++ r) - W (l ++ [a, b] ++ r)) 0 := by
      have h := HasVal.labelProjIdem k Φ J.src l (b :: r) (by simp; omega)
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
    have hc₁' : HasVal k Φ (W (l ++ [a, b, a] ++ r) - W (l ++ [a, a, b] ++ r)) 0 := by
      simpa only [neg_sub, neg_zero] using hc₁.neg
    simpa only [W, a, b, add_zero, List.append_assoc, List.cons_append, List.nil_append] using hc₁'.trans hc₂
  · simp only [stepRightSupport, ite_eq_right hJ, LineSupportProj.tags, List.length_cons, List.length_nil] at hc ⊢
    have h := HasVal.labelProjIdem k Φ J.src l r (by omega)
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

/-- A product with zero split values inherits the source and target label
projections of its two end factors. -/
theorem stepEndpointValue_zero (hΦ : IsPreLineClean k X Y Φ)
    (hSingle : ∀ a, longOp k Φ (LineSupportLaw.step a).slot = 0)
    (hSplit : ∀ I i, longOp k Φ (stepSplitSlot I i) = 0) (J : MultiInterval) :
    longOp k Φ (stepEndpointSlot J) = 0 := by
  have go (n : ℕ) : ∀ I : MultiInterval, I.1.len < n → longOp k Φ (stepEndpointSlot I) = 0 := by
    induction n with
    | zero => intro I hI; omega
    | succ n ih =>
      intro I hI
      let i : Fin (I.1.len - 1) := ⟨0, by have := I.2; omega⟩
      let E := splitEarlier I i
      let L := splitLater I i
      let x := tagStep E
      let y := tagStep L
      let t := tagStep I.1
      let a := tagLabelProj I.1.tgt
      let b := tagLabelProj I.1.src
      let W := FreeWordAlg.word k
      have he : E.len < n := by
        change i.val + 1 < n
        have hi := i.isLt
        omega
      have hl : L.len < n := by
        change I.1.len - (i.val + 1) < n
        omega
      have hEndE (l r : List (Tag m₀)) (hc : l.length + 6 + r.length ≤ 12) :=
        HasVal.stepSupportZero k (Φ := Φ) E hSingle (fun h ↦ ih _ (h.symm ▸ he)) l r hc
      have hEndL (l r : List (Tag m₀)) (hc : l.length + 6 + r.length ≤ 12) :=
        HasVal.stepSupportZero k (Φ := Φ) L hSingle (fun h ↦ ih _ (h.symm ▸ hl)) l r hc
      have h₁ : HasVal k Φ (W [t] - W [y, x]) 0 := by
        have h := HasVal.stepSplit k Φ I i [] [] (by simp)
        rw [hSplit, HomOp.zero_rmul, HomOp.lmul_zero] at h
        simpa only [List.nil_append, List.append_nil] using h
      have h₂ : HasVal k Φ (W [y, x] - W [a, y, x]) 0 := by
        have h := HasVal.supportAbsorbLeft k y (.label L.tgt) (stepRightSupport L) hEndL [] [x] (by simp)
        rw [show L.tgt = I.1.tgt from splitLater_tgt I i] at h
        simpa only [W, a, LineSupportProj.tags, List.nil_append, List.singleton_append, List.cons_append] using h
      have h₃ : HasVal k Φ (W [a, y, x] - W [a, y, x, b]) 0 := by
        have h := HasVal.supportAbsorbRightFactor k x (tagLabelProj E.src) (.label E.tgt) (stepRightSupport E) hEndE
          (HasVal.stepRightSupport_absorb_label k E) [a, y] [] (by simp)
        rw [show E.src = I.1.src from splitEarlier_src I i] at h
        simpa only [W, b, List.append_nil, List.cons_append, List.nil_append] using h
      have h₄ : HasVal k Φ (W [a, y, x, b] - W [a, t, b]) 0 := by
        have h := HasVal.stepSplit k Φ I i [a] [b] (by simp)
        rw [hSplit, HomOp.zero_rmul, HomOp.lmul_zero] at h
        simpa only [neg_sub, neg_zero, List.cons_append, List.nil_append] using h.neg
      have hzero : HasVal k Φ (W [t] - W [a, t, b]) 0 := by
        simpa only [add_zero] using ((h₁.trans h₂).trans h₃).trans h₄
      have h := HasVal.stepEndpoints k (Φ := Φ) I [] [] (by simp)
      simp only [evalTagList_nil, HomOp.one_lmul, HomOp.rmul_one, List.nil_append, List.append_nil] at h
      exact h.eq_of_same_poly hΦ hzero
  exact go (J.1.len + 1) J (Nat.lt_succ_self _)

/-- The long slot for absorption of an active input projection. -/
abbrev stepInputSlot (J : MultiInterval) (a : Fin 12) : LongLawSlot b₀ m₀ :=
  Sum.inl (Sum.inr (.stepMultiInput J a))

private theorem stepInputWord (J : MultiInterval) (a : Fin 12) (ha : J.1.hasSlot a = true) :
    wordLawUnpad k (longLawWord (stepInputSlot J a)) =
      FreeWordAlg.word k [tagStep J.1, tagProj (.slot a)] - FreeWordAlg.word k [tagStep J.1] := by
  have ht : tagProj (.slot a) ≠ tagU := by
    rw [tagProj, tagU, ← namedTagEmb_u]
    intro h
    cases namedTagEmb.injective h
  have hpoly : longLawWord (stepInputSlot J a) =
      WordLaw.sub (word6 [tagStep J.1, tagProj (.slot a)]) (word6 [tagStep J.1]) := by
    simp only [longLawWord, longStructLawWord, ha, ite_true]
  rw [hpoly]
  apply wordLawUnpad_sub_pad k _ _ (by simp) (by simp)
  intro he
  exact ht (congrFun he ⟨4, by decide⟩)

private theorem HasVal.stepInput (J : MultiInterval) (a : Fin 12) (ha : J.1.hasSlot a = true)
    (l r : List (Tag m₀)) (hc : l.length + 6 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagStep J.1, tagProj (.slot a)] ++ r) -
      FreeWordAlg.word k (l ++ [tagStep J.1] ++ r))
      (HomOp.lmul (evalTagList k Y.toCRep l)
        (HomOp.rmul (longOp k Φ (stepInputSlot J a)) (evalTagList k X.toCRep r))) := by
  have h := HasVal.ofLong (k := k) (Φ := Φ) l r (stepInputSlot J a) hc
  rw [stepInputWord k J a ha, FreeWordAlg.wrap_sub, FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h
  exact h

private theorem hasSlot_iff (J : StepInterval) (a : Fin 12) : J.hasSlot a = true ↔
    J.start.val ≤ a.val ∧ a.val < J.start.val + J.len := by
  simp [StepInterval.hasSlot]

private theorem splitEarlier_or_later_hasSlot (J : MultiInterval) (i : Fin (J.1.len - 1))
    (a : Fin 12) (ha : J.1.hasSlot a = true) :
    (splitEarlier J i).hasSlot a = true ∨ (splitLater J i).hasSlot a = true := by
  rw [hasSlot_iff] at ha ⊢
  rw [hasSlot_iff]
  have hi := i.isLt
  simp only [splitEarlier, splitLater]
  omega

private theorem earlier_disjoint_slot_of_later (J : MultiInterval) (i : Fin (J.1.len - 1)) (a : Fin 12)
    (ha : (splitLater J i).hasSlot a = true) :
    ∀ p ∈ (ProjTag.slot a).support, positionCommActive (.inr (splitEarlier J i)) p := by
  rw [hasSlot_iff] at ha
  intro p hp
  change p ∉ (splitEarlier J i).activePos
  simp only [ProjTag.support, Finset.mem_insert, Finset.mem_singleton] at hp
  intro hmem
  rw [StepInterval.activePos, Finset.mem_filter] at hmem
  have h := hmem.2
  change 2 * J.1.start.val ≤ p.val ∧ p.val < 2 * (J.1.start.val + (i.val + 1)) at h
  change J.1.start.val + i.val + 1 ≤ a.val ∧ _ at ha
  rcases hp with h' | h'
  · rw [h'] at h
    change 2 * J.1.start.val ≤ 2 * a.val ∧ 2 * a.val < 2 * (J.1.start.val + (i.val + 1)) at h
    omega
  · rw [h'] at h
    change 2 * J.1.start.val ≤ 2 * a.val + 1 ∧ 2 * a.val + 1 < 2 * (J.1.start.val + (i.val + 1)) at h
    omega

theorem HasVal.stepInputZero (I : StepInterval) (a : Fin 12) (ha : I.hasSlot a = true)
    (hSingle : ∀ v, longOp k Φ (LineSupportLaw.step v).slot = 0)
    (hMulti : ∀ {J : MultiInterval}, J.1 = I → longOp k Φ (stepInputSlot J a) = 0)
    (l r : List (Tag m₀)) (hc : l.length + 9 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagStep I, tagProj (.slot a)] ++ r) -
      FreeWordAlg.word k (l ++ [tagStep I] ++ r)) 0 := by
  by_cases hI : I.len = 1
  · have hstart : I.start = a := by
      rw [hasSlot_iff] at ha
      apply Fin.ext
      omega
    have hRight (l r : List (Tag m₀)) (hr : l.length + (stepRightSupport I).tags.length + 1 + r.length ≤ 12) :
        HasVal k Φ (FreeWordAlg.word k (l ++ (stepRightSupport I).tags ++ [tagProj (.slot a)] ++ r) -
          FreeWordAlg.word k (l ++ (stepRightSupport I).tags ++ r)) 0 := by
      simp only [stepRightSupport, hI, ite_true, hstart, LineSupportProj.tags,
        List.length_cons, List.length_nil] at hr ⊢
      have h := HasVal.projIdem k Φ (.inr (.slot a)) (l ++ [tagLabelProj I.src]) r (by simp; omega)
      simpa only [tagAllProj, List.append_assoc, List.cons_append, List.nil_append] using h
    have hSupport := HasVal.stepSupportZero k (Φ := Φ) I hSingle (fun {J} hJ ↦ by
      have h := J.2
      rw [hJ, hI] at h
      omega)
    have h := HasVal.supportAbsorbRightFactor k (tagStep I) (tagProj (.slot a)) (.label I.tgt) (stepRightSupport I)
      hSupport hRight l r hc
    simpa only [neg_sub, neg_zero] using h.neg
  · let J : MultiInterval := ⟨I, by have := I.hpos; omega⟩
    have h := HasVal.stepInput k (Φ := Φ) J a ha l r (by omega)
    rw [hMulti (J := J) rfl, HomOp.zero_rmul, HomOp.lmul_zero] at h
    exact h

/-- The longer input absorption laws follow by splitting off the earlier
factor and commuting the input projector when its slot lies in the later factor. -/
theorem stepInputValue_zero (hΦ : IsPreLineClean k X Y Φ)
    (hSingle : ∀ a, longOp k Φ (LineSupportLaw.step a).slot = 0)
    (hSplit : ∀ I i, longOp k Φ (stepSplitSlot I i) = 0)
    (hPos : ∀ y p u, longOp k Φ (positionCommSlot y p u) = 0) (J : MultiInterval) (a : Fin 12) :
    longOp k Φ (stepInputSlot J a) = 0 := by
  have go (n : ℕ) : ∀ I : MultiInterval, I.1.len < n → ∀ a, longOp k Φ (stepInputSlot I a) = 0 := by
    induction n with
    | zero => intro I hI; omega
    | succ n ih =>
      intro I hI a
      by_cases ha : I.1.hasSlot a = true
      · let i : Fin (I.1.len - 1) := ⟨0, by have := I.2; omega⟩
        let E := splitEarlier I i
        let L := splitLater I i
        let x := tagStep E
        let y := tagStep L
        let t := tagStep I.1
        let b := tagProj (.slot a)
        let W := FreeWordAlg.word k
        have he : E.len < n := by
          change i.val + 1 < n
          have hi := i.isLt
          omega
        have hl : L.len < n := by
          change I.1.len - (i.val + 1) < n
          omega
        have h₁ : HasVal k Φ (W [t, b] - W [y, x, b]) 0 := by
          have h := HasVal.stepSplit k Φ I i [] [b] (by simp)
          rw [hSplit, HomOp.zero_rmul, HomOp.lmul_zero] at h
          simpa only [List.nil_append, List.cons_append] using h
        have h₂ : HasVal k Φ (W [y, x, b] - W [y, x]) 0 := by
          rcases splitEarlier_or_later_hasSlot I i a ha with hE | hL
          · have h := HasVal.stepInputZero k (Φ := Φ) E a hE hSingle (fun h ↦ ih _ (h.symm ▸ he) a) [y] [] (by simp)
            simpa only [List.cons_append, List.nil_append, List.append_nil] using h
          · have hactive := earlier_disjoint_slot_of_later I i a hL
            have hz := projectionCommValue_zero k hΦ hPos (.inr E) (.slot a) hactive
            have h := HasVal.projectionComm k Φ (.inr E) (.slot a) hactive [y] [] (by simp)
            rw [hz, HomOp.zero_rmul, HomOp.lmul_zero] at h
            have hs : HasVal k Φ (W [y, x, b] - W [y, b, x]) 0 := by
              simpa only [W, x, b, positionCommTag, List.cons_append, List.nil_append, List.append_nil] using h
            have h := HasVal.stepInputZero k (Φ := Φ) L a hL hSingle (fun h ↦ ih _ (h.symm ▸ hl) a) [] [x] (by simp)
            have hs' : HasVal k Φ (W [y, b, x] - W [y, x]) 0 := by
              simpa only [List.cons_append, List.nil_append] using h
            simpa only [add_zero] using hs.trans hs'
        have h₃ : HasVal k Φ (W [y, x] - W [t]) 0 := by
          have h := HasVal.stepSplit k Φ I i [] [] (by simp)
          rw [hSplit, HomOp.zero_rmul, HomOp.lmul_zero] at h
          simpa only [List.nil_append, List.append_nil, neg_sub, neg_zero] using h.neg
        have hzero : HasVal k Φ (W [t, b] - W [t]) 0 := by
          simpa only [add_zero] using (h₁.trans h₂).trans h₃
        have h := HasVal.stepInput k (Φ := Φ) I a ha [] [] (by simp)
        simp only [evalTagList_nil, HomOp.one_lmul, HomOp.rmul_one, List.nil_append, List.append_nil] at h
        exact h.eq_of_same_poly hΦ hzero
      · have hw : longLawWord (stepInputSlot I a) = zeroWordLaw 6 m₀ := by
          simp only [longLawWord, longStructLawWord, ite_eq_right ha]
        have h := HasVal.ofLong (k := k) (Φ := Φ) [] [] (stepInputSlot I a) (by simp)
        simp only [hw, wordLawUnpad_zero, FreeWordAlg.wrap_zero, evalTagList_nil, HomOp.rmul_one, HomOp.one_lmul] at h
        exact h.eq_zero hΦ
  exact go (J.1.len + 1) J (Nat.lt_succ_self _) a

end GorensteinSymmetry.Part1
