module

public import GorensteinSymmetry.Part1.LineKArrowSupports

/-! # Supports of the row and column product-test values -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

private theorem rowScalar_result (f : InFamIdx) (s : ScalarArrowIdx) (h : s.tgt = f.base.v.1)
    (b : Tag m₀) (hb : testKResultTag? (.b_d f s h) = some b) :
    ∃ f' : InFamIdx, b = tagRow f' ∧ f'.a = f.a ∧ f'.base.v.1 = s.src := by
  cases s with
  | outside v w hvw i α β =>
    simp only [testKResultTag?] at hb
    split at hb
    · split at hb
      · exact ⟨_, (Option.some.inj hb).symm, rfl, rfl⟩
      · cases hb
    · cases hb
  | extraIn _ _ => cases hb
  | extraOut _ _ => cases hb

private theorem scalarCol_result (s : ScalarArrowIdx) (f : OutFamIdx) (h : f.base.w.1 = s.src)
    (b : Tag m₀) (hb : testKResultTag? (.d_c s f h) = some b) :
    ∃ f' : OutFamIdx, b = tagCol f' ∧ f'.a = f.a ∧ f'.base.w.1 = s.tgt := by
  cases s with
  | outside v w hvw i α β =>
    simp only [testKResultTag?] at hb
    split at hb
    · split at hb
      · exact ⟨_, (Option.some.inj hb).symm, rfl, rfl⟩
      · cases hb
    · cases hb
  | extraIn _ _ => cases hb
  | extraOut _ _ => cases hb

private theorem colRow_result (c : OutFamIdx) (f : InFamIdx) (h : f.a = c.a)
    (b : Tag m₀) (hb : testKResultTag? (.c_b c f h) = some b) :
    ∃ s : ScalarArrowIdx, b = tagScalar s ∧ s.src = f.base.v.1 ∧ s.tgt = c.base.w.1 := by
  simp only [testKResultTag?] at hb
  split at hb
  · exact ⟨_, (Option.some.inj hb).symm, rfl, rfl⟩
  · cases hb

/-- The row times scalar test is supported on the first output vector. -/
theorem testRowScalar_projLeft (hΦ : IsStructuralClean k X Y Φ) (f : InFamIdx) (s : ScalarArrowIdx)
    (h : s.tgt = f.base.v.1) :
    let V := longOp k Φ (testKSlot (.b_d f s h))
    HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagProj .star))) V = V := by
  apply testKValue_leftAbsorb k hΦ.toIsPreLineClean
  · exact HasVal.rowProjLeft k hΦ f [] [tagScalar s] (by simp)
  · intro b hb
    obtain ⟨f', rfl, _, _⟩ := rowScalar_result f s h b hb
    exact HasVal.rowProjLeft k hΦ f' [] [] (by simp)

/-- The scalar times column test is supported on the first input vector. -/
theorem testScalarCol_projRight (hΦ : IsStructuralClean k X Y Φ) (s : ScalarArrowIdx) (f : OutFamIdx)
    (h : f.base.w.1 = s.src) :
    let V := longOp k Φ (testKSlot (.d_c s f h))
    HomOp.rmul V (X.toCRep.evalCommonOp (substTagOp k (tagProj .star))) = V := by
  apply testKValue_rightAbsorb k hΦ.toIsPreLineClean
  · exact HasVal.colProjRight k hΦ f [tagScalar s] [] (by simp)
  · intro b hb
    obtain ⟨f', rfl, _, _⟩ := scalarCol_result s f h b hb
    exact HasVal.colProjRight k hΦ f' [] [] (by simp)

theorem HasVal.scalarProjComm (hΦ : IsStructuralClean k X Y Φ)
    (s : ScalarArrowIdx) (P : ProjTag) : CommutesWithZeroValue k Φ (tagScalar s) (tagProj P) := by
  intro l r h
  have hh := HasVal.projectionComm k Φ (.inl s) P (fun _ _ ↦ trivial) l r h
  rw [hΦ.long_zero k _, HomOp.zero_rmul, HomOp.lmul_zero] at hh
  exact hh

/-- The column times incoming extra test is supported on the first input vector. -/
theorem testColExtraIn_projRight (hΦ : IsStructuralClean k X Y Φ) (f : OutFamIdx)
    (v : InOutsideVertex) (a : Fin 13) (h : a = f.a) :
    let V := longOp k Φ (testKSlot (.c_exIn f v a h))
    HomOp.rmul V (X.toCRep.evalCommonOp (substTagOp k (tagProj .star))) = V := by
  apply testKValue_rightAbsorb k hΦ.toIsPreLineClean
  · have h₁ := HasVal.scalarProjComm k hΦ (.extraIn v a) .star [tagCol f] [] (by simp)
    have h₂ := HasVal.colProjRight k hΦ f [] [tagScalar (.extraIn v a)] (by simp)
    simp only [List.nil_append, List.append_nil, List.cons_append] at h₁ h₂
    simpa only [testKLeftTags, add_zero] using h₁.trans h₂
  · intro b hb
    cases hb

/-- The outgoing extra times row test is supported on the first output vector. -/
theorem testExtraOutRow_projLeft (hΦ : IsStructuralClean k X Y Φ) (a : Fin 13) (w : OutOutsideVertex)
    (f : InFamIdx) (h : f.a = a) :
    let V := longOp k Φ (testKSlot (.exOut_b a w f h))
    HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagProj .star))) V = V := by
  apply testKValue_leftAbsorb k hΦ.toIsPreLineClean
  · have h₁ := (HasVal.scalarProjComm k hΦ (.extraOut a w) .star [] [tagRow f] (by simp)).neg
    have h₂ := HasVal.rowProjLeft k hΦ f [tagScalar (.extraOut a w)] [] (by simp)
    simp only [neg_sub, neg_zero, List.nil_append, List.append_nil, List.cons_append] at h₁ h₂
    simpa only [testKLeftTags, add_zero] using h₁.trans h₂
  · intro b hb
    cases hb

/-- The source label used by the ordinary product array. -/
@[reducible, expose] def TestKIdx.sourceLabel : TestKIdx → Vertex
  | .dd _ s _ | .b_d _ s _ => s.src
  | .d_c _ f _ => .line f.a
  | .c_b _ f _ | .exOut_b _ _ f _ => f.base.v.1
  | .c_exIn _ v _ _ => v.1

/-- The target label used by the ordinary product array. -/
@[reducible, expose] def TestKIdx.targetLabel : TestKIdx → Vertex
  | .dd s _ _ | .d_c s _ _ => s.tgt
  | .b_d f _ _ => .line f.a
  | .c_b f _ _ | .c_exIn f _ _ _ => f.base.w.1
  | .exOut_b _ w _ _ => w.1

/-- All product-test values have the endpoint labels of their ordinary units. -/
theorem testKValue_labelSupport (hΦ : IsStructuralClean k X Y Φ) (t : TestKIdx) :
    let V := longOp k Φ (testKSlot t)
    HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagLabelProj t.targetLabel))) V = V ∧
      HomOp.rmul V (X.toCRep.evalCommonOp (substTagOp k (tagLabelProj t.sourceLabel))) = V := by
  cases t with
  | dd s₂ s₁ h => exact testScalarScalar_labelSupport k hΦ s₂ s₁ h
  | b_d f s h =>
    constructor
    · apply testKValue_leftAbsorb k hΦ.toIsPreLineClean
      · exact HasVal.rowLabelLeft k hΦ f [] [tagScalar s] (by simp)
      · intro b hb
        obtain ⟨f', rfl, h₁, _⟩ := rowScalar_result f s h b hb
        change HasVal k Φ (FreeWordAlg.word k [tagLabelProj (.line f.a), tagRow f'] - FreeWordAlg.word k [tagRow f']) 0
        rw [← h₁]
        exact HasVal.rowLabelLeft k hΦ f' [] [] (by simp)
    · apply testKValue_rightAbsorb k hΦ.toIsPreLineClean
      · exact HasVal.scalarLabelRight k hΦ s [tagRow f] [] (by simp)
      · intro b hb
        obtain ⟨f', rfl, _, h₂⟩ := rowScalar_result f s h b hb
        change HasVal k Φ (FreeWordAlg.word k [tagRow f', tagLabelProj s.src] - FreeWordAlg.word k [tagRow f']) 0
        rw [← h₂]
        exact HasVal.rowLabelRight k hΦ f' [] [] (by simp)
  | d_c s f h =>
    constructor
    · apply testKValue_leftAbsorb k hΦ.toIsPreLineClean
      · exact HasVal.scalarLabelLeft k hΦ s [] [tagCol f] (by simp)
      · intro b hb
        obtain ⟨f', rfl, _, h₂⟩ := scalarCol_result s f h b hb
        change HasVal k Φ (FreeWordAlg.word k [tagLabelProj s.tgt, tagCol f'] - FreeWordAlg.word k [tagCol f']) 0
        rw [← h₂]
        exact HasVal.colLabelLeft k hΦ f' [] [] (by simp)
    · apply testKValue_rightAbsorb k hΦ.toIsPreLineClean
      · exact HasVal.colLabelRight k hΦ f [tagScalar s] [] (by simp)
      · intro b hb
        obtain ⟨f', rfl, h₁, _⟩ := scalarCol_result s f h b hb
        change HasVal k Φ (FreeWordAlg.word k [tagCol f', tagLabelProj (.line f.a)] - FreeWordAlg.word k [tagCol f']) 0
        rw [← h₁]
        exact HasVal.colLabelRight k hΦ f' [] [] (by simp)
  | c_b c f h =>
    constructor
    · apply testKValue_leftAbsorb k hΦ.toIsPreLineClean
      · exact HasVal.colLabelLeft k hΦ c [] [tagRow f] (by simp)
      · intro b hb
        obtain ⟨s, rfl, _, ht⟩ := colRow_result c f h b hb
        change HasVal k Φ (FreeWordAlg.word k [tagLabelProj c.base.w.1, tagScalar s] - FreeWordAlg.word k [tagScalar s]) 0
        rw [← ht]
        exact HasVal.scalarLabelLeft k hΦ s [] [] (by simp)
    · apply testKValue_rightAbsorb k hΦ.toIsPreLineClean
      · exact HasVal.rowLabelRight k hΦ f [tagCol c] [] (by simp)
      · intro b hb
        obtain ⟨s, rfl, hs, _⟩ := colRow_result c f h b hb
        change HasVal k Φ (FreeWordAlg.word k [tagScalar s, tagLabelProj f.base.v.1] - FreeWordAlg.word k [tagScalar s]) 0
        rw [← hs]
        exact HasVal.scalarLabelRight k hΦ s [] [] (by simp)
  | c_exIn f v a h =>
    constructor
    · apply testKValue_leftAbsorb k hΦ.toIsPreLineClean
      · exact HasVal.colLabelLeft k hΦ f [] [tagScalar (.extraIn v a)] (by simp)
      · intro b hb
        cases hb
    · apply testKValue_rightAbsorb k hΦ.toIsPreLineClean
      · exact HasVal.scalarLabelRight k hΦ (.extraIn v a) [tagCol f] [] (by simp)
      · intro b hb
        cases hb
  | exOut_b a w f h =>
    constructor
    · apply testKValue_leftAbsorb k hΦ.toIsPreLineClean
      · exact HasVal.scalarLabelLeft k hΦ (.extraOut a w) [] [tagRow f] (by simp)
      · intro b hb
        cases hb
    · apply testKValue_rightAbsorb k hΦ.toIsPreLineClean
      · exact HasVal.rowLabelRight k hΦ f [tagScalar (.extraOut a w)] [] (by simp)
      · intro b hb
        cases hb

end GorensteinSymmetry.Part1
