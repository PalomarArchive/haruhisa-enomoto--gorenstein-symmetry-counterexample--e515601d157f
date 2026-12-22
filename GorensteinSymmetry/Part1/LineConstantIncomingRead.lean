module

public import GorensteinSymmetry.Part1.LineConstantIncomingValues

/-! # Reading the ordinary common-input precomposition equation -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000
set_option maxHeartbeats 600000

/-- A product of a row and a scalar has just its first output coordinate. -/
theorem HomOp.lmul_rowScalar_apply (hΦ : IsStructuralClean k X Y Φ)
    (T : EndOp k Y.X) (f : InFamIdx) (s : ScalarArrowIdx) (h : s.tgt = f.base.v.1)
    (j : Vertex) (x z : PosVec m₀) :
    HomOp.lmul T (longOp k Φ (testKSlot (.b_d f s h))) s.src j x z =
      (T (.line f.a) j (posZero m₀_pos) z).comp
        (longOp k Φ (testKSlot (.b_d f s h)) s.src (.line f.a) x (posZero m₀_pos)) := by
  unfold HomOp.lmul
  rw [Finset.sum_eq_single (.line f.a)]
  · rw [Finset.sum_eq_single (posZero m₀_pos)]
    · intro y _ hy
      rw [HomOp.entry_zero_of_leftStar k _ (testRowScalar_projLeft k hΦ f s h) _ _ _ _ hy, LinearMap.comp_zero]
    · simp
  · intro v _ hv
    apply Finset.sum_eq_zero
    intro y _
    rw [testKValue_read_array k hΦ]
    simp only [TestKIdx.sourceLabel, TestKIdx.targetLabel, dite_true, dite_eq_right hv, LinearMap.comp_zero]
  · simp

/-- Representation of an old unit from `p` to `o` by an outside scalar. -/
private abbrev scalarPO (e : KUnit m₀ .p .o) : ScalarArrowIdx :=
  .outside ⟨.p, rfl⟩ ⟨.o, rfl⟩ (by decide) e.label
    ((outsideCoordEquiv m₀ rfl e.label).symm e.srcCoord)
    ((outsideCoordEquiv m₀ rfl e.label).symm e.dstCoord)

private theorem scalarPO_toKUnit (e : KUnit m₀ .p .o) :
    (scalarPO e).toKUnit m₀ = e := by
  rcases e with ⟨i, α, β⟩
  simp [scalarPO, ScalarArrowIdx.toKUnit]

private theorem commonRow_product_result (a : Fin 13) (i : Vertex) (α : CoordIdx 1 .o i)
    (e : KUnit m₀ .p .o) :
    let b : InFamBase := ⟨⟨.o, Or.inr rfl⟩, i, α⟩
    let b' : InFamBase := ⟨⟨.p, Or.inl rfl⟩, i, .common ()⟩
    testKResultTag? (.b_d ⟨b, a⟩ (scalarPO e) rfl) =
      if e = (KUnit.mk i (.common ()) (outsideCoordEquiv m₀ rfl i α) : KUnit m₀ .p .o) then
        some (tagRow ⟨b', a⟩) else none := by
  rcases e with ⟨j, γ, β⟩
  have hg : γ = .common () := coordIdx_p_eq γ
  subst γ
  by_cases hj : j = i
  · subst j
    have hα : ((outsideCoordEquiv m₀ (show Vertex.p.isOutside = true from rfl) i).symm (.common ()) :
        CoordIdx 1 .p i) = .common () := coordIdx_p_eq _
    by_cases hβ : β = outsideCoordEquiv m₀ rfl i α
    · subst β
      simp only [testKResultTag?, dite_true, ite_true, Equiv.symm_apply_apply, hα]
    · have hβ' : (outsideCoordEquiv m₀ rfl i).symm β ≠ α := fun hh ↦
        hβ (by rw [← hh, Equiv.apply_symm_apply])
      have hne : (KUnit.mk i (.common ()) β : KUnit m₀ .p .o) ≠
          (KUnit.mk i (.common ()) (outsideCoordEquiv m₀ rfl i α) : KUnit m₀ .p .o) := fun he ↦
        hβ (by cases he; rfl)
      simp only [testKResultTag?, dite_true, ite_eq_right hβ', ite_eq_right hne]
  · have hne : (KUnit.mk j (.common ()) β : KUnit m₀ .p .o) ≠
        (KUnit.mk i (.common ()) (outsideCoordEquiv m₀ rfl i α) : KUnit m₀ .p .o) := fun he ↦ hj (congrArg KUnit.label he)
    simp only [testKResultTag?, dite_eq_right hj, ite_eq_right hne]

/-- The recovered ordinary assignment satisfies the common-input
precomposition identity. -/
theorem readOrdinaryAssignment_inConstPrecomp (hΦ : IsStructuralClean k X Y Φ)
    (a : Fin 12) (i : Vertex) (α : CoordIdx 1 .o i)
    (h : HIdx m₀) (κ : {y : Tag m₀ // isConstTag y = true}) (e : KUnit m₀ .p .o) :
    RelExpr.evalAssign k (readOrdinaryAssignment k (Φ := Φ)) (inConstPrecompExpr k a i α h κ e) = 0 := by
  let b : InFamBase := ⟨⟨.o, Or.inr rfl⟩, i, α⟩
  let b' : InFamBase := ⟨⟨.p, Or.inl rfl⟩, i, .common ()⟩
  let t : ConstantStepTest := ⟨a, b, κ⟩
  let u : ConstantStepTest := ⟨a, b', κ⟩
  let s := scalarPO e
  let P := e = (KUnit.mk i (.common ()) (outsideCoordEquiv m₀ rfl i α) : KUnit m₀ .p .o)
  let V (l : Fin 13) := longOp k Φ (testKSlot (.b_d ⟨b, l⟩ s rfl))
  let p := posZero m₀_pos
  let x := hIdxEquivPos m₀ h
  have hv := constantIncoming_comp_value k hΦ a b b' rfl κ s rfl P
    (commonRow_product_result a.castSucc i α e) (commonRow_product_result a.succ i α e)
  have he := congrArg (fun M : HomOp k X.X Y.X ↦ M .p (.line a.succ) x p) hv
  change HomOp.rmul (longOp k Φ t.slot) (X.toCRep.evalCommonOp (substTagOp k (tagScalar s)))
      s.src (.line a.succ) x p +
        constantStepRightValue k t (V a.succ) .p (.line a.succ) (hIdxEquivPos m₀ h) p =
    HomOp.lmul (evalTagList k Y.toCRep (stepExtractors a κ.1 ++ [tagStep (.singleton a)]))
        (V a.castSucc) .p (.line a.succ) x p +
      (if P then longOp k Φ u.slot else 0) .p (.line a.succ) x p at he
  rw [HomOp.rmul_scalar_apply, constantStepRightValue_apply k t (V a.succ) .p (.line a.succ) h p, evalTagList_append, HomOp.lmul_assoc,
    HomOp.extractors_lmul_apply] at he
  simp only [evalTagList_cons, evalTagList_nil, mul_one] at he
  change _ = HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagStep (.singleton a))))
      (longOp k Φ (testKSlot (.b_d ⟨b, a.castSucc⟩ s rfl))) s.src (.line a.succ) x (slotOnlyPosVec a κ.1) + _ at he
  rw [HomOp.lmul_rowScalar_apply k hΦ] at he
  change _ = (Y.toCRep.evalCommonOp (substTagOp k (tagStep (.singleton a))) (.line a.castSucc)
      (.line a.succ) (posZero m₀_pos) (slotOnlyPosVec a κ.1)).comp _ + _ at he
  rw [evalStepEntry k] at he
  have hread (l : Fin 13) (h' : HIdx m₀) :
      V l .p (.line l) (hIdxEquivPos m₀ h') p =
        readKComp k (Φ := Φ) s.level_lt (b.v.level_lt_line l) (InFamIdx.toKUnit m₀ ⟨b, l⟩ h') e := by
    rw [← scalarPO_toKUnit e]
    exact (readKComp_of_pair k (Φ := Φ) (.scalar s) (.inFam ⟨b, l⟩ h') rfl).symm
  change _ + (∑ h' : HIdx m₀, constAction k i κ.1 h' h •
      V a.succ .p (.line a.succ) (hIdxEquivPos m₀ h') p) =
    (Y.toCRep.arrowMap (.step a κ.1 rfl rfl)).comp (V a.castSucc .p (.line a.castSucc) (hIdxEquivPos m₀ h) p) + _ at he
  simp_rw [hread] at he
  rw [scalarPO_toKUnit e] at he
  unfold inConstPrecompExpr
  rw [map_sub, map_add, map_add, RelExpr.evalAssign_single, RelExpr.evalAssign_single, map_sum]
  simp only [map_smul, RelExpr.evalAssign_single, CPath.single, CRep.evalPath, LinearMap.comp_id,
    LinearMap.id_comp, readOrdinaryAssignment]
  apply sub_eq_zero.mpr
  by_cases hP : P
  · rw [ite_eq_left hP] at he ⊢
    simp only [RelExpr.evalAssign_single, CRep.evalPath, LinearMap.comp_id, LinearMap.id_comp, readOrdinaryAssignment]
    exact he
  · rw [ite_eq_right hP] at he ⊢
    simp only [map_zero, Pi.zero_apply, add_zero] at he ⊢
    exact he

end GorensteinSymmetry.Part1
