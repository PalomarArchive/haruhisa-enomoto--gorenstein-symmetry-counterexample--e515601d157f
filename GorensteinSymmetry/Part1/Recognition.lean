module

public import GorensteinSymmetry.Part1.MatrixRecognition
public import GorensteinSymmetry.Part1.LineMaps
public import GorensteinSymmetry.Part1.LineExtraDefinitionOrder

@[expose] public section

namespace GorensteinSymmetry.Part1

universe u

/-! # Recognition in arbitrary dimensions by restriction to the matrix diagram -/

section Recognition

variable (k : Type u) [Field k]

/-- Helper: if `T : EndOp k L` commutes with `posD p r` and `posX p r` for every `p ∉ S`,
then `T` acts as identity on coordinates `p ∉ S` and is independent of their values. -/
lemma endOp_comm_posDX_off {L : Vertex → Type u} [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
    (T : EndOp k L) (S : Finset (Fin 26))
    (hD : ∀ p ∉ S, ∀ r : Fin m₀,
      T * EndOp.ofUniformPosMat (posD p r) = EndOp.ofUniformPosMat (posD p r) * T)
    (hX : ∀ p ∉ S, ∀ r : { r : Fin m₀ // r.val ≠ 0 },
      T * EndOp.ofUniformPosMat (posX m₀_pos p r.1) =
        EndOp.ofUniformPosMat (posX m₀_pos p r.1) * T) :
    (∀ i j x y, (∃ p ∉ S, y p ≠ x p) → T i j x y = 0) ∧
    (∀ i j x y, (∀ p ∉ S, y p = x p) →
      T i j x y = T i j (fun p ↦ if p ∈ S then x p else ⟨0, m₀_pos⟩)
                        (fun p ↦ if p ∈ S then y p else ⟨0, m₀_pos⟩)) := by
  have hdiag : ∀ i j x y p, p ∉ S → y p ≠ x p → T i j x y = 0 := by
    intro i j x y p hp hne
    have h := congrFun (congrFun (congrFun (congrFun (hD p hp (y p)) i) j) x) y
    simp only [EndOp.ofUniformPosMat] at h
    rw [EndOp.mul_ofPosMat_right, EndOp.ofPosMat_mul_left] at h
    have hR : (∑ z : PosVec m₀, posD (k := k) p (y p) y z • T i j x z) = T i j x y := by
      rw [Finset.sum_eq_single y]
      · simp [posD, posUnit]
      · intro z _ hz
        rw [posD, posUnit, ite_eq_right_iff.mpr]
        · simp
        · rintro ⟨h1, h2⟩; rw [← h2, Function.update_eq_self] at h1; exact absurd h1.symm hz
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hL : (∑ z : PosVec m₀, posD (k := k) p (y p) z x • T i j z y) = 0 := by
      apply Finset.sum_eq_zero; intro z _
      rw [posD, posUnit, ite_eq_right_iff.mpr]
      · simp
      · rintro ⟨_, h2⟩; exact absurd h2.symm hne
    rw [hL, hR] at h
    exact h.symm
  refine ⟨fun i j x y ⟨p, hp, hne⟩ ↦ hdiag i j x y p hp hne, ?_⟩
  have hstep : ∀ i j x y p, p ∉ S → y p = x p →
      T i j x y = T i j (Function.update x p ⟨0, m₀_pos⟩) (Function.update y p ⟨0, m₀_pos⟩) := by
    intro i j x y p hp hxy
    by_cases hx0 : (x p).val = 0
    · have h0 : x p = ⟨0, m₀_pos⟩ := Fin.ext hx0
      rw [← h0, Function.update_eq_self, ← hxy, Function.update_eq_self]
    · have h := congrFun (congrFun (congrFun (congrFun (hX p hp ⟨x p, hx0⟩) i) j)
        (Function.update x p ⟨0, m₀_pos⟩)) y
      simp only [EndOp.ofUniformPosMat] at h
      rw [EndOp.mul_ofPosMat_right, EndOp.ofPosMat_mul_left] at h
      have hL : (∑ z : PosVec m₀, posX (k := k) m₀_pos p (x p) z (Function.update x p ⟨0, m₀_pos⟩) • T i j z y) =
          T i j x y := by
        rw [Finset.sum_eq_single x]
        · simp [posX, posUnit, Function.update_idem]
        · intro z _ hz
          rw [posX, posUnit, ite_eq_right_iff.mpr]
          · simp
          · rintro ⟨h1, _⟩; rw [Function.update_idem, Function.update_eq_self] at h1; exact absurd h1 hz
        · intro h0; exact absurd (Finset.mem_univ _) h0
      have hR : (∑ z : PosVec m₀, posX (k := k) m₀_pos p (x p) y z • T i j (Function.update x p ⟨0, m₀_pos⟩) z) =
          T i j (Function.update x p ⟨0, m₀_pos⟩) (Function.update y p ⟨0, m₀_pos⟩) := by
        rw [Finset.sum_eq_single (Function.update y p ⟨0, m₀_pos⟩)]
        · simp [posX, posUnit, hxy, Function.update_idem]
        · intro z _ hz
          rw [posX, posUnit, ite_eq_right_iff.mpr]
          · simp
          · rintro ⟨h1, h2⟩
            have hzy : z = Function.update y p ⟨0, m₀_pos⟩ := by
              have hupd := congrArg (fun f : PosVec m₀ ↦ Function.update f p ⟨0, m₀_pos⟩) h1
              simp only [Function.update_idem] at hupd
              rw [← h2, Function.update_eq_self, h2] at hupd
              exact hupd.symm
            exact absurd hzy hz
        · intro h0; exact absurd (Finset.mem_univ _) h0
      rw [hL, hR] at h
      exact h
  intro i j x y hxy
  -- Induct on finset of off-S positions
  suffices ∀ (U : Finset (Fin 26)), Disjoint U S →
      ∀ a b : PosVec m₀, (∀ p ∉ S, b p = a p) →
      T i j a b = T i j (fun p ↦ if p ∈ U then ⟨0, m₀_pos⟩ else a p)
                        (fun p ↦ if p ∈ U then ⟨0, m₀_pos⟩ else b p) by
    have hdisj : Disjoint (Finset.univ \ S) S := Finset.sdiff_disjoint
    have hmain := this (Finset.univ \ S) hdisj x y hxy
    convert hmain using 2 <;> funext p <;> by_cases hp : p ∈ S <;> simp [hp]
  intro U
  induction U using Finset.induction_on with
  | empty => intro _ a b _; simp
  | @insert q s hqs ih =>
    intro hdisj a b hab
    have hq : q ∉ S := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self q s)
    have hs : Disjoint s S := Finset.disjoint_of_subset_left (Finset.subset_insert q s) hdisj
    rw [hstep i j a b q hq (hab q hq)]
    have hab' : ∀ p ∉ S, Function.update b q ⟨0, m₀_pos⟩ p = Function.update a q ⟨0, m₀_pos⟩ p := by
      intro p hp
      by_cases hpq : p = q
      · subst hpq; simp
      · simp [Function.update_of_ne hpq, hab p hp]
    rw [ih hs _ _ hab']
    congr 1 <;> funext p <;> by_cases hpq : p = q <;> by_cases hps : p ∈ s <;>
      simp [hpq, hps, Function.update_of_ne]

/-- Recognition in prescribed coordinates. Once the restriction to `K` has been
identified with a matrix diagram, its coordinate maps also intertwine *all*
arrows for a suitable representation on the original vertex spaces. -/
theorem lift_matrixDiag {L : Vertex → Type u}
    [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
    (Y : A'Rep k) (eK : KRepIso (matrixDiag k m₀ L) Y.toKRep) :
    ∃ A : ∀ {v w}, CArrow m₀ v w → L v →ₗ[k] L w,
      ∀ {v w} (α : CArrow m₀ v w),
        (eK.equiv w).toLinearMap.comp ((F'_obj k ⟨L, fun {_ _} α ↦ A α⟩).arrowMap α) =
          (Y.arrowMap α).comp (eK.equiv v).toLinearMap := by
  let Y₀ : CRep k m₀ :=
    { X := MatrixSpace m₀ L
      arrowMap := fun {v w} α ↦
        match α with
        | .kUnit _ e => matrixUnitMap (k := k) e
        | .step a y hv hw =>
            hv ▸ hw ▸ (((eK.equiv (.line a.succ)).symm.toLinearMap.comp
              (Y.arrowMap (CArrow.step a y rfl rfl))).comp (eK.equiv (.line a.castSucc)).toLinearMap) }
  let e : CRepIso Y₀ Y.toCRep :=
    { equiv := eK.equiv
      comm := fun {v w} α ↦ by
        cases α with
        | kUnit hvw u => exact eK.comm hvw u
        | step a y hv hw =>
          cases hv; cases hw
          apply LinearMap.ext; intro f
          exact (eK.equiv (.line a.succ)).apply_symm_apply _ }
  let Y' : A'Rep k :=
    { toCRep := Y₀
      struct_rel := fun r ↦ by
        have hcomm := e.toHom.comm_evalPoly (structRelPoly k r)
        rw [Y.struct_rel r, LinearMap.zero_comp] at hcomm
        apply LinearMap.ext; intro f
        exact (e.equiv _).injective (by simpa [CRepIso.toHom] using LinearMap.congr_fun hcomm f) }
  -- The two extra-coordinate relations let us restrict each step to the common block.
  let OpStep : Fin 12 → Tag m₀ → EndOp k L := fun a y ↦
    HomOp.extractLine a.castSucc a.succ (Y'.arrowMap (CArrow.step a y rfl rfl))
  have hEmbedStep : ∀ (a : Fin 12) (y : Tag m₀),
      Y'.arrowMap (CArrow.step a y rfl rfl) = EndOp.embedLine a.castSucc a.succ (OpStep a y) := by
    intro a y
    symm
    apply HomOp.embedLine_extractLine_eq
    · intro v
      have h := Y'.struct_rel (.stepExtraIn a ⟨.p, Or.inl rfl⟩ y)
      dsimp only [structRelPoly, StructRel.src, StructRel.tgt] at h
      rw [CRep.evalPoly_comp, CRep.evalPoly_ofArrow, CRep.evalPoly_ofArrow] at h
      let u : KUnit m₀ .p (.line a.castSucc) := (.extraIn ⟨.p, Or.inl rfl⟩ a.castSucc : ScalarArrowIdx).toKUnit m₀
      have h' : Y'.arrowMap (CArrow.step a y rfl rfl)
          (matrixUnitMap (k := k) u (MatrixSpace.single (k := k) .p (.line a.castSucc) (.common ()) v)) = 0 :=
        LinearMap.congr_fun h _
      exact (congrArg (Y'.arrowMap (CArrow.step a y rfl rfl))
        (matrixUnitMap_single_src (L := L) k u v)).symm.trans h'
    · intro f
      have h := Y'.struct_rel (.stepExtraOut a ⟨.t, Or.inr rfl⟩ y)
      dsimp only [structRelPoly, StructRel.src, StructRel.tgt] at h
      rw [CRep.evalPoly_comp, CRep.evalPoly_ofArrow, CRep.evalPoly_ofArrow] at h
      let u : KUnit m₀ (.line a.succ) .t := (.extraOut a.succ ⟨.t, Or.inr rfl⟩ : ScalarArrowIdx).toKUnit m₀
      have h' : matrixUnitMap (k := k) u
          (Y'.arrowMap (CArrow.step a y rfl rfl) f) (.line a.succ) (.common ()) = 0 :=
        congrFun (congrFun (LinearMap.congr_fun h f) (.line a.succ)) (.common ())
      exact (matrixUnitMap_apply_dst k u (Y'.arrowMap (CArrow.step a y rfl rfl) f)).symm.trans h'
  -- Incoming units at p determine the action of a constant tag.
  have hConstOp : ∀ (a : Fin 12) (κ : Tag m₀) (hκ : isConstTag κ = true),
      OpStep a κ = EndOp.ofPosMat (fun i ↦ constPosMat k i κ) := by
    intro a κ hκ
    funext i j x z
    ext v
    let base : InFamBase := ⟨⟨.p, Or.inl rfl⟩, i, .common ()⟩
    let h := (hIdxEquivPos m₀).symm x
    have hrel := Y'.struct_rel (.constActionEq a base h ⟨κ, hκ⟩)
    dsimp only [structRelPoly, StructRel.src, StructRel.tgt] at hrel
    have hrel' : Y'.toCRep.evalPoly ((PathPoly.ofArrow (CArrow.step a κ rfl rfl)).comp
          (PathPoly.ofArrow (CArrow.kUnit (base.v.level_lt_line a.castSucc)
            (InFamIdx.toKUnit m₀ ⟨base, a.castSucc⟩ h))) -
          ∑ h' : HIdx m₀, constAction k base.label κ h' h •
            PathPoly.ofArrow (CArrow.kUnit (base.v.level_lt_line a.succ)
              (InFamIdx.toKUnit m₀ ⟨base, a.succ⟩ h'))) = 0 := hrel
    rw [CRep.evalPoly_sub, CRep.evalPoly_comp, CRep.evalPoly_ofArrow, CRep.evalPoly_ofArrow,
      CRep.evalPoly_sum, sub_eq_zero] at hrel'
    have hval := congrFun (congrFun (LinearMap.congr_fun hrel'
      (MatrixSpace.single (k := k) .p i (.common ()) v)) j) (.common ((hIdxEquivPos m₀).symm z))
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, Finset.sum_apply, CRep.evalPoly_smul,
      CRep.evalPoly_ofArrow, LinearMap.smul_apply, Pi.smul_apply, Y', Y₀] at hval
    have hIn (b : Fin 13) (h' : HIdx m₀) :
        matrixUnitMap (k := k) (InFamIdx.toKUnit m₀ ⟨base, b⟩ h')
          (MatrixSpace.single (k := k) .p i (.common ()) v) =
        MatrixSpace.single (k := k) (.line b) i (.common h') v :=
      matrixUnitMap_single_src (L := L) k (InFamIdx.toKUnit m₀ ⟨base, b⟩ h') v
    simp_rw [hIn] at hval
    change OpStep a κ i j x z v = _ at hval
    rw [hval]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single ((hIdxEquivPos m₀).symm z)]
      · simp [EndOp.ofPosMat, constAction_apply, h, base]
      · intro h' _ hh'
        have hne : (CoordIdx.common h' : CoordIdx m₀ (.line a.succ) i) ≠
            .common ((hIdxEquivPos m₀).symm z) := fun heq ↦ hh' (CoordIdx.common.inj heq)
        rw [MatrixSpace.single_apply_eq_ite, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne), smul_zero]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · simp only [EndOp.ofPosMat, hij, ↓reduceDIte, LinearMap.zero_apply]
      apply Finset.sum_eq_zero; intro h' _
      rw [MatrixSpace.single_apply_ne_label _ hij, smul_zero]
  have hTagU : ∀ a : Fin 12, OpStep a tagU = 1 := fun a ↦ by
    rw [hConstOp a tagU isConstTag_tagU]
    funext i j x z
    by_cases hij : i = j
    · subst hij
      by_cases hxz : x = z
      · subst hxz; simp [EndOp.ofPosMat, EndOp.one_apply, EndOp.one]
      · simp [EndOp.ofPosMat, EndOp.one_apply, EndOp.one, hxz, Matrix.one_apply_ne (Ne.symm hxz)]
    · simp [EndOp.ofPosMat, EndOp.one_apply, EndOp.one, hij]
  -- Helper: evaluate wordPath on Y' in terms of EndOp product
  have hEvalWord : ∀ (s len : ℕ) (hpos : 0 < len) (hb : s + len ≤ 12) (w : Fin len → Tag m₀),
      Y'.evalPath (StepInterval.wordPathAux s len hb w) =
        EndOp.embedLine ⟨s, by omega⟩ ⟨s + len, by omega⟩
          ((List.ofFn (fun i : Fin len ↦
            OpStep ⟨s + (len - 1 - i.val), by omega⟩ (w ⟨len - 1 - i.val, by omega⟩))).prod) := by
    intro s len hpos
    induction len with
    | zero => omega
    | succ len' ih =>
      intro hb w
      cases len' with
      | zero =>
        simp only [StepInterval.wordPathAux, CRep.evalPath, LinearMap.comp_id, hEmbedStep]
        congr 1; simp
      | succ len'' =>
        conv_lhs => rw [StepInterval.wordPathAux]
        simp only [CRep.evalPath, hEmbedStep]
        rw [ih (by omega) (by omega)]
        change (EndOp.embedLine ⟨s + (len'' + 1), by omega⟩ ⟨s + (len'' + 1 + 1), by omega⟩ _).comp
          (EndOp.embedLine ⟨s, by omega⟩ ⟨s + (len'' + 1), by omega⟩ _) = _
        rw [EndOp.embedLine_comp]
        congr 1
        conv_rhs => rw [List.ofFn_succ, List.prod_cons]
        refine congrArg₂ (· * ·) (by congr 1) ?_
        refine congrArg List.prod (congrArg List.ofFn (funext fun j ↦ ?_))
        congr 1
        · apply Fin.ext; simp
        · congr 1; apply Fin.ext; simp
  -- Sliding past a unit identifies the actions at consecutive steps.
  let Op : Tag m₀ → EndOp k L := OpStep ⟨0, by decide⟩
  have hSlide : ∀ (a : Fin 12) (y : Tag m₀), OpStep a y = Op y := by
    suffices ∀ (n : ℕ) (hn : n < 12) (y : Tag m₀), OpStep ⟨n, hn⟩ y = Op y from
      fun a y ↦ this a.val a.isLt y
    intro n
    induction n with
    | zero => intro _ y; rfl
    | succ n' ih =>
      intro hn y
      by_cases hy : y = tagU
      · subst hy; dsimp only [Op]; rw [hTagU, hTagU]
      · let I : ShortInterval := ⟨⟨⟨n', by omega⟩, 2, by decide, show n' + 2 ≤ 12 by omega⟩, rfl⟩
        have hrel := Y'.struct_rel (.shortLine I (Sum.inl (.slide y)))
        dsimp only [structRelPoly, StructRel.src, StructRel.tgt, evalWordLawPoly, I] at hrel
        have hEq : (shortLawWord (Sum.inl (.slide y))).eval (fun w ↦
            ((List.ofFn (fun i : Fin 2 ↦
              OpStep ⟨n' + (2 - 1 - i.val), by omega⟩ (w ⟨2 - 1 - i.val, by omega⟩))).prod)) = 0 := by
          apply EndOp.embedLine_injective (k := k) (L := L) ⟨n', by omega⟩ ⟨n' + 2, by omega⟩
          have hrel' : Y'.evalPoly ((shortLawWord (Sum.inl (.slide y))).eval
              (fun w ↦ PathPoly.ofPath ((⟨⟨n', by omega⟩, 2, by decide, show n' + 2 ≤ 12 by omega⟩ : StepInterval).wordPath w))) =
              (0 : MatrixSpace m₀ L (.line ⟨n', by omega⟩) →ₗ[k] MatrixSpace m₀ L (.line ⟨n' + 2, by omega⟩)) := hrel
          rw [EndOp.embedLine_zero, ← hrel']
          unfold WordLaw.eval
          rw [Y'.evalPoly_sum, EndOp.embedLine_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          cases hL : shortLawWord (Sum.inl (.slide y)) w with
          | zero => simp [SignedCoeff.act, EndOp.embedLine_zero]
          | pos =>
            simp only [SignedCoeff.act]
            exact (hEvalWord n' 2 (by decide) (by omega) w).symm.trans (CRep.evalPoly_ofPath _ _).symm
          | neg =>
            simp only [SignedCoeff.act, CRep.evalPoly_neg, EndOp.embedLine_neg]
            exact congrArg Neg.neg ((hEvalWord n' 2 (by decide) (by omega) w).symm.trans (CRep.evalPoly_ofPath _ _).symm)
        simp only [shortLawWord, shortLawM2Word] at hEq
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy)] at hEq
        rw [WordLaw.eval_sub (word2_ne_of_left hy)] at hEq
        simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
          word2, padRightWord, Fin.val_zero, Fin.val_succ, Nat.reduceSub, Nat.reduceAdd,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          hTagU, one_mul, mul_one] at hEq
        have hstep_eq : OpStep ⟨n' + 1, hn⟩ y = OpStep ⟨n', by omega⟩ y := sub_eq_zero.mp hEq
        rw [hstep_eq, ih (by omega) y]
  -- Every structural law of length six holds for this common action.
  have hLongLaw : ∀ slot : LongStructSlot b₀ m₀,
      (longStructLawWord slot).eval (evalWordMonoid Op) = 0 := by
    intro slot
    let I : LongInterval := ⟨⟨⟨0, by decide⟩, 6, by decide, by decide⟩, rfl⟩
    have hrel := Y'.struct_rel (.longLineStruct I slot)
    dsimp only [structRelPoly, StructRel.src, StructRel.tgt, evalWordLawPoly, I] at hrel
    apply EndOp.embedLine_injective (k := k) (L := L) ⟨0, by decide⟩ ⟨6, by decide⟩
    have hrel' : Y'.evalPoly ((longStructLawWord slot).eval
        (fun w ↦ PathPoly.ofPath ((⟨⟨0, by decide⟩, 6, by decide, by decide⟩ : StepInterval).wordPath w))) =
        (0 : MatrixSpace m₀ L (.line ⟨0, by decide⟩) →ₗ[k] MatrixSpace m₀ L (.line ⟨6, by decide⟩)) := hrel
    rw [EndOp.embedLine_zero, ← hrel']
    unfold WordLaw.eval
    rw [Y'.evalPoly_sum, EndOp.embedLine_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hprod : evalWordMonoid Op w =
        (List.ofFn (fun i : Fin 6 ↦ OpStep ⟨0 + (6 - 1 - i.val), by omega⟩ (w ⟨6 - 1 - i.val, by omega⟩))).prod := by
      simp only [evalWordMonoid, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
        Fin.val_zero, Fin.val_succ, Nat.reduceSub, Nat.reduceAdd, hSlide]
      rfl
    cases hL : longStructLawWord slot w with
    | zero => simp [SignedCoeff.act, EndOp.embedLine_zero]
    | pos =>
      simp only [SignedCoeff.act, hprod]
      exact (hEvalWord 0 6 (by decide) (by decide) w).symm.trans (CRep.evalPoly_ofPath _ _).symm
    | neg =>
      simp only [SignedCoeff.act, CRep.evalPoly_neg, EndOp.embedLine_neg, hprod]
      exact congrArg Neg.neg ((hEvalWord 0 6 (by decide) (by decide) w).symm.trans (CRep.evalPoly_ofPath _ _).symm)
  have hOpConst : ∀ κ : Tag m₀, isConstTag κ = true →
      Op κ = EndOp.ofPosMat (fun i ↦ constPosMat k i κ) := fun κ hκ ↦ hConstOp ⟨0, by decide⟩ κ hκ
  have hOpU : Op tagU = 1 := hTagU ⟨0, by decide⟩
  have hEvalW6 : ∀ (l : List (Tag m₀)), l.length ≤ 6 →
      evalWordMonoid Op (word6 l) = (l.map Op).prod := fun l hl ↦
    evalWordMonoid_padRight m₀_pos Op hOpU 6 l hl
  have hne_head : ∀ {a b : Tag m₀} {l₁ l₂ : List (Tag m₀)}, a ≠ b → word6 (a :: l₁) ≠ word6 (b :: l₂) := by
    intro a b l₁ l₂ hab heq
    have h := congrFun heq ⟨5, by decide⟩; simp only [word6, padRightWord, List.getD] at h; exact hab h
  -- Read the arrows of the original representation from the common action.
  let kUnitOp : (c : KUnitClass) → (L c.src →ₗ[k] L c.tgt)
    | .scalar s => Op (tagScalar s) s.src s.tgt (posZero m₀_pos) (posZero m₀_pos)
    | .inFam f h => Op (tagRow f) f.base.v.1 (.line f.a) (hIdxEquivPos m₀ h) (posZero m₀_pos)
    | .outFam f h => Op (tagCol f) (.line f.a) f.base.w.1 (posZero m₀_pos) (hIdxEquivPos m₀ h)
  let castMap : ∀ {u₁ u₂ w₁ w₂ : Vertex}, u₁ = u₂ → w₁ = w₂ → (L u₁ →ₗ[k] L w₁) → (L u₂ →ₗ[k] L w₂) :=
    fun hu hw f ↦ hu ▸ hw ▸ f
  let X : CRep k m₀ :=
    { X := L
      arrowMap := fun {u w} α ↦
        match α with
        | .kUnit huw e =>
            castMap (KUnitClass.ofKUnit_src huw e) (KUnitClass.ofKUnit_tgt huw e)
              (kUnitOp (KUnitClass.ofKUnit huw e))
        | .step a t hv hw =>
            hv ▸ hw ▸ Op (tagStep (.singleton a)) (.line a.castSucc) (.line a.succ)
              (posZero m₀_pos) (slotOnlyPosVec a t) }
  -- Simplify X.arrowMap on each arrow family
  have hX_kUnit : ∀ {u w : Vertex} (huw : level u < level w) (e : KUnit m₀ u w) (c : KUnitClass)
      (h : KUnitClass.ofKUnit huw e = c) (hs : c.src = u) (ht : c.tgt = w),
      X.arrowMap (CArrow.kUnit huw e) = castMap hs ht (kUnitOp c) := by
    intro u w huw e c h hs ht
    dsimp only [X]
    have hgen : ∀ (c₁ c₂ : KUnitClass) (h12 : c₁ = c₂)
        (hs₁ : c₁.src = u) (ht₁ : c₁.tgt = w) (hs₂ : c₂.src = u) (ht₂ : c₂.tgt = w),
        castMap hs₁ ht₁ (kUnitOp c₁) = castMap hs₂ ht₂ (kUnitOp c₂) := by
      rintro c₁ _ rfl _ _ _ _; rfl
    exact hgen _ _ h _ _ hs ht
  have hX_scalar : ∀ s : ScalarArrowIdx,
      X.arrowMap (CArrow.kUnit s.level_lt (s.toKUnit m₀)) =
        Op (tagScalar s) s.src s.tgt (posZero m₀_pos) (posZero m₀_pos) := fun s ↦
    hX_kUnit s.level_lt (s.toKUnit m₀) (.scalar s) (KUnitClass.ofKUnit_scalar s) rfl rfl
  have hX_inFam : ∀ (f : InFamIdx) (h : HIdx m₀),
      X.arrowMap (CArrow.kUnit (f.base.v.level_lt_line f.a) (f.toKUnit m₀ h)) =
        Op (tagRow f) f.base.v.1 (.line f.a) (hIdxEquivPos m₀ h) (posZero m₀_pos) := fun f h ↦
    hX_kUnit (f.base.v.level_lt_line f.a) (f.toKUnit m₀ h) (.inFam f h) (KUnitClass.ofKUnit_inFam f h) rfl rfl
  have hX_outFam : ∀ (f : OutFamIdx) (h : HIdx m₀),
      X.arrowMap (CArrow.kUnit (f.base.w.line_lt_level f.a) (f.toKUnit m₀ h)) =
        Op (tagCol f) (.line f.a) f.base.w.1 (posZero m₀_pos) (hIdxEquivPos m₀ h) := fun f h ↦
    hX_kUnit (f.base.w.line_lt_level f.a) (f.toKUnit m₀ h) (.outFam f h) (KUnitClass.ofKUnit_outFam f h) rfl rfl
  have hX_step : ∀ (a : Fin 12) (t : Tag m₀),
      X.arrowMap (CArrow.step a t rfl rfl) =
        Op (tagStep (.singleton a)) (.line a.castSucc) (.line a.succ) (posZero m₀_pos) (slotOnlyPosVec a t) :=
    fun _ _ ↦ rfl
  -- Match the ordinary tags first. The extra tags are then uniquely determined.
  have hMatchScalar : ∀ s : ScalarArrowIdx, Op (tagScalar s) = X.evalCommonOp (opScalar k s) := by
    intro s
    have hsupp := hLongLaw (Sum.inr (.scalarSupport s))
    simp only [longStructLawWord] at hsupp
    rw [WordLaw.eval_sub (hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this)),
      hEvalW6 _ (by simp), hEvalW6 _ (by simp), sub_eq_zero] at hsupp
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      hOpConst (tagLabelProj s.tgt) (by rw [tagLabelProj, isConstTag_namedTagEmb]; rfl),
      hOpConst (tagLabelProj s.src) (by rw [tagLabelProj, isConstTag_namedTagEmb]; rfl),
      constPosMat_tagLabelProj] at hsupp
    have hcomm := endOp_comm_posDX_off k (Op (tagScalar s)) ∅
      (fun p _ r ↦ by
        have hc := hLongLaw (Sum.inl (Sum.inl s, p, .d r))
        simp only [longStructLawWord] at hc
        rw [WordLaw.eval_sub (hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this)),
          hEvalW6 _ (by simp), hEvalW6 _ (by simp), sub_eq_zero] at hc
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          hOpConst (tagPosUnit p (.d r)) (isConstTag_tagPosUnit _ _), constPosMat_tagPosUnit,
          posUnitKindMat] at hc
        exact hc)
      (fun p _ r ↦ by
        have hc := hLongLaw (Sum.inl (Sum.inl s, p, .x r))
        simp only [longStructLawWord] at hc
        rw [WordLaw.eval_sub (hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this)),
          hEvalW6 _ (by simp), hEvalW6 _ (by simp), sub_eq_zero] at hc
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          hOpConst (tagPosUnit p (.x r)) (isConstTag_tagPosUnit _ _), constPosMat_tagPosUnit,
          posUnitKindMat] at hc
        exact hc)
    funext i j x y
    have hsupp' := congrFun (congrFun (congrFun (congrFun hsupp i) j) x) y
    rw [← mul_assoc, EndOp.mul_ofPosMat_right] at hsupp'
    simp_rw [EndOp.ofPosMat_mul_left] at hsupp'
    by_cases hi : i = s.src
    · subst hi
      by_cases hj : j = s.tgt
      · subst hj
        by_cases hxy : x = y
        · subst hxy
          rw [hcomm.2 s.src s.tgt x x (fun _ _ ↦ rfl)]
          simp only [Finset.notMem_empty, ↓reduceIte]
          change Op (tagScalar s) s.src s.tgt (posZero m₀_pos) (posZero m₀_pos) =
            X.evalPoly (opScalar k s s.src s.tgt x x)
          simp [opScalar, hX_scalar]
        · have hex : ∃ p ∉ (∅ : Finset (Fin 26)), y p ≠ x p := by
            by_contra hall; push Not at hall; exact hxy (funext fun p ↦ (hall p (Finset.notMem_empty p)).symm)
          rw [hcomm.1 s.src s.tgt x y hex]
          simp [CRep.evalCommonOp, opScalar, hxy]
      · simp only [Ne.symm hj, ↓reduceIte, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero] at hsupp'
        rw [hsupp']; simp [CRep.evalCommonOp, opScalar, hj]
    · simp only [Ne.symm hi, ↓reduceIte, Matrix.zero_apply, zero_smul, Finset.sum_const_zero] at hsupp'
      rw [hsupp']; simp [CRep.evalCommonOp, opScalar, hi]
  have hMatchRow : ∀ f : InFamIdx, Op (tagRow f) = X.evalCommonOp (opRow k f) := by
    intro f
    have hsupp := hLongLaw (Sum.inr (.rowSupport f))
    simp only [longStructLawWord] at hsupp
    rw [WordLaw.eval_sub (hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this)),
      hEvalW6 _ (by simp), hEvalW6 _ (by simp), sub_eq_zero] at hsupp
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      hOpConst (tagProj .star) (isConstTag_tagProj _), constPosMat_tagProj, ProjTag.support,
      hOpConst (tagLabelProj (.line f.a)) (by rw [tagLabelProj, isConstTag_namedTagEmb]; rfl),
      hOpConst (tagLabelProj f.base.v.1) (by rw [tagLabelProj, isConstTag_namedTagEmb]; rfl),
      constPosMat_tagLabelProj] at hsupp
    funext i j x y
    have hsupp' := congrFun (congrFun (congrFun (congrFun hsupp i) j) x) y
    rw [← mul_assoc, ← mul_assoc, EndOp.mul_ofPosMat_right] at hsupp'
    simp_rw [mul_assoc (EndOp.ofPosMat (L := L) (fun _ ↦ projZeroSet (k := k) m₀_pos Finset.univ)),
      EndOp.ofPosMat_mul_left] at hsupp'
    by_cases hi : i = f.base.v.1
    · subst hi
      by_cases hj : j = .line f.a
      · subst hj
        by_cases hy : y = posZero m₀_pos
        · subst hy
          simp [CRep.evalCommonOp, opRow, hX_inFam]
        · have hP0 : ∀ z : PosVec m₀, projZeroSet (k := k) m₀_pos Finset.univ y z = 0 := fun z ↦ by
            rw [projZeroSet, Matrix.diagonal_apply]
            split_ifs with h1 h2
            · exfalso; apply hy; funext p; exact h2 p (Finset.mem_univ p)
            · rfl
            · rfl
          simp only [hP0, zero_smul, Finset.sum_const_zero, smul_zero] at hsupp'
          rw [hsupp']; simp [CRep.evalCommonOp, opRow, hy]
      · simp only [Ne.symm hj, ↓reduceIte, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero] at hsupp'
        rw [hsupp']; simp [CRep.evalCommonOp, opRow, hj]
    · simp only [Ne.symm hi, ↓reduceIte, Matrix.zero_apply, zero_smul, Finset.sum_const_zero] at hsupp'
      rw [hsupp']; simp [CRep.evalCommonOp, opRow, hi]
  have hMatchCol : ∀ f : OutFamIdx, Op (tagCol f) = X.evalCommonOp (opCol k f) := by
    intro f
    have hsupp := hLongLaw (Sum.inr (.colSupport f))
    simp only [longStructLawWord] at hsupp
    rw [WordLaw.eval_sub (hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this)),
      hEvalW6 _ (by simp), hEvalW6 _ (by simp), sub_eq_zero] at hsupp
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      hOpConst (tagProj .star) (isConstTag_tagProj _), constPosMat_tagProj, ProjTag.support,
      hOpConst (tagLabelProj f.base.w.1) (by rw [tagLabelProj, isConstTag_namedTagEmb]; rfl),
      hOpConst (tagLabelProj (.line f.a)) (by rw [tagLabelProj, isConstTag_namedTagEmb]; rfl),
      constPosMat_tagLabelProj] at hsupp
    funext i j x y
    have hsupp' := congrFun (congrFun (congrFun (congrFun hsupp i) j) x) y
    rw [← mul_assoc, ← mul_assoc, EndOp.mul_ofPosMat_right] at hsupp'
    simp_rw [EndOp.mul_ofPosMat_right, EndOp.ofPosMat_mul_left] at hsupp'
    by_cases hi : i = .line f.a
    · subst hi
      by_cases hj : j = f.base.w.1
      · subst hj
        by_cases hx : x = posZero m₀_pos
        · subst hx
          simp [CRep.evalCommonOp, opCol, hX_outFam]
        · have hP0 : ∀ z : PosVec m₀, projZeroSet (k := k) m₀_pos Finset.univ z x = 0 := fun z ↦ by
            rw [projZeroSet, Matrix.diagonal_apply]
            split_ifs with h1 h2
            · exfalso; apply hx; rw [← h1]; funext p; exact h2 p (Finset.mem_univ p)
            · rfl
            · rfl
          simp only [hP0, zero_smul, Finset.sum_const_zero] at hsupp'
          rw [hsupp']; simp [CRep.evalCommonOp, opCol, hx]
      · simp only [Ne.symm hj, ↓reduceIte, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero] at hsupp'
        rw [hsupp']; simp [CRep.evalCommonOp, opCol, hj]
    · simp only [Ne.symm hi, ↓reduceIte, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero] at hsupp'
      rw [hsupp']; simp [CRep.evalCommonOp, opCol, hi]
  have hMatchStepSing : ∀ a : Fin 12,
      Op (tagStep (.singleton a)) = X.evalCommonOp (opStep k (.singleton a)) := by
    intro a
    have hsupp := hLongLaw (Sum.inr (.stepSingSupport a))
    simp only [longStructLawWord] at hsupp
    rw [WordLaw.eval_sub (hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this)),
      hEvalW6 _ (by simp), hEvalW6 _ (by simp), sub_eq_zero] at hsupp
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      hOpConst (tagProj (.slot a)) (isConstTag_tagProj _), constPosMat_tagProj, ProjTag.support,
      hOpConst (tagLabelProj (.line a.succ)) (by rw [tagLabelProj, isConstTag_namedTagEmb]; rfl),
      hOpConst (tagLabelProj (.line a.castSucc)) (by rw [tagLabelProj, isConstTag_namedTagEmb]; rfl),
      constPosMat_tagLabelProj] at hsupp
    have hcomm := endOp_comm_posDX_off k (Op (tagStep (.singleton a))) (StepInterval.singleton a).activePos
      (fun p hp r ↦ by
        have hc := hLongLaw (Sum.inl (Sum.inr (.singleton a), p, .d r))
        simp only [longStructLawWord] at hc
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
          WordLaw.eval_sub (hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this)),
          hEvalW6 _ (by simp), hEvalW6 _ (by simp), sub_eq_zero] at hc
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          hOpConst (tagPosUnit p (.d r)) (isConstTag_tagPosUnit _ _), constPosMat_tagPosUnit,
          posUnitKindMat] at hc
        exact hc)
      (fun p hp r ↦ by
        have hc := hLongLaw (Sum.inl (Sum.inr (.singleton a), p, .x r))
        simp only [longStructLawWord] at hc
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
          WordLaw.eval_sub (hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this)),
          hEvalW6 _ (by simp), hEvalW6 _ (by simp), sub_eq_zero] at hc
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          hOpConst (tagPosUnit p (.x r)) (isConstTag_tagPosUnit _ _), constPosMat_tagPosUnit,
          posUnitKindMat] at hc
        exact hc)
    have hsrc : (StepInterval.singleton a).src = .line a.castSucc := rfl
    have htgt : (StepInterval.singleton a).tgt = .line a.succ := by
      simp [StepInterval.singleton, StepInterval.tgt]; exact Fin.ext (by simp)
    funext i j x y
    have hsupp' := congrFun (congrFun (congrFun (congrFun hsupp i) j) x) y
    rw [← mul_assoc, ← mul_assoc, EndOp.mul_ofPosMat_right] at hsupp'
    simp_rw [EndOp.mul_ofPosMat_right, EndOp.ofPosMat_mul_left] at hsupp'
    by_cases hi : i = .line a.castSucc
    · subst hi
      by_cases hj : j = .line a.succ
      · subst hj
        by_cases hx0 : ∀ p ∈ (StepInterval.singleton a).activePos, x p = ⟨0, m₀_pos⟩
        · by_cases hoff : ∀ p ∉ (StepInterval.singleton a).activePos, y p = x p
          · rw [hcomm.2 (.line a.castSucc) (.line a.succ) x y hoff]
            have hact : (StepInterval.singleton a).activePos = {slotPos1 a, slotPos2 a} := by
              ext p
              rw [StepInterval.activePos, Finset.mem_filter]
              simp only [Finset.mem_univ, true_and, StepInterval.singleton, Finset.mem_insert,
                Finset.mem_singleton, slotPos1, slotPos2, Fin.ext_iff]
              omega
            have hx_eq : (fun p ↦ if p ∈ (StepInterval.singleton a).activePos then x p else ⟨0, m₀_pos⟩) =
                posZero m₀_pos := by
              funext p; by_cases hp : p ∈ (StepInterval.singleton a).activePos
              · simp [hp, hx0 p hp, posZero]
              · simp [hp, posZero]
            have hy_eq : (fun p ↦ if p ∈ (StepInterval.singleton a).activePos then y p else ⟨0, m₀_pos⟩) =
                slotOnlyPosVec a (y (slotPos1 a), y (slotPos2 a)) := by
              funext p
              have hne12 : slotPos1 a ≠ slotPos2 a := by simp [slotPos1, slotPos2, Fin.ext_iff]
              by_cases hp1 : p = slotPos1 a
              · subst hp1; simp [hact, slotOnlyPosVec, Function.update_of_ne hne12]
              · by_cases hp2 : p = slotPos2 a
                · subst hp2; simp [hact, slotOnlyPosVec]
                · have hp : p ∉ (StepInterval.singleton a).activePos := by rw [hact]; simp [hp1, hp2]
                  simp [hp, slotOnlyPosVec, Function.update_of_ne hp1, Function.update_of_ne hp2, posZero]
            rw [hx_eq, hy_eq, ← hX_step a (y (slotPos1 a), y (slotPos2 a))]
            change X.arrowMap (CArrow.step a (y (slotPos1 a), y (slotPos2 a)) rfl rfl) =
              X.evalPoly (opStep k (.singleton a) (.line a.castSucc) (.line a.succ) x y)
            rw [opStep_singleton_apply k a x y hx0 hoff, CRep.evalPoly_ofArrow]
          · have hex : ∃ p ∉ (StepInterval.singleton a).activePos, y p ≠ x p := by
              by_contra hall; push Not at hall; exact hoff hall
            rw [hcomm.1 (.line a.castSucc) (.line a.succ) x y hex]
            have h0 : opStep k (.singleton a) (.line a.castSucc) (.line a.succ) x y = 0 := by
              unfold opStep; simp [hsrc, htgt, hoff]
            simp [CRep.evalCommonOp, h0]
        · have hP0 : ∀ z : PosVec m₀, projZeroSet (k := k) m₀_pos {slotPos1 a, slotPos2 a} z x = 0 := fun z ↦ by
            rw [projZeroSet, Matrix.diagonal_apply]
            split_ifs with h1 h2
            · exfalso; apply hx0; intro p hp
              rw [StepInterval.activePos, Finset.mem_filter] at hp
              have hmem : p ∈ ({slotPos1 a, slotPos2 a} : Finset (Fin 26)) := by
                simp only [Finset.mem_insert, Finset.mem_singleton, slotPos1, slotPos2, Fin.ext_iff]
                have hp' := hp.2
                dsimp [StepInterval.singleton] at hp' ⊢
                omega
              rw [← h1]; exact h2 p hmem
            · rfl
            · rfl
          simp only [hP0, zero_smul, Finset.sum_const_zero] at hsupp'
          rw [hsupp']
          have h0 : opStep k (.singleton a) (.line a.castSucc) (.line a.succ) x y = 0 := by
            unfold opStep; simp [hsrc, htgt, hx0]
          simp [CRep.evalCommonOp, h0]
      · simp only [Ne.symm hj, ↓reduceIte, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero] at hsupp'
        rw [hsupp']
        have h0 : opStep k (.singleton a) (.line a.castSucc) j x y = 0 := by
          unfold opStep; simp [htgt, hj]
        simp [CRep.evalCommonOp, h0]
    · simp only [Ne.symm hi, ↓reduceIte, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero] at hsupp'
      rw [hsupp']
      have h0 : opStep k (.singleton a) i j x y = 0 := by
        unfold opStep; simp [hsrc, hi]
      simp [CRep.evalCommonOp, h0]
  have hMatchStep : ∀ J : StepInterval, Op (tagStep J) = X.evalCommonOp (opStep k J) := by
    suffices ∀ (n : ℕ) (J : StepInterval), J.len = n → Op (tagStep J) = X.evalCommonOp (opStep k J) from
      fun J ↦ this J.len J rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro J hlen
      by_cases h1 : J.len = 1
      · have hJ : J = StepInterval.singleton J.start := by
          rcases J with ⟨st, l, hp, hb⟩; dsimp only at h1; subst h1; rfl
        rw [hJ]; exact hMatchStepSing J.start
      · have hge2 : 2 ≤ J.len := by have := J.hpos; omega
        let JM : MultiInterval := ⟨J, hge2⟩
        let c : Fin (JM.1.len - 1) := ⟨0, by omega⟩
        have hsp := hLongLaw (Sum.inr (.stepSplit JM c))
        simp only [longStructLawWord] at hsp
        have hne : tagStep JM.1 ≠ tagStep (splitLater JM c) := fun h ↦ by
          have h1' := Sum.inl.inj (namedTagEmb.injective h)
          simp only [NamedTagConst0.stepVar.injEq] at h1'
          have hl := congrArg StepInterval.len h1'
          simp only [splitLater, c] at hl; omega
        rw [WordLaw.eval_sub (hne_head hne), hEvalW6 _ (by simp), hEvalW6 _ (by simp), sub_eq_zero] at hsp
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hsp
        rw [hsp, ih (splitLater JM c).len (by simp [splitLater, c, JM, hlen]; omega) _ rfl,
          ih (splitEarlier JM c).len (by simp [splitEarlier, c, JM]; omega) _ rfl,
          ← map_mul, opStep_split]
  have hMatchConst : ∀ y : Tag m₀, isConstTag y = true →
      Op y = X.evalCommonOp (substTagOp k y) := by
    intro y hy
    rw [hOpConst y hy, substTagOp_of_isConst k hy]
    funext i j x z
    by_cases hij : i = j
    · subst hij; simp [EndOp.ofPosMat, CommonOp.ofPosMat, CRep.evalCommonOp, X.evalPoly_smul]
    · simp [EndOp.ofPosMat, CommonOp.ofPosMat, CRep.evalCommonOp, hij]
  have hMatchAll : ∀ y : Tag m₀, Op y = X.evalCommonOp (substTagOp k y) := by
    apply eq_of_extraDefWord X.evalCommonOp (substTagOp k) Op (substTagOp_satisfies_extraDef k)
      (fun e ↦ hLongLaw (.inr (.extraDefLaw e))) (substTagOp_tagU k) hOpU
    intro y hnExtra
    by_cases hcy : isConstTag y = true
    · exact hMatchConst y hcy
    · cases hd : decodeTag y with
      | none =>
        exfalso; apply hcy; unfold isConstTag; rw [hd]
      | some t =>
        have hy : y = namedTagEmb t := (decodeTag_eq_some_iff.mp hd).symm
        subst hy
        rcases t with c | t'
        · cases c with
          | scalarVar s => rw [substTagOp_namedTagEmb]; exact hMatchScalar s
          | rowVar f => rw [substTagOp_namedTagEmb]; exact hMatchRow f
          | colVar f => rw [substTagOp_namedTagEmb]; exact hMatchCol f
          | stepVar J => rw [substTagOp_namedTagEmb]; exact hMatchStep J
          | extraDef e => exact (hnExtra e rfl).elim
          | _ => exfalso; apply hcy; rw [isConstTag_namedTagEmb]; rfl
        · exfalso; apply hcy; rw [isConstTag_namedTagEmb]; rfl
  -- The same coordinate maps intertwine every substituted arrow.
  refine ⟨fun {_ _} α ↦ X.arrowMap α, ?_⟩
  intro v w α
  have h : (F'_obj k X).arrowMap α = Y'.arrowMap α := by
    cases α with
    | kUnit hvw u => exact F'_kUnit k X hvw u
    | step a y hv hw =>
      cases hv; cases hw
      change X.evalMat (embedLineOp k a.castSucc a.succ (substTagOp k y)) = _
      rw [X.evalMat_embedLineOp, ← hMatchAll y, ← hSlide a y, ← hEmbedStep a y]
  change (eK.equiv w).toLinearMap.comp ((F'_obj k X).arrowMap α) = _
  rw [h]
  exact e.comm α

/-- Objectwise form of recognition in prescribed coordinates. -/
theorem exists_CRep_of_A'Rep_matrixDiag {L : Vertex → Type u}
    [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
    (Y : A'Rep k) (eK : KRepIso (matrixDiag k m₀ L) Y.toKRep) :
    ∃ (X : CRep k m₀), X.X = L ∧ Nonempty (A'RepIso (F'_obj k X) Y) := by
  obtain ⟨A, h⟩ := lift_matrixDiag k Y eK
  exact ⟨⟨L, fun {_ _} α ↦ A α⟩, rfl, ⟨⟨eK.equiv, h⟩⟩⟩

/-- **Arbitrary-dimension `K`-recognition theorem for `F'`:**
an `A'Rep k` lies in the essential image of `F'` iff its restriction to `K` satisfies
`RecognitionCond` (from `QuiverAndK.lean`). -/
theorem F'_recognition_iff (Y : A'Rep k) :
    (∃ X : CRep k m₀, Nonempty (A'RepIso (F'_obj k X) Y)) ↔ RecognitionCond Y.toKRep := by
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    have hK : KRepIso (matrixDiag k m₀ X.X) Y.toKRep := by
      have h := e.toKRepIso
      rw [F'_obj_toKRep] at h
      exact h
    exact recognitionCond_of_iso hK (matrixDiag_recognitionCond X.X)
  · intro hY
    obtain ⟨L, _, _, ⟨eK⟩⟩ := iso_matrixDiag_of_recognitionCond Y.toKRep hY
    obtain ⟨X, _, ⟨eFX⟩⟩ := exists_CRep_of_A'Rep_matrixDiag k Y eK
    exact ⟨X, ⟨eFX⟩⟩

end Recognition
end GorensteinSymmetry.Part1
