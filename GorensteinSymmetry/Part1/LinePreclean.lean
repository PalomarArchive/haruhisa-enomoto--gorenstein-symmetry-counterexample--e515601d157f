module

public import GorensteinSymmetry.Part1.StepActionVariations

/-! # Normalization of line relation assignments -/

@[expose] public section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

private theorem extraOut_transport (b c : Fin 13) (h : b = c)
    (w : OutOutsideVertex) :
    Eq.rec (motive := fun u _ ↦ KUnit m₀ u w.1)
      ((ScalarArrowIdx.extraOut b w).toKUnit m₀) (congrArg Vertex.line h) =
      (ScalarArrowIdx.extraOut c w).toKUnit m₀ := by
  subst c
  rfl

/-- When the step action values vanish, every line relation
has zero extra input column and zero extra output row, hence is embedded from `HomOp`. -/
lemma line_no_extra_of_step_clean {X Y : ARep k}
    {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}
    (hΦ : RespectsPart1Identities k Φ)
    (hIn : ∀ a v y, Φ (Sum.inl (.stepExtraIn a v y)) = 0)
    (hOut : ∀ a w y, Φ (Sum.inl (.stepExtraOut a w y)) = 0)
    (r : LineRelIdx) :
    ∃ M : HomOp k X.X Y.X,
      Φ r.toARel = r.toARel_src.symm ▸ r.toARel_tgt.symm ▸
        HomOp.embedLine r.interval.start.castSucc
          ⟨r.interval.start.val + r.interval.len, Nat.lt_succ_of_le r.interval.hbound⟩ M := by
  let vp : InOutsideVertex := ⟨.p, Or.inl rfl⟩
  let wt : OutOutsideVertex := ⟨.t, Or.inr rfl⟩
  have hcore : ∀ (r : LineRelIdx)
      (T : MatrixSpace m₀ X.X (.line r.interval.start.castSucc) →ₗ[k]
        MatrixSpace m₀ Y.X (.line ⟨r.interval.start.val + r.interval.len, Nat.lt_succ_of_le r.interval.hbound⟩)),
      (∀ (h_src : r.toARel.src = r.interval.src) (h_tgt : r.toARel.tgt = r.interval.tgt),
        Φ r.toARel = h_src.symm ▸ h_tgt.symm ▸ T) →
      ∃ M : HomOp k X.X Y.X, T = HomOp.embedLine r.interval.start.castSucc
        ⟨r.interval.start.val + r.interval.len, Nat.lt_succ_of_le r.interval.hbound⟩ M := by
    intro r T hT
    have hT_in : ∀ v : X.X (.line r.interval.start.castSucc),
        T (MatrixSpace.single (k := k) (.line r.interval.start.castSucc) (.line r.interval.start.castSucc)
          (.extra rfl (by intro h; cases h)) v) = 0 := by
      intro v
      have h0 : RelExpr.evalAssign k Φ (lineOnExtraInExpr k r vp) = 0 :=
        hΦ (.lineOnExtraIn r vp)
      unfold lineOnExtraInExpr at h0
      simp only [map_sub, map_sum, map_smul, RelExpr.evalAssign_single, hIn,
        LinearMap.comp_zero, smul_zero, Finset.sum_const_zero, sub_zero,
        CRep.evalPath, CPath.single, LinearMap.comp_id] at h0
      have hcast : ∀ {u₁ u₂ w₁ w₂ : Vertex} (hu : u₁ = u₂) (hw : w₁ = w₂)
          (hlt : level vp.1 < level u₁) (hlt2 : level vp.1 < level u₂)
          (e : KUnit m₀ vp.1 u₂) (S : (F_obj k X).toCRep.X u₂ →ₗ[k] (F_obj k Y).toCRep.X w₂),
          ((F_obj k Y).toCRep.evalPath (hw ▸ CPath.nil)).comp
            ((hu.symm ▸ hw.symm ▸ S).comp ((F_obj k X).toCRep.arrowMap (.kUnit hlt (hu.symm ▸ e)))) =
          S.comp ((F_obj k X).toCRep.arrowMap (.kUnit hlt2 e)) := by
        rintro _ _ _ _ rfl rfl _ _ _ _; simp [CRep.evalPath]
      have h0' : T.comp (matrixUnitMap (k := k) (L := X.X)
          ((ScalarArrowIdx.extraIn vp r.interval.start.castSucc).toKUnit m₀)) = 0 := by
        have h1 := hcast r.toARel_src r.toARel_tgt
          (by rw [r.toARel_src]; exact (ScalarArrowIdx.extraIn vp r.interval.start.castSucc).level_lt)
          (ScalarArrowIdx.extraIn vp r.interval.start.castSucc).level_lt
          ((ScalarArrowIdx.extraIn vp r.interval.start.castSucc).toKUnit m₀) T
        rw [hT r.toARel_src r.toARel_tgt] at h0
        let e : KUnit m₀ .p r.interval.src :=
          (ScalarArrowIdx.extraIn vp r.interval.start.castSucc).toKUnit m₀
        have hmap := F_obj_arrowMap_kUnit k X
          (show Vertex.p.level < r.interval.src.level from
            (ScalarArrowIdx.extraIn vp r.interval.start.castSucc).level_lt) e
        exact (congrArg (fun A ↦ T.comp A) hmap).symm.trans (h1.symm.trans h0)
      have hev := LinearMap.congr_fun h0'
        (MatrixSpace.single (k := k) .p (.line r.interval.start.castSucc) (.common ()) v)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hev
      have hm : matrixUnitMap (k := k) (L := X.X)
          ((ScalarArrowIdx.extraIn vp r.interval.start.castSucc).toKUnit m₀)
          (MatrixSpace.single (k := k) .p (.line r.interval.start.castSucc) (.common ()) v) =
          MatrixSpace.single (k := k) (.line r.interval.start.castSucc) (.line r.interval.start.castSucc)
            (.extra rfl (by intro h; cases h)) v := by
        let e : KUnit m₀ .p r.interval.src := (ScalarArrowIdx.extraIn vp r.interval.start.castSucc).toKUnit m₀
        exact matrixUnitMap_single_src (L := X.X) k e v
      exact (congrArg (fun z ↦ T z) hm).symm.trans hev
    have hT_out : ∀ f : MatrixSpace m₀ X.X (.line r.interval.start.castSucc),
        T f (.line ⟨r.interval.start.val + r.interval.len, Nat.lt_succ_of_le r.interval.hbound⟩)
          (.extra rfl (by intro h; cases h)) = 0 := by
      intro f
      have h0 : RelExpr.evalAssign k Φ (lineOnExtraOutExpr k r wt) = 0 :=
        hΦ (.lineOnExtraOut r wt)
      unfold lineOnExtraOutExpr at h0
      simp only [map_sub, map_sum, map_smul, RelExpr.evalAssign_single, hOut,
        LinearMap.zero_comp, LinearMap.comp_zero, smul_zero, Finset.sum_const_zero, sub_zero,
        CRep.evalPath, CPath.single, LinearMap.comp_id] at h0
      let aLast : Fin 12 := ⟨r.interval.start.val + r.interval.len - 1,
        by have := r.interval.hpos; have := r.interval.hbound; omega⟩
      have haLast_succ : Vertex.line aLast.succ = r.interval.tgt :=
        congrArg Vertex.line (Fin.ext (by show r.interval.start.val + r.interval.len - 1 + 1 = r.interval.start.val + r.interval.len; have := r.interval.hpos; omega))
      let eOut0 : KUnit m₀ (.line aLast.succ) wt.1 := (ScalarArrowIdx.extraOut aLast.succ wt).toKUnit m₀
      let eOut : KUnit m₀ r.interval.tgt wt.1 := haLast_succ ▸ eOut0
      have hcast : ∀ {u₁ u₂ w₁ w₂ : Vertex} (hu : u₁ = u₂) (hw : w₁ = w₂)
          (hlt : level w₁ < level wt.1) (hlt2 : level w₂ < level wt.1)
          (e : KUnit m₀ w₂ wt.1) (S : (F_obj k X).toCRep.X u₂ →ₗ[k] (F_obj k Y).toCRep.X w₂),
          ((F_obj k Y).toCRep.arrowMap (.kUnit hlt (hw.symm ▸ e))).comp
            ((hu.symm ▸ hw.symm ▸ S).comp ((F_obj k X).toCRep.evalPath (hu ▸ CPath.nil))) =
          ((F_obj k Y).toCRep.arrowMap (.kUnit hlt2 e)).comp S := by
        rintro _ _ _ _ rfl rfl _ _ _ _; simp [CRep.evalPath]
      have h0' : (matrixUnitMap (k := k) (L := Y.X) eOut).comp T = 0 := by
        have h1 := hcast r.toARel_src r.toARel_tgt
          (by rw [r.toARel_tgt, ← haLast_succ]; exact (ScalarArrowIdx.extraOut aLast.succ wt).level_lt)
          (by rw [← haLast_succ]; exact (ScalarArrowIdx.extraOut aLast.succ wt).level_lt) eOut T
        rw [hT r.toARel_src r.toARel_tgt] at h0
        have hl : r.interval.tgt.level < wt.1.level := by
          rw [← haLast_succ]
          exact (ScalarArrowIdx.extraOut aLast.succ wt).level_lt
        have hmap := F_obj_arrowMap_kUnit k Y hl eOut
        exact (congrArg (fun A ↦ A.comp T) hmap).symm.trans (h1.symm.trans h0)
      let b : Fin 13 := ⟨r.interval.start.val + r.interval.len, Nat.lt_succ_of_le r.interval.hbound⟩
      have heOut : eOut = ((ScalarArrowIdx.extraOut b wt).toKUnit m₀ : KUnit m₀ (.line b) wt.1) :=
        extraOut_transport aLast.succ b (Vertex.line.inj haLast_succ) wt
      have hf : matrixUnitMap (k := k) (L := Y.X) eOut (T f) = 0 :=
        LinearMap.congr_fun h0' f
      let e : KUnit m₀ (.line b) wt.1 := (ScalarArrowIdx.extraOut b wt).toKUnit m₀
      exact (matrixUnitMap_apply_dst (L := Y.X) k e (T f)).symm.trans
        (congrArg (fun g : MatrixSpace m₀ Y.X wt.1 ↦ g e.label e.dstCoord)
          ((congrArg (fun E : KUnit m₀ (.line b) wt.1 ↦ matrixUnitMap (k := k) E (T f))
            heOut).symm.trans hf))
    exact ⟨HomOp.extractLine _ _ T, (HomOp.embedLine_extractLine_eq _ _ T hT_in hT_out).symm⟩
  cases r with
  | short I s =>
    obtain ⟨M, hM⟩ := hcore (.short I s) (Φ (Sum.inl (.shortLine I s))) (fun _ _ ↦ rfl)
    exact ⟨M, hM⟩
  | longStruct I s =>
    obtain ⟨M, hM⟩ := hcore (.longStruct I s) (Φ (Sum.inl (.longLineStruct I s))) (fun _ _ ↦ rfl)
    exact ⟨M, hM⟩
  | longTest I s =>
    obtain ⟨M, hM⟩ := hcore (.longTest I s) (Φ (Sum.inr (.longLineTest I s))) (fun _ _ ↦ rfl)
    exact ⟨M, hM⟩

/-- Every short constant law vanishes after the step action cleanup. -/
lemma shortConst_zero_of_step_clean {X Y : ARep k}
    {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}
    (hΦ : RespectsPart1Identities k Φ)
    (hIn : ∀ a v y, Φ (Sum.inl (.stepExtraIn a v y)) = 0)
    (hConst : ∀ a base h κ, Φ (Sum.inl (.constActionEq a base h κ)) = 0)
    (I : ShortInterval) (s : ShortLawSlot b₀ m₀) (hs : isShortConstLaw s = true) :
    Φ (Sum.inl (.shortLine I s)) = 0 := by
  let vp : InOutsideVertex := ⟨.p, Or.inl rfl⟩
  let T : MatrixSpace m₀ X.X (.line I.1.start.castSucc) →ₗ[k]
      MatrixSpace m₀ Y.X (.line ⟨I.1.start.val + I.1.len, Nat.lt_succ_of_le I.1.hbound⟩) :=
    Φ (Sum.inl (.shortLine I s))
  change T = 0
  apply MatrixSpace.column_ext k
  intro i α x
  rw [LinearMap.zero_apply]
  cases α with
  | extra h1 h2 =>
    cases h1
    have h0 : RelExpr.evalAssign k Φ (lineOnExtraInExpr k (.short I s) vp) = 0 :=
      hΦ (.lineOnExtraIn (.short I s) vp)
    unfold lineOnExtraInExpr at h0
    simp only [map_sub, map_sum, map_smul, RelExpr.evalAssign_single, hIn,
      LinearMap.comp_zero, smul_zero, Finset.sum_const_zero, sub_zero,
      CRep.evalPath, CPath.single, LinearMap.id_comp, LinearMap.comp_id] at h0
    let e : KUnit m₀ .p I.1.src := (ScalarArrowIdx.extraIn vp I.1.start.castSucc).toKUnit m₀
    have hl : Vertex.p.level < I.1.src.level := (ScalarArrowIdx.extraIn vp I.1.start.castSucc).level_lt
    have hmap := F_obj_arrowMap_kUnit k X hl e
    have h0' : T.comp (matrixUnitMap (k := k) (L := X.X) e) = 0 :=
      (congrArg (fun A ↦ T.comp A) hmap).symm.trans h0
    have hev := LinearMap.congr_fun h0' (MatrixSpace.single (k := k) .p e.label e.srcCoord x)
    exact (congrArg (fun z ↦ T z) (matrixUnitMap_single_src (L := X.X) k e x)).symm.trans hev
  | common h =>
    have h0 : RelExpr.evalAssign k Φ (shortConstOnInCommonExpr k I ⟨s, hs⟩ ⟨vp, i, .common ()⟩ h) = 0 :=
      hΦ (.shortConstOnInCommon I ⟨s, hs⟩ ⟨vp, i, .common ()⟩ h)
    unfold shortConstOnInCommonExpr at h0
    rw [map_sub, map_sum] at h0
    have h0' : T.comp (matrixUnitMap (k := k) (L := X.X)
        (InFamIdx.toKUnit m₀ ⟨⟨vp, i, .common ()⟩, I.1.start.castSucc⟩ h)) = 0 := by
      have he := sub_eq_zero.mp h0
      simp only [RelExpr.evalAssign_single, CRep.evalPath, CPath.single,
        LinearMap.id_comp, LinearMap.comp_id] at he
      let e : KUnit m₀ .p I.1.src :=
        InFamIdx.toKUnit m₀ ⟨⟨vp, i, .common ()⟩, I.1.start.castSucc⟩ h
      have hl : Vertex.p.level < I.1.src.level := vp.level_lt_line I.1.start.castSucc
      have hmap := F_obj_arrowMap_kUnit k X hl e
      refine (congrArg (fun A ↦ T.comp A) hmap).symm.trans
        (he.trans (Finset.sum_eq_zero fun w _ ↦ ?_))
      by_cases hw : shortLawWord s w = .zero
      · simp [hw]
      · simp [hw, map_smul, map_add, map_sum, RelExpr.evalAssign_single, hConst]
        right
        have hz := hConst I.1.start ⟨vp, i, .common ()⟩ h
          ⟨w 0, shortLawWord_const_tags hs hw 0⟩
        rw [hz]
        simp
    let e : KUnit m₀ .p I.1.src :=
      InFamIdx.toKUnit m₀ ⟨⟨vp, i, .common ()⟩, I.1.start.castSucc⟩ h
    have hev := LinearMap.congr_fun h0'
      (MatrixSpace.single (k := k) .p e.label e.srcCoord x)
    have hm := matrixUnitMap_single_src (L := X.X) k e x
    exact (congrArg (fun z ↦ T z) hm).symm.trans hev

/-- Vary the common blocks of the variable step arrows. -/
noncomputable def mkVarLineStep {X Y : ARep k}
    (Δ : Fin 12 → Tag m₀ → HomOp k X.X Y.X) :
    CVariation k (F_obj k X).toCRep (F_obj k Y).toCRep :=
  mkStepVar k (fun a y ↦
    if isConstTag y = true then 0 else HomOp.embedLine a.castSucc a.succ (Δ a y))

lemma varToRelAssign_mkVarLineStep_kComp {X Y : ARep k}
    (Δ : Fin 12 → Tag m₀ → HomOp k X.X Y.X) (u v w huv hvw e₂ e₁) :
    varToRelAssign k (mkVarLineStep k Δ) (Sum.inl (.kComp u v w huv hvw e₂ e₁)) = 0 :=
  varToRelAssign_mkStepVar_kComp k _ u v w huv hvw e₂ e₁

lemma varToRelAssign_mkVarLineStep_stepExtraIn {X Y : ARep k}
    (Δ : Fin 12 → Tag m₀ → HomOp k X.X Y.X) (a : Fin 12) (v : InOutsideVertex) (y : Tag m₀) :
    varToRelAssign k (mkVarLineStep k Δ) (Sum.inl (.stepExtraIn a v y)) = 0 := by
  unfold mkVarLineStep
  rw [varToRelAssign_mkStepVar_stepExtraIn]
  change (if isConstTag y = true then 0 else HomOp.embedLine a.castSucc a.succ (Δ a y)).comp
      (matrixUnitMap (k := k) (L := X.X) ((ScalarArrowIdx.extraIn v a.castSucc).toKUnit m₀)) = 0
  apply LinearMap.ext; intro f
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  split_ifs with hy
  · simp
  · let e := (ScalarArrowIdx.extraIn v a.castSucc).toKUnit m₀
    exact HomOp.embedLine_extra _ _ (Δ a y) (f e.label e.srcCoord)

lemma varToRelAssign_mkVarLineStep_stepExtraOut {X Y : ARep k}
    (Δ : Fin 12 → Tag m₀ → HomOp k X.X Y.X) (a : Fin 12) (w : OutOutsideVertex) (y : Tag m₀) :
    varToRelAssign k (mkVarLineStep k Δ) (Sum.inl (.stepExtraOut a w y)) = 0 := by
  unfold mkVarLineStep
  rw [varToRelAssign_mkStepVar_stepExtraOut]
  change (matrixUnitMap (k := k) (L := Y.X) ((ScalarArrowIdx.extraOut a.succ w).toKUnit m₀)).comp
      (if isConstTag y = true then 0 else HomOp.embedLine a.castSucc a.succ (Δ a y)) = 0
  apply LinearMap.ext; intro f
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  split_ifs with hy
  · simp
  · let e : KUnit m₀ (.line a.succ) w.1 := (ScalarArrowIdx.extraOut a.succ w).toKUnit m₀
    have hzero : HomOp.embedLine a.castSucc a.succ (Δ a y) f e.label e.srcCoord = 0 := rfl
    exact (matrixUnitMap_apply_eq_single (L := Y.X) k e _).trans
      ((congrArg (fun x ↦ MatrixSpace.single (k := k) w.1 e.label e.dstCoord x) hzero).trans
        (LinearMap.map_zero _))

lemma varToRelAssign_mkVarLineStep_constActionEq {X Y : ARep k}
    (Δ : Fin 12 → Tag m₀ → HomOp k X.X Y.X)
    (a : Fin 12) (base : InFamBase) (h : HIdx m₀) (κ : { y : Tag m₀ // isConstTag y = true }) :
    varToRelAssign k (mkVarLineStep k Δ) (Sum.inl (.constActionEq a base h κ)) = 0 := by
  unfold mkVarLineStep
  rw [varToRelAssign_mkStepVar_constActionEq, ite_eq_left_iff.mpr (fun hn ↦ absurd κ.2 hn),
    LinearMap.zero_comp]; rfl

lemma mkVarLineStep_step {X Y : ARep k}
    (Δ : Fin 12 → Tag m₀ → HomOp k X.X Y.X) (a : Fin 12) (y : Tag m₀) :
    mkVarLineStep k Δ (.step a y rfl rfl) =
      HomOp.embedLine a.castSucc a.succ
        (if isConstTag y = true then 0 else Δ a y) := by
  change (if isConstTag y = true then 0 else HomOp.embedLine a.castSucc a.succ (Δ a y)) = _
  split_ifs
  · exact (HomOp.embedLine_zero _ _).symm
  · rfl

/-- The common-block arrow variations are additive in the changes assigned
to the step letters. -/
theorem mkVarLineStep_add {X Y : ARep k} (Δ₁ Δ₂ : Fin 12 → Tag m₀ → HomOp k X.X Y.X) :
    @Eq (CVariation k (F_obj k X).toCRep (F_obj k Y).toCRep)
      (mkVarLineStep k (Δ₁ + Δ₂)) (mkVarLineStep k Δ₁ + mkVarLineStep k Δ₂) := by
  funext v w a
  cases a with
  | kUnit _ _ => exact (add_zero _).symm
  | step j y hv hw =>
    subst v w
    simp only [Pi.add_apply, mkVarLineStep_step]
    split_ifs
    · have hzero := HomOp.embedLine_zero (k := k) (L := X.X) (L' := Y.X) j.castSucc j.succ
      change HomOp.embedLine j.castSucc j.succ (0 : HomOp k X.X Y.X) =
        HomOp.embedLine j.castSucc j.succ (0 : HomOp k X.X Y.X) + HomOp.embedLine j.castSucc j.succ (0 : HomOp k X.X Y.X)
      rw [hzero, add_zero]
    · exact HomOp.embedLine_add _ _ _ _

/-- The zero common-block change gives the zero arrow variation. -/
theorem mkVarLineStep_zero {X Y : ARep k} :
    @Eq (CVariation k (F_obj k X).toCRep (F_obj k Y).toCRep) (mkVarLineStep k 0) 0 := by
  funext v w a
  cases a with
  | kUnit _ _ => rfl
  | step j y hv hw =>
    subst v w
    rw [mkVarLineStep_step]
    split_ifs <;> exact HomOp.embedLine_zero _ _

private lemma mkVarLineStep_step_target {X Y : ARep k}
    (Δ : Fin 12 → Tag m₀ → HomOp k X.X Y.X) (a : Fin 12) (y : Tag m₀)
    (c : Fin 13) (hc : c = a.succ) :
    mkVarLineStep k Δ (.step a y rfl (congrArg Vertex.line hc)) =
      HomOp.embedLine a.castSucc c (if isConstTag y = true then 0 else Δ a y) := by
  subst c
  exact mkVarLineStep_step k Δ a y

private lemma F_obj_arrowMap_step_target (X : ARep k) (a : Fin 12) (y : Tag m₀)
    (c : Fin 13) (hc : c = a.succ) :
    (F_obj k X).toCRep.arrowMap (.step a y rfl (congrArg Vertex.line hc)) =
      EndOp.embedLine a.castSucc c (X.toCRep.evalCommonOp (substTagOp k y)) := by
  subst c
  exact F_obj_arrowMap_step k X a y

section SlideDerivative

private lemma evalPathDeriv_cons_single {X Y : CRep k m₀}
    (η : CVariation k X Y) {u v w : Vertex}
    (α : CArrow m₀ u v) (β : CArrow m₀ v w) :
    evalPathDeriv k X Y η (.cons β (.single α)) =
      (Y.arrowMap β).comp (η α) + (η β).comp (X.arrowMap α) := by
  simp only [CPath.single, evalPathDeriv, CRep.evalPath, LinearMap.comp_zero,
    LinearMap.comp_id, zero_add]

set_option maxRecDepth 12000 in
private lemma evalPathDeriv_mkVarLineStep_twoSteps {X Y : ARep k}
    (Δ : Fin 12 → Tag m₀ → HomOp k X.X Y.X)
    (s : ℕ) (hb : s + 2 ≤ 12) (x y : Tag m₀) :
    let a : Fin 12 := ⟨s, by omega⟩
    let b : Fin 12 := ⟨s + 1, by omega⟩
    evalPathDeriv k (F_obj k X).toCRep (F_obj k Y).toCRep (mkVarLineStep k Δ)
      (StepInterval.wordPathAux s 2 hb (word2 x y)) =
      HomOp.embedLine a.castSucc b.succ
        (HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k x))
          (if isConstTag y = true then 0 else Δ a y) +
         HomOp.rmul (if isConstTag x = true then 0 else Δ b x)
           (X.toCRep.evalCommonOp (substTagOp k y))) := by
  let a : Fin 12 := ⟨s, by omega⟩
  let b : Fin 12 := ⟨s + 1, by omega⟩
  let A := if isConstTag y = true then 0 else Δ a y
  let B := if isConstTag x = true then 0 else Δ b x
  let S := Y.toCRep.evalCommonOp (substTagOp k x)
  let T := X.toCRep.evalCommonOp (substTagOp k y)
  have hab : b.castSucc = a.succ := rfl
  let α : CArrow m₀ (.line a.castSucc) (.line b.castSucc) :=
    .step a y rfl (congrArg Vertex.line hab)
  let β : CArrow m₀ (.line b.castSucc) (.line b.succ) := .step b x rfl rfl
  have hpath : StepInterval.wordPathAux s 2 hb (word2 x y) = .cons β (.single α) := rfl
  have h1 := (congrArg (fun p ↦ evalPathDeriv k
    (F_obj k X).toCRep (F_obj k Y).toCRep (mkVarLineStep k Δ) p) hpath).trans
    (evalPathDeriv_cons_single k (mkVarLineStep k Δ) α β)
  change evalPathDeriv k (F_obj k X).toCRep (F_obj k Y).toCRep (mkVarLineStep k Δ)
      (StepInterval.wordPathAux s 2 hb (word2 x y)) =
    HomOp.embedLine a.castSucc b.succ (HomOp.lmul S A + HomOp.rmul B T)
  apply LinearMap.ext
  intro f
  have h₁ := congrArg (fun q : MatrixSpace m₀ X.X (.line a.castSucc) →ₗ[k]
    MatrixSpace m₀ Y.X (.line b.succ) ↦ q f) h1
  have hβM := F_obj_arrowMap_step k Y b x
  change (F_obj k Y).toCRep.arrowMap β = EndOp.embedLine b.castSucc b.succ S at hβM
  have hβ := LinearMap.congr_fun hβM (mkVarLineStep k Δ α f)
  have hα := mkVarLineStep_step_target k Δ a y b.castSucc hab
  change mkVarLineStep k Δ α = HomOp.embedLine a.castSucc b.castSucc A at hα
  have hαf := LinearMap.congr_fun hα f
  have h₂ : (F_obj k Y).toCRep.arrowMap β (mkVarLineStep k Δ α f) =
      HomOp.embedLine a.castSucc b.succ (HomOp.lmul S A) f := by
    refine hβ.trans ?_
    have hh : EndOp.embedLine b.castSucc b.succ S (mkVarLineStep k Δ α f) =
        EndOp.embedLine b.castSucc b.succ S (HomOp.embedLine a.castSucc b.castSucc A f) :=
      congrArg (fun q : MatrixSpace m₀ Y.X (.line b.castSucc) ↦
        EndOp.embedLine b.castSucc b.succ S q) hαf
    refine hh.trans ?_
    have hh' := LinearMap.congr_fun (HomOp.embedLine_comp_left a.castSucc b.castSucc b.succ S A) f
    change EndOp.embedLine b.castSucc b.succ S (HomOp.embedLine a.castSucc b.castSucc A f) =
      HomOp.embedLine a.castSucc b.succ (HomOp.lmul S A) f at hh'
    exact hh'
  have he := F_obj_arrowMap_step_target k X a y b.castSucc hab
  change (F_obj k X).toCRep.arrowMap α = EndOp.embedLine a.castSucc b.castSucc T at he
  have hα' := LinearMap.congr_fun he f
  have hβM' := mkVarLineStep_step k Δ b x
  change mkVarLineStep k Δ β = HomOp.embedLine b.castSucc b.succ B at hβM'
  have hβ' := LinearMap.congr_fun hβM' (EndOp.embedLine a.castSucc b.castSucc T f)
  change mkVarLineStep k Δ β (EndOp.embedLine a.castSucc b.castSucc T f) =
      HomOp.embedLine b.castSucc b.succ B (EndOp.embedLine a.castSucc b.castSucc T f) at hβ'
  have h₃ : mkVarLineStep k Δ β ((F_obj k X).toCRep.arrowMap α f) =
      HomOp.embedLine a.castSucc b.succ (HomOp.rmul B T) f := by
    have hcomp := LinearMap.congr_fun (HomOp.embedLine_comp_right a.castSucc b.castSucc b.succ B T) f
    change HomOp.embedLine b.castSucc b.succ B (EndOp.embedLine a.castSucc b.castSucc T f) =
      HomOp.embedLine a.castSucc b.succ (HomOp.rmul B T) f at hcomp
    rw [hα']
    refine hβ'.trans ?_
    exact hcomp
  have hsum := congrArg₂ (· + ·) h₂ h₃
  have hmiddle : ((F_obj k Y).toCRep.arrowMap β (mkVarLineStep k Δ α f) +
      mkVarLineStep k Δ β ((F_obj k X).toCRep.arrowMap α f)) =
      (HomOp.embedLine a.castSucc b.succ (HomOp.lmul S A) f +
        HomOp.embedLine a.castSucc b.succ (HomOp.rmul B T) f) := hsum
  refine h₁.trans ?_
  have hadd := LinearMap.congr_fun
    (HomOp.embedLine_add a.castSucc b.succ (HomOp.lmul S A) (HomOp.rmul B T)) f
  change HomOp.embedLine a.castSucc b.succ (HomOp.lmul S A + HomOp.rmul B T) f =
    HomOp.embedLine a.castSucc b.succ (HomOp.lmul S A) f +
      HomOp.embedLine a.castSucc b.succ (HomOp.rmul B T) f at hadd
  refine hmiddle.trans ?_
  exact hadd.symm

set_option maxRecDepth 4096 in
/-- For a variable letter the variation of its slide law is the forward
difference of the variations in consecutive steps. -/
lemma varToRelAssign_mkVarLineStep_slide {X Y : ARep k}
    (Δ : Fin 12 → Tag m₀ → HomOp k X.X Y.X)
    (I : ShortInterval) (y : Tag m₀) (hy : isConstTag y = false) :
    varToRelAssign k (mkVarLineStep k Δ) (Sum.inl (.shortLine I (Sum.inl (.slide y)))) =
      HomOp.embedLine I.1.start.castSucc ⟨I.1.start.val + I.1.len, Nat.lt_succ_of_le I.1.hbound⟩
        (Δ ⟨I.1.start.val + 1, by have := I.1.hbound; have := I.2; omega⟩ y - Δ I.1.start y) := by
  have hyne : y ≠ tagU := fun h ↦ by subst h; rw [isConstTag_tagU] at hy; exact Bool.noConfusion hy
  rcases I with ⟨⟨st, len, hpos, hb⟩, hlen⟩
  dsimp only at hlen
  subst hlen
  unfold varToRelAssign
  dsimp only [aRelPoly, structRelPoly, evalWordLawPoly, shortLawWord, shortLawM2Word]
  rw [ite_eq_right hyne, WordLaw.eval_sub (word2_ne_of_left hyne), evalPolyDeriv_poly_sub,
    evalPolyDeriv_poly_ofPath, evalPolyDeriv_poly_ofPath]
  have h₁ := evalPathDeriv_mkVarLineStep_twoSteps k Δ st.val hb y tagU
  have h₂ := evalPathDeriv_mkVarLineStep_twoSteps k Δ st.val hb tagU y
  dsimp only at h₁ h₂
  simp only [evalTagList_tagU, isConstTag_tagU, hy, Bool.false_eq_true, ite_true, ite_false,
    HomOp.lmul_zero, HomOp.zero_rmul, HomOp.one_lmul, HomOp.rmul_one, zero_add, add_zero] at h₁ h₂
  exact (congrArg₂ (· - ·) h₁ h₂).trans (HomOp.embedLine_sub _ _ _ _).symm

end SlideDerivative

set_option maxRecDepth 4096 in
/-- Normalize an assignment by arrow variations so that the step actions
and the short line laws vanish and every line value acts on common blocks. -/
theorem exists_preLineClean_variation {X Y : ARep k}
    (Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep)
    (hΦ : RespectsPart1Identities k Φ) :
    ∃ η : CVariation k (F_obj k X).toCRep (F_obj k Y).toCRep,
      let Φ' := Φ - varToRelAssign k η
      IsPreLineClean k X Y Φ' ∧
      (∀ u v w huv hvw e₂ e₁, Φ' (Sum.inl (.kComp u v w huv hvw e₂ e₁)) = 0) ∧
      (∀ a v y, Φ' (Sum.inl (.stepExtraIn a v y)) = 0) ∧
      (∀ a w y, Φ' (Sum.inl (.stepExtraOut a w y)) = 0) ∧
      (∀ a base h κ, Φ' (Sum.inl (.constActionEq a base h κ)) = 0) := by
  obtain ⟨η1, hΦ1_resp, hΦ1_kComp⟩ := kill_kComp k Φ hΦ
  let Φ₁ := Φ - varToRelAssign k η1
  obtain ⟨η2, hΦ2_resp, hΦ2_kComp, hΦ2_in, hΦ2_out, hΦ2_const⟩ :=
    kill_step_action k Φ₁ hΦ1_resp hΦ1_kComp
  let Φ₂ := Φ₁ - varToRelAssign k η2
  let slideOp : Fin 11 → Tag m₀ → HomOp k X.X Y.X := fun a y ↦
    HomOp.extractLine a.castSucc.castSucc ⟨a.val + 2, by omega⟩
      (Φ₂ (Sum.inl (.shortLine ⟨⟨a.castSucc, 2, by decide, by show a.val + 2 ≤ 12; omega⟩, rfl⟩
        (Sum.inl (.slide y)))))
  let Δ : Fin 12 → Tag m₀ → HomOp k X.X Y.X := fun a y ↦
    ∑ b : Fin 11, if b.val < a.val then slideOp b y else 0
  let η3 : CVariation k (F_obj k X).toCRep (F_obj k Y).toCRep := mkVarLineStep k Δ
  let Φ₃ := Φ₂ - varToRelAssign k η3
  have hΦ₃_eq : Φ₃ = Φ - varToRelAssign k (η1 + η2 + η3) := by
    funext r
    simp only [Φ₃, Φ₂, Φ₁, varToRelAssign, Pi.sub_apply, evalPolyDeriv_add]
    abel
  have hΦ₃_resp : RespectsPart1Identities k Φ₃ :=
    RespectsPart1Identities.sub k hΦ2_resp (RespectsPart1Identities.varToRelAssign k η3)
  have hΦ₃_kComp : ∀ u v w huv hvw e₂ e₁, Φ₃ (Sum.inl (.kComp u v w huv hvw e₂ e₁)) = 0 := by
    intro u v w huv hvw e₂ e₁
    change Φ₂ _ - varToRelAssign k η3 _ = 0
    dsimp only [Φ₂]
    rw [hΦ2_kComp, varToRelAssign_mkVarLineStep_kComp, sub_zero]
  have hΦ₃_in : ∀ a v y, Φ₃ (Sum.inl (.stepExtraIn a v y)) = 0 := by
    intro a v y
    change Φ₂ _ - varToRelAssign k η3 _ = 0
    dsimp only [Φ₂]
    rw [hΦ2_in, varToRelAssign_mkVarLineStep_stepExtraIn, sub_zero]
  have hΦ₃_out : ∀ a w y, Φ₃ (Sum.inl (.stepExtraOut a w y)) = 0 := by
    intro a w y
    change Φ₂ _ - varToRelAssign k η3 _ = 0
    dsimp only [Φ₂]
    rw [hΦ2_out, varToRelAssign_mkVarLineStep_stepExtraOut, sub_zero]
  have hΦ₃_const : ∀ a base h κ, Φ₃ (Sum.inl (.constActionEq a base h κ)) = 0 := by
    intro a base h κ
    change Φ₂ _ - varToRelAssign k η3 _ = 0
    dsimp only [Φ₂]
    rw [hΦ2_const, varToRelAssign_mkVarLineStep_constActionEq, sub_zero]
  have hΦ₃_noExtra : ∀ r : LineRelIdx, ∃ M : HomOp k X.X Y.X,
      Φ₃ r.toARel = r.toARel_src.symm ▸ r.toARel_tgt.symm ▸
        HomOp.embedLine r.interval.start.castSucc
          ⟨r.interval.start.val + r.interval.len, Nat.lt_succ_of_le r.interval.hbound⟩ M :=
    line_no_extra_of_step_clean k hΦ₃_resp hΦ₃_in hΦ₃_out
  have hΦ₃_short : ∀ (I : ShortInterval) (s : ShortLawSlot b₀ m₀), Φ₃ (Sum.inl (.shortLine I s)) = 0 := by
    intro I s
    by_cases hs : isShortConstLaw s = true
    · exact shortConst_zero_of_step_clean k hΦ₃_resp hΦ₃_in hΦ₃_const I s hs
    · rcases s with sM2 | (sLin | sC)
      · cases sM2 with
        | slide y =>
          have hy : isConstTag y = false := Bool.eq_false_iff.mpr hs
          change (Φ₂ - varToRelAssign k η3) (Sum.inl (.shortLine I (Sum.inl (.slide y)))) = 0
          rw [Pi.sub_apply, sub_eq_zero, varToRelAssign_mkVarLineStep_slide k Δ I y hy]
          have hΔ_diff : Δ ⟨I.1.start.val + 1, by have := I.1.hbound; have := I.2; omega⟩ y - Δ I.1.start y =
              slideOp ⟨I.1.start.val, by have := I.1.hbound; have := I.2; omega⟩ y := by
            dsimp only [Δ]
            rw [← Finset.sum_sub_distrib,
              Finset.sum_eq_single ⟨I.1.start.val, by have := I.1.hbound; have := I.2; omega⟩]
            · simp
            · intro b _ hne
              have hbv : b.val ≠ I.1.start.val := fun h ↦ hne (Fin.ext h)
              by_cases hlt : b.val < I.1.start.val
              · have hlt2 : b.val < I.1.start.val + 1 := by omega
                simp [hlt, hlt2]
              · have hlt2 : ¬ (b.val < I.1.start.val + 1) := by omega
                simp [hlt, hlt2]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [hΔ_diff]
          obtain ⟨M2, hM2⟩ := line_no_extra_of_step_clean k hΦ2_resp hΦ2_in hΦ2_out
            (.short I (Sum.inl (.slide y)))
          rcases I with ⟨⟨⟨sv, hsv⟩, len, hpos, hb⟩, hlen⟩
          dsimp only at hlen; subst hlen
          dsimp only [slideOp]
          change Φ₂ (Sum.inl (.shortLine ⟨⟨⟨sv, hsv⟩, 2, hpos, hb⟩, rfl⟩ (Sum.inl (.slide y)))) = _ at hM2 ⊢
          have hsv' : sv < 12 := hsv
          have hb' : sv + 2 ≤ 12 := hb
          let source : Fin 13 := ⟨sv, by omega⟩
          let target : Fin 13 := ⟨sv + 2, by omega⟩
          let embed := HomOp.embedLine (k := k) (L := X.X) (L' := Y.X) source target
          let extract := HomOp.extractLine (k := k) (L := X.X) (L' := Y.X) source target
          have hex : extract (embed M2) = M2 := HomOp.extractLine_embedLine _ _ _
          have he := congrArg extract hM2
          exact hM2.trans (congrArg embed (he.trans hex)).symm
        | unusedZero _ => exact absurd rfl hs
        | samePosProd _ _ _ => exact absurd rfl hs
        | diffPosComm _ _ _ => exact absurd rfl hs
        | labelProjComm _ _ => exact absurd rfl hs
      · exact absurd rfl hs
      · exact absurd rfl hs
  refine ⟨η1 + η2 + η3, ?_⟩
  rw [← hΦ₃_eq]
  exact ⟨⟨hΦ₃_resp, hΦ₃_short, hΦ₃_noExtra⟩, hΦ₃_kComp, hΦ₃_in, hΦ₃_out, hΦ₃_const⟩

end GorensteinSymmetry.Part1
