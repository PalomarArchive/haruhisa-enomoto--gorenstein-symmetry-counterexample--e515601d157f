module

public import GorensteinSymmetry.Part1.RelationIdentities

/-! # Structural variations of relation assignments

Remove the incoming, outgoing, and constant-action values on a step
after killing the values on matrix-unit products. The overlap identities
give compatible row and column prescriptions on a linear variation. -/

@[expose] public section

namespace GorensteinSymmetry.Part1

universe u

section StepRelations

variable (k : Type u) [Field k]

section MatrixUnitTests

variable {L : Vertex → Type u} [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]

lemma MatrixSpace.single_eq_pi (v i : Vertex) (α : CoordIdx m₀ v i) (x : L i) :
    MatrixSpace.single (k := k) v i α x = Pi.single i (Pi.single α x) := by
  funext j β
  by_cases h : i = j
  · subst j; simp [MatrixSpace.single_apply_eq_ite, Pi.single_apply, eq_comm]
  · rw [MatrixSpace.single_apply_ne_label _ h, Pi.single_eq_of_ne (Ne.symm h)]; rfl

/-- Linear maps out of a matrix space are determined by their columns. -/
theorem MatrixSpace.column_ext {v : Vertex} {N : Type u} [AddCommGroup N] [Module k N]
    {f g : MatrixSpace m₀ L v →ₗ[k] N}
    (h : ∀ i α x, f (MatrixSpace.single (k := k) v i α x) =
      g (MatrixSpace.single (k := k) v i α x)) : f = g := by
  apply LinearMap.pi_ext'
  intro i
  apply LinearMap.pi_ext
  intro α x
  simpa only [MatrixSpace.single_eq_pi, LinearMap.comp_apply, LinearMap.single_apply] using h i α x

/-- Evaluation at a coordinate as a linear map. -/
def matrixCoordProj (v i : Vertex) (α : CoordIdx m₀ v i) :
    MatrixSpace m₀ L v →ₗ[k] L i :=
  (LinearMap.proj (φ := fun _ : CoordIdx m₀ v i ↦ L i) α).comp
    (LinearMap.proj (φ := fun i ↦ CoordIdx m₀ v i → L i) i)

/-- The incoming units from `p` span the space at `o` by their images. -/
theorem stepLinearMap_ext_of_incoming
    {N : Type u} [AddCommGroup N] [Module k N]
    {f g : MatrixSpace m₀ L .o →ₗ[k] N}
    (h : ∀ e : KUnit m₀ .p .o, f.comp (matrixUnitMap e) = g.comp (matrixUnitMap e)) :
    f = g := by
  apply MatrixSpace.column_ext k
  intro i α x
  let e : KUnit m₀ .p .o := ⟨i, .common (), α⟩
  have he := LinearMap.congr_fun (h e) (MatrixSpace.single (k := k) .p e.label e.srcCoord x)
  simpa only [LinearMap.comp_apply, matrixUnitMap_single_src] using he

/-- The outgoing units to `t` detect every coordinate at `q`. -/
theorem stepLinearMap_ext_of_outgoing
    {N : Type u} [AddCommGroup N] [Module k N]
    {f g : N →ₗ[k] MatrixSpace m₀ L .q}
    (h : ∀ e : KUnit m₀ .q .t, (matrixUnitMap e).comp f = (matrixUnitMap e).comp g) :
    f = g := by
  apply LinearMap.ext
  intro x
  funext i α
  let e : KUnit m₀ .q .t := ⟨i, α, .common ()⟩
  have he := congrArg (fun z : MatrixSpace m₀ L .t ↦ z e.label e.dstCoord)
    (LinearMap.congr_fun (h e) x)
  simpa only [LinearMap.comp_apply, matrixUnitMap_apply_dst] using he

/-- A map obtained by precomposing with a matrix unit depends only on
the source coordinate of the unit. -/
theorem factor_through_input_coordinate
    {N : Type u} [AddCommGroup N] [Module k N] {v w : Vertex} (e : KUnit m₀ v w)
    (f : MatrixSpace m₀ L v →ₗ[k] N) (g : MatrixSpace m₀ L w →ₗ[k] N)
    (h : g.comp (matrixUnitMap e) = f) :
    f = (f.comp (MatrixSpace.single (k := k) v e.label e.srcCoord)).comp
      (matrixCoordProj k v e.label e.srcCoord) := by
  apply LinearMap.ext
  intro x
  let d := MatrixSpace.single (k := k) v e.label e.srcCoord (x e.label e.srcCoord)
  change f x = f d
  have h₁ := LinearMap.congr_fun h x
  have h₂ := LinearMap.congr_fun h d
  dsimp only [LinearMap.comp_apply] at h₁ h₂
  rw [matrixUnitMap_apply_eq_single k e] at h₁
  rw [matrixUnitMap_single_src k e] at h₂
  exact h₁.symm.trans h₂

/-- A map obtained by postcomposing with a matrix unit has image in
the target coordinate of the unit. -/
theorem factor_through_output_coordinate
    {N : Type u} [AddCommGroup N] [Module k N] {v w : Vertex} (e : KUnit m₀ v w)
    (f : N →ₗ[k] MatrixSpace m₀ L v) (g : N →ₗ[k] MatrixSpace m₀ L w)
    (h : (matrixUnitMap e).comp f = g) :
    g = (MatrixSpace.single (k := k) w e.label e.dstCoord).comp
      ((matrixCoordProj k w e.label e.dstCoord).comp g) := by
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun h x
  dsimp only [LinearMap.comp_apply] at hx
  have hy := congrArg (fun y : MatrixSpace m₀ L w ↦ y e.label e.dstCoord) hx
  rw [matrixUnitMap_apply_dst k e] at hy
  show g x = MatrixSpace.single (k := k) w e.label e.dstCoord (g x e.label e.dstCoord)
  rw [← hy]
  exact hx.symm.trans (matrixUnitMap_apply_eq_single k e (f x))

/-- Assemble a linear map from the extra column and all common columns at a
line vertex. A linear map on the output agrees with the prescribed row if it
agrees on every input column. -/
theorem exists_lineMap_of_columns
    {N D : Type u} [AddCommGroup N] [Module k N] [AddCommGroup D] [Module k D]
    (a : Fin 13) (proj : N →ₗ[k] D) (row : MatrixSpace m₀ L (.line a) →ₗ[k] D)
    (colE : L (.line a) →ₗ[k] N) (colC : ∀ i : Vertex, HIdx m₀ → L i →ₗ[k] N)
    (hE : proj.comp colE = row.comp (MatrixSpace.single (k := k) (.line a) (.line a)
      (.extra rfl (by intro h; cases h))))
    (hC : ∀ i h, proj.comp (colC i h) =
      row.comp (MatrixSpace.single (k := k) (.line a) i (.common h))) :
    ∃ δ : MatrixSpace m₀ L (.line a) →ₗ[k] N,
      δ.comp (MatrixSpace.single (k := k) (.line a) (.line a) (.extra rfl (by intro h; cases h))) = colE ∧
      (∀ i h, δ.comp (MatrixSpace.single (k := k) (.line a) i (.common h)) = colC i h) ∧
      proj.comp δ = row := by
  let col : ∀ i : Vertex, CoordIdx m₀ (.line a) i → L i →ₗ[k] N :=
    fun i α ↦ match α with
    | .common h => colC i h
    | .extra hi _ => hi ▸ colE
  let δ : MatrixSpace m₀ L (.line a) →ₗ[k] N :=
    LinearMap.lsum k (fun i ↦ CoordIdx m₀ (.line a) i → L i) k fun i ↦
      LinearMap.lsum k (fun _ ↦ L i) k (col i)
  have hδ (i : Vertex) (α : CoordIdx m₀ (.line a) i) (x : L i) :
      δ (MatrixSpace.single (k := k) (.line a) i α x) = col i α x := by
    rw [MatrixSpace.single_eq_pi]
    unfold δ
    rw [LinearMap.lsum_piSingle, LinearMap.lsum_piSingle]
  refine ⟨δ, LinearMap.ext (hδ _ _), fun i h ↦ LinearMap.ext (hδ i (.common h)), ?_⟩
  apply MatrixSpace.column_ext k
  intro i α x
  rw [LinearMap.comp_apply, hδ]
  cases α with
  | common h => exact LinearMap.congr_fun (hC i h) x
  | extra hi => cases hi; exact LinearMap.congr_fun hE x

end MatrixUnitTests

variable {X Y : ARep k}
  (Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep)

variable (hΦ : RespectsPart1Identities k Φ)

include hΦ in
/-- The input and output prescriptions agree on the intersection of the extra
column and the extra row. -/
theorem stepExtraInOut_compatible (a : Fin 12) (v : InOutsideVertex) (w : OutOutsideVertex)
    (y : Tag m₀) :
    (matrixUnitMap (k := k) ((ScalarArrowIdx.extraOut a.succ w).toKUnit m₀)).comp
        (Φ (Sum.inl (.stepExtraIn a v y))) =
      (Φ (Sum.inl (.stepExtraOut a w y))).comp
        (matrixUnitMap (k := k) ((ScalarArrowIdx.extraIn v a.castSucc).toKUnit m₀)) := by
  have h0 : RelExpr.evalAssign k Φ (extraInOutOverlapExpr k a v w y) = 0 :=
    hΦ (.extraInOutOverlap a v w y)
  unfold extraInOutOverlapExpr at h0
  simp only [map_sub, RelExpr.evalAssign_single, CRep.evalPath, CPath.single,
    LinearMap.id_comp, LinearMap.comp_id, F_obj_arrowMap_kUnit] at h0
  exact sub_eq_zero.mp h0

variable (hkComp : ∀ u v w huv hvw e₂ e₁, Φ (Sum.inl (.kComp u v w huv hvw e₂ e₁)) = 0)

include hΦ hkComp in
/-- The analogous compatibility on common columns for a constant step holds
after the values on products of matrix units have been removed. -/
theorem constAction_extraOut_compatible (a : Fin 12) (base : InFamBase) (h : HIdx m₀)
    (w : OutOutsideVertex) (κ : { y : Tag m₀ // isConstTag y = true }) :
    (matrixUnitMap (k := k) ((ScalarArrowIdx.extraOut a.succ w).toKUnit m₀)).comp
        (Φ (Sum.inl (.constActionEq a base h κ))) =
      (Φ (Sum.inl (.stepExtraOut a w κ.1))).comp
        (matrixUnitMap (k := k) (InFamIdx.toKUnit m₀ ⟨base, a.castSucc⟩ h)) := by
  have h0 : RelExpr.evalAssign k Φ (constExtraOutOverlapExpr k a base h w κ) = 0 :=
    hΦ (.constExtraOutOverlap a base h w κ)
  unfold constExtraOutOverlapExpr at h0
  simp only [map_sub, map_add, map_sum, map_smul, RelExpr.evalAssign_single, CRep.evalPath,
    CPath.single, LinearMap.id_comp, LinearMap.comp_id, F_obj_arrowMap_kUnit, hkComp,
    LinearMap.comp_zero, smul_zero, Finset.sum_const_zero, add_zero] at h0
  exact sub_eq_zero.mp h0

include hΦ hkComp in
/-- An extra input column from `o` is prescribed by the corresponding column
from `p` after precomposition by a matching matrix unit. -/
theorem stepExtraIn_precomp (a : Fin 12) (e : KUnit m₀ .p .o) (y : Tag m₀) :
    (Φ (Sum.inl (.stepExtraIn a ⟨.o, Or.inr rfl⟩ y))).comp (matrixUnitMap (k := k) e) =
      if e = (KUnit.mk (.line a.castSucc) (.common ()) (.common ()) : KUnit m₀ .p .o) then
        Φ (Sum.inl (.stepExtraIn a ⟨.p, Or.inl rfl⟩ y))
      else 0 := by
  have h0 : RelExpr.evalAssign k Φ (inExtraPrecompExpr k a e y) = 0 :=
    hΦ (.inExtraPrecomp a e y)
  unfold inExtraPrecompExpr at h0
  simp only [map_sub, map_add, apply_ite, map_zero, RelExpr.evalAssign_single, CRep.evalPath, CPath.single,
      LinearMap.id_comp, LinearMap.comp_id, F_obj_arrowMap_kUnit, hkComp,
      LinearMap.comp_zero, zero_add] at h0
  split_ifs at h0 ⊢ <;> exact sub_eq_zero.mp h0

include hΦ hkComp in
/-- A common input column of a constant step at `o` is prescribed by the
column at `p`. Precomposition by all nonmatching units gives zero. -/
theorem constAction_precomp (a : Fin 12) (i : Vertex) (α : CoordIdx 1 .o i)
    (h : HIdx m₀) (κ : { y : Tag m₀ // isConstTag y = true }) (e : KUnit m₀ .p .o) :
    (Φ (Sum.inl (.constActionEq a ⟨⟨.o, Or.inr rfl⟩, i, α⟩ h κ))).comp (matrixUnitMap (k := k) e) =
      if e = (KUnit.mk i (.common ()) (outsideCoordEquiv m₀ rfl i α) : KUnit m₀ .p .o) then
        Φ (Sum.inl (.constActionEq a ⟨⟨.p, Or.inl rfl⟩, i, .common ()⟩ h κ))
      else 0 := by
  have h0 : RelExpr.evalAssign k Φ (inConstPrecompExpr k a i α h κ e) = 0 :=
    hΦ (.inConstPrecomp a i α h κ e)
  unfold inConstPrecompExpr at h0
  simp only [map_sub, map_add, apply_ite, map_sum, map_smul, RelExpr.evalAssign_single,
      CRep.evalPath, CPath.single, LinearMap.id_comp, LinearMap.comp_id, F_obj_arrowMap_kUnit,
      hkComp, LinearMap.comp_zero, smul_zero, Finset.sum_const_zero, zero_add, add_zero] at h0
  split_ifs at h0 ⊢ <;> exact sub_eq_zero.mp h0

include hΦ hkComp in
/-- An extra output row at `q` is prescribed by the row at `t` after
postcomposition by a matching matrix unit. -/
theorem stepExtraOut_postcomp (a : Fin 12) (e : KUnit m₀ .q .t) (y : Tag m₀) :
    (matrixUnitMap (k := k) e).comp (Φ (Sum.inl (.stepExtraOut a ⟨.q, Or.inl rfl⟩ y))) =
      if e = (KUnit.mk (.line a.succ) (.common ()) (.common ()) : KUnit m₀ .q .t) then
        Φ (Sum.inl (.stepExtraOut a ⟨.t, Or.inr rfl⟩ y))
      else 0 := by
  have h0 : RelExpr.evalAssign k Φ (outExtraPostcompExpr k a e y) = 0 :=
    hΦ (.outExtraPostcomp a e y)
  unfold outExtraPostcompExpr at h0
  simp only [map_sub, map_add, apply_ite, map_zero, RelExpr.evalAssign_single, CRep.evalPath,
      CPath.single, LinearMap.id_comp, LinearMap.comp_id, F_obj_arrowMap_kUnit,
      hkComp, LinearMap.zero_comp, zero_add] at h0
  split_ifs at h0 ⊢ <;> exact sub_eq_zero.mp h0

include hΦ hkComp in
/-- Vanishing on the input prescriptions from `p` and the output
prescriptions to `t` forces vanishing on all step action relations. -/
theorem stepActions_eq_zero_of_boundary
    (hp : ∀ a y, Φ (Sum.inl (.stepExtraIn a ⟨.p, Or.inl rfl⟩ y)) = 0)
    (ht : ∀ a y, Φ (Sum.inl (.stepExtraOut a ⟨.t, Or.inr rfl⟩ y)) = 0)
    (hc : ∀ a i h κ, Φ (Sum.inl (.constActionEq a ⟨⟨.p, Or.inl rfl⟩, i, .common ()⟩ h κ)) = 0) :
    (∀ a v y, Φ (Sum.inl (.stepExtraIn a v y)) = 0) ∧
    (∀ a w y, Φ (Sum.inl (.stepExtraOut a w y)) = 0) ∧
    (∀ a base h κ, Φ (Sum.inl (.constActionEq a base h κ)) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro a ⟨v, rfl | rfl⟩ y
    · exact hp a y
    · apply stepLinearMap_ext_of_incoming k
      intro e
      have he := stepExtraIn_precomp k Φ hΦ hkComp a e y
      simp only [hp, ite_self] at he
      exact he.trans (LinearMap.zero_comp _).symm
  · rintro a ⟨w, rfl | rfl⟩ y
    · apply stepLinearMap_ext_of_outgoing k
      intro e
      have he := stepExtraOut_postcomp k Φ hΦ hkComp a e y
      simp only [ht, ite_self] at he
      exact he.trans (LinearMap.comp_zero _).symm
    · exact ht a y
  · rintro a ⟨⟨v, rfl | rfl⟩, i, α⟩ h κ
    · have hα : α = .common () := coordIdx_p_eq α
      subst α
      exact hc a i h κ
    · apply stepLinearMap_ext_of_incoming k
      intro e
      have he := constAction_precomp k Φ hΦ hkComp a i α h κ e
      simp only [hc, ite_self] at he
      exact he.trans (LinearMap.zero_comp _).symm

include hΦ hkComp in
/-- A step variation realizing the prescribed input columns at `p` and
the prescribed output row at `t`. -/
theorem exists_step_variation_at_boundary (a : Fin 12) (y : Tag m₀) :
    ∃ δ : MatrixSpace m₀ X.X (.line a.castSucc) →ₗ[k] MatrixSpace m₀ Y.X (.line a.succ),
      δ.comp (matrixUnitMap (k := k) ((ScalarArrowIdx.extraIn ⟨.p, Or.inl rfl⟩ a.castSucc).toKUnit m₀)) =
        Φ (Sum.inl (.stepExtraIn a ⟨.p, Or.inl rfl⟩ y)) ∧
      (matrixUnitMap (k := k) ((ScalarArrowIdx.extraOut a.succ ⟨.t, Or.inr rfl⟩).toKUnit m₀)).comp δ =
        Φ (Sum.inl (.stepExtraOut a ⟨.t, Or.inr rfl⟩ y)) ∧
      ∀ (hy : isConstTag y = true) i h,
        δ.comp (matrixUnitMap (k := k)
            (InFamIdx.toKUnit m₀ ⟨⟨⟨.p, Or.inl rfl⟩, i, .common ()⟩, a.castSucc⟩ h)) =
          Φ (Sum.inl (.constActionEq a ⟨⟨.p, Or.inl rfl⟩, i, .common ()⟩ h ⟨y, hy⟩)) := by
  classical
  let v := Vertex.line a.castSucc
  let w := Vertex.line a.succ
  let vp : InOutsideVertex := ⟨.p, Or.inl rfl⟩
  let wt : OutOutsideVertex := ⟨.t, Or.inr rfl⟩
  let exV : CoordIdx m₀ v v := .extra rfl (by change Vertex.line a.castSucc ≠ .p; intro h; cases h)
  let exW : CoordIdx m₀ w w := .extra rfl (by change Vertex.line a.succ ≠ .p; intro h; cases h)
  let pIn : MatrixSpace m₀ X.X .p →ₗ[k] MatrixSpace m₀ Y.X w :=
    Φ (Sum.inl (.stepExtraIn a vp y))
  let tOut : MatrixSpace m₀ X.X v →ₗ[k] MatrixSpace m₀ Y.X .t :=
    Φ (Sum.inl (.stepExtraOut a wt y))
  let cIn (hy : isConstTag y = true) (i : Vertex) (h : HIdx m₀) :
      MatrixSpace m₀ X.X .p →ₗ[k] MatrixSpace m₀ Y.X w :=
    Φ (Sum.inl (.constActionEq a ⟨vp, i, .common ()⟩ h ⟨y, hy⟩))
  let proj := matrixCoordProj (L := Y.X) k w w exW
  let row := (matrixCoordProj (L := Y.X) k .t w (.common ())).comp tOut
  let cExtra := pIn.comp (MatrixSpace.single (k := k) .p v (.common ()))
  let cCommon (i : Vertex) (h : HIdx m₀) : X.X i →ₗ[k] MatrixSpace m₀ Y.X w :=
    if hy : isConstTag y = true then
      (cIn hy i h).comp (MatrixSpace.single (k := k) .p i (.common ()))
    else
      (MatrixSpace.single (k := k) w w exW).comp
        (row.comp (MatrixSpace.single (k := k) v i (.common h)))
  have hE : proj.comp cExtra = row.comp (MatrixSpace.single (k := k) v v exV) := by
    apply LinearMap.ext
    intro x
    let eIn : KUnit m₀ .p v := (ScalarArrowIdx.extraIn vp a.castSucc).toKUnit m₀
    let eOut : KUnit m₀ w .t := (ScalarArrowIdx.extraOut a.succ wt).toKUnit m₀
    have he := LinearMap.congr_fun (stepExtraInOut_compatible k Φ hΦ a vp wt y)
      (MatrixSpace.single (k := k) .p eIn.label eIn.srcCoord x)
    change matrixUnitMap (k := k) eOut (pIn (MatrixSpace.single (k := k) .p eIn.label eIn.srcCoord x)) =
      tOut (matrixUnitMap (k := k) eIn (MatrixSpace.single (k := k) .p eIn.label eIn.srcCoord x)) at he
    have hpost := congrArg (fun f : MatrixSpace m₀ X.X v ↦ tOut f)
      (matrixUnitMap_single_src (L := X.X) k eIn x)
    have hcoord := congrArg (fun z : MatrixSpace m₀ Y.X .t ↦ z eOut.label eOut.dstCoord)
      (he.trans hpost)
    exact (matrixUnitMap_apply_dst (L := Y.X) k eOut _).symm.trans hcoord
  have hC (i : Vertex) (h : HIdx m₀) :
      proj.comp (cCommon i h) = row.comp (MatrixSpace.single (k := k) v i (.common h)) := by
    apply LinearMap.ext
    intro x
    by_cases hy : isConstTag y = true
    · have hcol : cCommon i h = (cIn hy i h).comp (MatrixSpace.single (k := k) .p i (.common ())) := by
        dsimp only [cCommon]
        rw [dite_eq_left hy]
      rw [hcol]
      let eIn : KUnit m₀ .p v := InFamIdx.toKUnit m₀ ⟨⟨vp, i, .common ()⟩, a.castSucc⟩ h
      let eOut : KUnit m₀ w .t := (ScalarArrowIdx.extraOut a.succ wt).toKUnit m₀
      have he := LinearMap.congr_fun (constAction_extraOut_compatible k Φ hΦ hkComp a
        ⟨vp, i, .common ()⟩ h wt ⟨y, hy⟩)
        (MatrixSpace.single (k := k) .p eIn.label eIn.srcCoord x)
      change matrixUnitMap (k := k) eOut (cIn hy i h (MatrixSpace.single (k := k) .p eIn.label eIn.srcCoord x)) =
        tOut (matrixUnitMap (k := k) eIn (MatrixSpace.single (k := k) .p eIn.label eIn.srcCoord x)) at he
      have hpost := congrArg (fun f : MatrixSpace m₀ X.X v ↦ tOut f)
        (matrixUnitMap_single_src (L := X.X) k eIn x)
      have hcoord := congrArg (fun z : MatrixSpace m₀ Y.X .t ↦ z eOut.label eOut.dstCoord)
        (he.trans hpost)
      exact (matrixUnitMap_apply_dst (L := Y.X) k eOut _).symm.trans hcoord
    · have hcol : cCommon i h = (MatrixSpace.single (k := k) w w exW).comp
          (row.comp (MatrixSpace.single (k := k) v i (.common h))) := by
        dsimp only [cCommon]
        rw [dite_eq_right hy]
      rw [hcol]
      exact MatrixSpace.single_apply_same (k := k) w w exW _
  obtain ⟨δ, hδE, hδC, hδR⟩ :=
    exists_lineMap_of_columns k a.castSucc proj row cExtra cCommon hE hC
  refine ⟨δ, ?_, ?_, ?_⟩
  · let e : KUnit m₀ .p .o := ⟨v, .common (), .common ()⟩
    have hin := stepExtraIn_precomp k Φ hΦ hkComp a e y
    have he : e = ⟨v, .common (), .common ()⟩ := rfl
    rw [ite_eq_left he] at hin
    have hfactor := factor_through_input_coordinate k e pIn _ hin
    apply LinearMap.ext
    intro x
    have hf := LinearMap.congr_fun hfactor x
    change δ (matrixUnitMap (k := k) ((ScalarArrowIdx.extraIn vp a.castSucc).toKUnit m₀) x) = pIn x
    rw [matrixUnitMap_apply_eq_single k]
    exact (LinearMap.congr_fun hδE (x v (.common ()))).trans hf.symm
  · let e : KUnit m₀ .q .t := ⟨w, .common (), .common ()⟩
    have hout := stepExtraOut_postcomp k Φ hΦ hkComp a e y
    have he : e = ⟨w, .common (), .common ()⟩ := rfl
    rw [ite_eq_left he] at hout
    have hfactor := factor_through_output_coordinate k e _ tOut hout
    apply LinearMap.ext
    intro x
    have hf := LinearMap.congr_fun hfactor x
    change matrixUnitMap (k := k) ((ScalarArrowIdx.extraOut a.succ wt).toKUnit m₀) (δ x) = tOut x
    rw [matrixUnitMap_apply_eq_single k]
    exact (congrArg (MatrixSpace.single (k := k) .t w (.common ()))
      (LinearMap.congr_fun hδR x)).trans hf.symm
  · intro hy i h
    let α : CoordIdx 1 .o i := .common ()
    let e : KUnit m₀ .p .o := ⟨i, .common (), outsideCoordEquiv m₀ rfl i α⟩
    have hin := constAction_precomp k Φ hΦ hkComp a i α h ⟨y, hy⟩ e
    have he : e = ⟨i, .common (), outsideCoordEquiv m₀ rfl i α⟩ := rfl
    rw [ite_eq_left he] at hin
    have hfactor := factor_through_input_coordinate k e (cIn hy i h) _ hin
    apply LinearMap.ext
    intro x
    have hf := LinearMap.congr_fun hfactor x
    change δ (matrixUnitMap (k := k) (InFamIdx.toKUnit m₀ ⟨⟨vp, i, .common ()⟩, a.castSucc⟩ h) x) = cIn hy i h x
    rw [matrixUnitMap_apply_eq_single k]
    have hcol := LinearMap.congr_fun (hδC i h) (x i (.common ()))
    have hcc : cCommon i h = (cIn hy i h).comp (MatrixSpace.single (k := k) .p i (.common ())) := by
      dsimp only [cCommon]
      rw [dite_eq_left hy]
    rw [hcc] at hcol
    exact hcol.trans hf.symm

include hΦ hkComp in
/-- After killing the matrix-unit product values, arrow variations can kill
the extra input, extra output, and constant-action values simultaneously. -/
theorem kill_step_action :
    ∃ η : CVariation k (F_obj k X).toCRep (F_obj k Y).toCRep,
      let Φ' := Φ - varToRelAssign k η
      RespectsPart1Identities k Φ' ∧
      (∀ u v w huv hvw e₂ e₁, Φ' (Sum.inl (.kComp u v w huv hvw e₂ e₁)) = 0) ∧
      (∀ a v y, Φ' (Sum.inl (.stepExtraIn a v y)) = 0) ∧
      (∀ a w y, Φ' (Sum.inl (.stepExtraOut a w y)) = 0) ∧
      (∀ a base h κ, Φ' (Sum.inl (.constActionEq a base h κ)) = 0) := by
  classical
  choose δ hδ using exists_step_variation_at_boundary k Φ hΦ hkComp
  let η : CVariation k (F_obj k X).toCRep (F_obj k Y).toCRep := mkStepVar k δ
  let Φ' := Φ - varToRelAssign k η
  have hr : RespectsPart1Identities k Φ' :=
    RespectsPart1Identities.sub k hΦ (RespectsPart1Identities.varToRelAssign k η)
  have hK : ∀ u v w huv hvw e₂ e₁, Φ' (Sum.inl (.kComp u v w huv hvw e₂ e₁)) = 0 := by
    intro u v w huv hvw e₂ e₁
    dsimp only [Φ', η, Pi.sub_apply]
    rw [hkComp, varToRelAssign_mkStepVar_kComp, sub_zero]
  refine ⟨η, hr, hK, stepActions_eq_zero_of_boundary k Φ' hr hK ?_ ?_ ?_⟩
  · intro a y
    dsimp only [Φ', η, Pi.sub_apply]
    rw [varToRelAssign_mkStepVar_stepExtraIn]
    exact sub_eq_zero.mpr (hδ a y).1.symm
  · intro a y
    dsimp only [Φ', η, Pi.sub_apply]
    rw [varToRelAssign_mkStepVar_stepExtraOut]
    exact sub_eq_zero.mpr (hδ a y).2.1.symm
  · intro a i h κ
    dsimp only [Φ', η, Pi.sub_apply]
    rw [varToRelAssign_mkStepVar_constActionEq]
    exact sub_eq_zero.mpr ((hδ a κ.1).2.2 κ.2 i h).symm

end StepRelations

end GorensteinSymmetry.Part1
