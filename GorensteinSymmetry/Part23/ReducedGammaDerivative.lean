module

public import GorensteinSymmetry.Part23.ReducedArrowDerivative

/-! # Differentiating paths in the substituted reduced diagonal -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

local notation "X₀" => relationRegularRep k
local notation "Y₀" => relationDualRep k
local notation "X₁" => F'_obj k (A'Rep.toCRep (ARep.toA'Rep X₀))
local notation "Y₁" => F'_obj k (A'Rep.toCRep (ARep.toA'Rep Y₀))

section ModuleAction

variable (M : Type u) [AddCommGroup M] [Module k M] [Module (RelationH0 k)ᵐᵒᵖ M]
  [SMulCommClass (RelationH0 k)ᵐᵒᵖ k M] [IsScalarTower k (RelationH0 k)ᵐᵒᵖ M]

/-- The block of an evaluated path acts by the corresponding entry in the
substituted reduced representation. -/
theorem relationGamma_blockEvalPath {v w : Vertex} (p : CPath m₀ v w)
    (α : RelationCopyIdx v) (β : RelationCopyIdx w) (a : relationVertexSpace k M α.1) :
    (relationBlockEquiv (relationModuleCRep k M) (relationModuleCRep k M) v w
      ((F'_obj k (relationModuleCRep k M)).toCRep.evalPath p) α β a).1 =
      MulOpposite.op ((relationGammaRep k).evalPath (relationOrdinaryPath p) α β) • a.1 := by
  rw [relationBlockEquiv_apply]
  change (((F'_toCRep k (relationModuleCRep k M)).evalPath p
      (MatrixSpace.single (k := k) v α.1 (relationCoord v α) a)) β.1 (relationCoord w β)).1 = _
  rw [F'_toCRep_evalPath]
  refine (congrArg (fun x : relationVertexSpace k M β.1 ↦ x.1)
    (CRep.evalMat_single (relationModuleCRep k M) (substPath k p)
      α.1 (relationCoord v α) a β.1 (relationCoord w β))).trans ?_
  rw [relationModuleCRep_evalPoly, relationGamma_evalPath_ordinary]
  rfl

theorem relationGamma_blockArrowMap {v w : Vertex} (g : CArrow m₀ v w)
    (α : RelationCopyIdx v) (β : RelationCopyIdx w) (a : relationVertexSpace k M α.1) :
    (relationBlockEquiv (relationModuleCRep k M) (relationModuleCRep k M) v w
      ((F'_obj k (relationModuleCRep k M)).toCRep.arrowMap g) α β a).1 =
      MulOpposite.op ((relationGammaRep k).evalPath
        (GPath.single (Q := relationGradedQuiver) (Sum.inl ⟨v, w, g⟩)) α β) • a.1 := by
  rw [relationBlockEquiv_apply]
  change ((relationModuleCRep k M).evalMat (substArrow k g)
    (MatrixSpace.single (k := k) v α.1 (relationCoord v α) a) β.1 (relationCoord w β)).1 = _
  rw [CRep.evalMat_single, relationModuleCRep_evalPoly, relationGamma_evalPath_single]
  rfl

end ModuleAction

private theorem cellDerivPath_single_cell {T : FreeGradedQuiverDGA k}
    {B₁ B₂ : DifferentialGradedAlgebra.{u, u} k}
    (R₁ : MatrixRep T B₁) (R₂ : MatrixRep T B₂)
    (g : T.G) (α : R₁.Idx (T.src g)) (β : R₂.Idx (T.tgt g)) :
    cellDerivPath R₁ R₂ (GPath.single (Q := T.toFreeGradedQuiver) g) α β =
      cell1 (R_L := R₁) (R_R := R₂) g α β (R₁.idem α).val (R₂.idem β).val := by
  simp only [GPath.single, cellDerivPath, MatrixRep.evalPath_nil, cellLeftSMul_zero_right,
    Finset.sum_const_zero, smul_zero, add_zero]
  rw [Finset.sum_eq_single β]
  · rw [ite_eq_left rfl]
  · intro γ _ hγ
    rw [ite_eq_right hγ, cell1_zero_right]
  · simp

/-- The derivative of a path with its two outside copy indices fixed. -/
abbrev relationGammaPathDerivative {v w : Vertex} (p : CPath m₀ v w)
    (α : RelationCopyIdx v) (β : RelationCopyIdx w) :=
  cellDeriv (relationGammaRep k) (relationGammaRep k) v w α β
    (PathAlg.ofPath (relationOrdinaryPath p))

private theorem relationGammaPathDerivative_cons {u v w : Vertex} (g : CArrow m₀ v w)
    (p : CPath m₀ u v) (α : RelationCopyIdx u) (β : RelationCopyIdx w) :
    relationGammaPathDerivative k (.cons g p) α β =
      (∑ γ : RelationCopyIdx v, cellRightAct k
        ((relationGammaRep k).evalPath (GPath.single (Q := relationGradedQuiver) (Sum.inl ⟨v, w, g⟩)) γ β)
        (relationGammaPathDerivative k p α γ)) +
      ∑ γ : RelationCopyIdx v, cellLeftSMul
        ((relationGammaRep k).evalPath (relationOrdinaryPath p) α γ)
        (cell1 (R_L := relationGammaRep k) (R_R := relationGammaRep k)
          (Sum.inl ⟨v, w, g⟩) γ β (relationVertex k γ.1) (relationVertex k β.1)) := by
  rw [show relationGammaPathDerivative k (.cons g p) α β =
      cellDerivPath (relationGammaRep k) (relationGammaRep k) (relationOrdinaryPath (.cons g p)) α β from
        cellDeriv_ofPath _ _ _ _ _]
  rw [relationOrdinaryPath]
  refine (cellDerivPath_append (relationGammaRep k) (relationGammaRep k)
    (relationOrdinaryPath p) (GPath.single (Q := relationGradedQuiver) (Sum.inl ⟨v, w, g⟩)) α β).trans ?_
  simp only [degree_relationOrdinaryPath, Int.negOnePow_zero, Units.val_one, one_zsmul]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl (fun γ _ ↦ ?_)
    exact congrArg (cellRightAct k (R₁ := relationGammaRep k) (R₂ := relationGammaRep k)
      ((relationGammaRep k).evalPath (GPath.single (Q := relationGradedQuiver) (Sum.inl ⟨v, w, g⟩)) γ β))
      (cellDeriv_ofPath (relationGammaRep k) (relationGammaRep k) (relationOrdinaryPath p) α γ).symm
  · refine Finset.sum_congr rfl (fun γ _ ↦ ?_)
    apply congrArg (cellLeftSMul ((relationGammaRep k).evalPath (relationOrdinaryPath p) α γ))
    exact (cellDerivPath_single_cell k (relationGammaRep k) (relationGammaRep k)
      (Sum.inl ⟨v, w, g⟩) γ β).trans (congrArg₂
        (cell1 (R_L := relationGammaRep k) (R_R := relationGammaRep k) (Sum.inl ⟨v, w, g⟩) γ β)
        (relationGammaRep_idem k v γ) (relationGammaRep_idem k w β))

private abbrev gammaArrowFunctional (k : Type u) [Field k] :=
  Module.Dual k ((cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading (-1))

private abbrev gammaVariationPathBlock (f : gammaArrowFunctional k) {u v : Vertex} (p : CPath m₀ u v)
    (α : RelationCopyIdx u) (β : RelationCopyIdx v) :=
  relationBlockEquiv (X₀).toCRep (Y₀).toCRep u v
    (evalPathDeriv k (X₁).toCRep (Y₁).toCRep (relationGammaDualOne k f) p) α β

private theorem relationGammaVariationBlock_apply (f : gammaArrowFunctional k)
    {v w : Vertex} (g : CArrow m₀ v w) (α : RelationCopyIdx v) (β : RelationCopyIdx w) :
    relationBlockEquiv (X₀).toCRep (Y₀).toCRep v w (relationGammaDualOne k f g) α β =
      relationGammaDualOneBlocks k f ⟨⟨v, w, g⟩, α, β⟩ := by
  have h := (relationVariationBlockEquiv k (X₀).toCRep (Y₀).toCRep).apply_symm_apply
    (relationGammaDualOneBlocks k f)
  exact congrFun h ⟨⟨v, w, g⟩, α, β⟩

private theorem gammaVariationPathBlock_cons (f : gammaArrowFunctional k)
    {u v w : Vertex} (g : CArrow m₀ v w) (p : CPath m₀ u v)
    (α : RelationCopyIdx u) (β : RelationCopyIdx w) (a : (X₀).X α.1) :
    gammaVariationPathBlock k f (.cons g p) α β a =
      (∑ γ : RelationCopyIdx v, relationBlockEquiv (Y₀).toCRep (Y₀).toCRep v w
        ((Y₁).arrowMap g) γ β (gammaVariationPathBlock k f p α γ a)) +
      ∑ γ : RelationCopyIdx v, relationGammaDualOneBlocks k f ⟨⟨v, w, g⟩, γ, β⟩
        (relationBlockEquiv (X₀).toCRep (X₀).toCRep u v ((X₁).toCRep.evalPath p) α γ a) := by
  unfold gammaVariationPathBlock
  rw [evalPathDeriv, map_add]
  change relationBlockEquiv (X₀).toCRep (Y₀).toCRep u w
    (((Y₁).arrowMap g).comp (evalPathDeriv k (X₁).toCRep (Y₁).toCRep (relationGammaDualOne k f) p))
      α β a +
    relationBlockEquiv (X₀).toCRep (Y₀).toCRep u w
      ((relationGammaDualOne k f g).comp ((X₁).toCRep.evalPath p)) α β a = _
  rw [relationBlockEquiv_comp_apply, relationBlockEquiv_comp_apply]
  simp only [relationGammaVariationBlock_apply]

/-- Pairing the substituted derivative with an arrow functional evaluates
the corresponding block of the linearized path. -/
private theorem relationGammaDualOne_evalPathDerivative' (f : gammaArrowFunctional k)
    {u w : Vertex} (p : CPath m₀ u w) (α : RelationCopyIdx u) (β : RelationCopyIdx w)
    (a : (X₀).X α.1) (b : leftRegularVertexSpace (relationVertexIdempotents k) β.1) :
    relationInDegreeFunctional k (relationGammaRep k) (relationGammaRep k) (-1) f
        (cellOuterAct k (R₁ := relationGammaRep k) (R₂ := relationGammaRep k) a.1 b.1 (relationGammaPathDerivative k p α β)) =
      ((gammaVariationPathBlock k f p α β a).1 : Module.Dual k (RelationH0 k)) b.1 := by
  induction p with
  | nil =>
    rw [show relationGammaPathDerivative k (.nil : CPath m₀ u u) α β = 0 by
      rw [relationGammaPathDerivative, relationOrdinaryPath]
      exact cellDeriv_ofPath (relationGammaRep k) (relationGammaRep k) (GPath.nil (Q := relationGradedQuiver) u) α β]
    change relationInDegreeFunctional k (relationGammaRep k) (relationGammaRep k) (-1) f
      ((cellOuterLinear k (R₁ := relationGammaRep k) (R₂ := relationGammaRep k) a.1 b.1) 0) = _
    rw [map_zero, map_zero]
    simp only [gammaVariationPathBlock, evalPathDeriv, map_zero, Pi.zero_apply, LinearMap.zero_apply]
    exact (LinearMap.zero_apply (σ₁₂ := RingHom.id k) (M₂ := k) b.1).symm
  | @cons v w g p ih =>
    let c (γ : RelationCopyIdx v) :=
      (relationGammaRep k).evalPath (GPath.single (Q := relationGradedQuiver) (Sum.inl ⟨v, w, g⟩)) γ β
    let d (γ : RelationCopyIdx v) := (relationGammaRep k).evalPath (relationOrdinaryPath p) α γ
    let a' (γ : RelationCopyIdx v) :=
      relationBlockEquiv (X₀).toCRep (X₀).toCRep u v ((X₁).toCRep.evalPath p) α γ a
    have ha' (γ : RelationCopyIdx v) : (a' γ).1 = a.1 * d γ :=
      relationGamma_blockEvalPath k (RelationH0 k) p α γ a
    let b' (γ : RelationCopyIdx v) : leftRegularVertexSpace (relationVertexIdempotents k) γ.1 :=
      ⟨c γ * b.1, (mem_leftRegularVertexSpace (relationVertexIdempotents k) γ.1 _).mpr (by
        rw [← mul_assoc]
        apply congrArg (· * b.1)
        change relationVertex k γ.1 * c γ = c γ
        rw [← relationGammaRep_idem k v γ]
        exact (relationGammaRep k).evalPath_idem_left _ γ β)⟩
    have ha (γ : RelationCopyIdx v) : (a' γ).1 * relationVertex k γ.1 = (a' γ).1 :=
      (mem_relationVertexSpace k (RelationH0 k) γ.1 (a' γ).1).mp (a' γ).2
    have hb : relationVertex k β.1 * b.1 = b.1 :=
      (mem_leftRegularVertexSpace (relationVertexIdempotents k) β.1 b.1).mp b.2
    let E : (Y₀).X β.1 →ₗ[k] k :=
      (LinearMap.applyₗ (R := k) (M₂ := k) b.1).comp
        (relationVertexSpace k (LeftRegularDual k (RelationH0 k)) β.1).subtype
    change relationInDegreeFunctional k (relationGammaRep k) (relationGammaRep k) (-1) f
      ((cellOuterLinear k (R₁ := relationGammaRep k) (R₂ := relationGammaRep k) a.1 b.1)
        (relationGammaPathDerivative k (.cons g p) α β)) =
      E (gammaVariationPathBlock k f (.cons g p) α β a)
    rw [relationGammaPathDerivative_cons, gammaVariationPathBlock_cons]
    simp only [map_add, map_sum]
    apply congrArg₂ (· + ·)
    · refine Finset.sum_congr rfl fun γ _ ↦ ?_
      change relationInDegreeFunctional k (relationGammaRep k) (relationGammaRep k) (-1) f
        (cellOuterAct k a.1 b.1 (cellRightAct k (c γ) (relationGammaPathDerivative k p α γ))) =
        E (relationBlockEquiv (Y₀).toCRep (Y₀).toCRep v w ((Y₁).arrowMap g)
          γ β (gammaVariationPathBlock k f p α γ a))
      rw [cellOuterAct_right]
      change relationInDegreeFunctional k (relationGammaRep k) (relationGammaRep k) (-1) f
        (cellOuterAct k a.1 (b' γ).1 (relationGammaPathDerivative k p α γ)) =
        ((relationBlockEquiv (Y₀).toCRep (Y₀).toCRep v w ((Y₁).arrowMap g)
          γ β (gammaVariationPathBlock k f p α γ a)).1 : Module.Dual k (RelationH0 k)) b.1
      rw [ih γ (b' γ)]
      exact congrArg (fun ψ : LeftRegularDual k (RelationH0 k) ↦ ψ b.1)
        (relationGamma_blockArrowMap k (LeftRegularDual k (RelationH0 k))
          g γ β (gammaVariationPathBlock k f p α γ a)).symm
    · refine Finset.sum_congr rfl fun γ _ ↦ ?_
      change relationInDegreeFunctional k (relationGammaRep k) (relationGammaRep k) (-1) f
        (cellOuterAct k a.1 b.1 (cellLeftSMul (d γ)
          (cell1 (R_L := relationGammaRep k) (R_R := relationGammaRep k) (Sum.inl ⟨v, w, g⟩) γ β
            (relationVertex k γ.1) (relationVertex k β.1)))) =
        ((relationGammaDualOneBlocks k f ⟨⟨v, w, g⟩, γ, β⟩ (a' γ)).1 : Module.Dual k (RelationH0 k)) b.1
      rw [cellOuterAct_left]
      rw [cellOuterAct_cell1 k (R₁ := relationGammaRep k) (R₂ := relationGammaRep k) (Sum.inl ⟨v, w, g⟩) γ β
        (a.1 * d γ) (relationVertex k γ.1) b.1 (relationVertex k β.1)]
      rw [← ha', ha, hb]
      exact (relationGammaDualOneBlocks_eval k f g γ β (a' γ) b).symm

private theorem relationGammaDualOne_evalPolyDerivative (f : gammaArrowFunctional k)
    {u w : Vertex} (p : PathPoly k m₀ u w) (α : RelationCopyIdx u) (β : RelationCopyIdx w)
    (a : (X₀).X α.1) (b : leftRegularVertexSpace (relationVertexIdempotents k) β.1) :
    relationInDegreeFunctional k (relationGammaRep k) (relationGammaRep k) (-1) f
        (cellOuterAct k (R₁ := relationGammaRep k) (R₂ := relationGammaRep k) a.1 b.1
          (cellDeriv (relationGammaRep k) (relationGammaRep k) u w α β (relationOrdinaryPoly k p))) =
      ((relationBlockEquiv (X₀).toCRep (Y₀).toCRep u w
        (evalPolyDeriv k (X₁).toCRep (Y₁).toCRep (relationGammaDualOne k f) p) α β a).1 :
          Module.Dual k (RelationH0 k)) b.1 := by
  classical
  let E : (Y₀).X β.1 →ₗ[k] k :=
    (LinearMap.applyₗ (R := k) (M₂ := k) b.1).comp
      (relationVertexSpace k (LeftRegularDual k (RelationH0 k)) β.1).subtype
  change relationInDegreeFunctional k (relationGammaRep k) (relationGammaRep k) (-1) f
    ((cellOuterLinear k (R₁ := relationGammaRep k) (R₂ := relationGammaRep k) a.1 b.1)
      (cellDeriv (relationGammaRep k) (relationGammaRep k) u w α β (relationOrdinaryPoly k p))) =
    E (relationBlockEquiv (X₀).toCRep (Y₀).toCRep u w
      (evalPolyDeriv k (X₁).toCRep (Y₁).toCRep (relationGammaDualOne k f) p) α β a)
  rw [relationOrdinaryPoly, Finsupp.linearCombination_apply, Finsupp.sum, evalPolyDeriv, Finsupp.sum]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl (fun g _ ↦ ?_)
  exact congrArg (p g • ·) (relationGammaDualOne_evalPathDerivative' k f g α β a b)

private theorem relationGammaD_relCell (r : ARel)
    (α : RelationCopyIdx r.src) (β : RelationCopyIdx r.tgt) (a b : RelationH0 k) :
    cellTotalD (relationGammaRep k) (relationGammaRep k)
        (cell1 (R_L := relationGammaRep k) (R_R := relationGammaRep k) (Sum.inr r) α β a b) =
      - cellOuterAct k (R₁ := relationGammaRep k) (R₂ := relationGammaRep k)
          (a * relationVertex k α.1) (relationVertex k β.1 * b)
          (cellDeriv (relationGammaRep k) (relationGammaRep k) r.src r.tgt α β (relationOrdinaryPoly k (aRelPoly k r))) := by
  refine (cellTotalD_degreeZero_neg_gen k (relationGammaRep k) (relationGammaRep k)
    (Sum.inr r) (by change (-1 : ℤ) ≠ 0; decide) α β a b).trans ?_
  rw [relationGammaRep_idem, relationGammaRep_idem]
  rfl

/-- The dual of the reduced substituted differential is the negative of the
relation-assignment map for variations of the substituted representations. -/
theorem relationGammaDualTwo_differential
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading (-1))) :
    relationGammaDualTwo k (Module.Dual.transpose
      (relationCellDInDegree k (relationGammaRep k) (relationGammaRep k) (-2) (-1) (by decide)) f) =
      - varToRelAssign k (relationGammaDualOne k f) := by
  let B := relationAssignmentBlockEquiv k (X₀).toCRep (Y₀).toCRep
  apply B.injective
  rw [map_neg]
  change B (B.symm (relationGammaDualTwoBlocks k (Module.Dual.transpose
    (relationCellDInDegree k (relationGammaRep k) (relationGammaRep k) (-2) (-1) (by decide)) f))) = _
  rw [LinearEquiv.apply_symm_apply]
  funext i
  rcases i with ⟨r, α, β⟩
  apply LinearMap.ext
  intro a
  apply (relationDualVertexEquiv k β.1).injective
  apply LinearMap.ext
  intro b
  rw [relationDualVertexEquiv_apply, relationDualVertexEquiv_apply, relationGammaDualTwoBlocks_eval,
    relationCellDInDegree_dual_apply]
  change relationInDegreeFunctional k (relationGammaRep k) (relationGammaRep k) (-1) f
      (cellTotalD (relationGammaRep k) (relationGammaRep k) (cell1 (R_L := relationGammaRep k) (R_R := relationGammaRep k) (Sum.inr r) α β a.1 b.1)) =
    - ((relationBlockEquiv (X₀).toCRep (Y₀).toCRep r.src r.tgt
        (evalPolyDeriv k (X₁).toCRep (Y₁).toCRep (relationGammaDualOne k f) (aRelPoly k r))
        α β a).1 : Module.Dual k (RelationH0 k)) b.1
  have ha : a.1 * relationVertex k α.1 = a.1 :=
    (mem_relationVertexSpace k (RelationH0 k) α.1 a.1).mp a.2
  have hb : relationVertex k β.1 * b.1 = b.1 :=
    (mem_leftRegularVertexSpace (relationVertexIdempotents k) β.1 b.1).mp b.2
  rw [relationGammaD_relCell, ha, hb, map_neg, relationGammaDualOne_evalPolyDerivative]

end GorensteinSymmetry.Part23
