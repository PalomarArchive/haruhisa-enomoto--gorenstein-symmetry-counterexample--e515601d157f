module

public import GorensteinSymmetry.Part23.ReducedArrowDual
public import GorensteinSymmetry.Part1.RelationComparison

/-! # Differentiating ordinary paths in the reduced diagonal -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

/-- An ordinary basis path differentiated in the one-copy reduced diagonal. -/
abbrev relationPathDerivative {v w : Vertex} (p : CPath m₀ v w) :=
  cellDeriv (relationReducedRep k) (relationReducedRep k) v w PUnit.unit PUnit.unit
    (PathAlg.ofPath (relationOrdinaryPath p))

private theorem relationPathDerivative_cons {u v w : Vertex} (g : CArrow m₀ v w)
    (p : CPath m₀ u v) :
    relationPathDerivative k (.cons g p) =
      cellRightAct k (relationH0Poly k (PathPoly.ofArrow g)) (relationPathDerivative k p) +
      cellLeftSMul (relationH0Poly k (PathPoly.ofPath p))
        (cell1 (R_L := relationReducedRep k) (R_R := relationReducedRep k)
          (Sum.inl ⟨v, w, g⟩) PUnit.unit PUnit.unit (relationVertex k v) (relationVertex k w)) := by
  change cellDeriv (relationReducedRep k) (relationReducedRep k) u w PUnit.unit PUnit.unit
    (PathAlg.ofPath (relationOrdinaryPath (.cons g p))) = _
  rw [cellDeriv_ofPath, relationOrdinaryPath, cellDerivPath_append]
  simp only [Finset.univ_unique, Finset.sum_singleton, degree_relationOrdinaryPath,
    Int.negOnePow_zero, Units.val_one, one_zsmul]
  rw [relationReduced_evalPath_ordinary, relationReduced_evalPath_single]
  rw [← cellDeriv_ofPath (relationReducedRep k) (relationReducedRep k) (relationOrdinaryPath p)]
  rw [← cellDeriv_ofPath (relationReducedRep k) (relationReducedRep k)
    (GPath.single (Q := relationGradedQuiver) (Sum.inl ⟨v, w, g⟩))]
  rw [show PathAlg.ofPath (k := k) (GPath.single (Q := relationGradedQuiver) (Sum.inl ⟨v, w, g⟩)) =
    PathAlg.gen (Sum.inl ⟨v, w, g⟩) from rfl, relationCellDeriv_gen]

/-- Pairing the differentiated path with the arrow functional is the
linearized path evaluation of its variation. -/
theorem relationReducedDualOne_evalPathDerivative
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading (-1)))
    {u w : Vertex} (p : CPath m₀ u w) (a : (relationRegularRep k).X u)
    (b : leftRegularVertexSpace (relationVertexIdempotents k) w) :
    relationInDegreeFunctional k (relationReducedRep k) (relationReducedRep k) (-1) f
        (cellOuterAct k (R₁ := relationReducedRep k) (R₂ := relationReducedRep k)
          a.1 b.1 (relationPathDerivative k p)) =
      ((evalPathDeriv k (relationRegularRep k).toCRep (relationDualRep k).toCRep
        (relationReducedDualOne k f) p a).1 : Module.Dual k (RelationH0 k)) b.1 := by
  induction p with
  | nil =>
    change relationInDegreeFunctional k (relationReducedRep k) (relationReducedRep k) (-1) f
      (cellOuterAct k a.1 b.1 (cellDeriv (relationReducedRep k) (relationReducedRep k) u u
        PUnit.unit PUnit.unit (PathAlg.ofPath (relationOrdinaryPath (.nil : CPath m₀ u u))))) = _
    rw [relationOrdinaryPath, cellDeriv_ofPath, cellDerivPath]
    change relationInDegreeFunctional k (relationReducedRep k) (relationReducedRep k) (-1) f
      ((cellOuterLinear k (R₁ := relationReducedRep k) (R₂ := relationReducedRep k) a.1 b.1) 0) = _
    rw [map_zero, map_zero]
    simp only [evalPathDeriv, LinearMap.zero_apply]
    exact (LinearMap.zero_apply (σ₁₂ := RingHom.id k) (M₂ := k) b.1).symm
  | @cons v w g p ih =>
    let c := relationH0Poly k (PathPoly.ofArrow g)
    let d := relationH0Poly k (PathPoly.ofPath p)
    let a' := (relationRegularRep k).toCRep.evalPath p a
    have ha' : a'.1 = a.1 * d := by
      exact congrArg (fun F ↦ (F a).1) (relationModuleCRep_evalPath k (RelationH0 k) p)
    let b' : leftRegularVertexSpace (relationVertexIdempotents k) v :=
      ⟨c * b.1, (mem_leftRegularVertexSpace (relationVertexIdempotents k) v _).mpr (by
        rw [← mul_assoc]
        exact congrArg (· * b.1) (relationVertex_mul_path k (PathPoly.ofArrow g)))⟩
    have ha : a'.1 * relationVertex k v = a'.1 :=
      (mem_relationVertexSpace k (RelationH0 k) v a'.1).mp a'.2
    have hb : relationVertex k w * b.1 = b.1 :=
      (mem_leftRegularVertexSpace (relationVertexIdempotents k) w b.1).mp b.2
    rw [relationPathDerivative_cons]
    change relationInDegreeFunctional k (relationReducedRep k) (relationReducedRep k) (-1) f
      ((cellOuterLinear k (R₁ := relationReducedRep k) (R₂ := relationReducedRep k) a.1 b.1)
        (cellRightAct k c (relationPathDerivative k p) +
          cellLeftSMul d (cell1 (R_L := relationReducedRep k) (R_R := relationReducedRep k)
            (Sum.inl ⟨v, w, g⟩) PUnit.unit PUnit.unit (relationVertex k v) (relationVertex k w)))) = _
    rw [map_add, map_add]
    change relationInDegreeFunctional k (relationReducedRep k) (relationReducedRep k) (-1) f
      (cellOuterAct k a.1 b.1 (cellRightAct k c (relationPathDerivative k p))) +
        relationInDegreeFunctional k (relationReducedRep k) (relationReducedRep k) (-1) f
        (cellOuterAct k a.1 b.1 (cellLeftSMul d
          (cell1 (R_L := relationReducedRep k) (R_R := relationReducedRep k)
            (Sum.inl ⟨v, w, g⟩) PUnit.unit PUnit.unit (relationVertex k v) (relationVertex k w)))) = _
    rw [cellOuterAct_right, cellOuterAct_left, cellOuterAct_cell1, ← ha', ha, hb]
    change relationInDegreeFunctional k (relationReducedRep k) (relationReducedRep k) (-1) f
      (cellOuterAct k a.1 b'.1 (relationPathDerivative k p)) + _ = _
    rw [ih b', ← relationReducedDualOne_eval k f g a' b]
    rw [evalPathDeriv]
    rfl

/-- Pairing the differentiated path polynomial with the arrow functional is
the linearized polynomial evaluation of its variation. -/
theorem relationReducedDualOne_evalPolyDerivative
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading (-1)))
    {u w : Vertex} (p : PathPoly k m₀ u w) (a : (relationRegularRep k).X u)
    (b : leftRegularVertexSpace (relationVertexIdempotents k) w) :
    relationInDegreeFunctional k (relationReducedRep k) (relationReducedRep k) (-1) f
        (cellOuterAct k (R₁ := relationReducedRep k) (R₂ := relationReducedRep k) a.1 b.1
          (cellDeriv (relationReducedRep k) (relationReducedRep k) u w PUnit.unit PUnit.unit
            (relationOrdinaryPoly k p))) =
      ((evalPolyDeriv k (relationRegularRep k).toCRep (relationDualRep k).toCRep
        (relationReducedDualOne k f) p a).1 : Module.Dual k (RelationH0 k)) b.1 := by
  classical
  let E : (relationDualRep k).X w →ₗ[k] k :=
    (LinearMap.applyₗ (R := k) (M₂ := k) b.1).comp
      (relationVertexSpace k (LeftRegularDual k (RelationH0 k)) w).subtype
  change relationInDegreeFunctional k (relationReducedRep k) (relationReducedRep k) (-1) f
    ((cellOuterLinear k (R₁ := relationReducedRep k) (R₂ := relationReducedRep k) a.1 b.1)
      (cellDeriv (relationReducedRep k) (relationReducedRep k) u w PUnit.unit PUnit.unit
        (relationOrdinaryPoly k p))) =
    E (evalPolyDeriv k (relationRegularRep k).toCRep (relationDualRep k).toCRep
      (relationReducedDualOne k f) p a)
  rw [relationOrdinaryPoly, Finsupp.linearCombination_apply, Finsupp.sum, evalPolyDeriv, Finsupp.sum]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl (fun g _ ↦ ?_)
  exact congrArg (p g • ·) (relationReducedDualOne_evalPathDerivative k f g a b)

/-- The reduced differential between two homogeneous cell terms. -/
@[expose] def relationCellDInDegree
    (R₁ R₂ : MatrixRep (relationDGA k) (DifferentialGradedAlgebra.degreeZero k (RelationH0 k)))
    (n m : ℤ) (h : n + 1 = m) : (cellRightModule (relationDGA k) R₁ R₂).grading n →ₗ[k]
      (cellRightModule (relationDGA k) R₁ R₂).grading m :=
  let M := cellRightModule (relationDGA k) R₁ R₂
  (M.d.comp (M.grading n).subtype).codRestrict _ (fun x ↦ h ▸ M.d_mem n x.1 x.2)

theorem relationCellDInDegree_dual_apply
    (R₁ R₂ : MatrixRep (relationDGA k) (DifferentialGradedAlgebra.degreeZero k (RelationH0 k)))
    (n m : ℤ) (h : n + 1 = m) (f : Module.Dual k ((cellRightModule (relationDGA k) R₁ R₂).grading m))
    (x : (cellRightModule (relationDGA k) R₁ R₂).grading n) :
    Module.Dual.transpose (relationCellDInDegree k R₁ R₂ n m h) f x =
      relationInDegreeFunctional k R₁ R₂ m f (cellTotalD R₁ R₂ x.1) := by
  exact (relationInDegreeFunctional_apply_of_mem k R₁ R₂ m f _
    (h ▸ (cellRightModule (relationDGA k) R₁ R₂).d_mem n x.1 x.2)).symm

/-- The dual of the reduced ordinary differential from relation cells to
arrow cells is the negative of the relation-assignment map on variations. -/
theorem relationReducedDualTwo_differential
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading (-1))) :
    relationReducedDualTwo k (Module.Dual.transpose
      (relationCellDInDegree k (relationReducedRep k) (relationReducedRep k) (-2) (-1) (by decide)) f) =
      - varToRelAssign k (relationReducedDualOne k f) := by
  funext r
  apply LinearMap.ext
  intro a
  apply (relationDualVertexEquiv k r.tgt).injective
  apply LinearMap.ext
  intro b
  rw [relationDualVertexEquiv_apply, relationDualVertexEquiv_apply, relationReducedDualTwo_eval,
    relationCellDInDegree_dual_apply]
  change relationInDegreeFunctional k (relationReducedRep k) (relationReducedRep k) (-1) f
    (cellTotalD (relationReducedRep k) (relationReducedRep k)
      (cell1 (R_L := relationReducedRep k) (R_R := relationReducedRep k)
        (Sum.inr r) PUnit.unit PUnit.unit a.1 b.1)) = _
  have ha : a.1 * relationVertex k r.src = a.1 :=
    (mem_relationVertexSpace k (RelationH0 k) r.src a.1).mp a.2
  have hb : relationVertex k r.tgt * b.1 = b.1 :=
    (mem_leftRegularVertexSpace (relationVertexIdempotents k) r.tgt b.1).mp b.2
  rw [relationReducedD_relCell, ha, hb, map_neg, relationReducedDualOne_evalPolyDerivative]
  rfl

/-- On the degree-minus-one term, the dual comparison differentiates the
substituted arrow entry. -/
theorem relationReducedDualOne_mapBlocks
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading (-1)))
    {v w : Vertex} (g : CArrow m₀ v w) (α : RelationCopyIdx v) (β : RelationCopyIdx w) :
    relationGammaDualOneBlocks k (Module.Dual.transpose (relationReducedMapInDegree k (-1)) f)
      ⟨⟨v, w, g⟩, α, β⟩ =
      evalPolyDeriv k (relationRegularRep k).toCRep (relationDualRep k).toCRep (relationReducedDualOne k f)
        (substArrow k g α.1 β.1 (relationCoord v α) (relationCoord w β)) := by
  apply LinearMap.ext
  intro a
  apply (relationDualVertexEquiv k β.1).injective
  apply LinearMap.ext
  intro b
  rw [relationDualVertexEquiv_apply, relationDualVertexEquiv_apply, relationGammaDualOneBlocks_eval]
  let h : RelationGenerator := Sum.inl ⟨v, w, g⟩
  let x := cell1 (R_L := relationGammaRep k) (R_R := relationGammaRep k) h α β a.1 b.1
  have hx : x ∈ (cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading (-1) :=
    cell1_mem_grading_degreeZero k (relationGammaRep k) (relationGammaRep k) h α β a.1 b.1
  rw [relationInDegreeFunctional_apply_of_mem k (relationGammaRep k) (relationGammaRep k) (-1)
    (Module.Dual.transpose (relationReducedMapInDegree k (-1)) f) x hx]
  let S := relationMatrixSubst k
  rw [Module.Dual.transpose_apply, LinearMap.comp_apply]
  change f ⟨S.diagComparisonLin (relationQuotHom k) (relationQuotHom k) x, _⟩ = _
  have hx' : S.diagComparisonLin (relationQuotHom k) (relationQuotHom k) x ∈
      (cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading (-1) :=
    S.diagComparisonLin_mem_grading (relationQuotHom k) (relationQuotHom k) (-1) x hx
  refine (relationInDegreeFunctional_apply_of_mem k (relationReducedRep k) (relationReducedRep k)
    (-1) f _ hx').symm.trans ?_
  dsimp only [x]
  rw [S.diagComparisonLin_cell1 (relationQuotHom k) (relationQuotHom k) h α β a.1 b.1]
  exact relationReducedDualOne_evalPolyDerivative k f _ a b

/-- Under the identification with variations the dual comparison is the
linearized substitution. -/
theorem relationGammaDualOne_map
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading (-1))) :
    @Eq (CVariation k (F'_obj k (relationRegularRep k).toCRep).toCRep
      (F'_obj k (relationDualRep k).toCRep).toCRep)
      (relationGammaDualOne k (Module.Dual.transpose (relationReducedMapInDegree k (-1)) f))
      (F'_variationFun k (relationRegularRep k).toCRep (relationDualRep k).toCRep (relationReducedDualOne k f)) := by
  let B := relationVariationBlockEquiv k (relationRegularRep k).toCRep (relationDualRep k).toCRep
  apply B.injective
  unfold relationGammaDualOne
  change B (B.symm (relationGammaDualOneBlocks k (Module.Dual.transpose (relationReducedMapInDegree k (-1)) f))) = _
  rw [LinearEquiv.apply_symm_apply]
  funext i
  rcases i with ⟨⟨v, w, g⟩, α, β⟩
  exact (relationReducedDualOne_mapBlocks k f g α β).trans
    (relationBlockEquiv_variationFun (relationRegularRep k).toCRep (relationDualRep k).toCRep
      (relationReducedDualOne k f) g α β).symm

end GorensteinSymmetry.Part23
