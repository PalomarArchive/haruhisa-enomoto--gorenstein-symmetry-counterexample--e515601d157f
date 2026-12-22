module

public import GorensteinSymmetry.Part23.ReducedProjectives

/-! # The reduced diagonal comparison on relation cells -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1
open DifferentialGradedModule DifferentialGradedAlgebra

universe u

variable (k : Type u) [Field k]

/-- The ordinary quotient map used to reduce the diagonal on both sides. -/
abbrev relationQuotHom : (relationDGA k).toDGA.Hom (degreeZero k (RelationH0 k)) :=
  H0Alg.quotHom (relationDGA k).toDGA (isConnective_freeQuiver (relationDGA k))

/-- The one-copy representation of the relation quiver over its ordinary quotient. -/
abbrev relationReducedRep := MatrixRep.ofHom (relationDGA k) (relationQuotHom k)

/-- The substituted representation after projection to the ordinary quotient. -/
abbrev relationGammaRep := (relationMatrixSubst k).toMatrixRep.map (relationQuotHom k)

theorem relationQuotHom_poly {v w : Vertex} (p : PathPoly k m₀ v w) :
    (relationQuotHom k).toAlgebraHom (relationOrdinaryPoly k p) = relationH0Poly k p := by
  change H0Alg.mkAlgHom (relationDGA k).toDGA (isConnective_freeQuiver (relationDGA k))
    (H0Alg.projZero (relationDGA k).toDGA (relationOrdinaryPoly k p)) =
    H0Alg.mkAlgHom (relationDGA k).toDGA (isConnective_freeQuiver (relationDGA k))
      (relationDegreeZeroPoly k p)
  exact congrArg (H0Alg.mkAlgHom (relationDGA k).toDGA (isConnective_freeQuiver (relationDGA k)))
    (H0Alg.projZero_of_mem_zero (relationDGA k).toDGA (relationOrdinaryPoly_mem_grading k p))

/-- A path in the one-copy reduced representation evaluates to its class
in the ordinary quotient. -/
theorem relationReduced_evalPath_ordinary {v w : Vertex} (p : CPath m₀ v w) :
    (relationReducedRep k).evalPath (relationOrdinaryPath p) PUnit.unit PUnit.unit =
      relationH0Poly k (PathPoly.ofPath p) := by
  rw [← MatrixRep.evalEntry_ofPath,
    MatrixRep.ofHom_evalEntry_of_mem_corner _ _ (PathAlg.ofPath_mem_corner (relationOrdinaryPath p))]
  have hp : relationOrdinaryPoly k (PathPoly.ofPath p) = PathAlg.ofPath (relationOrdinaryPath p) := by
    rw [PathPoly.ofPath, relationOrdinaryPoly_single, one_smul]
  rw [← hp, relationQuotHom_poly]

/-- The corresponding statement for one arrow. -/
theorem relationReduced_evalPath_single {v w : Vertex} (g : CArrow m₀ v w) :
    (relationReducedRep k).evalPath
      (GPath.single (Q := relationGradedQuiver) (Sum.inl ⟨v, w, g⟩)) PUnit.unit PUnit.unit =
      relationH0Poly k (PathPoly.ofArrow g) := by
  simpa only [CPath.single, relationOrdinaryPath, GPath.nil_append, PathPoly.ofArrow] using
    relationReduced_evalPath_ordinary k (CPath.single g)

/-- An ordinary path in the substituted reduced representation evaluates
to the corresponding ordinary matrix entry in the quotient. -/
theorem relationGamma_evalPath_ordinary {v w : Vertex} (p : CPath m₀ v w)
    (α : RelationCopyIdx v) (β : RelationCopyIdx w) :
    (relationGammaRep k).evalPath (relationOrdinaryPath p) α β =
      relationH0Poly k (substPath k p α.1 β.1 (relationCoord v α) (relationCoord w β)) := by
  refine ((relationMatrixSubst k).toMatrixRep.map_evalPath (relationQuotHom k)
    (relationOrdinaryPath p) α β).trans ?_
  change (relationQuotHom k).toAlgebraHom (relationEvalPath k (relationOrdinaryPath p) α β) = _
  rw [relationEvalPath_ordinary, relationQuotHom_poly]

theorem relationGamma_evalPath_single {v w : Vertex} (g : CArrow m₀ v w)
    (α : RelationCopyIdx v) (β : RelationCopyIdx w) :
    (relationGammaRep k).evalPath
      (GPath.single (Q := relationGradedQuiver) (Sum.inl ⟨v, w, g⟩)) α β =
      relationH0Poly k (substArrow k g α.1 β.1 (relationCoord v α) (relationCoord w β)) := by
  refine ((relationMatrixSubst k).toMatrixRep.map_evalPath (relationQuotHom k)
    (GPath.single (Q := relationGradedQuiver) (Sum.inl ⟨v, w, g⟩)) α β).trans ?_
  change (relationQuotHom k).toAlgebraHom
    (relationEvalPath k (GPath.single (Q := relationGradedQuiver) (Sum.inl ⟨v, w, g⟩)) α β) = _
  rw [relationEvalPath_single]
  exact relationQuotHom_poly k _

/-- A vertex or generator label in the one-copy reduced diagonal is the
underlying vertex. -/
theorem relationReducedRep_idem (v : Vertex) :
    ((relationReducedRep k).idem (v := v) PUnit.unit).val = relationVertex k v := by
  have e : relationOrdinaryPoly k (PathPoly.one v) =
      PathAlg.e (Q := relationGradedQuiver) v := by
    simp [PathPoly.one, relationOrdinaryPath, PathAlg.ofPath, PathAlg.e, PathWord.nilWord]
  change (relationQuotHom k).toAlgebraHom (PathAlg.e (Q := relationGradedQuiver) v) = _
  rw [← e]
  exact relationQuotHom_poly k (PathPoly.one v)

/-- The labels in the substituted reduced diagonal are the labels of the
matrix copies. -/
theorem relationGammaRep_idem (v : Vertex) (α : RelationCopyIdx v) :
    ((relationGammaRep k).idem α).val = relationVertex k α.1 :=
  relationReducedRep_idem k α.1

/-- The derivative of a single generator in the ordinary reduced diagonal
is its own cell, with the two vertex idempotents as coefficients. -/
theorem relationCellDeriv_gen (g : RelationGenerator) :
    cellDeriv (relationReducedRep k) (relationReducedRep k)
      (relationGradedQuiver.src g) (relationGradedQuiver.tgt g) PUnit.unit PUnit.unit
      (PathAlg.gen g) =
      cell1 (R_L := relationReducedRep k) (R_R := relationReducedRep k) g PUnit.unit PUnit.unit
        (relationVertex k (relationGradedQuiver.src g)) (relationVertex k (relationGradedQuiver.tgt g)) := by
  let R := relationReducedRep k
  change cellDeriv R R _ _ PUnit.unit PUnit.unit
      (PathAlg.ofPath (GPath.single (Q := relationGradedQuiver) g)) = _
  rw [cellDeriv_ofPath]
  simp only [GPath.single, cellDerivPath, MatrixRep.evalPath_nil, Finset.univ_unique,
    Finset.sum_singleton, cellLeftSMul_zero_right, smul_zero, add_zero]
  exact congrArg₂ (cell1 (R_L := R) (R_R := R) g PUnit.unit PUnit.unit)
    (relationReducedRep_idem k _) (relationReducedRep_idem k _)

/-- Differentiating a linear combination of relation symbols gives the same
linear combination of relation cells. -/
theorem relationCellDeriv_symbolPoly {v w : Vertex} (p : RelPoly k v w) :
    cellDeriv (relationReducedRep k) (relationReducedRep k) v w PUnit.unit PUnit.unit
      (relationSymbolPoly k p) =
      ∑ r ∈ p.support, p r •
        cell1 (R_L := relationReducedRep k) (R_R := relationReducedRep k) (Sum.inr r.1)
          PUnit.unit PUnit.unit (relationVertex k r.1.src) (relationVertex k r.1.tgt) := by
  classical
  rw [relationSymbolPoly, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨r, rfl, rfl⟩ _
  rw [map_smul]
  exact congrArg ((p ⟨r, rfl, rfl⟩) • ·) (relationCellDeriv_gen k (Sum.inr r))

/-- Apply a right coefficient to an element of the cell module. -/
abbrev cellRightAct {T : FreeGradedQuiverDGA k}
    {B₁ B₂ : DifferentialGradedAlgebra.{u, u} k}
    {R₁ : MatrixRep T B₁} {R₂ : MatrixRep T B₂}
    (b : B₂.A) (x : CellCarrier T R₁ R₂) : CellCarrier T R₁ R₂ := MulOpposite.op b • x

/-- Apply the two outside coefficients to an element of the cell module. -/
abbrev cellOuterAct {T : FreeGradedQuiverDGA k}
    {B₁ B₂ : DifferentialGradedAlgebra.{u, u} k}
    {R₁ : MatrixRep T B₁} {R₂ : MatrixRep T B₂}
    (a : B₁.A) (b : B₂.A) (x : CellCarrier T R₁ R₂) : CellCarrier T R₁ R₂ :=
  cellLeftSMul a (MulOpposite.op b • x)

@[expose] def cellOuterLinear {T : FreeGradedQuiverDGA k}
    {B₁ B₂ : DifferentialGradedAlgebra.{u, u} k}
    {R₁ : MatrixRep T B₁} {R₂ : MatrixRep T B₂}
    (a : B₁.A) (b : B₂.A) : CellCarrier T R₁ R₂ →ₗ[k] CellCarrier T R₁ R₂ where
  toFun := cellOuterAct k a b
  map_add' x y := by
    change cellLeftSMul a (MulOpposite.op b • (x + y)) =
      cellLeftSMul a (MulOpposite.op b • x) + cellLeftSMul a (MulOpposite.op b • y)
    rw [smul_add, cellLeftSMul_add]
  map_smul' c x := by
    change cellLeftSMul a (MulOpposite.op b • (c • x)) = c • cellLeftSMul a (MulOpposite.op b • x)
    rw [smul_comm (MulOpposite.op b) c, cellLeftSMul_smul_right]

theorem cellOuterAct_right {T : FreeGradedQuiverDGA k}
    {B₁ B₂ : DifferentialGradedAlgebra.{u, u} k}
    {R₁ : MatrixRep T B₁} {R₂ : MatrixRep T B₂}
    (a : B₁.A) (b c : B₂.A) (x : CellCarrier T R₁ R₂) :
    cellOuterAct k a b (cellRightAct k c x) = cellOuterAct k a (c * b) x := by
  unfold cellOuterAct cellRightAct
  rw [← mul_smul, ← MulOpposite.op_mul]

theorem cellOuterAct_left {T : FreeGradedQuiverDGA k}
    {B₁ B₂ : DifferentialGradedAlgebra.{u, u} k}
    {R₁ : MatrixRep T B₁} {R₂ : MatrixRep T B₂}
    (a c : B₁.A) (b : B₂.A) (x : CellCarrier T R₁ R₂) :
    cellOuterAct k a b (cellLeftSMul c x) = cellOuterAct k (a * c) b x := by
  unfold cellOuterAct
  rw [← cellLeftSMul_comm_right c, ← cellLeftSMul_mul]

theorem cellOuterAct_cell1 {T : FreeGradedQuiverDGA k}
    {B₁ B₂ : DifferentialGradedAlgebra.{u, u} k}
    {R₁ : MatrixRep T B₁} {R₂ : MatrixRep T B₂}
    (g : T.G) (α : R₁.Idx (T.src g)) (β : R₂.Idx (T.tgt g))
    (a a' : B₁.A) (b b' : B₂.A) :
    cellOuterAct k a b (cell1 (R_L := R₁) (R_R := R₂) g α β a' b') =
      cell1 (R_L := R₁) (R_R := R₂) g α β (a * a') (b' * b) := by
  change cellLeftSMul a (MulOpposite.op b • cell1 g α β a' b') = _
  rw [cellRightSMul_cell1, cellLeftSMul_cell1]

/-- In degree minus two, the diagonal comparison uses exactly the
coefficients of the substitution on relation symbols. -/
theorem relationReducedComparison_cell
    (r : ARel) (α : RelationCopyIdx r.src) (β : RelationCopyIdx r.tgt) (a b : RelationH0 k) :
    (relationMatrixSubst k).diagComparisonLin (relationQuotHom k) (relationQuotHom k)
        (cell1 (R_L := relationGammaRep k) (R_R := relationGammaRep k) (Sum.inr r) α β a b) =
      let p := substRel k r α.1 β.1 (relationCoord r.src α) (relationCoord r.tgt β)
      cellOuterAct k (R₁ := relationReducedRep k) (R₂ := relationReducedRep k) a b (
        ∑ s ∈ p.support, p s •
          cell1 (R_L := relationReducedRep k) (R_R := relationReducedRep k) (Sum.inr s.1)
            PUnit.unit PUnit.unit (relationVertex k s.1.src) (relationVertex k s.1.tgt)) := by
  rw [(relationMatrixSubst k).diagComparisonLin_cell1 (relationQuotHom k) (relationQuotHom k) (Sum.inr r) α β a b]
  change cellOuterAct k (R₁ := relationReducedRep k) (R₂ := relationReducedRep k) a b (
    cellDeriv (relationReducedRep k) (relationReducedRep k) α.1 β.1 PUnit.unit PUnit.unit
      (relationSymbolPoly k (substRel k r α.1 β.1 (relationCoord r.src α) (relationCoord r.tgt β)))) = _
  rw [relationCellDeriv_symbolPoly]

/-- On an individual pure tensor in the degree-minus-two term the
comparison is the linear combination prescribed by the relation matrix. -/
theorem relationReducedComparison_pure
    (r : ARel) (α : RelationCopyIdx r.src) (β : RelationCopyIdx r.tgt) (a b : RelationH0 k)
    (ha : a * relationVertex k α.1 = a) (hb : relationVertex k β.1 * b = b) :
    (relationMatrixSubst k).diagComparisonLin (relationQuotHom k) (relationQuotHom k)
        (cell1 (R_L := relationGammaRep k) (R_R := relationGammaRep k) (Sum.inr r) α β a b) =
      let p := substRel k r α.1 β.1 (relationCoord r.src α) (relationCoord r.tgt β)
      ∑ s ∈ p.support, p s • cell1 (R_L := relationReducedRep k) (R_R := relationReducedRep k)
        (Sum.inr s.1) PUnit.unit PUnit.unit a b := by
  rw [relationReducedComparison_cell]
  let p := substRel k r α.1 β.1 (relationCoord r.src α) (relationCoord r.tgt β)
  change cellOuterLinear k (R₁ := relationReducedRep k) (R₂ := relationReducedRep k) a b
    (∑ s ∈ p.support, p s • cell1 (R_L := relationReducedRep k) (R_R := relationReducedRep k)
      (Sum.inr s.1) PUnit.unit PUnit.unit (relationVertex k s.1.src) (relationVertex k s.1.tgt)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul]
  change p s • cellOuterAct k a b (cell1 (R_L := relationReducedRep k) (R_R := relationReducedRep k)
    (Sum.inr s.1) PUnit.unit PUnit.unit (relationVertex k s.1.src) (relationVertex k s.1.tgt)) = _
  rw [cellOuterAct_cell1, s.2.1, s.2.2, ha, hb]

private theorem matGen_eq_zero_of_neg {A : Type u} [Ring A] [Algebra k A]
    {T : FreeGradedQuiverDGA k} (R : MatrixRep T (degreeZero k A))
    (g : T.G) (hg : T.deg g ≠ 0) (α : R.Idx (T.src g)) (β : R.Idx (T.tgt g)) :
    R.matGen g α β = 0 := by
  have h := R.matGen_mem g α β
  simpa [degreeZero, degreeZeroGrading, hg] using h

/-- Over degree-zero coefficients, the differential of a negative generator
cell is minus the derivative of the generator's differential. -/
theorem cellTotalD_degreeZero_neg_gen {A : Type u} [Ring A] [Algebra k A]
    {T : FreeGradedQuiverDGA k} (R₁ R₂ : MatrixRep T (degreeZero k A))
    (g : T.G) (hg : T.deg g ≠ 0) (α : R₁.Idx (T.src g)) (β : R₂.Idx (T.tgt g))
    (a b : (degreeZero k A).A) :
    cellTotalD R₁ R₂ (cell1 (R_L := R₁) (R_R := R₂) g α β a b) =
      - cellOuterAct k (a * (R₁.idem α).val) ((R₂.idem β).val * b)
        (cellDeriv R₁ R₂ (T.src g) (T.tgt g) α β (T.dGen g)) := by
  have ha : a ∈ (degreeZero k A).grading 0 := by simp [degreeZero, degreeZeroGrading]
  simp only [cellTotalD, LinearMap.add_apply, cellDiagD_cell1 R₁ R₂ g α β ha,
    cellTwist_cell1 R₁ R₂ g α β ha, cellPhi_cell1 R₁ R₂ g α β ha, Int.negOnePow_zero, Units.val_one,
    one_zsmul, neg_smul, degreeZero, LinearMap.zero_apply, cell1_zero_left, cell1_zero_right,
    matGen_eq_zero_of_neg k R₁ g hg, matGen_eq_zero_of_neg k R₂ g hg, mul_zero, zero_mul,
    cell0_zero_left, cell0_zero_right, Finset.sum_const_zero, sub_zero, smul_zero, zero_add, add_zero]

/-- The differential from the ordinary relation cell reads the displayed
relation polynomial. -/
theorem relationReducedD_relCell (r : ARel) (a b : RelationH0 k) :
    cellTotalD (relationReducedRep k) (relationReducedRep k)
        (cell1 (R_L := relationReducedRep k) (R_R := relationReducedRep k)
          (Sum.inr r) PUnit.unit PUnit.unit a b) =
      - cellOuterAct k (R₁ := relationReducedRep k) (R₂ := relationReducedRep k)
          (a * relationVertex k r.src) (relationVertex k r.tgt * b)
          (cellDeriv (relationReducedRep k) (relationReducedRep k) r.src r.tgt
            PUnit.unit PUnit.unit (relationOrdinaryPoly k (aRelPoly k r))) := by
  exact (cellTotalD_degreeZero_neg_gen k (relationReducedRep k) (relationReducedRep k)
    (Sum.inr r) (by change (-1 : ℤ) ≠ 0; decide) PUnit.unit PUnit.unit a b).trans (by
      rw [relationReducedRep_idem, relationReducedRep_idem]
      rfl)

/-- The projective specification for a degree of the reduced relation diagonal. -/
abbrev relationDiagSpec (n : ℤ) : ProjSpec :=
  cellSpec k (relationReducedRep k) (relationReducedRep k) n (fun v _ ↦ v) (fun v _ ↦ v)

/-- The projective specification for a degree of the substituted reduced relation diagonal. -/
abbrev relationGammaSpec (n : ℤ) : ProjSpec :=
  cellSpec k (relationGammaRep k) (relationGammaRep k) n (fun _ α ↦ α.1) (fun _ β ↦ β.1)

/-- Identify the ordinary reduced term with its projective specification. -/
@[expose] def relationDiagProjEquiv (n : ℤ) :
    (cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading n ≃ₗ[k]
      (∀ i : (relationDiagSpec k n).Idx,
        ((relationVertexIdempotents k).elemProj ((relationDiagSpec k n).src i)
          ((relationDiagSpec k n).tgt i)).restrictScalars k) :=
  cellGradingProjEquiv k (relationReducedRep k) (relationReducedRep k) n (relationVertexIdempotents k)
    (fun v _ ↦ v) (fun v _ ↦ v) (fun v _ ↦ relationReducedRep_idem k v)
    (fun v _ ↦ relationReducedRep_idem k v)

/-- Identify the substituted reduced term with its projective specification. -/
@[expose] def relationGammaProjEquiv (n : ℤ) :
    (cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading n ≃ₗ[k]
      (∀ i : (relationGammaSpec k n).Idx,
        ((relationVertexIdempotents k).elemProj ((relationGammaSpec k n).src i)
          ((relationGammaSpec k n).tgt i)).restrictScalars k) :=
  cellGradingProjEquiv k (relationGammaRep k) (relationGammaRep k) n (relationVertexIdempotents k)
    (fun _ α ↦ α.1) (fun _ β ↦ β.1) (relationGammaRep_idem k) (relationGammaRep_idem k)

end GorensteinSymmetry.Part23
