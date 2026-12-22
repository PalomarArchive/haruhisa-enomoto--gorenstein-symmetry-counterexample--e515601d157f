module

public import GorensteinSymmetry.Part23.ReducedVertexDual

/-! # The differential from arrows to vertices -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1
open DifferentialGradedAlgebra

universe u

variable (k : Type u) [Field k]

/-- The two endpoints of a generator cell with zero generator differential
over a degree-zero coefficient algebra. -/
theorem cellTotalD_degreeZero_of_dGen_eq_zero {A : Type u} [Ring A] [Algebra k A]
    {T : FreeGradedQuiverDGA k} (R₁ R₂ : MatrixRep T (degreeZero k A))
    (g : T.G) (hg : T.dGen g = 0) (α : R₁.Idx (T.src g)) (β : R₂.Idx (T.tgt g))
    (a b : (degreeZero k A).A) :
    cellTotalD R₁ R₂ (cell1 (R_L := R₁) (R_R := R₂) g α β a b) =
      (∑ γ : R₁.Idx (T.tgt g), cell0 (R_L := R₁) (R_R := R₂)
        (T.tgt g) γ β (a * R₁.matGen g α γ) b) -
      ∑ γ : R₂.Idx (T.src g), cell0 (R_L := R₁) (R_R := R₂)
        (T.src g) α γ a (R₂.matGen g γ β * b) := by
  have ha : a ∈ (degreeZero k A).grading 0 := by simp [degreeZero, degreeZeroGrading]
  simp only [cellTotalD, LinearMap.add_apply, cellDiagD_cell1 R₁ R₂ g α β ha,
    cellTwist_cell1 R₁ R₂ g α β ha, cellPhi_cell1 R₁ R₂ g α β ha, hg, map_zero, smul_zero,
    degreeZero, LinearMap.zero_apply, cell1_zero_left, cell1_zero_right,
    Int.negOnePow_zero, Units.val_one, one_zsmul, zero_add]
  change (-1 : ℤ) • cellOuterLinear k (R₁ := R₁) (R₂ := R₂)
    (a * (R₁.idem α).val) ((R₂.idem β).val * b) 0 + _ = _
  rw [map_zero, smul_zero, zero_add]

/-- The reduced ordinary differential on the arrow term. -/
abbrev relationReducedArrowD :=
  relationCellDInDegree k (relationReducedRep k) (relationReducedRep k) (-1) 0 (by decide)

/-- The reduced substituted differential on the arrow term. -/
abbrev relationGammaArrowD :=
  relationCellDInDegree k (relationGammaRep k) (relationGammaRep k) (-1) 0 (by decide)

theorem relationInDegreeFunctional_dualD
    (R₁ R₂ : MatrixRep (relationDGA k) (degreeZero k (RelationH0 k)))
    (n m : ℤ) (hn : n + 1 = m)
    (f : Module.Dual k ((cellRightModule (relationDGA k) R₁ R₂).grading m))
    (x : CellCarrier (relationDGA k) R₁ R₂) (hx : x ∈ (cellRightModule (relationDGA k) R₁ R₂).grading n) :
    relationInDegreeFunctional k R₁ R₂ n (Module.Dual.transpose (relationCellDInDegree k R₁ R₂ n m hn) f) x =
      relationInDegreeFunctional k R₁ R₂ m f (cellTotalD R₁ R₂ x) :=
  (relationInDegreeFunctional_apply_of_mem k R₁ R₂ n _ x hx).trans
    (relationCellDInDegree_dual_apply k R₁ R₂ n m hn f ⟨x, hx⟩)

private theorem relationReducedD_arrowCell {v w : Vertex} (g : CArrow m₀ v w) (a b : RelationH0 k) :
    cellTotalD (relationReducedRep k) (relationReducedRep k)
      (cell1 (R_L := relationReducedRep k) (R_R := relationReducedRep k)
        (Sum.inl ⟨v, w, g⟩) PUnit.unit PUnit.unit a b) =
      cell0 (R_L := relationReducedRep k) (R_R := relationReducedRep k)
        w PUnit.unit PUnit.unit (a * relationH0Poly k (PathPoly.ofArrow g)) b -
      cell0 (R_L := relationReducedRep k) (R_R := relationReducedRep k)
        v PUnit.unit PUnit.unit a (relationH0Poly k (PathPoly.ofArrow g) * b) := by
  refine (cellTotalD_degreeZero_of_dGen_eq_zero k (relationReducedRep k) (relationReducedRep k)
    (Sum.inl ⟨v, w, g⟩) rfl PUnit.unit PUnit.unit a b).trans ?_
  simp only [Finset.univ_unique, Finset.sum_singleton]
  have hg := (relationReduced_evalPath_single k g).symm.trans
    ((relationReducedRep k).evalPath_single (Sum.inl ⟨v, w, g⟩) PUnit.unit PUnit.unit)
  exact congrArg (fun x : RelationH0 k ↦
    cell0 (R_L := relationReducedRep k) (R_R := relationReducedRep k)
      w PUnit.unit PUnit.unit (a * x) b -
    cell0 (R_L := relationReducedRep k) (R_R := relationReducedRep k)
      v PUnit.unit PUnit.unit a (x * b)) hg.symm

/-- The ordinary end-point differential is the negative of the coboundary
on vertex maps after dualizing. -/
theorem relationReducedDualOne_differential
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading 0)) :
    @Eq (CVariation k (relationRegularRep k).toCRep (relationDualRep k).toCRep)
      (relationReducedDualOne k (Module.Dual.transpose (relationReducedArrowD k) f))
      (- CVertexMap.coboundary k (relationReducedDualZero k f)) := by
  funext v w g
  apply LinearMap.ext
  intro a
  apply (relationDualVertexEquiv k w).injective
  apply LinearMap.ext
  intro b
  rw [relationDualVertexEquiv_apply, relationDualVertexEquiv_apply, relationReducedDualOne_eval]
  rw [relationInDegreeFunctional_dualD k (relationReducedRep k) (relationReducedRep k) (-1) 0
    (by decide) f _ (cell1_mem_grading_degreeZero k (relationReducedRep k) (relationReducedRep k)
      (Sum.inl ⟨v, w, g⟩) PUnit.unit PUnit.unit a.1 b.1)]
  rw [relationReducedD_arrowCell, map_sub]
  let a' := (relationRegularRep k).arrowMap g a
  let b' : leftRegularVertexSpace (relationVertexIdempotents k) v :=
    ⟨relationH0Poly k (PathPoly.ofArrow g) * b.1,
      (mem_leftRegularVertexSpace _ _ _).mpr (by
        rw [← mul_assoc]
        exact congrArg (· * b.1) (relationVertex_mul_path k (PathPoly.ofArrow g)))⟩
  change relationInDegreeFunctional k (relationReducedRep k) (relationReducedRep k) 0 f
    (cell0 w PUnit.unit PUnit.unit a'.1 b.1) -
    relationInDegreeFunctional k (relationReducedRep k) (relationReducedRep k) 0 f
    (cell0 v PUnit.unit PUnit.unit a.1 b'.1) = _
  rw [← relationReducedDualZero_eval k f w a' b, ← relationReducedDualZero_eval k f v a b']
  rw [Pi.neg_apply, CVertexMap.coboundary, LinearMap.neg_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.comp_apply]
  change ((relationReducedDualZero k f w a').1 : Module.Dual k (RelationH0 k)) b.1 -
    ((relationReducedDualZero k f v a).1 : Module.Dual k (RelationH0 k)) b'.1 =
    - (((relationReducedDualZero k f v a).1 : Module.Dual k (RelationH0 k)) b'.1 -
      ((relationReducedDualZero k f w a').1 : Module.Dual k (RelationH0 k)) b.1)
  exact (neg_sub _ _).symm

end GorensteinSymmetry.Part23
