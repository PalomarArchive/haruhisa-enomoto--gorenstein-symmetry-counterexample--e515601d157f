module

public import GorensteinSymmetry.Part23.ReducedBimoduleMaps

/-! # The reduced relation comparison on projective bimodules -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open DifferentialGradedAlgebra
open scoped TensorProduct

universe u

variable (k : Type u) [Field k]
variable {A : Type u} [Ring A] [Algebra k A]

/-- Compatibility with the two outside actions implies enveloping linearity. -/
@[expose] def envelopingLinearOfTensors {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module k M] [Module k N] [Module (EnvAlg k A) M] [Module (EnvAlg k A) N]
    (f : M →ₗ[k] N) (h : ∀ (a b : A) (x : M),
      f ((a ⊗ₜ[k] MulOpposite.op b : EnvAlg k A) • x) = (a ⊗ₜ[k] MulOpposite.op b : EnvAlg k A) • f x) :
    M →ₗ[EnvAlg k A] N where
  toFun := f
  map_add' := map_add f
  map_smul' z x := by
    change f (z • x) = z • f x
    refine TensorProduct.inductionOn (motive := fun w : EnvAlg k A ↦ f (w • x) = w • f x) z ?_ ?_
    · exact fun a b ↦ h a b.unop x
    · intro a b ha hb
      rw [add_smul, map_add, ha, hb, add_smul]

/-- The labels of the two coefficients carried by a reduced cell. -/
structure ReducedCellLabels {T : FreeGradedQuiverDGA k} (E : VertexIdempotents k A)
    (R₁ R₂ : MatrixRep T (degreeZero k A)) where
  leftLabel : ∀ v, R₁.Idx v → Part1.Vertex
  rightLabel : ∀ v, R₂.Idx v → Part1.Vertex
  leftIdem : ∀ v (α : R₁.Idx v), (R₁.idem α).val = E.e (leftLabel v α)
  rightIdem : ∀ v (β : R₂.Idx v), (R₂.idem β).val = E.e (rightLabel v β)

namespace ReducedCellLabels

variable {k} {T : FreeGradedQuiverDGA k} [Finite T.V] [Finite T.G]
variable {E : VertexIdempotents k A} {R₁ R₂ S₁ S₂ : MatrixRep T (degreeZero k A)}
variable (L : ReducedCellLabels k E R₁ R₂) (M : ReducedCellLabels k E S₁ S₂)

abbrev spec (n : ℤ) : ProjSpec := cellSpec k R₁ R₂ n L.leftLabel L.rightLabel

@[expose] def equiv (n : ℤ) : (cellRightModule T R₁ R₂).grading n ≃ₗ[k] ProjBimod E (L.spec n) :=
  cellGradingProjEquiv k R₁ R₂ n E L.leftLabel L.rightLabel L.leftIdem L.rightIdem

theorem equiv_smul (n : ℤ) (a b : A) (x : (cellRightModule T R₁ R₂).grading n) :
    L.equiv n ⟨cellOuterAct k (R₁ := R₁) (R₂ := R₂) a b x.1, cellOuterAct_mem k R₁ R₂ n a b x⟩ =
      (a ⊗ₜ[k] MulOpposite.op b : EnvAlg k A) • L.equiv n x := by
  funext i
  apply Subtype.ext
  exact cellGradingProjEquiv_outer k R₁ R₂ n E L.leftLabel L.rightLabel L.leftIdem L.rightIdem a b x i

/-- Transport a reduced cell map compatible with outside coefficients to
the enveloping-module terms. -/
def transport {n m : ℤ}
    (f : (cellRightModule T R₁ R₂).grading n →ₗ[k] (cellRightModule T S₁ S₂).grading m)
    (hf : ∀ (a b : A) (x : (cellRightModule T R₁ R₂).grading n),
      (f ⟨cellOuterAct k (R₁ := R₁) (R₂ := R₂) a b x.1, cellOuterAct_mem k R₁ R₂ n a b x⟩).1 =
        cellOuterAct k (R₁ := S₁) (R₂ := S₂) a b (f x).1) :
    ProjBimod E (L.spec n) →ₗ[EnvAlg k A] ProjBimod E (M.spec m) := by
  let e := L.equiv n
  let e' := M.equiv m
  let g := e'.toLinearMap.comp (f.comp e.symm.toLinearMap)
  apply envelopingLinearOfTensors k g
  intro a b y
  obtain ⟨x, rfl⟩ := e.surjective y
  change e' (f (e.symm ((a ⊗ₜ[k] MulOpposite.op b : EnvAlg k A) • e x))) =
    (a ⊗ₜ[k] MulOpposite.op b : EnvAlg k A) • e' (f (e.symm (e x)))
  rw [← L.equiv_smul n a b x, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    ← M.equiv_smul m a b (f x)]
  exact congrArg e' (Subtype.ext (hf a b x))

theorem transport_apply {n m : ℤ}
    (f : (cellRightModule T R₁ R₂).grading n →ₗ[k] (cellRightModule T S₁ S₂).grading m) (hf : _)
    (x : (cellRightModule T R₁ R₂).grading n) :
    L.transport M f hf (L.equiv n x) = M.equiv m (f x) := by
  change M.equiv m (f ((L.equiv n).symm (L.equiv n x))) = _
  rw [LinearEquiv.symm_apply_apply]

end ReducedCellLabels

@[expose] def relationDiagLabels :
    ReducedCellLabels k (relationVertexIdempotents k) (relationReducedRep k) (relationReducedRep k) where
  leftLabel v _ := v
  rightLabel v _ := v
  leftIdem v _ := relationReducedRep_idem k v
  rightIdem v _ := relationReducedRep_idem k v

@[expose] def relationGammaLabels :
    ReducedCellLabels k (relationVertexIdempotents k) (relationGammaRep k) (relationGammaRep k) where
  leftLabel _ α := α.1
  rightLabel _ β := β.1
  leftIdem := relationGammaRep_idem k
  rightIdem := relationGammaRep_idem k

/-- The reduced differential on elementary projective bimodules. -/
@[expose] def relationProjectiveD
    {R₁ R₂ : MatrixRep (relationDGA k) (degreeZero k (RelationH0 k))}
    (L : ReducedCellLabels k (relationVertexIdempotents k) R₁ R₂) (n m : ℤ) (hn : n + 1 = m) :
    ProjBimod (relationVertexIdempotents k) (L.spec n) →ₗ[EnvAlg k (RelationH0 k)]
      ProjBimod (relationVertexIdempotents k) (L.spec m) :=
  L.transport L (relationCellDInDegree k R₁ R₂ n m hn) (cellTotalD_outer_degreeZero k R₁ R₂ n)

set_option maxHeartbeats 600000 in
/-- The reduced diagonal comparison on projective bimodule terms. -/
@[expose] def relationProjectiveMap (n : ℤ) :
    ProjBimod (relationVertexIdempotents k) ((relationGammaLabels k).spec n) →ₗ[EnvAlg k (RelationH0 k)]
      ProjBimod (relationVertexIdempotents k) ((relationDiagLabels k).spec n) :=
  (relationGammaLabels k).transport (relationDiagLabels k) (relationReducedMapInDegree k n) (by
    intro a b x
    let S := relationMatrixSubst k
    let φ := relationQuotHom k
    change S.diagComparisonLin φ φ (cellOuterAct k (R₁ := relationGammaRep k) (R₂ := relationGammaRep k) a b x.1) =
      cellOuterAct k (R₁ := relationReducedRep k) (R₂ := relationReducedRep k) a b (S.diagComparisonLin φ φ x.1)
    exact (S.diagComparisonLin_leftSMul φ φ a
      (cellRightAct k (R₁ := relationGammaRep k) (R₂ := relationGammaRep k) b x.1)).trans
      (congrArg (cellLeftSMul (R_L := relationReducedRep k) (R_R := relationReducedRep k) a)
        (S.diagComparisonLin_rightSMul φ φ b x.1)))

theorem relationProjectiveD_apply
    {R₁ R₂ : MatrixRep (relationDGA k) (degreeZero k (RelationH0 k))}
    (L : ReducedCellLabels k (relationVertexIdempotents k) R₁ R₂) (n m : ℤ) (hn : n + 1 = m)
    (x : (cellRightModule (relationDGA k) R₁ R₂).grading n) :
    relationProjectiveD k L n m hn (L.equiv n x) = L.equiv m (relationCellDInDegree k R₁ R₂ n m hn x) :=
  L.transport_apply L _ _ x

theorem relationProjectiveMap_apply (n : ℤ)
    (x : (cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading n) :
    relationProjectiveMap k n ((relationGammaLabels k).equiv n x) =
      (relationDiagLabels k).equiv n (relationReducedMapInDegree k n x) :=
  (relationGammaLabels k).transport_apply (relationDiagLabels k) _ _ x

end GorensteinSymmetry.Part23
