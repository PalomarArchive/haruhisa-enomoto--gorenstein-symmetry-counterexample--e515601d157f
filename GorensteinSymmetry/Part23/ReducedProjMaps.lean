module

public import GorensteinSymmetry.Part23.ReducedCellBasis

/-! # Reduced differentials and comparisons on projective bimodules

For any free graded quiver dg algebra with labelled reduced cells, the cell
differential and the substituted diagonal comparison become enveloping-linear
maps of elementary projective bimodules. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open DifferentialGradedAlgebra
open scoped TensorProduct

universe u

variable (k : Type u) [Field k]
variable {A : Type u} [Ring A] [Algebra k A]

section Grading

variable {T : FreeGradedQuiverDGA k} (R₁ R₂ : MatrixRep T (degreeZero k A))

/-- The cell differential on one homogeneous component. -/
def cellDIn (n m : ℤ) (h : n + 1 = m) :
    (cellRightModule T R₁ R₂).grading n →ₗ[k] (cellRightModule T R₁ R₂).grading m :=
  let M := cellRightModule T R₁ R₂
  (M.d.comp (M.grading n).subtype).codRestrict _ (fun x ↦ h ▸ M.d_mem n x.1 x.2)

lemma cellDIn_val (n m : ℤ) (h : n + 1 = m) (x : (cellRightModule T R₁ R₂).grading n) :
    (cellDIn k R₁ R₂ n m h x).1 = cellTotalD R₁ R₂ x.1 := rfl

end Grading

section Comparison

variable {T : FreeGradedQuiverDGA k} (S : DGMatrixSubst T) (π : T.toDGA.Hom (degreeZero k A))

/-- The substituted diagonal comparison on one homogeneous component. -/
def cellCompIn (n : ℤ) :
    (cellRightModule T (S.toMatrixRep.map π) (S.toMatrixRep.map π)).grading n →ₗ[k]
      (cellRightModule T (MatrixRep.ofHom T π) (MatrixRep.ofHom T π)).grading n :=
  ((S.diagComparisonLin π π).comp
    ((cellRightModule T (S.toMatrixRep.map π) (S.toMatrixRep.map π)).grading n).subtype).codRestrict
      _ (fun x ↦ S.diagComparisonLin_mem_grading π π n x.1 x.2)

lemma cellCompIn_val (n : ℤ)
    (x : (cellRightModule T (S.toMatrixRep.map π) (S.toMatrixRep.map π)).grading n) :
    (cellCompIn k S π n x).1 = S.diagComparisonLin π π x.1 := rfl

lemma diagComparisonLin_outer (a b : (degreeZero k A).A)
    (x : CellCarrier T (S.toMatrixRep.map π) (S.toMatrixRep.map π)) :
    S.diagComparisonLin π π (cellOuterAct k (R₁ := S.toMatrixRep.map π) (R₂ := S.toMatrixRep.map π) a b x) =
      cellOuterAct k (R₁ := MatrixRep.ofHom T π) (R₂ := MatrixRep.ofHom T π) a b (S.diagComparisonLin π π x) :=
  (S.diagComparisonLin_leftSMul π π a
      (cellRightAct k (R₁ := S.toMatrixRep.map π) (R₂ := S.toMatrixRep.map π) b x)).trans
    (congrArg (cellLeftSMul (R_L := MatrixRep.ofHom T π) (R_R := MatrixRep.ofHom T π) a)
      (S.diagComparisonLin_rightSMul π π b x))

end Comparison

section Projective

variable {k}
variable {T : FreeGradedQuiverDGA k} [Finite T.V] [Finite T.G] {E : VertexIdempotents k A}

/-- The cell differential on elementary projective bimodules. -/
def projD {R₁ R₂ : MatrixRep T (degreeZero k A)} (L : ReducedCellLabels k E R₁ R₂) (n m : ℤ)
    (h : n + 1 = m) : ProjBimod E (L.spec n) →ₗ[EnvAlg k A] ProjBimod E (L.spec m) :=
  L.transport L (cellDIn k R₁ R₂ n m h) (cellTotalD_outer_degreeZero k R₁ R₂ n)

theorem projD_apply {R₁ R₂ : MatrixRep T (degreeZero k A)} (L : ReducedCellLabels k E R₁ R₂)
    (n m : ℤ) (h : n + 1 = m) (x : (cellRightModule T R₁ R₂).grading n) :
    projD L n m h (L.equiv n x) = L.equiv m (cellDIn k R₁ R₂ n m h x) :=
  L.transport_apply L _ _ x

/-- The substituted diagonal comparison on elementary projective bimodules. -/
def projComp (S : DGMatrixSubst T) (π : T.toDGA.Hom (degreeZero k A))
    (LΓ : ReducedCellLabels k E (S.toMatrixRep.map π) (S.toMatrixRep.map π))
    (LD : ReducedCellLabels k E (MatrixRep.ofHom T π) (MatrixRep.ofHom T π)) (n : ℤ) :
    ProjBimod E (LΓ.spec n) →ₗ[EnvAlg k A] ProjBimod E (LD.spec n) :=
  LΓ.transport LD (cellCompIn k S π n) (fun a b x ↦ diagComparisonLin_outer k S π a b x.1)

theorem projComp_apply (S : DGMatrixSubst T) (π : T.toDGA.Hom (degreeZero k A))
    (LΓ : ReducedCellLabels k E (S.toMatrixRep.map π) (S.toMatrixRep.map π))
    (LD : ReducedCellLabels k E (MatrixRep.ofHom T π) (MatrixRep.ofHom T π)) (n : ℤ)
    (x : (cellRightModule T (S.toMatrixRep.map π) (S.toMatrixRep.map π)).grading n) :
    projComp S π LΓ LD n (LΓ.equiv n x) = LD.equiv n (cellCompIn k S π n x) :=
  LΓ.transport_apply LD _ _ x

end Projective

namespace ProjBimod

variable {k}
variable {E : VertexIdempotents k A}

theorem linearMap_ext {S : ProjSpec} {M : Type*} [AddCommGroup M] [Module (EnvAlg k A) M]
    {f g : ProjBimod E S →ₗ[EnvAlg k A] M} (h : ∀ s, f (basisGen S s) = g (basisGen S s)) : f = g := by
  refine LinearMap.ext fun x ↦ ?_
  rw [eq_sum_basisGen x]
  simp only [map_sum, map_smul, h]

theorem linearMap_prod_ext {S₁ S₂ : ProjSpec} {M : Type*} [AddCommGroup M] [Module (EnvAlg k A) M]
    {f g : (ProjBimod E S₁ × ProjBimod E S₂) →ₗ[EnvAlg k A] M}
    (h₁ : ∀ s, f (basisGen S₁ s, 0) = g (basisGen S₁ s, 0))
    (h₂ : ∀ s, f (0, basisGen S₂ s) = g (0, basisGen S₂ s)) : f = g :=
  LinearMap.prod_ext (linearMap_ext h₁) (linearMap_ext h₂)

end ProjBimod

end GorensteinSymmetry.Part23
