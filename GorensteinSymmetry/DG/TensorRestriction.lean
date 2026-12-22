module

public import GorensteinSymmetry.Part5.BimoduleComp
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorRegularRight
public import StacksFrontier.Algebra.DifferentialGraded.Module.Triangulated

/-! # Restriction of the right algebra and comparison after an exact functor

Restriction is tensoring with the regular bimodule. To test a map of derived
tensor functors after an exact functor preserving direct sums, it suffices
to apply the latter to the underlying map of bimodules. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part5

universe u

variable {k : Type u} [Field k]

/-- Restricting the right algebra of a dg `(A, S)`-bimodule along a DGA homomorphism `ψ : C → S`. -/
@[reducible] def restrictRightBimodule {A S C : DifferentialGradedAlgebra.{u, u} k}
    (ψ : C.Hom S) (N : DifferentialGraded.Bimodule A S) : DifferentialGraded.Bimodule A C where
  rightModule := restrictScalars ψ N.rightModule
  leftAction := restrictScalarsBimoduleStructure ψ N.leftAction

/-- Bimodule homomorphism `compTensor N (regularRight ψ) ⟶ restrictRightBimodule ψ N` whose
underlying right-module map is the right unitor `tensorRegularRightIso ψ N.rightModule`. -/
def compRegularRightHom {A S C : DifferentialGradedAlgebra.{u, u} k}
    (ψ : C.Hom S) (N : DifferentialGraded.Bimodule A S) :
    compTensor N (regularRight ψ) ⟶ restrictRightBimodule ψ N where
  rightHom := (tensorRegularRightIso ψ N.rightModule).hom
  map_left := fun n p a x ↦ by
    have hcomm : ∀ (s : S.A) (y : N.rightModule.M),
        DifferentialGraded.leftActionTotal A S N.rightModule N.leftAction.val (a : A.A)
            (MulOpposite.op s • y) =
          MulOpposite.op s • DifferentialGraded.leftActionTotal A S N.rightModule
            N.leftAction.val (a : A.A) y := by
      intro s y
      induction s using DirectSum.Decomposition.inductionOn S.grading with
      | zero => simp
      | add s₁ s₂ h₁ h₂ => simp only [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
      | @homogeneous q s =>
        exact DifferentialGraded.leftActionTotal_commutes A S N.rightModule N.leftAction.val
          N.leftAction.property a s y
    have hlin : (tensorRegularRightIso ψ N.rightModule).hom.toFun.comp
          (DifferentialGraded.leftActionTotal A C (compTensor N (regularRight ψ)).rightModule
            (compTensor N (regularRight ψ)).leftAction.val (a : A.A)) =
        (DifferentialGraded.leftActionTotal A C (restrictRightBimodule ψ N).rightModule
          (restrictRightBimodule ψ N).leftAction.val (a : A.A)).comp
          (tensorRegularRightIso ψ N.rightModule).hom.toFun := by
      refine tensorObj_linearMap_ext (regularRight ψ) N.rightModule _ _ fun y s ↦ ?_
      change (tensorRegularRightIso ψ N.rightModule).hom.toFun
          (DifferentialGraded.leftActionTotal A C (compTensor N (regularRight ψ)).rightModule
            (compTensor N (regularRight ψ)).leftAction.val (a : A.A)
            ((tensorPure (regularRight ψ) N.rightModule).toLinearMap y s)) =
        DifferentialGraded.leftActionTotal A C (restrictRightBimodule ψ N).rightModule
          (restrictRightBimodule ψ N).leftAction.val (a : A.A)
          ((tensorRegularRightIso ψ N.rightModule).hom.toFun
            ((tensorPure (regularRight ψ) N.rightModule).toLinearMap y s))
      rw [compTensor_leftActionTotal_tensorPure N (regularRight ψ) a y s,
        tensorRegularRightIso_hom_pure ψ N.rightModule _ s,
        tensorRegularRightIso_hom_pure ψ N.rightModule y s]
      exact (hcomm s y).symm
    have hval := LinearMap.congr_fun hlin x.1
    change (tensorRegularRightIso ψ N.rightModule).hom.toFun
        (DifferentialGraded.leftActionTotal A C (compTensor N (regularRight ψ)).rightModule
          (compTensor N (regularRight ψ)).leftAction.val (a : A.A) x.1) =
      DifferentialGraded.leftActionTotal A C (restrictRightBimodule ψ N).rightModule
        (restrictRightBimodule ψ N).leftAction.val (a : A.A)
        ((tensorRegularRightIso ψ N.rightModule).hom.toFun x.1) at hval
    have hL : DifferentialGraded.leftActionTotal A C (compTensor N (regularRight ψ)).rightModule
          (compTensor N (regularRight ψ)).leftAction.val (a : A.A) x.1 =
        (((compTensor N (regularRight ψ)).leftAction.val.action n a).v p (p + n) rfl x).1 := by
      rw [DifferentialGraded.leftActionTotal_apply A C (compTensor N (regularRight ψ)).rightModule
          (compTensor N (regularRight ψ)).leftAction.val n a,
        DifferentialGradedModule.totalizeCochain_apply_of_eq C
          (compTensor N (regularRight ψ)).rightModule n p (p + n) rfl _ x]
      rfl
    have hR : DifferentialGraded.leftActionTotal A C (restrictRightBimodule ψ N).rightModule
          (restrictRightBimodule ψ N).leftAction.val (a : A.A)
          ((tensorRegularRightIso ψ N.rightModule).hom.toFun x.1) =
        (((restrictRightBimodule ψ N).leftAction.val.action n a).v p (p + n) rfl
          ⟨(tensorRegularRightIso ψ N.rightModule).hom.toFun x.1,
            (tensorRegularRightIso ψ N.rightModule).hom.map_grading p x.1 x.2⟩).1 := by
      rw [DifferentialGraded.leftActionTotal_apply A C (restrictRightBimodule ψ N).rightModule
          (restrictRightBimodule ψ N).leftAction.val n a,
        DifferentialGradedModule.totalizeCochain_apply_of_eq C
          (restrictRightBimodule ψ N).rightModule n p (p + n) rfl _
          ⟨(tensorRegularRightIso ψ N.rightModule).hom.toFun x.1,
            (tensorRegularRightIso ψ N.rightModule).hom.map_grading p x.1 x.2⟩]
      rfl
    rw [hL, hR] at hval
    exact hval

/-- The derived tensor functor commutes with restriction of the right action.
Since restriction preserves quasi-isomorphisms, its comparison is invertible
at every module, including `N` itself. -/
def derivedTensorFunctor_restrictRightIso {A S C : DifferentialGradedAlgebra.{u, u} k}
    (ψ : C.Hom S) (N : DifferentialGraded.Bimodule A S) :
    derivedTensorFunctor (restrictRightBimodule ψ N) ≅
      derivedTensorFunctor N ⋙ derivedRestriction ψ := by
  have := isIso_derivedTensorFunctorCounit_of_preservesQuasiIso (regularRight ψ)
    (tensorPreservesQuasiIso_regularRight ψ)
  have : IsIso (derivedTensorNatTrans (compRegularRightHom ψ N)) := by
    apply isIso_derivedTensorNatTrans_of_quasiIso
    change QuasiIso ((forgetToCochainComplex C).map (tensorRegularRightIso ψ N.rightModule).hom)
    infer_instance
  exact (asIso (derivedTensorNatTrans (compRegularRightHom ψ N))).symm ≪≫
    (derivedTensorFunctorCompTensorIso_local N (regularRight ψ) (by infer_instance)).symm ≪≫
    Functor.isoWhiskerLeft (derivedTensorFunctor N) (derivedTensorRegularRightIso ψ)

/-- Apply the regular module test after an exact functor `R` preserving direct sums. -/
lemma isIso_tensor_whiskerRight {A C D : DifferentialGradedAlgebra.{u, u} k}
    {M N : DifferentialGraded.Bimodule A C} (f : M ⟶ N)
    (R : derivedCategory' C ⥤ derivedCategory' D) [R.CommShift ℤ] [R.IsTriangulated]
    [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) R]
    (hf : IsIso (R.map ((toDerivedCategory' C).map f.rightHom))) :
    IsIso (Functor.whiskerRight (derivedTensorNatTrans f) R) := by
  have := (derivedTensorFunctor_adj_derivedHomFunctor M).leftAdjoint_preservesColimits
  have := (derivedTensorFunctor_adj_derivedHomFunctor N).leftAdjoint_preservesColimits
  apply isIso_of_regular
  let Q := (toDerivedCategory' A).obj (regularModule A)
  have h := congrArg R.map (derivedTensorNatTrans_app_regular_comm f)
  simp only [Functor.map_comp] at h
  have : IsIso (R.map ((derivedTensorNatTrans f).app Q) ≫
      R.map (derivedTensorRegularIsoExplicit N).hom) := by
    dsimp only [Q]
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right (R.map ((derivedTensorNatTrans f).app Q))
    (R.map (derivedTensorRegularIsoExplicit N).hom)

end GorensteinSymmetry.Part5
