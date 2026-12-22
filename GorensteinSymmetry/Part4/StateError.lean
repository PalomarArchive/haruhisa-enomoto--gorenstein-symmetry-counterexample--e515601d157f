module

public import GorensteinSymmetry.Part4.StepCylinder
public import GorensteinSymmetry.Part4.FieldResExt
public import StacksFrontier.Algebra.DifferentialGraded.Module.BaseChangeRestriction
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedHomLeftOrthogonal
public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomPrecompositionDescent
public import GorensteinSymmetry.DG.InternalHomTensorIso

/-! # The error object of a state, restricted to `B`

For a `(A, B)`-bimodule `T` and a `(C, B)`-bimodule `N`, the restriction to `A` of
`Q(Hom_B(T, N)) ∈ D(Cᵒᵖ ⊗ A)` is `Q(Hom_B(T, N))` read as an `A`-module; when `T` is
K-projective as a right module this is `RHom(T, Q N)` (Stacks 0BYW). -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DifferentialGradedModule DifferentialGraded DifferentialGradedAlgebra
  DifferentialGraded.Bimodule

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k]

/-! ### Restricting the image of a bimodule -/

section Res

variable {A B : DifferentialGradedAlgebra.{u, u} k}

/-- The restriction to `B` of a bimodule, read in `D(Aᵒᵖ ⊗ B)`, is its right module. -/
def resTensorIso (M : Bimodule A B) :
    (resB_LB A B).obj ((toDerivedCategory' (tensorAlgebra A B)).obj ((tensorFunctor A B).obj M)) ≅
      (toDerivedCategory' B).obj M.rightModule :=
  (derivedRestrictionFactorization (tensorInclRight (oppAlgebra A) B)).app _ ≪≫
    (quasiIsomorphisms' B).Q.mapIso
      ((restrictScalarsHomotopyFunctorIso (tensorInclRight (oppAlgebra A) B)).app _) ≪≫
    (toDerivedCategory' B).mapIso (ofTensorRightModuleToTensorIso A B M)

end Res

/-! ### Hom out of a K-projective module computes derived Hom -/

section RHom

variable {A B : DifferentialGradedAlgebra.{u, u} k}

/-- `Q(Hom_B(T, -)) ≅ RHom(T, Q -)` as functors on dg `B`-modules, for `T` K-projective. -/
def homRHomIso (T : Bimodule A B)
    (hT : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj T.rightModule)) :
    homModuleFunctor A B T.rightModule T.leftAction ⋙ toDerivedCategory' A ≅
      toDerivedCategory' B ⋙
        (derivedHomData A B T.rightModule T.leftAction).functor :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (homHomotopyDescent T.rightModule T.leftAction).symm
      (quasiIsomorphisms' A).Q ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (toHomotopyCategory B)
      (DerivedHomData.comparisonNatIso A B T.rightModule T.leftAction
        (derivedHomData A B T.rightModule T.leftAction)
        fun _ => bijective_q_map_of_leftOrthogonal hT _) ≪≫ (Functor.associator _ _ _).symm

/-- `Q(Hom_B(T, -)) ≅ G_T(Q -)` with `G_T = - ⊗^L Hom_B(T, B)`, for `T` K-projective and
compact. -/
def homGIso (T : Bimodule A B)
    (hT : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj T.rightModule))
    (hc : IsCompactObject.{u} ((toHomotopyCategory B ⋙ (quasiIsomorphisms' B).Q).obj
      T.rightModule)) :
    homModuleFunctor A B T.rightModule T.leftAction ⋙ toDerivedCategory' A ≅
      toDerivedCategory' B ⋙ derivedTensorFunctor (homDualBimodule T) :=
  homRHomIso T hT ≪≫ Functor.isoWhiskerLeft (toDerivedCategory' B)
    (derivedTensorHomDualFunctorIso T hc
      (haveI := DerivedHomData.isIso_comparison_of_bijective_q_map A B T.rightModule T.leftAction
        (derivedHomData A B T.rightModule T.leftAction)
        fun _ => bijective_q_map_of_leftOrthogonal hT _
       inferInstance)).symm

end RHom

end GorensteinSymmetry.Part4
