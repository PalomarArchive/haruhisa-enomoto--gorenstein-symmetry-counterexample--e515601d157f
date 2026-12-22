module

public import GorensteinSymmetry.Part4.WindowModules
public import GorensteinSymmetry.Part5.BimoduleComp
public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomCommShift
public import GorensteinSymmetry.DG.InternalHomTensorIso
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedHomLeftOrthogonal
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedHomCoproducts
public import StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleCohomology

/-! # The first localization of the window

For the window `B = Window.dga L`, the column bimodule `U = colsB L` gives the localization
`π = - ⊗^L_B U : D(B) ⥤ D(L)` with right adjoint `j = RHom_L(U, -)`.

This file records the formal part: the adjunction, and that `U` is compact over `L` and
orthogonal on the left to the acyclic modules (it is `L ⊕ L ⊕ L`). -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DifferentialGradedModule DifferentialGraded.Bimodule

namespace GorensteinSymmetry.Part4

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance 10000] DifferentialGradedModule.instIsTriangulatedHomotopyCategory'

open Part23

universe u

variable {k : Type u} [Field k] (L : DifferentialGradedAlgebra.{u, u} k)

/-! ### `U` as a right `L`-module -/

lemma leftOrthogonal_colsBase :
    (acyclic' L).leftOrthogonal ((toHomotopyCategory L).obj (colsBase L)) :=
  ObjectProperty.prop_of_iso _ ((toHomotopyCategory L).mapIso
      (finitePiIsoDirectSum (fun _ : Fin 3 ↦ regularModule L)).symm)
    (leftOrthogonal_acyclic_directSumObj _
      fun _ ↦ leftOrthogonal_acyclic_toHomotopyCategory_regularModule L)

lemma isCompactObject_colsBase :
    IsCompactObject.{u} ((toHomotopyCategory L ⋙ (quasiIsomorphisms' L).Q).obj (colsBase L)) := by
  let N : ULift.{u} (Fin 3) → DifferentialGradedModule.{u, u, u} L := fun _ ↦ regularModule L
  have hc := isColimit_q_mapCocone_directSumObj N
    (fun _ ↦ leftOrthogonal_acyclic_toHomotopyCategory_regularModule L)
  have hreg : IsCompactObject.{u}
      ((toHomotopyCategory L ⋙ (quasiIsomorphisms' L).Q).obj (regularModule L)) :=
    inferInstance
  let Z : ULift.{u} (Fin 3) → derivedCategory' L :=
    fun _ ↦ (toHomotopyCategory L ⋙ (quasiIsomorphisms' L).Q).obj (regularModule L)
  have hZ : IsCompactObject.{u} (∐ Z) := isCompactObject_sigma Z fun _ ↦ hreg
  refine isCompactObject_of_iso ?_ hZ
  exact ((toHomotopyCategory L ⋙ (quasiIsomorphisms' L).Q).mapIso
      (finitePiIsoDirectSum (fun _ : Fin 3 ↦ regularModule L))) ≪≫
    (hc.coconePointUniqueUpToIso (colimit.isColimit _)) ≪≫
    HasColimit.isoOfNatIso (Discrete.natIso fun _ ↦ Iso.refl _)

/-! ### The localization `π ⊣ j` -/

/-- The right adjoint `j = RHom_L(U, -)` of the localization `π = - ⊗^L_B U`. -/
def jFun : derivedCategory' L ⥤ derivedCategory' (Window.dga L) :=
  (derivedHomData (Window.dga L) L (colsB L).rightModule (colsB L).leftAction).functor

/-- The adjunction `π ⊣ j` (Stacks 09LT). -/
def adjπ : derivedTensorFunctor (colsB L) ⊣ jFun L :=
  derivedTensorFunctor_adj_derivedHomFunctor (colsB L)

instance : (jFun L).CommShift ℤ := by unfold jFun; infer_instance

instance : (jFun L).IsTriangulated := by unfold jFun; infer_instance

lemma isIso_comparison_colsB :
    IsIso (derivedHomData (Window.dga L) L (colsB L).rightModule
      (colsB L).leftAction).comparison :=
  DerivedHomData.isIso_comparison_of_bijective_q_map _ _ _ _ _
    fun P ↦ bijective_q_map_of_leftOrthogonal (leftOrthogonal_colsBase L) P

/-- **`j` is derived tensor with the dual of `U`** (Stacks 0BZ0). -/
def jIsoHomDual : derivedTensorFunctor (homDualBimodule (colsB L)) ≅ jFun L :=
  haveI := isIso_comparison_colsB L
  derivedTensorHomDualFunctorIso (colsB L) (isCompactObject_colsBase L) inferInstance

end GorensteinSymmetry.Part4
