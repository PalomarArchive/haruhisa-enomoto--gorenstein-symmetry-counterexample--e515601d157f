module

public import StacksFrontier.Homology.KFlat.AcyclicModule
public import StacksFrontier.Algebra.DifferentialGraded.Module.AbsoluteTensorModuleTotal

/-! # Tensoring over a field

Over a field every complex is K-flat. Hence the tensor product `V ⊗_k N` of the complex
underlying any differential graded module `V` with an acyclic differential graded module `N`
is acyclic. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DifferentialGradedModule

namespace GorensteinSymmetry.Part4

universe u

/-- Every cochain complex of vector spaces is K-flat. -/
theorem kFlat_of_field {k : Type u} [Field k] (C : CochainComplex (ModuleCat.{u} k) ℤ) :
    CochainComplex.KFlat.{u, u} C := by
  have h : (colimit (CochainComplex.KFlat.truncLESequence C)).KFlat :=
    CochainComplex.KFlat.kFlat_colimit (CochainComplex.KFlat.truncLESequence C) (fun n ↦
      CochainComplex.KFlat.kFlat_of_flat (C.truncLE (n : ℤ)) n)
  let e := (colimit.isColimit (CochainComplex.KFlat.truncLESequence C)).coconePointUniqueUpToIso
    (CochainComplex.KFlat.truncLECocone_isColimit C)
  intro M hM
  exact HomologicalComplex.Acyclic.of_iso
    ((MonoidalCategory.tensorLeft M).mapIso e) (h M hM)

attribute [local instance 10000] ModuleCat.liftedModuleMonoidalStruct

/-- `V ⊗_k N` is acyclic when `N` is. -/
theorem acyclic_absoluteTensorModule {k : Type u} [Field k]
    {A B : DifferentialGradedAlgebra.{u, u} k}
    (V : DifferentialGradedModule.{u, u, u} A) (N : DifferentialGradedModule.{u, u, u} B)
    (hN : N.toCochainComplex.Acyclic) : (absoluteTensorModule V N).toCochainComplex.Acyclic :=
  HomologicalComplex.Acyclic.of_iso (DifferentialGraded.absModTotalIso V N)
    (CochainComplex.KFlat.acyclic_tensorObj_of_kFlat_of_acyclic (kFlat_of_field N.toCochainComplex)
      hN V.toCochainComplex)

end GorensteinSymmetry.Part4
