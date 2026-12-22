module

public import GorensteinSymmetry.Part4.StateError
public import GorensteinSymmetry.Part4.CorrectionAssembly
public import GorensteinSymmetry.Part4.VertexImage
public import GorensteinSymmetry.Part4.LeftFree
public import GorensteinSymmetry.Part4.WindowKernel

/-! # States of the correction

A state is a right dg module `Z` over `Bᵉ = Bᵒᵖ ⊗ B`, `B` the window of the final algebra `L`,
whose bimodule `T = ofTensorModule Z` is K-projective and compact as a right `B`-module. Its
functor is `G_T = - ⊗^L Hom_B(T, B) ≅ RHom_B(T, -)`, and its error object is
`Q(Hom_B(T, V)) ∈ D(Lᵒᵖ ⊗ B)` with `V = rows(P_T) ≅ Hom_L(U, P_T)`, a strict model of
`j f (L)`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DifferentialGradedModule DifferentialGraded
  DifferentialGraded.Bimodule

namespace GorensteinSymmetry.Part4

open Part23 Window

universe u

variable {k : Type u} [Field k] (D : RelationBlockData k)

/-- The `(L, B)`-bimodule `V = rows(P_T)`, a model of `Hom_L(U, P_T)`. -/
abbrev Vb : Bimodule D.L.toDGA (dga D.L.toDGA) := rowsBim D.S_L.P_T

/-- `V` is a model of `j f (L)`. -/
def νIso : (toDerivedCategory' (dga D.L.toDGA)).obj (Vb D).rightModule ≅
    (jf D).obj ((toDerivedCategory' D.L.toDGA).obj (regularModule _)) :=
  (jObjIso D.S_L.P_T.rightModule).symm ≪≫
    (jFun D.L.toDGA).mapIso (derivedTensorRegularIso D.S_L.P_T).symm

/-- `V` is finite free on the left. -/
def leftFreeV : LeftFreeData (Vb D) (Fin 3 × Σ v : D.L.V, D.S_L.toMatrixRep.Idx v) :=
  (leftFreeRep D.S_L.toMatrixRep).rows

/-- A state of the correction. -/
structure State where
  /-- The state, as a right module over `Bᵉ`. -/
  Z : DifferentialGradedModule.{u, u, u} (tensorAlgebra (dga D.L.toDGA) (dga D.L.toDGA))
  kproj : (acyclic' _).leftOrthogonal
    ((toHomotopyCategory _).obj (ofTensorModule (dga D.L.toDGA) (dga D.L.toDGA) Z).rightModule)
  compact : IsCompactObject.{u} ((toHomotopyCategory _ ⋙ (quasiIsomorphisms' _).Q).obj
    (ofTensorModule (dga D.L.toDGA) (dga D.L.toDGA) Z).rightModule)

namespace State

variable {D} (s : State D)

/-- The bimodule `T` of a state. -/
abbrev T : Bimodule (dga D.L.toDGA) (dga D.L.toDGA) :=
  ofTensorModule (dga D.L.toDGA) (dga D.L.toDGA) s.Z

/-- The bimodule `X_T = Hom_B(T, B)` of a state. -/
abbrev X : Bimodule (dga D.L.toDGA) (dga D.L.toDGA) := homDualBimodule s.T

/-- The error object `Q(Hom_B(T, V))`. -/
abbrev E : derivedCategory' (tensorAlgebra D.L.toDGA (dga D.L.toDGA)) := hE (Vb D) s.Z

/-- The restriction of the error object is `G_T (j f L)`. -/
def hEIso : (resB_LB D.L.toDGA (dga D.L.toDGA)).obj s.E ≅
    (derivedTensorFunctor s.X).obj ((jf D).obj ((toDerivedCategory' D.L.toDGA).obj
      (regularModule _))) :=
  resTensorIso (homBimod s.T (Vb D)) ≪≫ (homGIso s.T s.kproj s.compact).app (Vb D).rightModule ≪≫
    (derivedTensorFunctor s.X).mapIso (νIso D)

end State

end GorensteinSymmetry.Part4
