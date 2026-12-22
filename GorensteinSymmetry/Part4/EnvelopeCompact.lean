module

public import GorensteinSymmetry.Part4.EnvelopeCompare
public import GorensteinSymmetry.Part4.ExtRightCompare
public import GorensteinSymmetry.Part4.KProjLeft

/-! # Tensoring over the enveloping algebra preserves compact objects

For a right dg module `Z` over `Aᵒᵖ ⊗ B`, let `Φ_Z = - ⊗^L_{Bᵉ} W_Z : D(Bᵉ) ⥤ D(Aᵒᵖ ⊗ B)`. Since
`Φ_Z (Bᵉ) = W_Z = Z|_{Aᵒᵖ} ⊠ B`, `Φ_Z` preserves compact objects as soon as `Z|_{Aᵒᵖ}` is
K-projective with compact image in `D(Aᵒᵖ)` (`isCompactObject_Φ`). The K-projectivity holds
when `Z` itself is K-projective (`kProj_ZA`). -/

open CategoryTheory DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
open scoped TensorProduct

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k] {A B : DifferentialGradedAlgebra.{u, u} k}

open EnvTensor

/-- `Z|_{Aᵒᵖ}` is K-projective when `Z` is. -/
theorem kProj_ZA {Z : DifferentialGradedModule.{u, u, u} (tensorAlgebra A B)}
    (hZ : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj Z)) :
    (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj (ZA Z)) :=
  kProj_restrictLeft hZ

/-- **`Φ_Z` preserves compact objects** when `Z|_{Aᵒᵖ}` is K-projective with compact image. -/
theorem isCompactObject_Φ (Z : DifferentialGradedModule.{u, u, u} (tensorAlgebra A B))
    (hK : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj (ZA Z)))
    (hc : IsCompactObject.{u} ((quasiIsomorphisms' _).Q.obj ((toHomotopyCategory _).obj (ZA Z))))
    (P : derivedCategory' (tensorAlgebra B B)) (hP : IsCompactObject.{u} P) :
    IsCompactObject.{u} ((derivedTensorFunctor (W Z)).obj P) :=
  preservesCompact_of_regular _
    (isCompactObject_of_iso (derivedTensorRegularIso (W Z))
      (isCompactObject_q_extTensor_regular (Y := B) (ZA Z) hK hc)) P hP

end GorensteinSymmetry.Part4

end
