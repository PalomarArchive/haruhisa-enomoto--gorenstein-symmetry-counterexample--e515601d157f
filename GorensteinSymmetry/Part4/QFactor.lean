module

public import GorensteinSymmetry.Part4.QClassify
public import GorensteinSymmetry.Part4.CorrectionAssembly
public import GorensteinSymmetry.Part4.StateCompact

/-! # The factors of `Q`, strictly

A shift of an indecomposable summand of `Q = Lᵒᵖ ⊠ P` is `e_v Lᵒᵖ ⊠ R̃` for a vertex `v` and a
cell module `R̃` over the window with `π R̃ = 0`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
open scoped TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

open Part23 Window

universe u

variable {k : Type u} [Field k]

/-! ### Splitting `ε_v` strictly -/

section Split

variable {X Y : DifferentialGradedAlgebra.{u, u} k}

/-- The closed idempotent of the vertex `v`. -/
abbrev CornerData.idem (E : CornerData X) (v : E.ι) : DGIdem X :=
  ⟨E.e v, E.e_mul_self v, E.e_mem v, E.d_e v⟩

lemma fixRetr_kernelι' {C : DifferentialGradedAlgebra.{u, u} k}
    {M : DifferentialGradedModule.{u, u, u} C} {f : M ⟶ M} (hf : f ≫ f = f) :
    DirectedStructure.fixRetr hf ≫ (𝟙 M - f).kernelι = f :=
  Hom.ext (LinearMap.ext fun _ ↦ rfl)

lemma extMap_id (V : DifferentialGradedModule.{u, u, u} X) (M : DifferentialGradedModule.{u, u, u} Y) :
    extMap (𝟙 V) (𝟙 M) = 𝟙 _ :=
  Hom.ext (TensorProduct.ext' fun _ _ ↦ rfl)

/-- **`ε_v` on `ext M` splits through `e_v X ⊠ M`.** -/
theorem eps_split (E : CornerData X) (v : E.ι) (M : DifferentialGradedModule.{u, u, u} Y) :
    ∃ (γ : (toDerivedCategory' (DifferentialGradedAlgebra.tensorProduct X Y)).obj
        (ExtTensor.extTensor (idemObj (E.idem v)) M) ⟶
        (CornerData.ext X Y).obj ((toDerivedCategory' Y).obj M))
      (δ : (CornerData.ext X Y).obj ((toDerivedCategory' Y).obj M) ⟶
        (toDerivedCategory' (DifferentialGradedAlgebra.tensorProduct X Y)).obj
          (ExtTensor.extTensor (idemObj (E.idem v)) M)),
      γ ≫ δ = 𝟙 _ ∧ δ ≫ γ = (E.eps v).app _ := by
  have hf := idemLmul_idem (E.idem v)
  refine ⟨(toDerivedCategory' _).map (extMap (𝟙 _ - idemLmul (E.idem v)).kernelι (𝟙 M)) ≫
    (extIso M).inv, (extIso M).hom ≫ (toDerivedCategory' _).map (extMap (DirectedStructure.fixRetr hf) (𝟙 M)),
    ?_, ?_⟩
  · rw [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, CornerData.extMap_comp,
      DirectedStructure.fix_retract, Category.comp_id, extMap_id, CategoryTheory.Functor.map_id]
  · rw [Category.assoc, ← Category.assoc (toDerivedCategory' _ |>.map _), ← Functor.map_comp,
      CornerData.extMap_comp, fixRetr_kernelι', Category.comp_id, ← Category.assoc,
      ← extIso_corner M (E.e v) (E.e_mem v) (E.d_e v), Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

end Split

end GorensteinSymmetry.Part4
