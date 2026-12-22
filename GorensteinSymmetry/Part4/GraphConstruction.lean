module

public import GorensteinSymmetry.Part4.RoofsAndRetracts
public import GorensteinSymmetry.Part5.DualBimodule
public import StacksFrontier.Algebra.DifferentialGraded.Endomorphism.BimoduleOfTensor
public import StacksFrontier.Algebra.DifferentialGraded.Module.CanonicalDeltaFunctorStacksSign
public import StacksFrontier.Algebra.DifferentialGraded.TensorProductInclusion
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionTriangulated
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorCounitDevissage
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorHomAdjunction
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorTriangulated
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Triangulated.Adjunction

/-! # Adjunctions for the graph construction

The bimodule correction uses extension along the right tensor factor and its
conservative right adjoint. The final passage through the localization uses
`mateIso` and the identity `counit_adjunct_eq_composite_counit`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open scoped ZeroObject

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance 10000] DifferentialGradedModule.instIsTriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k]

/-- `derivedRestriction φ` detects zero objects in `derivedCategory' B`. -/
theorem isZero_of_derivedRestriction_isZero {A B : DifferentialGradedAlgebra.{u, u} k}
    (φ : A.Hom B) {X : derivedCategory' B}
    (hX : IsZero ((derivedRestriction φ).obj X)) :
    IsZero X := by
  have : (quasiIsomorphisms' B).Q.EssSurj :=
    Localization.essSurj (quasiIsomorphisms' B).Q (quasiIsomorphisms' B)
  let M : DifferentialGradedModule B := ((quasiIsomorphisms' B).Q.objPreimage X).as
  have eM : (toDerivedCategory' B).obj M ≅ X := (quasiIsomorphisms' B).Q.objObjPreimageIso X
  have hM0 : IsZero ((derivedRestriction φ).obj ((toDerivedCategory' B).obj M)) :=
    hX.of_iso ((derivedRestriction φ).mapIso eM)
  have eRes : (derivedRestriction φ).obj ((toDerivedCategory' B).obj M) ≅
      (toDerivedCategory' A).obj (restrictScalars φ M) :=
    (derivedRestrictionFactorization φ).app ((toHomotopyCategory B).obj M)
  have hRes0 : IsZero ((toDerivedCategory' A).obj (restrictScalars φ M)) :=
    hM0.of_iso eRes.symm
  let zB : M ⟶ (0 : DifferentialGradedModule B) := 0
  let zA : restrictScalars φ M ⟶ restrictScalars φ (0 : DifferentialGradedModule B) :=
    restrictScalarsHom φ zB
  have h0A : IsZero ((toDerivedCategory' A).obj (restrictScalars φ (0 : DifferentialGradedModule B))) := by
    have hz : IsZero (restrictScalars φ (0 : DifferentialGradedModule B)) := by
      rw [IsZero.iff_id_eq_zero]
      have h0B : (𝟙 (0 : DifferentialGradedModule B)) = 0 := (isZero_zero _).eq_of_src _ _
      exact congrArg (restrictScalarsFunctor φ).map h0B
    exact (toDerivedCategory' A).map_isZero hz
  have hzA_iso : IsIso ((toDerivedCategory' A).map zA) :=
    ⟨⟨0, hRes0.eq_of_src _ _, h0A.eq_of_src _ _⟩⟩
  have hzA_qiso : QuasiIso ((forgetToCochainComplex A).map zA) :=
    (isIso_q_map_toHomotopyCategory_map_iff (A := A) zA).1 hzA_iso
  have hzB_qiso : QuasiIso ((forgetToCochainComplex B).map zB) := by
    have heq : (forgetToCochainComplex A).map zA = (forgetToCochainComplex B).map zB :=
      restrictScalarsHom_toCochainMap φ zB
    rwa [heq] at hzA_qiso
  have hzB_iso : IsIso ((toDerivedCategory' B).map zB) :=
    (isIso_q_map_toHomotopyCategory_map_iff (A := B) zB).2 hzB_qiso
  have h0B : IsZero ((toDerivedCategory' B).obj (0 : DifferentialGradedModule B)) :=
    (toDerivedCategory' B).map_isZero (isZero_zero _)
  exact (h0B.of_iso (asIso ((toDerivedCategory' B).map zB))).of_iso eM.symm

/-- Any triangulated functor `F : derivedCategory' A ⥤ derivedCategory' B` sending the regular
module `A` to a compact object preserves all compact objects. -/
theorem preservesCompact_of_regular {A B : DifferentialGradedAlgebra.{u, u} k}
    (F : derivedCategory' A ⥤ derivedCategory' B) [F.CommShift ℤ] [F.IsTriangulated]
    (hreg : IsCompactObject.{u} (F.obj ((toDerivedCategory' A).obj (regularModule A)))) :
    ∀ X : derivedCategory' A, IsCompactObject.{u} X → IsCompactObject.{u} (F.obj X) := by
  let P : ObjectProperty (derivedCategory' A) := fun X ↦ IsCompactObject.{u} (F.obj X)
  have hPiso : P.IsClosedUnderIsomorphisms :=
    ⟨fun e hX ↦ isCompactObject_of_iso (F.mapIso e.symm) hX⟩
  have hPret : P.IsStableUnderRetracts :=
    ⟨fun r hY ↦ isCompactObject_of_retract hY (F.map r.i) (F.map r.r)
      (by rw [← F.map_comp, r.retract, F.map_id])⟩
  have hPzero : P.ContainsZero :=
    ⟨⟨0, isZero_zero _, isCompactObject_of_retract
      (isCompactObject_q_regularModule B) (0 : F.obj 0 ⟶ _) 0
      ((F.map_isZero (isZero_zero _)).eq_of_src _ _)⟩⟩
  have hPshift : P.IsStableUnderShift ℤ :=
    ⟨fun n ↦ ⟨fun X hX ↦
      isCompactObject_of_iso ((F.commShiftIso n).app X) (isCompactObject_shift hX n)⟩⟩
  have hPext : P.IsTriangulatedClosed₂ :=
    ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ ↦ by
      have hT' := F.map_distinguished T hT
      have hrot := rot_of_distTriang _ hT'
      have hrot2 := rot_of_distTriang _ hrot
      have h2 : IsCompactObject.{u} ((F.obj T.obj₂)⟦(1 : ℤ)⟧) :=
        isCompactObject_obj₃ _ hrot2 h₃ (isCompactObject_shift h₁ 1)
      have e : F.obj T.obj₂ ≅ (F.obj T.obj₂)⟦(1 : ℤ)⟧⟦(-1 : ℤ)⟧ :=
        ((shiftFunctorCompIsoId (derivedCategory' B) (1 : ℤ) (-1) (by simp)).app (F.obj T.obj₂)).symm
      exact isCompactObject_of_iso e (isCompactObject_shift h2 (-1))
  have : P.IsTriangulated := ⟨⟩
  have hle : Part5.thickObj k ((toDerivedCategory' A).obj (regularModule A)) ≤ P := by
    rw [ObjectProperty.triangEnvelope_le_iff, ObjectProperty.ofObj_le_iff]
    rintro ⟨⟩
    exact hreg
  intro X hX
  exact hle X (Part5.isCompactObject_le_thickObj_regular k A X hX)

/-- Derived extension of scalars along any DGA homomorphism `φ : A → B` preserves compact objects. -/
theorem isCompactObject_derivedExtension {A B : DifferentialGradedAlgebra.{u, u} k}
    (φ : A.Hom B) {X : derivedCategory' A} (hX : IsCompactObject.{u} X) :
    IsCompactObject.{u} ((derivedTensorFunctor (DifferentialGraded.Bimodule.regular φ)).obj X) := by
  refine preservesCompact_of_regular (derivedTensorFunctor (DifferentialGraded.Bimodule.regular φ)) ?_ X hX
  exact isCompactObject_of_iso (derivedTensorRegularIso (DifferentialGraded.Bimodule.regular φ))
    (isCompactObject_q_regularModule B)

/-- Left-extension functor `extLeft L B : D(B) ⥤ D(Lᵒᵖ ⊗ B)` sending `M` to `Lᵒᵖ ⊠ M`, defined
concretely as derived extension of scalars along `tensorInclRight (oppAlgebra L) B`. -/
abbrev extLeft (L B : DifferentialGradedAlgebra.{u, u} k) :
    derivedCategory' B ⥤ derivedCategory' (tensorAlgebra L B) :=
  derivedTensorFunctor (DifferentialGraded.Bimodule.regular (tensorInclRight (oppAlgebra L) B))

/-- Restriction functor `resB_LB L B : D(Lᵒᵖ ⊗ B) ⥤ D(B)` forgetting the left `L`-action. -/
abbrev resB_LB (L B : DifferentialGradedAlgebra.{u, u} k) :
    derivedCategory' (tensorAlgebra L B) ⥤ derivedCategory' B :=
  derivedRestriction (tensorInclRight (oppAlgebra L) B)

/-- Canonical adjunction `extLeft L B ⊣ resB_LB L B`. -/
abbrev adj_extLeft (L B : DifferentialGradedAlgebra.{u, u} k) :
    extLeft L B ⊣ resB_LB L B :=
  derivedTensorFunctor_adj_derivedRestriction (tensorInclRight (oppAlgebra L) B)

/-- Right adjoint of `derivedTensorFunctor N` is triangulated (with its unique shift commutation
compatible with `derivedTensorFunctor_adj_derivedHomFunctor N`). -/
instance derivedHomFunctor_commShift {A B : DifferentialGradedAlgebra.{u, u} k}
    (N : DifferentialGraded.Bimodule A B) :
    (derivedHomData A B N.rightModule N.leftAction).functor.CommShift ℤ :=
  (derivedTensorFunctor_adj_derivedHomFunctor N).rightAdjointCommShift ℤ

instance derivedTensor_adj_derivedHom_commShift {A B : DifferentialGradedAlgebra.{u, u} k}
    (N : DifferentialGraded.Bimodule A B) :
    (derivedTensorFunctor_adj_derivedHomFunctor N).CommShift ℤ :=
  (derivedTensorFunctor_adj_derivedHomFunctor N).commShift_of_leftAdjoint ℤ

instance derivedHomFunctor_isTriangulated {A B : DifferentialGradedAlgebra.{u, u} k}
    (N : DifferentialGraded.Bimodule A B) :
    (derivedHomData A B N.rightModule N.leftAction).functor.IsTriangulated :=
  (derivedTensorFunctor_adj_derivedHomFunctor N).isTriangulated_rightAdjoint

/-- Mate isomorphism `j ⋙ F ≅ f ⋙ j` induced by `θ : G ⋙ π ≅ π ⋙ g` and the adjunctions
`G ⊣ F`, `π ⊣ j`, `g ⊣ f`. -/
def mateIso {D₁ D₂ : Type*} [Category D₁] [Category D₂]
    {π : D₁ ⥤ D₂} {j : D₂ ⥤ D₁} {g f : D₂ ⥤ D₂} {G F : D₁ ⥤ D₁}
    (adj_π : π ⊣ j) (adj_g : g ⊣ f) (adj_G : G ⊣ F)
    (θ : G ⋙ π ≅ π ⋙ g) :
    j ⋙ F ≅ f ⋙ j :=
  ((adj_G.comp adj_π).ofNatIsoLeft θ).rightAdjointUniq (adj_π.comp adj_g)

/-- Exact mate counit identity: under `θ : G ⋙ π ≅ π ⋙ g` and its mate `θR : j ⋙ F ≅ f ⋙ j`,
the `adj_π`-adjunct of the composite counit `π(G(j(f W))) ──θ──▶ g(π(j(f W))) ──g(ε^π)──▶ g(f W) ──ε^g──▶ W`
equals `G.map (θR.inv.app W) ≫ adj_G.counit.app (j.obj W)`. -/
theorem counit_adjunct_eq_composite_counit {D₁ D₂ : Type*} [Category D₁] [Category D₂]
    {π : D₁ ⥤ D₂} {j : D₂ ⥤ D₁} {g f : D₂ ⥤ D₂} {G F : D₁ ⥤ D₁}
    (adj_π : π ⊣ j) (adj_g : g ⊣ f) (adj_G : G ⊣ F)
    (θ : G ⋙ π ≅ π ⋙ g) (W : D₂) :
    G.map ((mateIso adj_π adj_g adj_G θ).inv.app W) ≫ adj_G.counit.app (j.obj W) =
      adj_π.homEquiv (G.obj (j.obj (f.obj W))) W
        (θ.hom.app (j.obj (f.obj W)) ≫ g.map (adj_π.counit.app (f.obj W)) ≫ adj_g.counit.app W) := by
  let adj₁ : π ⋙ g ⊣ j ⋙ F := (adj_G.comp adj_π).ofNatIsoLeft θ
  let adj₂ : π ⋙ g ⊣ f ⋙ j := adj_π.comp adj_g
  have hcounit : (π ⋙ g).map ((adj₁.rightAdjointUniq adj₂).inv.app W) ≫ adj₁.counit.app W =
      adj₂.counit.app W := by
    rw [Adjunction.rightAdjointUniq_inv_app]
    exact Adjunction.rightAdjointUniq_hom_app_counit adj₂ adj₁ W
  apply (adj_π.homEquiv (G.obj (j.obj (f.obj W))) W).symm.injective
  rw [Equiv.symm_apply_apply]
  change π.map (G.map ((adj₁.rightAdjointUniq adj₂).inv.app W) ≫ adj_G.counit.app (j.obj W)) ≫
      adj_π.counit.app W =
    θ.hom.app (j.obj (f.obj W)) ≫ g.map (adj_π.counit.app (f.obj W)) ≫ adj_g.counit.app W
  have hnat : (π ⋙ g).map ((adj₁.rightAdjointUniq adj₂).inv.app W) ≫
        θ.inv.app (F.obj (j.obj W)) =
      θ.inv.app (j.obj (f.obj W)) ≫
        (G ⋙ π).map ((adj₁.rightAdjointUniq adj₂).inv.app W) :=
    θ.inv.naturality ((adj₁.rightAdjointUniq adj₂).inv.app W)
  have hcounit' : (π ⋙ g).map ((adj₁.rightAdjointUniq adj₂).inv.app W) ≫
        θ.inv.app (F.obj (j.obj W)) ≫
        π.map (adj_G.counit.app (j.obj W)) ≫ adj_π.counit.app W =
      g.map (adj_π.counit.app (f.obj W)) ≫ adj_g.counit.app W := by
    simpa [adj₁, adj₂, Adjunction.ofNatIsoLeft, Adjunction.comp, Category.assoc] using hcounit
  rw [← Category.assoc, hnat, Category.assoc] at hcounit'
  have hmul := congrArg (θ.hom.app (j.obj (f.obj W)) ≫ ·) hcounit'
  simpa [Functor.comp_map, Functor.map_comp, Category.assoc] using hmul

end GorensteinSymmetry.Part4
