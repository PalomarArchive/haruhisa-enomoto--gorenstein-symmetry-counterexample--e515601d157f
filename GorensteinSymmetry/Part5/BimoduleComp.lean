module

public import GorensteinSymmetry.Part4.FieldKProj
public import GorensteinSymmetry.DG.TensorComparison
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleComposition
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorAssocHomotopy
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorBimoduleShift
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorUnit
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorBaseChangeFirstVariable
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorBimoduleMap
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorNatTransCommShift
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Bimodule shifts, composition over a field, and binary direct sums

Bimodule constructions over a field `k`

1. **`shiftBimodule N m`:** shifting a differential graded `(A, B)`-bimodule by `m : ℤ`, together
   with `derivedTensorFunctor_shiftBimoduleIso : derivedTensorFunctor (shiftBimodule N m) ≅
   derivedTensorFunctor N ⋙ shiftFunctor (derivedCategory' B) m`.
2. **`isIso_derivedTensorFunctorCounit_baseChangeModule`** and
   **`derivedTensorFunctorCompIso_over_field`:** unconditional composition of derived tensor
   functors over a field `k`:
   `derivedTensorFunctor N ⋙ derivedTensorFunctor N' ≅
     derivedTensorFunctor (compTensor (propertyPResolution N) N')`.
3. **`biprodBimodule N₁ N₂`:** binary direct sum of `(A, B)`-bimodules with concrete product
   carrier `N₁.rightModule.M × N₂.rightModule.M`, projections/inclusions, and
   `derivedTensorFunctor_biprodBimoduleIso`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CochainComplex.HomComplex
open DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open scoped DirectSum TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part5

universe u

variable {k : Type u} [Field k]

/-! ### Shifting a bimodule -/

section ShiftBimodule

variable {A B : DifferentialGradedAlgebra.{u, u} k}

/-- Natural isomorphism of plain tensor functors induced by an isomorphism of bimodules. -/
def tensorModuleNatIsoOfBimoduleIso {N N' : DifferentialGraded.Bimodule A B} (e : N ≅ N') :
    tensorCompFunctor N ≅ tensorCompFunctor N' where
  hom := tensorModuleNatTrans e.hom
  inv := tensorModuleNatTrans e.inv
  hom_inv_id := by rw [← tensorModuleNatTrans_comp, e.hom_inv_id, tensorModuleNatTrans_id]
  inv_hom_id := by rw [← tensorModuleNatTrans_comp, e.inv_hom_id, tensorModuleNatTrans_id]

/-- The `m`-shifted `(A, B)`-bimodule `N[m]`. -/
def shiftBimodule (N : DifferentialGraded.Bimodule A B) (m : ℤ) :
    DifferentialGraded.Bimodule A B :=
  ofTensorModule A B (DifferentialGradedModule.shift (toTensorModule A B N) m)

/-- Natural isomorphism `tensorCompFunctor (shiftBimodule N m) ≅
tensorCompFunctor N ⋙ shiftFunctor B m`. -/
def tensorCompFunctor_shiftBimoduleIso (N : DifferentialGraded.Bimodule A B) (m : ℤ) :
    tensorCompFunctor (shiftBimodule N m) ≅
      tensorCompFunctor N ⋙ DifferentialGradedModule.shiftFunctor B m :=
  NatIso.ofComponents
    (fun W ↦
      (tensorBimoduleShiftIso A B W (toTensorModule A B N) m :
          (tensorCompFunctor (shiftBimodule N m)).obj W ≅
            (DifferentialGradedModule.shiftFunctor B m).obj
              ((tensorCompFunctor (ofTensorModule A B (toTensorModule A B N))).obj W)) ≪≫
        (DifferentialGradedModule.shiftFunctor B m).mapIso
          ((tensorModuleNatIsoOfBimoduleIso (ofTensorModuleToTensorModuleIso A B N)).app W))
    (fun {W W'} ρ ↦ by
      have h1 := tensorBimoduleShiftIso_naturality A B ρ (toTensorModule A B N) m
      have h2 :=
        (tensorModuleNatIsoOfBimoduleIso (ofTensorModuleToTensorModuleIso A B N)).hom.naturality ρ
      have hmap : (DifferentialGradedModule.shiftFunctor B m).map
            ((tensorBimoduleNatTrans A B ρ).app (toTensorModule A B N)) ≫
          (DifferentialGradedModule.shiftFunctor B m).map
            ((tensorModuleNatIsoOfBimoduleIso (ofTensorModuleToTensorModuleIso A B N)).hom.app W') =
          (DifferentialGradedModule.shiftFunctor B m).map
            ((tensorModuleNatIsoOfBimoduleIso (ofTensorModuleToTensorModuleIso A B N)).hom.app W) ≫
          (DifferentialGradedModule.shiftFunctor B m).map ((tensorCompFunctor N).map ρ) := by
        have hcomp1 : (DifferentialGradedModule.shiftFunctor B m).map
              ((ofTensorModule A B (toTensorModule A B N)).tensorCompFunctor.map ρ) ≫
            (DifferentialGradedModule.shiftFunctor B m).map
              ((tensorModuleNatIsoOfBimoduleIso (ofTensorModuleToTensorModuleIso A B N)).hom.app W') =
            (DifferentialGradedModule.shiftFunctor B m).map
              ((ofTensorModule A B (toTensorModule A B N)).tensorCompFunctor.map ρ ≫
                (tensorModuleNatIsoOfBimoduleIso (ofTensorModuleToTensorModuleIso A B N)).hom.app W') :=
          ((DifferentialGradedModule.shiftFunctor B m).map_comp _ _).symm
        have hcomp2 : (DifferentialGradedModule.shiftFunctor B m).map
              ((tensorModuleNatIsoOfBimoduleIso (ofTensorModuleToTensorModuleIso A B N)).hom.app W) ≫
            (DifferentialGradedModule.shiftFunctor B m).map ((tensorCompFunctor N).map ρ) =
            (DifferentialGradedModule.shiftFunctor B m).map
              ((tensorModuleNatIsoOfBimoduleIso (ofTensorModuleToTensorModuleIso A B N)).hom.app W ≫
                (tensorCompFunctor N).map ρ) :=
          ((DifferentialGradedModule.shiftFunctor B m).map_comp _ _).symm
        exact hcomp1.trans ((congrArg (DifferentialGradedModule.shiftFunctor B m).map h2).trans hcomp2.symm)
      change (tensorBimoduleNatTrans A B ρ).app
            (DifferentialGradedModule.shift (toTensorModule A B N) m) ≫
          ((tensorBimoduleShiftIso A B W' (toTensorModule A B N) m).hom ≫
          (DifferentialGradedModule.shiftFunctor B m).map
            ((tensorModuleNatIsoOfBimoduleIso (ofTensorModuleToTensorModuleIso A B N)).hom.app W')) =
        ((tensorBimoduleShiftIso A B W (toTensorModule A B N) m).hom ≫
          (DifferentialGradedModule.shiftFunctor B m).map
            ((tensorModuleNatIsoOfBimoduleIso (ofTensorModuleToTensorModuleIso A B N)).hom.app W)) ≫
          (DifferentialGradedModule.shiftFunctor B m).map ((tensorCompFunctor N).map ρ)
      rw [← Category.assoc, h1, Category.assoc, Category.assoc, hmap]
      rfl)

/-- Natural isomorphism `derivedTensorFunctor (shiftBimodule N m) ≅
derivedTensorFunctor N ⋙ shiftFunctor (derivedCategory' B) m`. -/
def derivedTensorFunctor_shiftBimoduleIso (N : DifferentialGraded.Bimodule A B) (m : ℤ) :
    derivedTensorFunctor (shiftBimodule N m) ≅
      derivedTensorFunctor N ⋙ CategoryTheory.shiftFunctor (derivedCategory' B) m := by
  let eMod := tensorCompFunctor_shiftBimoduleIso N m
  let eH : tensorHomotopyFunctor (shiftBimodule N m) ≅
      tensorHomotopyFunctor N ⋙ CategoryTheory.shiftFunctor (HomotopyCategory B) m :=
    NatIso.ofComponents
      (fun X ↦
        (Iso.app (tensorCompFunctor_quotient (shiftBimodule N m)) X.as).symm ≪≫
          (toHomotopyCategory B).mapIso (eMod.app X.as) ≪≫
          ((toHomotopyCategory B).commShiftIso m).app ((tensorCompFunctor N).obj X.as) ≪≫
          (CategoryTheory.shiftFunctor (HomotopyCategory B) m).mapIso
            (Iso.app (tensorCompFunctor_quotient N) X.as))
      (fun {X Y} f ↦ by
        obtain ⟨f, rfl⟩ := (toHomotopyCategory A).map_surjective f
        have hq1 : (tensorHomotopyFunctor (shiftBimodule N m)).map ((toHomotopyCategory A).map f) ≫
              (tensorCompFunctor_quotient (shiftBimodule N m)).inv.app Y.as =
            (tensorCompFunctor_quotient (shiftBimodule N m)).inv.app X.as ≫
              (toHomotopyCategory B).map ((tensorCompFunctor (shiftBimodule N m)).map f) :=
          (tensorCompFunctor_quotient (shiftBimodule N m)).inv.naturality f
        have hmod : (toHomotopyCategory B).map ((tensorCompFunctor (shiftBimodule N m)).map f) ≫
              (toHomotopyCategory B).map (eMod.hom.app Y.as) =
            (toHomotopyCategory B).map (eMod.hom.app X.as) ≫
              (toHomotopyCategory B).map
                ((DifferentialGradedModule.shiftFunctor B m).map ((tensorCompFunctor N).map f)) := by
          rw [← Functor.map_comp, ← Functor.map_comp]
          exact congrArg (toHomotopyCategory B).map (eMod.hom.naturality f)
        have hsh : (toHomotopyCategory B).map
                ((DifferentialGradedModule.shiftFunctor B m).map ((tensorCompFunctor N).map f)) ≫
              ((toHomotopyCategory B).commShiftIso m).hom.app ((tensorCompFunctor N).obj Y.as) =
            ((toHomotopyCategory B).commShiftIso m).hom.app ((tensorCompFunctor N).obj X.as) ≫
              (CategoryTheory.shiftFunctor (HomotopyCategory B) m).map
                ((toHomotopyCategory B).map ((tensorCompFunctor N).map f)) :=
          ((toHomotopyCategory B).commShiftIso m).hom.naturality ((tensorCompFunctor N).map f)
        have hq2 : (CategoryTheory.shiftFunctor (HomotopyCategory B) m).map
                ((toHomotopyCategory B).map ((tensorCompFunctor N).map f)) ≫
              (CategoryTheory.shiftFunctor (HomotopyCategory B) m).map
                ((tensorCompFunctor_quotient N).hom.app Y.as) =
            (CategoryTheory.shiftFunctor (HomotopyCategory B) m).map
                ((tensorCompFunctor_quotient N).hom.app X.as) ≫
              (CategoryTheory.shiftFunctor (HomotopyCategory B) m).map
                ((tensorHomotopyFunctor N).map ((toHomotopyCategory A).map f)) := by
          rw [← Functor.map_comp, ← Functor.map_comp]
          exact congrArg (CategoryTheory.shiftFunctor (HomotopyCategory B) m).map
            ((tensorCompFunctor_quotient N).hom.naturality f)
        change (tensorHomotopyFunctor (shiftBimodule N m)).map ((toHomotopyCategory A).map f) ≫
              ((tensorCompFunctor_quotient (shiftBimodule N m)).inv.app Y.as ≫
                (toHomotopyCategory B).map (eMod.hom.app Y.as) ≫
                ((toHomotopyCategory B).commShiftIso m).hom.app ((tensorCompFunctor N).obj Y.as) ≫
                (CategoryTheory.shiftFunctor (HomotopyCategory B) m).map
                  ((tensorCompFunctor_quotient N).hom.app Y.as)) =
            ((tensorCompFunctor_quotient (shiftBimodule N m)).inv.app X.as ≫
              (toHomotopyCategory B).map (eMod.hom.app X.as) ≫
              ((toHomotopyCategory B).commShiftIso m).hom.app ((tensorCompFunctor N).obj X.as) ≫
              (CategoryTheory.shiftFunctor (HomotopyCategory B) m).map
                ((tensorCompFunctor_quotient N).hom.app X.as)) ≫
              (CategoryTheory.shiftFunctor (HomotopyCategory B) m).map
                ((tensorHomotopyFunctor N).map ((toHomotopyCategory A).map f))
        simp only [Category.assoc]
        rw [← Category.assoc ((tensorHomotopyFunctor (shiftBimodule N m)).map _), hq1,
          Category.assoc,
          ← Category.assoc ((toHomotopyCategory B).map ((tensorCompFunctor (shiftBimodule N m)).map f)),
          hmod, Category.assoc,
          ← Category.assoc ((toHomotopyCategory B).map
            ((DifferentialGradedModule.shiftFunctor B m).map _)),
          hsh, Category.assoc, hq2])
  let eD : tensorFunctorToDerivedCategory (shiftBimodule N m) ≅
      tensorFunctorToDerivedCategory N ⋙ CategoryTheory.shiftFunctor (derivedCategory' B) m :=
    Functor.isoWhiskerRight eH (quasiIsomorphisms' B).Q ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (tensorHomotopyFunctor N)
        ((quasiIsomorphisms' B).Q.commShiftIso m) ≪≫
      (Functor.associator _ _ _).symm
  let α : (quasiIsomorphisms' A).Q ⋙
      (derivedTensorFunctor N ⋙ CategoryTheory.shiftFunctor (derivedCategory' B) m) ⟶
      tensorFunctorToDerivedCategory N ⋙ CategoryTheory.shiftFunctor (derivedCategory' B) m :=
    (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (derivedTensorFunctorCounit N)
        (CategoryTheory.shiftFunctor (derivedCategory' B) m)
  haveI : (derivedTensorFunctor (shiftBimodule N m)).IsRightKanExtension
      (derivedTensorFunctorCounit (shiftBimodule N m)) :=
    (derivedTensorFunctor_isLeftDerivedFunctor (shiftBimodule N m)).isRightKanExtension
  haveI : (derivedTensorFunctor N).IsRightKanExtension (derivedTensorFunctorCounit N) :=
    (derivedTensorFunctor_isLeftDerivedFunctor N).isRightKanExtension
  haveI : (derivedTensorFunctor N ⋙
      CategoryTheory.shiftFunctor (derivedCategory' B) m).IsRightKanExtension α :=
    (Functor.isRightKanExtension_postcompose₂_iff (derivedTensorFunctor N)
      (derivedTensorFunctorCounit N)
      (CategoryTheory.shiftFunctor (derivedCategory' B) m)).mpr inferInstance
  exact Functor.rightKanExtensionUniqueOfIso
    (derivedTensorFunctor (shiftBimodule N m)) (derivedTensorFunctorCounit (shiftBimodule N m))
    eD (derivedTensorFunctor N ⋙ CategoryTheory.shiftFunctor (derivedCategory' B) m) α

end ShiftBimodule

/-! ### Unconditional bimodule composition over a field `k` -/

section FieldComposition

variable {A B C : DifferentialGradedAlgebra.{u, u} k}

/-- Right `B`-action on a pure tensor in `baseChangeModule A B`. -/
lemma baseChange_smul_tmul (A B : DifferentialGradedAlgebra.{u, u} k)
    (a : A.A) (b₁ b₂ : B.A) :
    let x : (DifferentialGraded.baseChangeModule A B).M :=
      (a ᵍ⊗ₜ[k] b₁ : A.grading ᵍ⊗[k] B.grading)
    MulOpposite.op b₂ • x = (a ᵍ⊗ₜ[k] (b₁ * b₂) : A.grading ᵍ⊗[k] B.grading) :=
  DifferentialGradedAlgebra.tmul_mul_one_tmul A B a b₁ b₂

/-- Differential on a pure tensor with homogeneous left factor in `baseChangeModule A B`. -/
lemma baseChange_d_tmul (A B : DifferentialGradedAlgebra.{u, u} k)
    {p : ℤ} (a : A.grading p) (b : B.A) :
    (DifferentialGraded.baseChangeModule A B).d
        ((a.1 ᵍ⊗ₜ[k] b : A.grading ᵍ⊗[k] B.grading) : (DifferentialGraded.baseChangeModule A B).M) =
      (A.d a.1 ᵍ⊗ₜ[k] b : A.grading ᵍ⊗[k] B.grading) +
        (p.negOnePow : ℤ) • (a.1 ᵍ⊗ₜ[k] B.d b : A.grading ᵍ⊗[k] B.grading) :=
  DifferentialGraded.tensorProductDifferential_tmul_of_mem (X := A) (Y := B) p a.1 a.2 b

/-- Over a field `k`, the comparison `derivedTensorFunctorCounit N'` is invertible at
`baseChangeModule A B = (A ⊗_k B)_B` for every `(B, C)`-bimodule `N'`. -/
theorem isIso_derivedTensorFunctorCounit_baseChangeModule
    (A B C : DifferentialGradedAlgebra.{u, u} k) (N' : DifferentialGraded.Bimodule B C) :
    IsIso ((derivedTensorFunctorCounit N').app
      ((toHomotopyCategory B).obj (DifferentialGraded.baseChangeModule A B))) :=
  isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal N' _
    (Part4.kProj_tensorRes (X := A) (Y := B))

/-- Tag 0BZ3 (without `InverseLimit`): if `derivedTensorFunctorCounit N'` is invertible at
`N.rightModule`, then `derivedTensorFunctor N ⋙ derivedTensorFunctor N' ≅
derivedTensorFunctor (compTensor N N')`. -/
def derivedTensorFunctorCompTensorIso_local
    (N : DifferentialGraded.Bimodule A B) (N' : DifferentialGraded.Bimodule B C)
    (hiso : IsIso ((derivedTensorFunctorCounit N').app
      ((toHomotopyCategory B).obj N.rightModule))) :
    derivedTensorFunctor N ⋙ derivedTensorFunctor N' ≅
      derivedTensorFunctor (compTensor N N') := by
  let derivedAssocCounit : (quasiIsomorphisms' A).Q ⋙
      (derivedTensorFunctor N ⋙ derivedTensorFunctor N') ⟶
      (tensorHomotopyFunctor N ⋙ tensorHomotopyFunctor N') ⋙ (quasiIsomorphisms' C).Q :=
    (Functor.associator (quasiIsomorphisms' A).Q (derivedTensorFunctor N)
        (derivedTensorFunctor N')).inv ≫
      Functor.whiskerRight (derivedTensorFunctorCounit N) (derivedTensorFunctor N') ≫
        (Functor.associator (tensorHomotopyFunctor N) (quasiIsomorphisms' B).Q
            (derivedTensorFunctor N')).hom ≫
          Functor.whiskerLeft (tensorHomotopyFunctor N) (derivedTensorFunctorCounit N') ≫
            (Functor.associator (tensorHomotopyFunctor N) (tensorHomotopyFunctor N')
              (quasiIsomorphisms' C).Q).inv
  let ordinaryAssocNatTrans :
      (tensorHomotopyFunctor N ⋙ tensorHomotopyFunctor N') ⋙ (quasiIsomorphisms' C).Q ⟶
        tensorFunctorToDerivedCategory (compTensor N N') :=
    Functor.whiskerRight (tensorHomotopyFunctorAssocIso N N').inv (quasiIsomorphisms' C).Q
  let τ : derivedTensorFunctor N ⋙ derivedTensorFunctor N' ⟶
      derivedTensorFunctor (compTensor N N') :=
    Functor.leftDerivedNatTrans (derivedTensorFunctor N ⋙ derivedTensorFunctor N')
      (derivedTensorFunctor (compTensor N N')) derivedAssocCounit
      (derivedTensorFunctorCounit (compTensor N N')) (quasiIsomorphisms' A)
      ordinaryAssocNatTrans
  have hτ_comp : ∀ X : HomotopyCategory A,
      τ.app ((quasiIsomorphisms' A).Q.obj X) ≫
          (derivedTensorFunctorCounit (compTensor N N')).app X =
        (derivedAssocCounit.app X) ≫ (ordinaryAssocNatTrans.app X) :=
    fun X ↦ Functor.leftDerivedNatTrans_app (derivedTensorFunctor N ⋙ derivedTensorFunctor N')
      (derivedTensorFunctor (compTensor N N')) derivedAssocCounit
      (derivedTensorFunctorCounit (compTensor N N')) (quasiIsomorphisms' A)
      ordinaryAssocNatTrans X
  haveI : NatTrans.CommShift ordinaryAssocNatTrans ℤ :=
    inferInstanceAs (NatTrans.CommShift (Functor.whiskerRight
      (tensorHomotopyFunctorAssocIso N N').inv (quasiIsomorphisms' C).Q) ℤ)
  haveI : NatTrans.CommShift derivedAssocCounit ℤ := by
    have h1 : NatTrans.CommShift (Functor.associator (quasiIsomorphisms' A).Q
        (derivedTensorFunctor N) (derivedTensorFunctor N')).inv ℤ := inferInstance
    have h2 : NatTrans.CommShift (Functor.whiskerRight (derivedTensorFunctorCounit N)
        (derivedTensorFunctor N')) ℤ := inferInstance
    have h3 : NatTrans.CommShift (Functor.associator (tensorHomotopyFunctor N)
        (quasiIsomorphisms' B).Q (derivedTensorFunctor N')).hom ℤ := inferInstance
    have h4 : NatTrans.CommShift (Functor.whiskerLeft (tensorHomotopyFunctor N)
        (derivedTensorFunctorCounit N')) ℤ := inferInstance
    have h5 : NatTrans.CommShift (Functor.associator (tensorHomotopyFunctor N)
        (tensorHomotopyFunctor N') (quasiIsomorphisms' C).Q).inv ℤ := inferInstance
    have h45 := @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h4 h5
    have h345 := @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h3 h45
    have h2345 := @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h2 h345
    exact @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h1 h2345
  haveI : NatTrans.CommShift τ ℤ :=
    Functor.leftDerivedNatTrans_commShift (derivedTensorFunctor N ⋙ derivedTensorFunctor N')
      (derivedTensorFunctor (compTensor N N')) derivedAssocCounit
      (derivedTensorFunctorCounit (compTensor N N')) (quasiIsomorphisms' A) ℤ
      ordinaryAssocNatTrans
  have := (derivedTensorFunctor_adj_derivedHomFunctor N).leftAdjoint_preservesColimits
  have := (derivedTensorFunctor_adj_derivedHomFunctor N').leftAdjoint_preservesColimits
  have := (derivedTensorFunctor_adj_derivedHomFunctor (compTensor N N')).leftAdjoint_preservesColimits
  have : IsIso τ := by
    apply isIso_of_regular
    let X := (toHomotopyCategory A).obj (regularModule A)
    have hL := leftOrthogonal_acyclic_toHomotopyCategory_regularModule A
    have hcN : IsIso ((derivedTensorFunctorCounit N).app X) :=
      isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal N X hL
    have hcNN' : IsIso ((derivedTensorFunctorCounit (compTensor N N')).app X) :=
      isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal (compTensor N N') X hL
    let e : (toHomotopyCategory B).obj N.rightModule ≅ (tensorHomotopyFunctor N).obj X :=
      (toHomotopyCategory B).mapIso (tensorRegularIso N).val.symm ≪≫
        Iso.app (tensorCompFunctor_quotient N) (regularModule A)
    have hcN' : IsIso ((derivedTensorFunctorCounit N').app ((tensorHomotopyFunctor N).obj X)) :=
      StacksDraft.NatTransDevissage.isIso_app_of_iso (derivedTensorFunctorCounit N') e hiso
    have hα : IsIso (derivedAssocCounit.app X) := by
      have h : derivedAssocCounit.app X =
          (derivedTensorFunctor N').map ((derivedTensorFunctorCounit N).app X) ≫
            (derivedTensorFunctorCounit N').app ((tensorHomotopyFunctor N).obj X) := by
        simp [derivedAssocCounit]
      rw [h]
      infer_instance
    have hord : IsIso (ordinaryAssocNatTrans.app X) := by
      have h : ordinaryAssocNatTrans.app X =
          (quasiIsomorphisms' C).Q.map ((tensorHomotopyFunctorAssocIso N N').inv.app X) := rfl
      rw [h]
      exact (inferInstance : IsIso ((quasiIsomorphisms' C).Q.map
        ((Iso.app (tensorHomotopyFunctorAssocIso N N') X).inv)))
    have hcomp : IsIso (τ.app ((quasiIsomorphisms' A).Q.obj X) ≫
        (derivedTensorFunctorCounit (compTensor N N')).app X) := by
      rw [hτ_comp X]
      infer_instance
    exact IsIso.of_isIso_comp_right (τ.app ((quasiIsomorphisms' A).Q.obj X))
      ((derivedTensorFunctorCounit (compTensor N N')).app X)
  exact asIso τ

/-- **Unconditional bimodule composition over a field `k`:** for any dg `k`-algebras `A, B, C`,
`(A, B)`-bimodule `N`, and `(B, C)`-bimodule `N'`,
`derivedTensorFunctor N ⋙ derivedTensorFunctor N' ≅
  derivedTensorFunctor (compTensor (propertyPResolution N) N')`. -/
def derivedTensorFunctorCompIso_over_field
    (N : DifferentialGraded.Bimodule A B) (N' : DifferentialGraded.Bimodule B C) :
    derivedTensorFunctor N ⋙ derivedTensorFunctor N' ≅
      derivedTensorFunctor (compTensor (propertyPResolution N) N') := by
  have hqN : QuasiIso ((forgetToCochainComplex B).map (propertyPResolutionHom N).rightHom) :=
    quasiIso_propertyPResolutionHom N
  haveI : IsIso (derivedTensorNatTrans (propertyPResolutionHom N)) :=
    isIso_derivedTensorNatTrans_of_quasiIso (propertyPResolutionHom N) hqN
  have hP : Nonempty (PropertyPFiltration (toTensorModule A B (propertyPResolution N))) :=
    nonempty_propertyPFiltration_propertyPResolution N
  have hbase : IsIso ((derivedTensorFunctorCounit N').app
      ((toHomotopyCategory B).obj (DifferentialGraded.baseChangeModule A B))) :=
    isIso_derivedTensorFunctorCounit_baseChangeModule A B C N'
  have hiso : IsIso ((derivedTensorFunctorCounit N').app
      ((toHomotopyCategory B).obj (propertyPResolution N).rightModule)) :=
    isIso_derivedTensorFunctorCounit_app_rightModule_of_propertyP N' hbase
      (propertyPResolution N) hP
  exact Functor.isoWhiskerRight (asIso (derivedTensorNatTrans (propertyPResolutionHom N))).symm
      (derivedTensorFunctor N') ≪≫
    derivedTensorFunctorCompTensorIso_local (propertyPResolution N) N' hiso

end FieldComposition

/-! ### Binary direct sum of bimodules -/

section BiprodBimodule

variable {A B : DifferentialGradedAlgebra.{u, u} k}

/-- Helper inclusion of `M₁.grading n` into `(M₁.grading n).prod (M₂.grading n)`. -/
def prodInlGraded (M₁ M₂ : DifferentialGradedModule.{u, u, u} B) (n : ℤ) :
    M₁.grading n →+ (M₁.grading n).prod (M₂.grading n) where
  toFun y := ⟨(y.1, 0), y.2, Submodule.zero_mem _⟩
  map_zero' := Subtype.ext (Prod.ext rfl rfl)
  map_add' _ _ := Subtype.ext (Prod.ext rfl (add_zero _).symm)

/-- Helper inclusion of `M₂.grading n` into `(M₁.grading n).prod (M₂.grading n)`. -/
def prodInrGraded (M₁ M₂ : DifferentialGradedModule.{u, u, u} B) (n : ℤ) :
    M₂.grading n →+ (M₁.grading n).prod (M₂.grading n) where
  toFun y := ⟨(0, y.1), Submodule.zero_mem _, y.2⟩
  map_zero' := Subtype.ext (Prod.ext rfl rfl)
  map_add' _ _ := Subtype.ext (Prod.ext (add_zero _).symm rfl)

/-- Concrete binary direct sum of two right dg `B`-modules on the product carrier `M₁ × M₂`. -/
def prodDGModule (M₁ M₂ : DifferentialGradedModule.{u, u, u} B) :
    DifferentialGradedModule.{u, u, u} B where
  M := M₁.M × M₂.M
  rmodule := inferInstance
  isScalarTower :=
    { smul_assoc := fun r b x ↦ Prod.ext (smul_assoc r b x.1) (smul_assoc r b x.2) }
  grading n := (M₁.grading n).prod (M₂.grading n)
  decomposition :=
    { decompose' := fun x ↦
        DirectSum.map (prodInlGraded M₁ M₂) (DirectSum.decompose M₁.grading x.1) +
        DirectSum.map (prodInrGraded M₁ M₂) (DirectSum.decompose M₂.grading x.2)
      left_inv := fun x ↦ by
        simp only [map_add]
        refine Prod.ext ?_ ?_
        · have h1 : (DirectSum.coeAddMonoidHom (fun n ↦ (M₁.grading n).prod (M₂.grading n))
              (DirectSum.map (prodInlGraded M₁ M₂) (DirectSum.decompose M₁.grading x.1))).1 = x.1 := by
            have hinv : DirectSum.coeAddMonoidHom M₁.grading (DirectSum.decompose M₁.grading x.1) =
                x.1 := DirectSum.Decomposition.left_inv (ℳ := M₁.grading) x.1
            have hmap : ∀ z : DirectSum ℤ (fun n ↦ M₁.grading n),
                (DirectSum.coeAddMonoidHom (fun n ↦ (M₁.grading n).prod (M₂.grading n))
                  (DirectSum.map (prodInlGraded M₁ M₂) z)).1 = DirectSum.coeAddMonoidHom M₁.grading z := by
              intro z
              induction z using DirectSum.induction_on with
              | zero => simp
              | of n y => simp [prodInlGraded]
              | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
            rw [hmap, hinv]
          have h2 : (DirectSum.coeAddMonoidHom (fun n ↦ (M₁.grading n).prod (M₂.grading n))
              (DirectSum.map (prodInrGraded M₁ M₂) (DirectSum.decompose M₂.grading x.2))).1 = 0 := by
            have hmap : ∀ z : DirectSum ℤ (fun n ↦ M₂.grading n),
                (DirectSum.coeAddMonoidHom (fun n ↦ (M₁.grading n).prod (M₂.grading n))
                  (DirectSum.map (prodInrGraded M₁ M₂) z)).1 = 0 := by
              intro z
              induction z using DirectSum.induction_on with
              | zero => simp
              | of n y => simp [prodInrGraded]
              | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
            exact hmap _
          change _ + _ = x.1
          rw [h1, h2, add_zero]
        · have h1 : (DirectSum.coeAddMonoidHom (fun n ↦ (M₁.grading n).prod (M₂.grading n))
              (DirectSum.map (prodInlGraded M₁ M₂) (DirectSum.decompose M₁.grading x.1))).2 = 0 := by
            have hmap : ∀ z : DirectSum ℤ (fun n ↦ M₁.grading n),
                (DirectSum.coeAddMonoidHom (fun n ↦ (M₁.grading n).prod (M₂.grading n))
                  (DirectSum.map (prodInlGraded M₁ M₂) z)).2 = 0 := by
              intro z
              induction z using DirectSum.induction_on with
              | zero => simp
              | of n y => simp [prodInlGraded]
              | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
            exact hmap _
          have h2 : (DirectSum.coeAddMonoidHom (fun n ↦ (M₁.grading n).prod (M₂.grading n))
              (DirectSum.map (prodInrGraded M₁ M₂) (DirectSum.decompose M₂.grading x.2))).2 = x.2 := by
            have hinv : DirectSum.coeAddMonoidHom M₂.grading (DirectSum.decompose M₂.grading x.2) =
                x.2 := DirectSum.Decomposition.left_inv (ℳ := M₂.grading) x.2
            have hmap : ∀ z : DirectSum ℤ (fun n ↦ M₂.grading n),
                (DirectSum.coeAddMonoidHom (fun n ↦ (M₁.grading n).prod (M₂.grading n))
                  (DirectSum.map (prodInrGraded M₁ M₂) z)).2 = DirectSum.coeAddMonoidHom M₂.grading z := by
              intro z
              induction z using DirectSum.induction_on with
              | zero => simp
              | of n y => simp [prodInrGraded]
              | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
            rw [hmap, hinv]
          change _ + _ = x.2
          rw [h1, h2, zero_add]
      right_inv := fun z ↦ by
        induction z using DirectSum.induction_on with
        | zero => simp
        | of n y =>
          simp only [DirectSum.coeAddMonoidHom_of]
          rw [DirectSum.decompose_of_mem M₁.grading y.2.1,
            DirectSum.decompose_of_mem M₂.grading y.2.2]
          apply DFinsupp.ext
          intro m
          by_cases hm : m = n
          · subst hm
            simp only [DirectSum.add_apply, DirectSum.map_of, DirectSum.of_eq_same,
              prodInlGraded, prodInrGraded, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            apply Subtype.ext
            exact Prod.ext (add_zero y.1.1) (zero_add y.1.2)
          · simp [DirectSum.map_of, DirectSum.of_eq_of_ne _ _ _ hm]
        | add z₁ z₂ hz₁ hz₂ =>
          have hadd : (DirectSum.coeAddMonoidHom (fun n ↦ (M₁.grading n).prod (M₂.grading n)))
              (z₁ + z₂) =
            (DirectSum.coeAddMonoidHom (fun n ↦ (M₁.grading n).prod (M₂.grading n))) z₁ +
            (DirectSum.coeAddMonoidHom (fun n ↦ (M₁.grading n).prod (M₂.grading n))) z₂ :=
            map_add _ z₁ z₂
          rw [hadd]
          change DirectSum.map (prodInlGraded M₁ M₂) (DirectSum.decompose M₁.grading
                (((DirectSum.coeAddMonoidHom _ z₁).1) + ((DirectSum.coeAddMonoidHom _ z₂).1))) +
              DirectSum.map (prodInrGraded M₁ M₂) (DirectSum.decompose M₂.grading
                (((DirectSum.coeAddMonoidHom _ z₁).2) + ((DirectSum.coeAddMonoidHom _ z₂).2))) =
            z₁ + z₂
          simp only [DirectSum.decompose_add, map_add]
          calc (DirectSum.map (prodInlGraded M₁ M₂) (DirectSum.decompose M₁.grading (DirectSum.coeAddMonoidHom _ z₁).1) +
                DirectSum.map (prodInlGraded M₁ M₂) (DirectSum.decompose M₁.grading (DirectSum.coeAddMonoidHom _ z₂).1)) +
               (DirectSum.map (prodInrGraded M₁ M₂) (DirectSum.decompose M₂.grading (DirectSum.coeAddMonoidHom _ z₁).2) +
                DirectSum.map (prodInrGraded M₁ M₂) (DirectSum.decompose M₂.grading (DirectSum.coeAddMonoidHom _ z₂).2))
              = (DirectSum.map (prodInlGraded M₁ M₂) (DirectSum.decompose M₁.grading (DirectSum.coeAddMonoidHom _ z₁).1) +
                 DirectSum.map (prodInrGraded M₁ M₂) (DirectSum.decompose M₂.grading (DirectSum.coeAddMonoidHom _ z₁).2)) +
                (DirectSum.map (prodInlGraded M₁ M₂) (DirectSum.decompose M₁.grading (DirectSum.coeAddMonoidHom _ z₂).1) +
                 DirectSum.map (prodInrGraded M₁ M₂) (DirectSum.decompose M₂.grading (DirectSum.coeAddMonoidHom _ z₂).2)) := by
                abel
            _ = z₁ + z₂ := by dsimp only at hz₁ hz₂; rw [hz₁, hz₂] }
  smul_mem n₁ n₂ x a hx ha :=
    ⟨M₁.smul_mem n₁ n₂ x.1 a hx.1 ha, M₂.smul_mem n₁ n₂ x.2 a hx.2 ha⟩
  d := M₁.d.prodMap M₂.d
  d_mem n x hx := ⟨M₁.d_mem n x.1 hx.1, M₂.d_mem n x.2 hx.2⟩
  d_comp_d := LinearMap.ext fun x ↦
    Prod.ext (LinearMap.congr_fun M₁.d_comp_d x.1) (LinearMap.congr_fun M₂.d_comp_d x.2)
  leibniz n m x a hx ha :=
    Prod.ext (M₁.leibniz n m x.1 a hx.1 ha) (M₂.leibniz n m x.2 a hx.2 ha)

/-- Binary direct sum `N₁ ⊕ N₂` of `(A, B)`-bimodules on the product carrier `N₁.M × N₂.M`. -/
def biprodBimodule (N₁ N₂ : DifferentialGraded.Bimodule A B) :
    DifferentialGraded.Bimodule A B where
  rightModule := prodDGModule N₁.rightModule N₂.rightModule
  leftAction :=
    let mkCochain (n : ℤ) (a : A.grading n) :
        Cochain (prodDGModule N₁.rightModule N₂.rightModule).toCochainComplex
          (prodDGModule N₁.rightModule N₂.rightModule).toCochainComplex n :=
      Cochain.mk fun p q hpq ↦ ModuleCat.ofHom
        { toFun := fun x ↦
            ⟨(((N₁.leftAction.val.action n a).v p q hpq ⟨x.1.1, x.2.1⟩).1,
              ((N₂.leftAction.val.action n a).v p q hpq ⟨x.1.2, x.2.2⟩).1),
             ((N₁.leftAction.val.action n a).v p q hpq ⟨x.1.1, x.2.1⟩).2,
             ((N₂.leftAction.val.action n a).v p q hpq ⟨x.1.2, x.2.2⟩).2⟩
          map_add' := fun x₁ x₂ ↦ Subtype.ext <| Prod.ext
            (congrArg Subtype.val (map_add ((N₁.leftAction.val.action n a).v p q hpq).hom
              ⟨x₁.1.1, x₁.2.1⟩ ⟨x₂.1.1, x₂.2.1⟩))
            (congrArg Subtype.val (map_add ((N₂.leftAction.val.action n a).v p q hpq).hom
              ⟨x₁.1.2, x₁.2.2⟩ ⟨x₂.1.2, x₂.2.2⟩))
          map_smul' := fun r x ↦ Subtype.ext <| Prod.ext
            (congrArg Subtype.val (map_smul ((N₁.leftAction.val.action n a).v p q hpq).hom r
              ⟨x.1.1, x.2.1⟩))
            (congrArg Subtype.val (map_smul ((N₂.leftAction.val.action n a).v p q hpq).hom r
              ⟨x.1.2, x.2.2⟩)) }
    let actLin (n : ℤ) : A.grading n →ₗ[k]
        Cochain (prodDGModule N₁.rightModule N₂.rightModule).toCochainComplex
          (prodDGModule N₁.rightModule N₂.rightModule).toCochainComplex n :=
      { toFun := mkCochain n
        map_add' := fun a b ↦ by
          ext p q hpq x
          apply Subtype.ext
          exact Prod.ext
            (congrArg (fun φ ↦ (φ.v p q hpq ⟨x.1.1, x.2.1⟩).1) (map_add (N₁.leftAction.val.action n) a b))
            (congrArg (fun φ ↦ (φ.v p q hpq ⟨x.1.2, x.2.2⟩).1) (map_add (N₂.leftAction.val.action n) a b))
        map_smul' := fun r a ↦ by
          ext p q hpq x
          apply Subtype.ext
          exact Prod.ext
            (congrArg (fun φ ↦ (φ.v p q hpq ⟨x.1.1, x.2.1⟩).1) (map_smul (N₁.leftAction.val.action n) r a))
            (congrArg (fun φ ↦ (φ.v p q hpq ⟨x.1.2, x.2.2⟩).1) (map_smul (N₂.leftAction.val.action n) r a)) }
    let L : DifferentialGradedAlgebra.LeftAction A
        (prodDGModule N₁.rightModule N₂.rightModule).toCochainComplex :=
      { action := actLin
        map_one := by
          ext p x
          apply Subtype.ext
          have h1 := congrArg (fun φ ↦ (φ.v p p (add_zero p) ⟨x.1.1, x.2.1⟩).1)
            N₁.leftAction.val.map_one
          have h2 := congrArg (fun φ ↦ (φ.v p p (add_zero p) ⟨x.1.2, x.2.2⟩).1)
            N₂.leftAction.val.map_one
          simp only [Cochain.ofHom_v] at h1 h2 ⊢
          exact Prod.ext h1 h2
        map_mul := fun m n a b ↦ by
          ext p q hpq x
          apply Subtype.ext
          have h1 := congrArg (fun φ ↦ (φ.v p q hpq ⟨x.1.1, x.2.1⟩).1)
            (N₁.leftAction.val.map_mul m n a b)
          have h2 := congrArg (fun φ ↦ (φ.v p q hpq ⟨x.1.2, x.2.2⟩).1)
            (N₂.leftAction.val.map_mul m n a b)
          exact Prod.ext h1 h2
        map_d := fun n a ↦ by
          ext p q hpq x
          apply Subtype.ext
          have hq : q = (p + n) + 1 := by omega
          subst hq
          have h1 := congrArg (fun φ ↦ (φ.v p ((p + n) + 1) hpq ⟨x.1.1, x.2.1⟩).1)
            (N₁.leftAction.val.map_d n a)
          have h2 := congrArg (fun φ ↦ (φ.v p ((p + n) + 1) hpq ⟨x.1.2, x.2.2⟩).1)
            (N₂.leftAction.val.map_d n a)
          simp only [δ_v _ _ (show n + 1 = n + 1 from rfl) _ _ _ hpq (p + n) (p + 1)
            (by omega) (by omega), DifferentialGradedModule.toCochainComplex_d,
            ModuleCat.hom_add, LinearMap.add_apply] at h1 h2 ⊢
          exact Prod.ext h1 h2 }
    ⟨L, fun n a ↦ by
      obtain ⟨g₁, hg₁⟩ := N₁.leftAction.property n a
      obtain ⟨g₂, hg₂⟩ := N₂.leftAction.property n a
      let g : (prodDGModule N₁.rightModule N₂.rightModule).M →ₗ[k]
          (prodDGModule N₁.rightModule N₂.rightModule).M := g₁.val.prodMap g₂.val
      refine ⟨⟨g, ?_⟩, fun p x ↦ ?_⟩
      · refine ⟨fun i x hx ↦ ⟨g₁.property.1 i x.1 hx.1, g₂.property.1 i x.2 hx.2⟩, fun b x ↦ ?_⟩
        exact Prod.ext (g₁.property.2 b x.1) (g₂.property.2 b x.2)
      · exact Prod.ext (hg₁ p ⟨x.1.1, x.2.1⟩) (hg₂ p ⟨x.1.2, x.2.2⟩)⟩

/-- First inclusion `N₁ ⟶ biprodBimodule N₁ N₂`. -/
def biprodBimoduleInl (N₁ N₂ : DifferentialGraded.Bimodule A B) :
    N₁ ⟶ biprodBimodule N₁ N₂ where
  rightHom :=
    { toFun := LinearMap.inl k N₁.rightModule.M N₂.rightModule.M
      map_smul := fun _ _ ↦ Prod.ext rfl (smul_zero _).symm
      map_grading := fun _ _ hx ↦ ⟨hx, Submodule.zero_mem _⟩
      map_d := LinearMap.ext fun _ ↦ Prod.ext rfl (map_zero N₂.rightModule.d).symm }
  map_left := fun n p a _ ↦
    Prod.ext rfl (congrArg Subtype.val
      (map_zero ((N₂.leftAction.val.action n a).v p (p + n) rfl).hom)).symm

/-- Second inclusion `N₂ ⟶ biprodBimodule N₁ N₂`. -/
def biprodBimoduleInr (N₁ N₂ : DifferentialGraded.Bimodule A B) :
    N₂ ⟶ biprodBimodule N₁ N₂ where
  rightHom :=
    { toFun := LinearMap.inr k N₁.rightModule.M N₂.rightModule.M
      map_smul := fun _ _ ↦ Prod.ext (smul_zero _).symm rfl
      map_grading := fun _ _ hx ↦ ⟨Submodule.zero_mem _, hx⟩
      map_d := LinearMap.ext fun _ ↦ Prod.ext (map_zero N₁.rightModule.d).symm rfl }
  map_left := fun n p a _ ↦
    Prod.ext (congrArg Subtype.val
      (map_zero ((N₁.leftAction.val.action n a).v p (p + n) rfl).hom)).symm rfl

/-- First projection `biprodBimodule N₁ N₂ ⟶ N₁`. -/
def biprodBimoduleFst (N₁ N₂ : DifferentialGraded.Bimodule A B) :
    biprodBimodule N₁ N₂ ⟶ N₁ where
  rightHom :=
    { toFun := LinearMap.fst k N₁.rightModule.M N₂.rightModule.M
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ hx ↦ hx.1
      map_d := rfl }
  map_left := fun _ _ _ _ ↦ rfl

/-- Second projection `biprodBimodule N₁ N₂ ⟶ N₂`. -/
def biprodBimoduleSnd (N₁ N₂ : DifferentialGraded.Bimodule A B) :
    biprodBimodule N₁ N₂ ⟶ N₂ where
  rightHom :=
    { toFun := LinearMap.snd k N₁.rightModule.M N₂.rightModule.M
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ hx ↦ hx.2
      map_d := rfl }
  map_left := fun _ _ _ _ ↦ rfl

/-- Any zero bimodule homomorphism induces `derivedTensorNatTrans z = 0`. -/
lemma derivedTensorNatTrans_eq_zero_of_toFun_eq_zero {M₁ M₂ : DifferentialGraded.Bimodule A B}
    (z : M₁ ⟶ M₂) (hz : z.rightHom.toFun = 0) :
    derivedTensorNatTrans z = 0 := by
  have := (derivedTensorFunctor_isLeftDerivedFunctor M₂).isRightKanExtension
  refine Functor.hom_ext_of_isRightKanExtension (derivedTensorFunctor M₂)
    (derivedTensorFunctorCounit M₂) _ _ ?_
  rw [derivedTensorNatTrans_counit]
  have hord : ordinaryTensorNatTrans z = 0 := by
    ext X
    change (quasiIsomorphisms' B).Q.map ((tensorHomotopyNatTrans z).app ((toHomotopyCategory A).obj X.as)) = 0
    rw [tensorHomotopyNatTrans_app]
    have hzero : (tensorModuleNatTrans z).app X.as = 0 := by
      refine tensorObj_hom_ext M₁ X.as _ _ fun x y ↦ ?_
      change (tensorHomOfBimoduleHom z X.as).toFun
          ((tensorPure M₁ X.as).toLinearMap x y) = 0
      rw [tensorHomOfBimoduleHom_pure]
      have : z.rightHom.toFun y = 0 := LinearMap.congr_fun hz y
      rw [this, map_zero]
    change (quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient M₁).inv.app X.as ≫
        (toHomotopyCategory B).map ((tensorModuleNatTrans z).app X.as) ≫
        (tensorCompFunctor_quotient M₂).hom.app X.as) = 0
    rw [hzero, (toHomotopyCategory B).map_zero, zero_comp, comp_zero,
      (quasiIsomorphisms' B).Q.map_zero]
  rw [hord, comp_zero]
  ext X
  simp

/-- `derivedTensorFunctor (biprodBimodule N₁ N₂)` is naturally isomorphic to the pointwise
biproduct `(derivedTensorFunctor N₁).obj U ⊞ (derivedTensorFunctor N₂).obj U`. -/
def derivedTensorFunctor_biprodBimoduleIso (N₁ N₂ : DifferentialGraded.Bimodule A B)
    (U : derivedCategory' A) :
    (derivedTensorFunctor (biprodBimodule N₁ N₂)).obj U ≅
      (derivedTensorFunctor N₁).obj U ⊞ (derivedTensorFunctor N₂).obj U := by
  let inl : (derivedTensorFunctor N₁).obj U ⟶
      (derivedTensorFunctor (biprodBimodule N₁ N₂)).obj U :=
    (derivedTensorNatTrans (biprodBimoduleInl N₁ N₂)).app U
  let inr : (derivedTensorFunctor N₂).obj U ⟶
      (derivedTensorFunctor (biprodBimodule N₁ N₂)).obj U :=
    (derivedTensorNatTrans (biprodBimoduleInr N₁ N₂)).app U
  let fst : (derivedTensorFunctor (biprodBimodule N₁ N₂)).obj U ⟶
      (derivedTensorFunctor N₁).obj U :=
    (derivedTensorNatTrans (biprodBimoduleFst N₁ N₂)).app U
  let snd : (derivedTensorFunctor (biprodBimodule N₁ N₂)).obj U ⟶
      (derivedTensorFunctor N₂).obj U :=
    (derivedTensorNatTrans (biprodBimoduleSnd N₁ N₂)).app U
  have h11 : inl ≫ fst = 𝟙 _ := by
    have hcomp : biprodBimoduleInl N₁ N₂ ≫ biprodBimoduleFst N₁ N₂ = 𝟙 N₁ :=
      DifferentialGraded.Bimodule.Hom.ext (DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ by
        rfl))
    calc inl ≫ fst
        = (derivedTensorNatTrans (biprodBimoduleInl N₁ N₂ ≫ biprodBimoduleFst N₁ N₂)).app U := by
          rw [derivedTensorNatTrans_comp]; rfl
      _ = (derivedTensorNatTrans (𝟙 N₁)).app U := by rw [hcomp]
      _ = 𝟙 _ := by rw [derivedTensorNatTrans_id]; rfl
  have h22 : inr ≫ snd = 𝟙 _ := by
    have hcomp : biprodBimoduleInr N₁ N₂ ≫ biprodBimoduleSnd N₁ N₂ = 𝟙 N₂ :=
      DifferentialGraded.Bimodule.Hom.ext (DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ by
        rfl))
    calc inr ≫ snd
        = (derivedTensorNatTrans (biprodBimoduleInr N₁ N₂ ≫ biprodBimoduleSnd N₁ N₂)).app U := by
          rw [derivedTensorNatTrans_comp]; rfl
      _ = (derivedTensorNatTrans (𝟙 N₂)).app U := by rw [hcomp]
      _ = 𝟙 _ := by rw [derivedTensorNatTrans_id]; rfl
  have h12 : inl ≫ snd = 0 := by
    calc inl ≫ snd
        = (derivedTensorNatTrans (biprodBimoduleInl N₁ N₂ ≫ biprodBimoduleSnd N₁ N₂)).app U := by
          rw [derivedTensorNatTrans_comp]; rfl
      _ = 0 := by
          rw [derivedTensorNatTrans_eq_zero_of_toFun_eq_zero _ (LinearMap.ext fun x ↦ by
            rfl)]; rfl
  have h21 : inr ≫ fst = 0 := by
    calc inr ≫ fst
        = (derivedTensorNatTrans (biprodBimoduleInr N₁ N₂ ≫ biprodBimoduleFst N₁ N₂)).app U := by
          rw [derivedTensorNatTrans_comp]; rfl
      _ = 0 := by
          rw [derivedTensorNatTrans_eq_zero_of_toFun_eq_zero _ (LinearMap.ext fun x ↦ by
            rfl)]; rfl
  have hsum : fst ≫ inl + snd ≫ inr = 𝟙 _ := by
    have := (derivedTensorFunctor_isLeftDerivedFunctor (biprodBimodule N₁ N₂)).isRightKanExtension
    have hnat : derivedTensorNatTrans (biprodBimoduleFst N₁ N₂ ≫ biprodBimoduleInl N₁ N₂) +
        derivedTensorNatTrans (biprodBimoduleSnd N₁ N₂ ≫ biprodBimoduleInr N₁ N₂) =
        𝟙 (derivedTensorFunctor (biprodBimodule N₁ N₂)) := by
      refine Functor.hom_ext_of_isRightKanExtension
        (derivedTensorFunctor (biprodBimodule N₁ N₂))
        (derivedTensorFunctorCounit (biprodBimodule N₁ N₂)) _ _ ?_
      ext X
      change ((derivedTensorNatTrans (biprodBimoduleFst N₁ N₂ ≫ biprodBimoduleInl N₁ N₂)).app
              ((quasiIsomorphisms' A).Q.obj X) +
            (derivedTensorNatTrans (biprodBimoduleSnd N₁ N₂ ≫ biprodBimoduleInr N₁ N₂)).app
              ((quasiIsomorphisms' A).Q.obj X)) ≫
          (derivedTensorFunctorCounit (biprodBimodule N₁ N₂)).app X =
        𝟙 _ ≫ (derivedTensorFunctorCounit (biprodBimodule N₁ N₂)).app X
      rw [Preadditive.add_comp, Category.id_comp,
        derivedTensorNatTrans_app_comp_counit, derivedTensorNatTrans_app_comp_counit,
        ← Preadditive.comp_add]
      have hord : (ordinaryTensorNatTrans (biprodBimoduleFst N₁ N₂ ≫ biprodBimoduleInl N₁ N₂)).app X +
          (ordinaryTensorNatTrans (biprodBimoduleSnd N₁ N₂ ≫ biprodBimoduleInr N₁ N₂)).app X =
          𝟙 _ := by
        change (quasiIsomorphisms' B).Q.map
              ((tensorHomotopyNatTrans (biprodBimoduleFst N₁ N₂ ≫ biprodBimoduleInl N₁ N₂)).app
                ((toHomotopyCategory A).obj X.as)) +
            (quasiIsomorphisms' B).Q.map
              ((tensorHomotopyNatTrans (biprodBimoduleSnd N₁ N₂ ≫ biprodBimoduleInr N₁ N₂)).app
                ((toHomotopyCategory A).obj X.as)) =
          𝟙 _
        rw [tensorHomotopyNatTrans_app, tensorHomotopyNatTrans_app]
        rw [← (quasiIsomorphisms' B).Q.map_add, ← Preadditive.comp_add, ← Preadditive.add_comp,
          ← (toHomotopyCategory B).map_add]
        have hdg : (tensorModuleNatTrans (biprodBimoduleFst N₁ N₂ ≫ biprodBimoduleInl N₁ N₂)).app X.as +
            (tensorModuleNatTrans (biprodBimoduleSnd N₁ N₂ ≫ biprodBimoduleInr N₁ N₂)).app X.as =
            𝟙 ((tensorCompFunctor (biprodBimodule N₁ N₂)).obj X.as) := by
          refine tensorObj_hom_ext (biprodBimodule N₁ N₂) X.as _ _ fun x y ↦ ?_
          change (tensorHomOfBimoduleHom (biprodBimoduleFst N₁ N₂ ≫ biprodBimoduleInl N₁ N₂) X.as).toFun
              ((tensorPure (biprodBimodule N₁ N₂) X.as).toLinearMap x y) +
            (tensorHomOfBimoduleHom (biprodBimoduleSnd N₁ N₂ ≫ biprodBimoduleInr N₁ N₂) X.as).toFun
              ((tensorPure (biprodBimodule N₁ N₂) X.as).toLinearMap x y) =
            (tensorPure (biprodBimodule N₁ N₂) X.as).toLinearMap x y
          rw [tensorHomOfBimoduleHom_pure, tensorHomOfBimoduleHom_pure, ← map_add]
          congr 1
          exact Prod.ext (add_zero y.1) (zero_add y.2)
        change (quasiIsomorphisms' B).Q.map
            ((tensorCompFunctor_quotient (biprodBimodule N₁ N₂)).inv.app X.as ≫
              (toHomotopyCategory B).map
                ((tensorModuleNatTrans (biprodBimoduleFst N₁ N₂ ≫ biprodBimoduleInl N₁ N₂)).app X.as +
                 (tensorModuleNatTrans (biprodBimoduleSnd N₁ N₂ ≫ biprodBimoduleInr N₁ N₂)).app X.as) ≫
              (tensorCompFunctor_quotient (biprodBimodule N₁ N₂)).hom.app X.as) = 𝟙 _
        rw [hdg, (toHomotopyCategory B).map_id]
        simp [Iso.inv_hom_id_app]
      rw [hord, Category.comp_id]
    have hU := congrArg (fun α ↦ α.app U) hnat
    simpa [derivedTensorNatTrans_comp, fst, snd, inl, inr] using hU
  exact
    { hom := biprod.lift fst snd
      inv := biprod.desc inl inr
      hom_inv_id := by
        rw [biprod.lift_desc]
        exact hsum
      inv_hom_id := by
        apply biprod.hom_ext'
        · apply biprod.hom_ext <;> simp [h11, h12]
        · apply biprod.hom_ext <;> simp [h21, h22] }

end BiprodBimodule

end GorensteinSymmetry.Part5
