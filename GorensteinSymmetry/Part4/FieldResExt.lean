module

public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorPlainIso
public import GorensteinSymmetry.Part4.FieldBaseChange
public import GorensteinSymmetry.Part4.GraphConstruction
public import StacksFrontier.Algebra.DifferentialGraded.Module.BaseChangeLeftOrthogonal
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorCounitDevissage

/-! # Restriction after extension kills the kernel of `π`, over a field

Let `π = - ⊗ U : D(B) ⥤ D(L)`. For `P` with `π P = 0`, the restriction to `B` of
`Aᵒᵖ ⊠ P` is `Aᵒᵖ ⊗_k P`, and `π` of it is `Aᵒᵖ ⊗_k π P = 0`
(`isZero_π_res_extLeft`). On a K-projective representative `M` of `P` every step is computed by
plain modules: `M ⊗_B (Aᵒᵖ ⊗ B) ≅ Aᵒᵖ ⊠ M` (`ExtCompare.iso`), its restriction is still
K-projective (`kProj_restrict`), `(Aᵒᵖ ⊗_k M) ⊗_B U ≅ Aᵒᵖ ⊗_k (M ⊗_B U)`
(`AbsCompare.iso`), and tensoring over a field preserves acyclicity. -/

open CategoryTheory CategoryTheory.Limits DifferentialGradedModule DifferentialGraded
  DifferentialGraded.Bimodule DifferentialGradedAlgebra
open scoped TensorProduct

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k]

lemma isZero_of_isIso_zero' {C : Type*} [Category C] [Preadditive C] {X : C} (h : IsIso (0 : X ⟶ X)) :
    IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  simpa only [zero_comp] using (IsIso.hom_inv_id (0 : X ⟶ X)).symm

/-- A dg module is zero in the derived category exactly when it is acyclic. -/
lemma isZero_q_obj_iff_acyclic {C : DifferentialGradedAlgebra.{u, u} k}
    (X : DifferentialGradedModule.{u, u, u} C) :
    IsZero ((quasiIsomorphisms' C).Q.obj ((toHomotopyCategory C).obj X)) ↔
      X.toCochainComplex.Acyclic := by
  have key := isIso_q_map_toHomotopyCategory_map_iff C (0 : X ⟶ X)
  rw [Functor.map_zero, Functor.map_zero] at key
  constructor
  · intro h i
    have hq := key.1 ⟨⟨0, h.eq_of_src _ _, h.eq_of_src _ _⟩⟩
    have hi := hq.quasiIsoAt i
    rw [quasiIsoAt_iff_isIso_homologyMap, Functor.map_zero, HomologicalComplex.homologyMap_zero] at hi
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ i).2 (isZero_of_isIso_zero' hi)
  · intro h
    refine isZero_of_isIso_zero' (key.2 ⟨fun i ↦ ?_⟩)
    rw [Functor.map_zero]
    exact (quasiIsoAt_iff_exactAt _ i (h i)).2 (h i)

section Restrict

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower
  DifferentialGradedModule.absModDecomposition
  ExtTensor.rmod ExtTensor.isScalarTower

variable {X Y : DifferentialGradedAlgebra.{u, u} k} (V : DifferentialGradedModule.{u, u, u} X)
  (M : DifferentialGradedModule.{u, u, u} Y)

lemma inclRight_smul (b : Y.A) (z : V.M ⊗[k] M.M) :
    MulOpposite.op (α := (tensorProduct X Y).A) ((tensorInclRight X Y).toAlgebraHom b) • z =
      MulOpposite.op b • z := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [smul_add, smul_add, hz, hz']
  | tmul l m =>
    induction m using DirectSum.Decomposition.inductionOn M.grading with
    | zero => rw [TensorProduct.tmul_zero, smul_zero, smul_zero]
    | add m m' hm hm' => rw [TensorProduct.tmul_add, smul_add, smul_add, hm, hm']
    | @homogeneous r m =>
      rw [absMod_smul_tmul, tensorInclRight_toAlgebraHom,
        GradedTensorProduct.includeRight_apply,
        ExtTensor.smul_tmul_tmul (SetLike.GradedOne.one_mem (A := X.grading)) b l m.2, zero_mul,
        Int.negOnePow_zero, Units.val_one, one_smul, MulOpposite.op_one, one_smul]

/-- `(V ⊠ M)|_Y` is `V ⊗_k M`, by the identity. -/
def resTHom : DifferentialGradedModule.Hom (restrictScalars (tensorInclRight X Y)
    (ExtTensor.extTensor V M)) (absoluteTensorModule V M) where
  toFun := LinearMap.id
  map_smul z b := inclRight_smul V M b z
  map_grading _ _ hz := hz
  map_d := rfl

/-- `(V ⊠ M)|_Y ≅ V ⊗_k M`. -/
def resTIso : restrictScalars (tensorInclRight X Y) (ExtTensor.extTensor V M) ≅
    absoluteTensorModule V M :=
  Hom.isoOfBijective (resTHom V M) Function.bijective_id

end Restrict

section Main

variable {A B L : DifferentialGradedAlgebra.{u, u} k} (U : Bimodule B L)

theorem isZero_π_res_extLeft_of_kProj (M : DifferentialGradedModule.{u, u, u} B)
    (hM : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj M))
    (hπ : IsZero ((derivedTensorFunctor U).obj
      ((quasiIsomorphisms' B).Q.obj ((toHomotopyCategory B).obj M)))) :
    IsZero ((derivedTensorFunctor U).obj ((resB_LB A B).obj ((extLeft A B).obj
      ((quasiIsomorphisms' B).Q.obj ((toHomotopyCategory B).obj M))))) := by
  let ψ := tensorInclRight (oppAlgebra A) B
  let E := tensorObj (regular ψ) M
  have hE : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj E) :=
    leftOrthogonal_tensorCompFunctor_obj ψ hM
  have hEr := kProj_restrict hE
  have e1 := derivedTensorObjIsoPlain (regular ψ) M hM
  have e2 : (resB_LB A B).obj ((quasiIsomorphisms' _).Q.obj ((toHomotopyCategory _).obj E)) ≅
      (quasiIsomorphisms' B).Q.obj ((toHomotopyCategory B).obj (restrictScalars ψ E)) :=
    (derivedRestrictionFactorization ψ).app _ ≪≫
      (quasiIsomorphisms' B).Q.mapIso ((restrictScalarsHomotopyFunctorIso ψ).app E)
  have e3 := derivedTensorObjIsoPlain U (restrictScalars ψ E) hEr
  have e4 : tensorObj U (restrictScalars ψ E) ≅
      absoluteTensorModule (regularModule (oppAlgebra A)) (tensorObj U M) :=
    (tensorCompFunctor U).mapIso ((restrictScalarsFunctor ψ).mapIso (ExtCompare.iso M) ≪≫
      resTIso _ M) ≪≫ AbsCompare.iso _ U M
  have hW : (tensorObj U M).toCochainComplex.Acyclic :=
    (isZero_q_obj_iff_acyclic _).1 (hπ.of_iso (derivedTensorObjIsoPlain U M hM).symm)
  have hZ := (isZero_q_obj_iff_acyclic _).2
    (acyclic_absoluteTensorModule (regularModule (oppAlgebra A)) _ hW)
  exact hZ.of_iso ((derivedTensorFunctor U).mapIso ((resB_LB A B).mapIso e1 ≪≫ e2) ≪≫ e3 ≪≫
    (quasiIsomorphisms' L).Q.mapIso ((toHomotopyCategory L).mapIso e4))

/-- **Over a field, `π ∘ res ∘ extLeft` kills the kernel of `π`.** -/
theorem isZero_π_res_extLeft (P : derivedCategory' B)
    (hP : IsZero ((derivedTensorFunctor U).obj P)) :
    IsZero ((derivedTensorFunctor U).obj ((resB_LB A B).obj ((extLeft A B).obj P))) := by
  obtain ⟨M, f, hf, hM⟩ := exists_quasiIso_leftOrthogonal_acyclic B
    ((quasiIsomorphisms' B).Q.objPreimage P).as
  have : IsIso ((quasiIsomorphisms' B).Q.map ((toHomotopyCategory B).map f)) :=
    (isIso_q_map_toHomotopyCategory_map_iff B f).2 hf
  let e : (quasiIsomorphisms' B).Q.obj ((toHomotopyCategory B).obj M) ≅ P :=
    asIso ((quasiIsomorphisms' B).Q.map ((toHomotopyCategory B).map f)) ≪≫
      (quasiIsomorphisms' B).Q.objObjPreimageIso P
  have h := isZero_π_res_extLeft_of_kProj (A := A) U M hM
    (hP.of_iso ((derivedTensorFunctor U).mapIso e))
  exact h.of_iso ((extLeft A B ⋙ resB_LB A B ⋙ derivedTensorFunctor U).mapIso e.symm)

end Main

end GorensteinSymmetry.Part4

end
