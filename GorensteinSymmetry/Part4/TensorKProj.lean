module

public import GorensteinSymmetry.Part4.LeftFreeCompact
public import GorensteinSymmetry.Part4.StateError
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorAssocIso

/-! # Tensor products of bimodules: K-projectivity, functoriality, associativity

* `kProj_tensor`: `E ⊗_A N` is K-projective when `E` is and `N` is K-projective as a right module.
* `compTensorLeft g N : X ⊗_A N → X' ⊗_A N` for a bimodule map `g : X → X'`.
* `assocBim : M ⊗ (N ⊗ N') ≅ (M ⊗ N) ⊗ N'` as bimodules.
* `resTensorIso_naturality`: the restriction iso of `StateError` is natural. -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k]

/-! ### K-projectivity of a tensor product -/

section KProj

variable {A B : DifferentialGradedAlgebra.{u, u} k} (N : Bimodule A B)
  (hN : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj N.rightModule))
include hN

lemma acyclic_homHom {Zh : HomotopyCategory B} (hZ : acyclic' B Zh) :
    acyclic' A ((homHomotopyCategoryFunctor A B N.rightModule N.leftAction).obj Zh) := by
  set H := (homHomotopyCategoryFunctor A B N.rightModule N.leftAction).obj Zh
  intro i
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  refine (degreeZeroHomology_shift_isZero_iff A H.as i).1 ?_
  refine Limits.IsZero.of_iso ?_ ((homShiftCoyonedaIso _ _ _ _ i).app Zh)
  have : Subsingleton ((toHomotopyCategory B).obj N.rightModule ⟶ Zh⟦i⟧) :=
    ⟨fun a b ↦ (hN a (ObjectProperty.le_shift _ i _ hZ)).trans
      (hN b (ObjectProperty.le_shift _ i _ hZ)).symm⟩
  exact @ModuleCat.isZero_of_subsingleton _ _ _ this

/-- **`E ⊗_A N` is K-projective** when `E` is K-projective and `N` is K-projective on the
right. -/
theorem kProj_tensor {E : DifferentialGradedModule.{u, u, u} A}
    (hE : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj E)) :
    (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj ((tensorCompFunctor N).obj E)) := by
  refine ObjectProperty.prop_of_iso _ ((tensorCompFunctor_quotient N).app E).symm ?_
  intro Zh g hZ
  let adj := tensorHomotopyFunctor_adj_homHomotopyCategoryFunctor N
  have h0 : (adj.homEquiv ((toHomotopyCategory A).obj E) Zh) g = 0 :=
    hE _ (acyclic_homHom N hN hZ)
  have h1 := congrArg (adj.homEquiv ((toHomotopyCategory A).obj E) Zh).symm h0
  refine (Equiv.symm_apply_apply _ g).symm.trans (h1.trans ?_)
  have : (tensorHomotopyFunctor N).IsLeftAdjoint := adj.isLeftAdjoint
  have : (tensorHomotopyFunctor N).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  rw [Adjunction.homEquiv_counit, Functor.map_zero, Limits.zero_comp]

/-- **`M ⊗_A N` is K-projective on the right** when `M` and `N` are. -/
theorem kProj_compTensor {C : DifferentialGradedAlgebra.{u, u} k} {M : Bimodule C A}
    (hM : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj M.rightModule)) :
    (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj (compTensor M N).rightModule) :=
  kProj_tensor N hN hM

end KProj

/-! ### Tensoring a bimodule map on the left -/

section CompLeft

variable {A B C : DifferentialGradedAlgebra.{u, u} k} {X X' : Bimodule C A} (g : X ⟶ X')
  (N : Bimodule A B)

/-- `g ⊗_A N` on right modules. -/
def compTensorLeftHom : (compTensor X N).rightModule ⟶ (compTensor X' N).rightModule :=
  (tensorCompFunctor N).map g.rightHom

lemma compTensorLeftHom_pure (x : X.rightModule.M) (y : N.rightModule.M) :
    (compTensorLeftHom g N).toFun ((tensorPure N X.rightModule).toLinearMap x y) =
      (tensorPure N X'.rightModule).toLinearMap (g.rightHom.toFun x) y :=
  tensorCompFunctor_map_pure N g.rightHom x y

lemma compTensorLeftHom_lat (a : C.A) :
    (compTensorLeftHom g N).toFun ∘ₗ
        leftActionTotal C B (compTensor X N).rightModule (compTensor X N).leftAction.val a =
      leftActionTotal C B (compTensor X' N).rightModule (compTensor X' N).leftAction.val a ∘ₗ
        (compTensorLeftHom g N).toFun := by
  induction a using DirectSum.Decomposition.inductionOn C.grading with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ha, ha']
  | @homogeneous n a =>
    refine tensorObj_linearMap_ext N X.rightModule _ _ fun x y ↦ ?_
    change (compTensorLeftHom g N).toFun (leftActionTotal C B (compTensor X N).rightModule
        (compTensor X N).leftAction.val a ((tensorPure N X.rightModule).toLinearMap x y)) =
      leftActionTotal C B (compTensor X' N).rightModule (compTensor X' N).leftAction.val a
        ((compTensorLeftHom g N).toFun ((tensorPure N X.rightModule).toLinearMap x y))
    rw [compTensor_leftActionTotal_tensorPure, compTensorLeftHom_pure, compTensorLeftHom_pure,
      compTensor_leftActionTotal_tensorPure, Hom.map_leftActionTotal' g]

/-- `g ⊗_A N : X ⊗_A N → X' ⊗_A N`, a map of `(C, B)`-bimodules. -/
def compTensorLeft : compTensor X N ⟶ compTensor X' N :=
  homOfLeftActionTotal C B (compTensorLeftHom g N)
    (fun a y ↦ LinearMap.congr_fun (compTensorLeftHom_lat g N a) y)

lemma compTensorLeft_pure (x : X.rightModule.M) (y : N.rightModule.M) :
    (compTensorLeft g N).rightHom.toFun ((tensorPure N X.rightModule).toLinearMap x y) =
      (tensorPure N X'.rightModule).toLinearMap (g.rightHom.toFun x) y :=
  compTensorLeftHom_pure g N x y

end CompLeft

/-! ### The associativity isomorphism of bimodules -/

section Assoc

variable {A B C D : DifferentialGradedAlgebra.{u, u} k} (M : Bimodule D A) (N : Bimodule A B)
  (N' : Bimodule B C)

/-- The associativity comparison as a linear map between the bimodules' carriers. -/
abbrev aF : (compTensor M (compTensor N N')).rightModule.M →ₗ[k]
    (compTensor (compTensor M N) N').rightModule.M :=
  (assocForward N N' M.rightModule).toFun

lemma assocForward_lat (a : D.A) (w : (compTensor M (compTensor N N')).rightModule.M) :
    aF M N N' (latN (compTensor M (compTensor N N')) a w) =
      latN (compTensor (compTensor M N) N') a (aF M N N' w) := by
  induction a using DirectSum.Decomposition.inductionOn D.grading with
  | zero =>
    rw [show latN (compTensor M (compTensor N N')) 0 = 0 from map_zero _,
      show latN (compTensor (compTensor M N) N') 0 = 0 from map_zero _]
    rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  | add a a' ha ha' =>
    rw [show latN (compTensor M (compTensor N N')) (a + a') =
        latN (compTensor M (compTensor N N')) a + latN (compTensor M (compTensor N N')) a' from
          map_add _ _ _,
      show latN (compTensor (compTensor M N) N') (a + a') =
        latN (compTensor (compTensor M N) N') a + latN (compTensor (compTensor M N) N') a' from
          map_add _ _ _, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, ha']
  | @homogeneous n a =>
    revert w
    refine LinearMap.congr_fun (f := aF M N N' ∘ₗ latN (compTensor M (compTensor N N')) a)
      (g := latN (compTensor (compTensor M N) N') a ∘ₗ aF M N N') ?_
    refine tensorObj_linearMap_ext (compTensor N N') M.rightModule _ _ fun x z ↦ ?_
    refine LinearMap.congr_fun (tensorObj_linearMap_ext N' N.rightModule
      ((aF M N N' ∘ₗ latN (compTensor M (compTensor N N')) a) ∘ₗ
        (tensorPure (compTensor N N') M.rightModule).toLinearMap x)
      ((latN (compTensor (compTensor M N) N') a ∘ₗ aF M N N') ∘ₗ
        (tensorPure (compTensor N N') M.rightModule).toLinearMap x) fun y y' ↦ ?_) z
    have e1 := compTensor_leftActionTotal_tensorPure M (compTensor N N') a x
      ((tensorPure N' N.rightModule).toLinearMap y y')
    have e2 := compTensor_leftActionTotal_tensorPure (compTensor M N) N' a
      ((tensorPure N M.rightModule).toLinearMap x y) y'
    have e3 := compTensor_leftActionTotal_tensorPure M N a x y
    refine (congrArg (aF M N N') e1).trans ?_
    refine (assocForward_pure N N' M.rightModule _ y y').trans ?_
    refine Eq.trans ?_ (congrArg (latN (compTensor (compTensor M N) N') (a : D.A))
      (assocForward_pure N N' M.rightModule x y y')).symm
    refine Eq.trans ?_ e2.symm
    exact congrArg (fun w ↦ (tensorPure N' (compTensor M N).rightModule).toLinearMap w y') e3.symm

/-- **`M ⊗_A (N ⊗_B N') ≅ (M ⊗_A N) ⊗_B N'` as `(D, C)`-bimodules.** -/
def assocBim : compTensor M (compTensor N N') ≅ compTensor (compTensor M N) N' :=
  isoOfRightIso D C (assocIso N N' M.rightModule)
    (fun a y ↦ assocForward_lat M N N' a y)

lemma assocBim_hom_pure (x : M.rightModule.M) (y : N.rightModule.M) (y' : N'.rightModule.M) :
    (assocBim M N N').hom.rightHom.toFun
        ((tensorPure (compTensor N N') M.rightModule).toLinearMap x
          ((tensorPure N' N.rightModule).toLinearMap y y')) =
      (tensorPure N' (compTensor M N).rightModule).toLinearMap
        ((tensorPure N M.rightModule).toLinearMap x y) y' :=
  assocForward_pure N N' M.rightModule x y y'

end Assoc

/-! ### Naturality of the restriction isomorphism -/

section ResNat

variable {A B : DifferentialGradedAlgebra.{u, u} k}

/-- **`resTensorIso` is natural in the bimodule.** -/
theorem resTensorIso_naturality {M M' : Bimodule A B} (φ : M ⟶ M') :
    (resB_LB A B).map ((toDerivedCategory' (tensorAlgebra A B)).map ((tensorFunctor A B).map φ)) ≫
        (resTensorIso M').hom =
      (resTensorIso M).hom ≫ (toDerivedCategory' B).map φ.rightHom := by
  have h1 := (derivedRestrictionFactorization (DifferentialGradedAlgebra.tensorInclRight (oppAlgebra A) B)).hom.naturality
    ((toHomotopyCategory _).map ((tensorFunctor A B).map φ))
  have h2 := (restrictScalarsHomotopyFunctorIso (DifferentialGradedAlgebra.tensorInclRight (oppAlgebra A) B)).hom.naturality
    ((tensorFunctor A B).map φ)
  have h3 : restrictScalarsHom (DifferentialGradedAlgebra.tensorInclRight (oppAlgebra A) B) ((tensorFunctor A B).map φ) ≫
      (ofTensorRightModuleToTensorIso A B M').hom =
      (ofTensorRightModuleToTensorIso A B M).hom ≫ φ.rightHom := by
    exact DifferentialGradedModule.Hom.ext rfl
  simp only [resTensorIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
  change ((quasiIsomorphisms' _).Q ⋙ derivedRestriction _).map
    ((toHomotopyCategory _).map ((tensorFunctor A B).map φ)) ≫ _ = _
  erw [reassoc_of% h1]
  congr 1
  simp only [Functor.comp_map] at h2 ⊢
  rw [← Functor.map_comp_assoc, h2, Functor.map_comp_assoc]
  congr 1
  change (toDerivedCategory' B).map _ ≫ (toDerivedCategory' B).map _ =
    (toDerivedCategory' B).map _ ≫ (toDerivedCategory' B).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ h3

end ResNat

end GorensteinSymmetry.Part4

end
