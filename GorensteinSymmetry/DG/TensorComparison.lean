module

public import StacksFrontier.Algebra.DifferentialGraded.Module.CanonicalDeltaFunctorStacksSign
public import StacksFrontier.Algebra.DifferentialGraded.Endomorphism.BimoduleTensorEquivalence
public import StacksFrontier.Algebra.DifferentialGraded.Module.BaseChangeTensorKFlat
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleComposition
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorUnit
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryDevissage
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorBimoduleMap
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorHomAdjunction
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorTriangulated
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorNatTransCommShift
public import StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleHom
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorCounitDevissage

/-! # Detecting tensor comparisons on the regular module

A natural transformation between exact coproduct-preserving functors out of
`D(A)` that commutes with shifts is an isomorphism as soon as it is one on `A`.
For a map of bimodules this test recovers the underlying map of right modules.

Adapted from AxiomMath/Stacks at 0fda22615cc667db43a1f335ab21abba659c976e
(Apache 2.0). The left-action lemma comes from
`DerivedTensorQuasiIsoDevissage`, and the last lemma from `BimoduleFlipBalance`.
We use the regular module test in place of a separate proof on each shift. -/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule DifferentialGradedAlgebra

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra.{u, u} R}

/-- A homomorphism of differential graded bimodules commutes with the totalized left action of the
algebra, for an arbitrary element of the algebra and not only a homogeneous one. -/
theorem Hom.map_leftActionTotal' {N N' : Bimodule A B} (f : N ⟶ N') (a : A.A)
    (y : N.rightModule.M) :
    f.rightHom.toFun (leftActionTotal A B N.rightModule N.leftAction.val a y) =
      leftActionTotal A B N'.rightModule N'.leftAction.val a (f.rightHom.toFun y) := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | @homogeneous m a => exact Hom.map_leftActionTotal A B f m a a.property y

end DifferentialGraded.Bimodule

namespace GorensteinSymmetry.Part5

open CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGraded.Bimodule
open StacksDraft.NatTransDevissage

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

variable {k : Type u} [CommRing k] {A B : DifferentialGradedAlgebra.{u, u} k}

/-- The shifts of the regular module generate the unbounded derived category. -/
theorem isIso_of_regular {F G : derivedCategory' A ⥤ derivedCategory' B}
    [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
    [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) F]
    [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) G]
    (τ : F ⟶ G) [NatTrans.CommShift τ ℤ]
    (h : IsIso (τ.app ((toDerivedCategory' A).obj (regularModule A)))) : IsIso τ := by
  have : ∀ X, IsIso (τ.app X) := by
    refine property_of_coproducts_of_two_out_of_three_of_shifts A (fun X ↦ IsIso (τ.app X))
      (fun K hK ↦ isIso_app_of_isColimit τ (Discrete.functor K) (colimit.isColimit _)
        (fun j ↦ hK j.as)) ?_ (isIso_app_shift τ h)
    intro T hT
    have hF := F.map_distinguished T hT
    have hG := G.map_distinguished T hT
    let φ := mapTriangleHom τ T
    exact ⟨isIso₃_of_isIso₁₂ φ hF hG, isIso₂_of_isIso₁₃ φ hF hG, isIso₁_of_isIso₂₃ φ hF hG⟩
  exact NatIso.isIso_of_isIso_app _

/-- Exposed version of `derivedTensorRegularIso` for explicit naturality computations. -/
def derivedTensorRegularIsoExplicit {A C : DifferentialGradedAlgebra.{u, u} k}
    (N : DifferentialGraded.Bimodule A C) :
    (derivedTensorFunctor N).obj ((toDerivedCategory' A).obj (regularModule A)) ≅
      (toDerivedCategory' C).obj N.rightModule := by
  have := isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal N
    ((toHomotopyCategory A).obj (regularModule A))
    (leftOrthogonal_acyclic_toHomotopyCategory_regularModule A)
  exact asIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj (regularModule A))) ≪≫
    (quasiIsomorphisms' C).Q.mapIso
      ((Iso.app (tensorCompFunctor_quotient N) (regularModule A)).symm ≪≫
        (toHomotopyCategory C).mapIso (tensorRegularIso N).val)

/-- Helper: `derivedTensorNatTrans f` evaluated at `regA` corresponds under
`derivedTensorRegularIsoExplicit` to `(toDerivedCategory' C).map f.rightHom`. -/
lemma derivedTensorNatTrans_app_regular_comm {A C : DifferentialGradedAlgebra.{u, u} k}
    {M₁ M₂ : DifferentialGraded.Bimodule A C} (f : M₁ ⟶ M₂) :
    (derivedTensorNatTrans f).app ((toDerivedCategory' A).obj (regularModule A)) ≫
        (derivedTensorRegularIsoExplicit M₂).hom =
      (derivedTensorRegularIsoExplicit M₁).hom ≫ (toDerivedCategory' C).map f.rightHom := by
  let R := regularModule A
  let QR := (toDerivedCategory' A).obj R
  have h1 : (derivedTensorNatTrans f).app QR ≫
        (derivedTensorFunctorCounit M₂).app ((toHomotopyCategory A).obj R) =
      (derivedTensorFunctorCounit M₁).app ((toHomotopyCategory A).obj R) ≫
        (ordinaryTensorNatTrans f).app ((toHomotopyCategory A).obj R) :=
    derivedTensorNatTrans_app_comp_counit f ((toHomotopyCategory A).obj R)
  have hnat : tensorHomOfBimoduleHom f R ≫ (tensorRegularIso M₂).val.hom =
      (tensorRegularIso M₁).val.hom ≫ f.rightHom := by
    refine tensorObj_hom_ext M₁ R _ _ fun a y ↦ ?_
    change (tensorRegularIso M₂).val.hom.toFun
        ((tensorHomOfBimoduleHom f R).toFun ((tensorPure M₁ R).toLinearMap a y)) =
      f.rightHom.toFun ((tensorRegularIso M₁).val.hom.toFun ((tensorPure M₁ R).toLinearMap a y))
    rw [tensorHomOfBimoduleHom_pure, (tensorRegularIso M₂).property, (tensorRegularIso M₁).property]
    exact (Hom.map_leftActionTotal' f a y).symm
  have hord : (ordinaryTensorNatTrans f).app ((toHomotopyCategory A).obj R) ≫
        (quasiIsomorphisms' C).Q.map ((tensorCompFunctor_quotient M₂).inv.app R) ≫
        (toDerivedCategory' C).map (tensorRegularIso M₂).val.hom =
      (quasiIsomorphisms' C).Q.map ((tensorCompFunctor_quotient M₁).inv.app R) ≫
        (toDerivedCategory' C).map (tensorRegularIso M₁).val.hom ≫
        (toDerivedCategory' C).map f.rightHom := by
    rw [ordinaryTensorNatTrans_app, tensorHomotopyNatTrans_app]
    simp only [Functor.map_comp, Category.assoc]
    rw [← Category.assoc ((quasiIsomorphisms' C).Q.map ((tensorCompFunctor_quotient M₂).hom.app R)),
      ← (quasiIsomorphisms' C).Q.map_comp, Iso.hom_inv_id_app,
      (quasiIsomorphisms' C).Q.map_id, Category.id_comp]
    congr 1
    change (toDerivedCategory' C).map (tensorHomOfBimoduleHom f R) ≫
        (toDerivedCategory' C).map (tensorRegularIso M₂).val.hom =
      (toDerivedCategory' C).map (tensorRegularIso M₁).val.hom ≫
        (toDerivedCategory' C).map f.rightHom
    rw [← (toDerivedCategory' C).map_comp, ← (toDerivedCategory' C).map_comp, hnat]
  have hreg : ∀ (N : DifferentialGraded.Bimodule A C),
      (derivedTensorRegularIsoExplicit N).hom =
        (derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj R) ≫
        (quasiIsomorphisms' C).Q.map ((tensorCompFunctor_quotient N).inv.app R) ≫
        (toDerivedCategory' C).map (tensorRegularIso N).val.hom := fun N ↦ by
    simp [derivedTensorRegularIsoExplicit]
    rfl
  rw [hreg M₁, hreg M₂]
  simp only [← Category.assoc]
  rw [h1]
  simp only [Category.assoc]
  rw [hord]

/-- A quasi-isomorphism `f : N ⟶ N'` of `(A, B)`-bimodules induces an isomorphism
`derivedTensorNatTrans f : derivedTensorFunctor N ⟶ derivedTensorFunctor N'`. -/
theorem isIso_derivedTensorNatTrans_of_quasiIso {N N' : DifferentialGraded.Bimodule A B}
    (f : N ⟶ N') (hf : QuasiIso ((forgetToCochainComplex B).map f.rightHom)) :
    IsIso (derivedTensorNatTrans f) := by
  have := (derivedTensorFunctor_adj_derivedHomFunctor N).leftAdjoint_preservesColimits
  have := (derivedTensorFunctor_adj_derivedHomFunctor N').leftAdjoint_preservesColimits
  have : IsIso ((toDerivedCategory' B).map f.rightHom) :=
    (isIso_q_map_toHomotopyCategory_map_iff B f.rightHom).2 hf
  apply isIso_of_regular
  have : IsIso ((derivedTensorNatTrans f).app ((toDerivedCategory' A).obj (regularModule A)) ≫
      (derivedTensorRegularIsoExplicit N').hom) := by
    rw [derivedTensorNatTrans_app_regular_comm]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (derivedTensorRegularIsoExplicit N').hom

end GorensteinSymmetry.Part5

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, u} R}
variable {X : DifferentialGradedModule.{u, u, u} A}

/-- At a module orthogonal on the left to the acyclic modules, tensoring with a homomorphism of
bimodules whose underlying map is a quasi-isomorphism gives a quasi-isomorphism: the second
assertion of Tag 09S3, read through the comparison of Tag 09LS, which is invertible there. -/
theorem quasiIso_tensorHomOfBimoduleHom_of_leftOrthogonal {B : DifferentialGradedAlgebra.{u, u} R}
    {N N' : Bimodule A B} (g : N ⟶ N')
    (hg : QuasiIso ((forgetToCochainComplex B).map g.rightHom))
    (hX : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj X)) :
    QuasiIso ((forgetToCochainComplex B).map (tensorHomOfBimoduleHom g X)) := by
  have hiso : IsIso (derivedTensorNatTrans g) := GorensteinSymmetry.Part5.isIso_derivedTensorNatTrans_of_quasiIso g hg
  have hnat : IsIso ((derivedTensorNatTrans g).app
      ((quasiIsomorphisms' A).Q.obj ((toHomotopyCategory A).obj X))) := inferInstance
  have hc (M : Bimodule A B) : IsIso ((derivedTensorFunctorCounit M).app
      ((toHomotopyCategory A).obj X)) :=
    isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal M _ hX
  have hcomp : IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj X) ≫
      (ordinaryTensorNatTrans g).app ((toHomotopyCategory A).obj X)) := by
    rw [← derivedTensorNatTrans_app_comp_counit]
    infer_instance
  have hord : IsIso ((ordinaryTensorNatTrans g).app ((toHomotopyCategory A).obj X)) :=
    IsIso.of_isIso_comp_left ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj X)) _
  rw [← isIso_q_map_toHomotopyCategory_map_iff B (tensorHomOfBimoduleHom g X)]
  rw [ordinaryTensorNatTrans_app, tensorHomotopyNatTrans_app, Functor.map_comp,
    Functor.map_comp] at hord
  have h3 : IsIso ((quasiIsomorphisms' B).Q.map
      ((toHomotopyCategory B).map ((tensorModuleNatTrans g).app X)) ≫
      (quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient N').hom.app X)) :=
    IsIso.of_isIso_comp_left ((quasiIsomorphisms' B).Q.map
      ((tensorCompFunctor_quotient N).inv.app X)) _
  exact IsIso.of_isIso_comp_right
    ((quasiIsomorphisms' B).Q.map ((toHomotopyCategory B).map ((tensorModuleNatTrans g).app X)))
    ((quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient N').hom.app X))

end DifferentialGraded.Bimodule

end
