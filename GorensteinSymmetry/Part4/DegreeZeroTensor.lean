module

public import GorensteinSymmetry.Part4.FieldExtQI
public import GorensteinSymmetry.Part4.FieldTensor
public import GorensteinSymmetry.Part4.LambdaQI
public import StacksFrontier.Algebra.DifferentialGraded.Module.AbsoluteTensorModuleLeftFunctor

/-! # Tensoring complexes over a field preserves quasi-isomorphisms

For a right dg `B`-module `N` and a map `φ : L → L'` of complexes over `k` (dg modules over
`degreeZero k k`), `φ ⊗ N : L ⊗_k N → L' ⊗_k N` is a quasi-isomorphism when `φ` is
(`quasiIso_absModLeftMap`). The relative tensor product with `N` read as a
`(degreeZero k k, B)`-bimodule is the absolute tensor product (adapted from Stacks
`Dualizing.baseAbsBalanceIso`), and that tensor functor preserves quasi-isomorphisms because
`L ⊗_k N` is acyclic for acyclic `L`. -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
open scoped TensorProduct

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k] {B : DifferentialGradedAlgebra.{u, u} k}

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower DifferentialGradedModule.absModDecomposition

/-- `N` as a `(k, B)`-bimodule. -/
abbrev Nd (N : DifferentialGradedModule.{u, u, u} B) :
    Bimodule (DifferentialGradedAlgebra.degreeZero k k) B where
  rightModule := N
  leftAction := (Part5.degreeZeroLeftBimodule k B N).leftAction

variable (N : DifferentialGradedModule.{u, u, u} B)

lemma Nd_action {n : ℤ} (a : (DifferentialGradedAlgebra.degreeZero k k).grading n) (q : ℤ)
    (y : N.grading q) :
    ((show N.grading (q + n) from ((Nd N).leftAction.val.action n a).v q (q + n) (by omega) y) :
      N.M) = (a : k) • (y : N.M) :=
  congrArg Subtype.val (DifferentialGraded.LeftModule.leftAction_apply
    (DifferentialGradedAlgebra.degreeZero k k) (Part5.degreeZeroLeftMod k B N) N.toCochainComplex
    (Iso.refl _) n q a y)

variable (K : DifferentialGradedModule.{u, u, u} (DifferentialGradedAlgebra.degreeZero k k))

/-- `x ⊗ y` as a balanced bilinear map. -/
def ndBalanced : BalancedBilinearMap K (Nd N) (absoluteTensorModule K N) where
  toLinearMap := TensorProduct.mk k K.M N.M
  map_grading p q x y := absModTmul_mem K N p q _ _ x.property y.property
  map_d p x y := absModDifferential_tmul K N p x y
  balance p q n x y a := by
    rw [Nd_action N a q y]
    exact (congrArg (fun z : K.M ↦ (TensorProduct.mk k K.M N.M z) (y : N.M))
      (op_algebraMap_smul' _ K (a : k) (x : K.M))).trans (TensorProduct.smul_tmul _ _ _)
  map_right x y b := (absMod_smul_tmul K N x y b).symm

/-- `K ⊗_k N → K ⊗_k N`, from the relative to the absolute tensor product. -/
def ndForward : tensorObj (Nd N) K ⟶ absoluteTensorModule K N :=
  ((tensorDGFunctor (Nd N)).universal K (absoluteTensorModule K N) (ndBalanced N K)).choose

lemma ndForward_pure (x : K.M) (y : N.M) :
    (ndForward N K).toFun (((tensorDGFunctor (Nd N)).pure K).toLinearMap x y) = x ⊗ₜ[k] y :=
  ((tensorDGFunctor (Nd N)).universal K (absoluteTensorModule K N) (ndBalanced N K)).choose_spec.1
    x y

/-- The inverse of `ndForward`. -/
def ndInverse : absoluteTensorModule K N ⟶ tensorObj (Nd N) K where
  toFun := TensorProduct.lift ((tensorDGFunctor (Nd N)).pure K).toLinearMap
  map_smul z b := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul x y =>
      rw [absMod_smul_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
      exact ((tensorDGFunctor (Nd N)).pure K).map_right x y b
  map_grading n z hz := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨p, q, x, y, hx, hy, rfl, rfl⟩ := hz
      rw [TensorProduct.lift.tmul]
      exact ((tensorDGFunctor (Nd N)).pure K).map_grading p q ⟨x, hx⟩ ⟨y, hy⟩
    | zero => simp
    | add x y hx hy ihx ihy => simpa only [map_add] using Submodule.add_mem _ ihx ihy
    | smul r x hx ih => simpa only [map_smul] using Submodule.smul_mem _ r ih
  map_d := by
    refine LinearMap.ext fun z ↦ ?_
    change TensorProduct.lift ((tensorDGFunctor (Nd N)).pure K).toLinearMap
        (absModDifferential K N z) =
      (tensorObj (Nd N) K).d (TensorProduct.lift ((tensorDGFunctor (Nd N)).pure K).toLinearMap z)
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      induction x using DirectSum.Decomposition.inductionOn K.grading with
      | zero => simp
      | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
      | @homogeneous p x =>
        rw [absModDifferential_tmul, map_add, map_zsmul, TensorProduct.lift.tmul,
          TensorProduct.lift.tmul, TensorProduct.lift.tmul]
        exact (((tensorDGFunctor (Nd N)).pure K).map_d p x y).symm

/-- **`K ⊗_k N` as a relative tensor product.** -/
def ndIso : tensorObj (Nd N) K ≅ absoluteTensorModule K N where
  hom := ndForward N K
  inv := ndInverse N K
  hom_inv_id := tensorObj_hom_ext' (Nd N) K _ _ fun x y ↦
    (congrArg (ndInverse N K).toFun (ndForward_pure N K x y)).trans
      (TensorProduct.lift.tmul (f' := ((tensorDGFunctor (Nd N)).pure K).toLinearMap) x y)
  inv_hom_id := by
    refine DifferentialGradedModule.Hom.ext (TensorProduct.ext' fun x y ↦ ?_)
    change (ndForward N K).toFun
      (TensorProduct.lift ((tensorDGFunctor (Nd N)).pure K).toLinearMap (x ⊗ₜ[k] y)) = x ⊗ₜ[k] y
    rw [TensorProduct.lift.tmul]
    exact ndForward_pure N K x y

lemma ndForward_naturality {K K' : DifferentialGradedModule.{u, u, u}
    (DifferentialGradedAlgebra.degreeZero k k)} (φ : K ⟶ K') :
    (tensorCompFunctor (Nd N)).map φ ≫ ndForward N K' = ndForward N K ≫ absModLeftMap φ N := by
  refine tensorObj_hom_ext' (Nd N) K _ _ fun x y ↦ ?_
  change (ndForward N K').toFun (((tensorCompFunctor (Nd N)).map φ).toFun
      (((tensorDGFunctor (Nd N)).pure K).toLinearMap x y)) =
    (absModLeftMap φ N).toFun ((ndForward N K).toFun
      (((tensorDGFunctor (Nd N)).pure K).toLinearMap x y))
  rw [tensorCompFunctor_map_pure', ndForward_pure, ndForward_pure, absModLeftMap_tmul]

attribute [local instance 10000] ModuleCat.liftedModuleMonoidalStruct in
/-- `L ⊗_k N` is acyclic when `L` is. -/
theorem acyclic_absoluteTensorModule_left {A : DifferentialGradedAlgebra.{u, u} k}
    (L : DifferentialGradedModule.{u, u, u} A) (hL : L.toCochainComplex.Acyclic) :
    (absoluteTensorModule L N).toCochainComplex.Acyclic :=
  HomologicalComplex.Acyclic.of_iso (DifferentialGraded.absModTotalIso L N)
    (kFlat_of_field N.toCochainComplex L.toCochainComplex hL)

/-- **`- ⊗_k N` preserves quasi-isomorphisms.** -/
theorem quasiIso_absModLeftMap {K K' : DifferentialGradedModule.{u, u, u}
    (DifferentialGradedAlgebra.degreeZero k k)} (φ : K ⟶ K')
    (hφ : QuasiIso ((forgetToCochainComplex _).map φ)) :
    QuasiIso ((forgetToCochainComplex B).map (absModLeftMap φ N)) := by
  have h := tensorPreservesQuasiIso_of_acyclic (Nd N) (fun L hL ↦
    HomologicalComplex.Acyclic.of_iso ((forgetToCochainComplex B).mapIso (ndIso N L)).symm
      (acyclic_absoluteTensorModule_left N L hL)) φ hφ
  refine (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
    ((forgetToCochainComplex B).mapIso (ndIso N K))
    ((forgetToCochainComplex B).mapIso (ndIso N K')) ?_)).1 h
  simp only [Arrow.mk_hom, Functor.mapIso_hom]
  exact (Functor.map_comp _ _ _).symm.trans
    ((congrArg (forgetToCochainComplex B).map (ndForward_naturality N φ)).symm.trans
      (Functor.map_comp _ _ _))

end GorensteinSymmetry.Part4
