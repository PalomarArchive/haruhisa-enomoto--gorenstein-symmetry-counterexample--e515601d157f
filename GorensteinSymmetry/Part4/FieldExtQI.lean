module

public import GorensteinSymmetry.Part4.StepCylinder
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorLeftPropertyP
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorTriangulated

/-! # Extension of scalars along `Y → X ⊗ Y` is exact, over a field

A bimodule `N` whose tensor functor keeps acyclic modules acyclic preserves quasi-isomorphisms
(`tensorPreservesQuasiIso_of_acyclic`): factor `f : M → M'` as `M → M ⊕ cone(id) → M'`; the
first map is a homotopy equivalence and the second is an admissible epimorphism with acyclic
kernel, and `- ⊗ N` is triangulated on homotopy categories.

Over a field `- ⊗_Y (X ⊗ Y) ≅ X ⊠ -` keeps acyclic modules acyclic, so the derived extension
`extLeft` is computed by the plain tensor product on every module (`extObjIso`), not only on
K-projective ones. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k]

section General

variable {A B : DifferentialGradedAlgebra.{u, u} k}

/-- A map of `K(A)` that becomes invertible gives a quasi-isomorphism. -/
lemma quasiIso_of_isIso_toHomotopyCategory {M M' : DifferentialGradedModule.{u, u, u} A}
    (g : M ⟶ M') (h : IsIso ((toHomotopyCategory A).map g)) :
    QuasiIso ((forgetToCochainComplex A).map g) :=
  (isIso_q_map_toHomotopyCategory_map_iff A g).1 inferInstance

/-- **A bimodule whose tensor functor keeps acyclic modules acyclic preserves
quasi-isomorphisms.** -/
theorem tensorPreservesQuasiIso_of_acyclic (N : Bimodule A B)
    (hN : ∀ K : DifferentialGradedModule.{u, u, u} A, K.toCochainComplex.Acyclic →
      (tensorObj N K).toCochainComplex.Acyclic) :
    TensorPreservesQuasiIso N := by
  intro M M' f hf
  obtain ⟨_, _⟩ := tensorHomotopyFunctor_isTriangulated' N
  let e := tensorCompFunctor_quotient N
  -- `T ⊗ N` of a map is a quasi-isomorphism once `- ⊗ N` on `K(A)` inverts it in `D(B)`.
  have key : ∀ {P P' : DifferentialGradedModule.{u, u, u} A} (g : P ⟶ P'),
      IsIso ((quasiIsomorphisms' B).Q.map
        ((tensorHomotopyFunctor N).map ((toHomotopyCategory A).map g))) →
      QuasiIso ((forgetToCochainComplex B).map ((tensorCompFunctor N).map g)) := by
    intro P P' g hg
    refine (isIso_q_map_toHomotopyCategory_map_iff B _).1 ?_
    have hn : (toHomotopyCategory B).map ((tensorCompFunctor N).map g) =
        e.hom.app P ≫ (tensorHomotopyFunctor N).map ((toHomotopyCategory A).map g) ≫
          e.inv.app P' := by
      rw [← Category.assoc]
      exact (Iso.eq_comp_inv (e.app P')).2 (e.hom.naturality g)
    rw [hn, Functor.map_comp, Functor.map_comp]
    infer_instance
  -- the cylinder inclusion is invertible in `K(A)`
  have hI : IsIso ((toHomotopyCategory A).map (cylI (T := M) (Y := M'))) :=
    (Triangle.isZero₃_iff_isIso₁ _ (associatedTriangle_mem_distTriang A _ _
      (cyl_isAdmissibleShortExact₂ (T := M) (Y := M')))).1 isZero_cylC
  have hIq : QuasiIso ((forgetToCochainComplex A).map (cylI (T := M) (Y := M'))) :=
    quasiIso_of_isIso_toHomotopyCategory _ hI
  -- so `cylP f` is a quasi-isomorphism
  have hP : QuasiIso ((forgetToCochainComplex A).map (cylP f)) := by
    have h := hf
    rw [← cylI_cylP f, Functor.map_comp] at h
    exact (quasiIso_iff_comp_left _ _).1 h
  -- its kernel is acyclic
  have hT := (quasiIsomorphisms' A).Q.map_distinguished _
    (associatedTriangle_mem_distTriang A _ _ (cyl_isAdmissibleShortExact f))
  have hKz : IsZero ((quasiIsomorphisms' A).Q.obj ((toHomotopyCategory A).obj (cylK f))) :=
    (Triangle.isZero₁_iff_isIso₂ _ hT).2
      ((isIso_q_map_toHomotopyCategory_map_iff A _).2 hP)
  have hK := (isZero_q_obj_iff_acyclic _).1 hKz
  -- apply `- ⊗ N`
  have hT' := (quasiIsomorphisms' B).Q.map_distinguished _
    ((tensorHomotopyFunctor N).map_distinguished _
      (associatedTriangle_mem_distTriang A _ _ (cyl_isAdmissibleShortExact f)))
  have hKz' : IsZero ((quasiIsomorphisms' B).Q.obj
      ((tensorHomotopyFunctor N).obj ((toHomotopyCategory A).obj (cylK f)))) :=
    ((isZero_q_obj_iff_acyclic _).2 (hN _ hK)).of_iso
      ((quasiIsomorphisms' B).Q.mapIso (e.app (cylK f))).symm
  have hP' := key (cylP f) ((Triangle.isZero₁_iff_isIso₂ _ hT').1 hKz')
  have hI' := key (cylI (T := M) (Y := M')) inferInstance
  rw [← cylI_cylP f, Functor.map_comp, Functor.map_comp]
  infer_instance

end General

section Field

open DifferentialGradedAlgebra

variable {X Y : DifferentialGradedAlgebra.{u, u} k}

/-- **Over a field, `- ⊗_Y (X ⊗ Y)` preserves quasi-isomorphisms.** -/
theorem tensorPreservesQuasiIso_regular_inclRight :
    TensorPreservesQuasiIso (regular (tensorInclRight X Y)) := by
  refine tensorPreservesQuasiIso_of_acyclic _ fun K hK ↦ ?_
  have h1 := acyclic_absoluteTensorModule (regularModule X) K hK
  have h2 : (restrictScalars (tensorInclRight X Y)
      (ExtTensor.extTensor (regularModule X) K)).toCochainComplex.Acyclic :=
    h1.of_iso ((forgetToCochainComplex Y).mapIso (resTIso (regularModule X) K)).symm
  have h3 : (ExtTensor.extTensor (regularModule X) K).toCochainComplex.Acyclic := h2
  exact h3.of_iso ((forgetToCochainComplex _).mapIso (ExtCompare.iso K)).symm

instance isIso_extCounit (P : HomotopyCategory Y) :
    IsIso ((derivedTensorFunctorCounit (regular (tensorInclRight X Y))).app P) := by
  have := isIso_derivedTensorFunctorCounit_of_preservesQuasiIso _
    (tensorPreservesQuasiIso_regular_inclRight (X := X) (Y := Y))
  infer_instance

/-- **The derived extension is the plain one on every module.** -/
def extObjIso (M : DifferentialGradedModule.{u, u, u} Y) :
    (derivedTensorFunctor (regular (tensorInclRight X Y))).obj
        ((quasiIsomorphisms' Y).Q.obj ((toHomotopyCategory Y).obj M)) ≅
      (quasiIsomorphisms' (tensorProduct X Y)).Q.obj
        ((toHomotopyCategory _).obj (tensorObj (regular (tensorInclRight X Y)) M)) :=
  asIso ((derivedTensorFunctorCounit (regular (tensorInclRight X Y))).app
      ((toHomotopyCategory Y).obj M)) ≪≫
    ((quasiIsomorphisms' _).Q.mapIso
      ((tensorCompFunctor_quotient (regular (tensorInclRight X Y))).app M)).symm

end Field

end GorensteinSymmetry.Part4
