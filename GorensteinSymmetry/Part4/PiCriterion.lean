module

public import GorensteinSymmetry.Part4.WindowJ
public import StacksFrontier.CategoryTheory.Adjunction.Quotient

/-! # A criterion for `π` to invert a map into `j`

For a K-projective right `B`-module `K`, a right `L`-module `I` and `g : K → Hom_L(U, I)`, the
map `π(Q g)` is invertible as soon as the adjoint `K ⊗_B U → I` of `g` is a quasi-isomorphism.
This is the compatibility `Adjunction.derivedε_fac_app` of the derived adjunction `π ⊣ j` with
the ordinary tensor–Hom adjunction. -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule

namespace CategoryTheory.Quotient

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable (r : HomRel C) (s : HomRel D) {L : C ⥤ D} {R : D ⥤ C}

/-- The inverse hom-set bijection of a descended adjunction, on the image of a morphism. -/
lemma adjunctionOfSquares_homEquiv_symm {L' : Quotient r ⥤ Quotient s}
    {R' : Quotient s ⥤ Quotient r} (adj : L ⊣ R) (α : L ⋙ functor s ≅ functor r ⋙ L')
    (β : R ⋙ functor r ≅ functor s ⋙ R') {X : C} {Y : D} (g : X ⟶ R.obj Y) :
    ((adjunctionOfSquares r s adj α β).homEquiv _ _).symm ((functor r).map g ≫ β.hom.app Y) =
      α.inv.app X ≫ (functor s).map ((adj.homEquiv X Y).symm g) := by
  unfold adjunctionOfSquares
  rw [Adjunction.homEquiv_ofNatIsoRight_symm_apply, Adjunction.homEquiv_ofNatIsoLeft_symm_apply]
  simp [Adjunction.homEquiv_counit, adjunctionLift, natIsoLift]
  rfl

end CategoryTheory.Quotient

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k] (L : DifferentialGradedAlgebra.{u, u} k)

/-- The derived adjunction `π ⊣ j` against the ordinary one: for `g : K ⟶ Hom_L(U, I)` in the
homotopy category, `π(Q g)` followed by the comparison and the counit is the derived counit at
`K` followed by the adjoint of `g`. -/
lemma π_map_comp_counit {K : HomotopyCategory (Window.dga L)} {I : HomotopyCategory L}
    (g : K ⟶ (homHomotopyCategoryFunctor (Window.dga L) L (colsB L).rightModule
      (colsB L).leftAction).obj I) :
    (derivedTensorFunctor (colsB L)).map ((quasiIsomorphisms' _).Q.map g) ≫
      (derivedTensorFunctor (colsB L)).map
        ((derivedHomData (Window.dga L) L (colsB L).rightModule (colsB L).leftAction).comparison.app
          I) ≫ (adjπ L).counit.app ((quasiIsomorphisms' L).Q.obj I) =
      (derivedTensorFunctorCounit (colsB L)).app K ≫ (quasiIsomorphisms' L).Q.map
        (((tensorHomotopyFunctor_adj_homHomotopyCategoryFunctor (colsB L)).homEquiv _ _).symm g) := by
  let D := derivedHomData (Window.dga L) L (colsB L).rightModule (colsB L).leftAction
  have hβ : D.functor.IsRightDerivedFunctor
      (show homHomotopyCategoryFunctor (Window.dga L) L (colsB L).rightModule
        (colsB L).leftAction ⋙ (quasiIsomorphisms' (Window.dga L)).Q ⟶
          (quasiIsomorphisms' L).Q ⋙ D.functor from D.comparison) (quasiIsomorphisms' L) :=
    D.isRightDerived
  have hright := Functor.isRightDerivedFunctor_comp_of_coresolutions (quasiIsomorphisms' L)
    (show homHomotopyCategoryFunctor (Window.dga L) L (colsB L).rightModule
        (colsB L).leftAction ⋙ (quasiIsomorphisms' (Window.dga L)).Q ⟶
          (quasiIsomorphisms' L).Q ⋙ D.functor from D.comparison)
    (derivedTensorFunctor (colsB L))
    (exists_coresolution_map_bijective_of_propertyI_resolutions L (exists_propertyI_resolution L))
  have hfac := Adjunction.derivedε_fac_app (tensorHomotopyFunctor_adj_homHomotopyCategoryFunctor
    (colsB L)) (quasiIsomorphisms' L) (derivedTensorFunctorCounit (colsB L))
    (show homHomotopyCategoryFunctor (Window.dga L) L (colsB L).rightModule
        (colsB L).leftAction ⋙ (quasiIsomorphisms' (Window.dga L)).Q ⟶
          (quasiIsomorphisms' L).Q ⋙ D.functor from D.comparison) I
  have hnat := (derivedTensorFunctorCounit (colsB L)).naturality g
  dsimp only [Functor.comp_map] at hnat
  rw [Adjunction.homEquiv_counit, Functor.map_comp, ← Category.assoc, ← hnat, Category.assoc]
  congr 1

/-- **The criterion.** For `K` K-projective and `g : K ⟶ Hom_L(U, I)`, `π(Q g)` is invertible
exactly when the adjoint `K ⊗_B U ⟶ I` of `g` is a quasi-isomorphism. -/
theorem isIso_π_map_iff (hε : IsIso (adjπ L).counit)
    {K : DifferentialGradedModule.{u, u, u} (Window.dga L)}
    (hK : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj K))
    {I : DifferentialGradedModule.{u, u, u} L}
    (g : K ⟶ (homModuleFunctor (Window.dga L) L (colsB L).rightModule (colsB L).leftAction).obj I) :
    IsIso ((derivedTensorFunctor (colsB L)).map ((toDerivedCategory' _).map g)) ↔
      QuasiIso ((forgetToCochainComplex L).map ((tensorHomEquiv (colsB L) K I).symm g)) := by
  let e := homHomotopyDescent (A := Window.dga L) (colsB L).rightModule (colsB L).leftAction
  have key := π_map_comp_counit L ((toHomotopyCategory _).map g ≫ e.inv.app I)
  have hsq := CategoryTheory.Quotient.adjunctionOfSquares_homEquiv_symm (homotopyRel _)
    (homotopyRel L) (tensorCompFunctor_adj_homModuleFunctor (colsB L))
    (tensorCompFunctor_quotient (colsB L)) e.symm g
  change ((tensorHomotopyFunctor_adj_homHomotopyCategoryFunctor (colsB L)).homEquiv _ _).symm
    ((toHomotopyCategory _).map g ≫ e.inv.app I) = _ at hsq
  rw [hsq] at key
  simp only [Functor.map_comp, Category.assoc] at key
  have hα := isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal (colsB L) _ hK
  have hβ : IsIso ((derivedHomData (Window.dga L) L (colsB L).rightModule
      (colsB L).leftAction).comparison.app ((toHomotopyCategory L).obj I)) := by
    have := isIso_comparison_colsB L
    infer_instance
  have h1 : IsIso ((adjπ L).counit.app ((quasiIsomorphisms' L).Q.obj
      ((toHomotopyCategory L).obj I))) := NatIso.isIso_app_of_isIso _ _
  have h3 := Functor.map_isIso (derivedTensorFunctor (colsB L))
    ((derivedHomData (Window.dga L) L (colsB L).rightModule (colsB L).leftAction).comparison.app
      ((toHomotopyCategory L).obj I))
  have h4 := Functor.map_isIso (derivedTensorFunctor (colsB L))
    ((quasiIsomorphisms' (Window.dga L)).Q.map (e.inv.app I))
  have h5 : IsIso ((quasiIsomorphisms' L).Q.map
      ((tensorCompFunctor_quotient (colsB L)).inv.app K)) := inferInstance
  have h6 : IsIso (((derivedTensorFunctor (colsB L)).map
      ((quasiIsomorphisms' (Window.dga L)).Q.map (e.inv.app I))) ≫
    ((derivedTensorFunctor (colsB L)).map ((derivedHomData (Window.dga L) L (colsB L).rightModule
      (colsB L).leftAction).comparison.app ((toHomotopyCategory L).obj I))) ≫
    (adjπ L).counit.app ((quasiIsomorphisms' L).Q.obj ((toHomotopyCategory L).obj I))) :=
    IsIso.comp_isIso' h4 (IsIso.comp_isIso' h3 h1)
  rw [← isIso_q_map_toHomotopyCategory_map_iff]
  change IsIso ((derivedTensorFunctor (colsB L)).map
      ((quasiIsomorphisms' _).Q.map ((toHomotopyCategory _).map g))) ↔ _
  rw [← isIso_comp_right_iff _ (((derivedTensorFunctor (colsB L)).map
      ((quasiIsomorphisms' (Window.dga L)).Q.map (e.inv.app I))) ≫
    ((derivedTensorFunctor (colsB L)).map ((derivedHomData (Window.dga L) L (colsB L).rightModule
      (colsB L).leftAction).comparison.app ((toHomotopyCategory L).obj I))) ≫
    (adjπ L).counit.app ((quasiIsomorphisms' L).Q.obj ((toHomotopyCategory L).obj I))), key,
    isIso_comp_left_iff, isIso_comp_left_iff]
  rfl

/-- **The criterion**, the direction used to invert `π(Q g)`. -/
theorem isIso_π_map_of_quasiIso (hε : IsIso (adjπ L).counit)
    {K : DifferentialGradedModule.{u, u, u} (Window.dga L)}
    (hK : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj K))
    {I : DifferentialGradedModule.{u, u, u} L}
    (g : K ⟶ (homModuleFunctor (Window.dga L) L (colsB L).rightModule (colsB L).leftAction).obj I)
    (hg : QuasiIso ((forgetToCochainComplex L).map ((tensorHomEquiv (colsB L) K I).symm g))) :
    IsIso ((derivedTensorFunctor (colsB L)).map ((toDerivedCategory' _).map g)) :=
  (isIso_π_map_iff L hε hK g).2 hg
