module

public import GorensteinSymmetry.Part4.StepState
public import GorensteinSymmetry.Part4.HomYVanish
public import GorensteinSymmetry.DG.TensorRestriction
public import GorensteinSymmetry.Part4.BaseState

/-! # The intertwining isomorphism of the new state

For the new state `Z' = ker(Z ⊕ C → Y)` of a correction step, `π G_{Z'} ≅ π G_Z`, so the
intertwining isomorphism `θ` of `Z` gives one of `Z'` (`thetaStep`). Writing
`H(X) = Hom_B(X, B)`, the admissible sequences `Z → Z ⊕ C → C` and `Z' → Z ⊕ C → Y` give
triangles `H(C) → H(Z ⊕ C) → H(Z)` and `H(Y) → H(Z ⊕ C) → H(Z')` of right `B`-modules, with
`H(C)` acyclic and `π H(Y) = 0` (`isZero_π_HY`). By dévissage the two maps out of `H(Z ⊕ C)`
become isomorphisms of functors after `π`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace DifferentialGraded.Bimodule

universe u

variable {R : Type u} [CommRing R] {A B C : DifferentialGradedAlgebra.{u, u} R}
  {K L M : Bimodule A B} {f : K ⟶ L} {g : L ⟶ M} (N : Bimodule C B)

/-- **Contravariant exactness of the Hom bimodule**, on right modules. -/
theorem isAdmissibleShortExact_homHMap_right (hfg : IsAdmissibleShortExact A B f g) :
    DifferentialGradedModule.IsAdmissibleShortExact (homHMap N g).rightHom
      (homHMap N f).rightHom := by
  obtain ⟨c⟩ := nonempty_compatibleSplittings f g hfg
  have h := isAdmissibleShortExact_homHMap N hfg
  have hsg : (gPrecompLinearMap c.s (homPres L N) (homPres M N)) ∘ₗ
      (gPrecompLinearMap g.toGradedHom (homPres M N) (homPres L N)) = LinearMap.id := by
    rw [← gPrecompLinearMap_comp _ _ _ c.s g.toGradedHom (Hom.toGradedHom A B (𝟙 M))
      fun z => (c.hs z).symm]
    exact gPrecompLinearMap_id _ _ fun z => rfl
  have hfπ : (gPrecompLinearMap f.toGradedHom (homPres L N) (homPres K N)) ∘ₗ
      (gPrecompLinearMap c.π (homPres K N) (homPres L N)) = LinearMap.id := by
    rw [← gPrecompLinearMap_comp _ _ _ f.toGradedHom c.π (Hom.toGradedHom A B (𝟙 K))
      fun z => (c.hπ z).symm]
    exact gPrecompLinearMap_id _ _ fun z => rfl
  exact
    { injective := h.injective
      surjective := h.surjective
      exact := h.exact
      admissibleMono := ⟨(homGMap N c.s).rightHom, fun x => LinearMap.congr_fun hsg x⟩
      admissibleEpi := ⟨(homGMap N c.π).rightHom, fun x => LinearMap.congr_fun hfπ x⟩ }

end DifferentialGraded.Bimodule

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k]

section HB

variable {A B : DifferentialGradedAlgebra.{u, u} k}

lemma hb_act (T : Bimodule A B) (b : B.A) (y : (homDualBimodule T).rightModule.M) :
    leftActionTotal B A (homBimod T (regularBimodule B)).rightModule
      (homBimod T (regularBimodule B)).leftAction.val b y =
    leftActionTotal B A (homDualBimodule T).rightModule (homDualBimodule T).leftAction.val b y := by
  induction b using DirectSum.Decomposition.inductionOn B.grading with
  | zero => simp only [map_zero, LinearMap.zero_apply]; rfl
  | add a₁ a₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₂]; rfl
  | @homogeneous n a =>
    let F := leftActionTotal B A (homBimod T (regularBimodule B)).rightModule
      (homBimod T (regularBimodule B)).leftAction.val (a : B.A)
    let G := leftActionTotal B A (homDualBimodule T).rightModule
      (homDualBimodule T).leftAction.val (a : B.A)
    induction y using DirectSum.Decomposition.inductionOn
      (homDualBimodule T).rightModule.grading with
    | zero => exact (map_zero F).trans (map_zero G).symm
    | add y₁ y₂ h₁ h₂ =>
      exact (map_add F y₁ y₂).trans ((congrArg₂ (· + ·) h₁ h₂).trans (map_add G y₁ y₂).symm)
    | @homogeneous q y =>
      have hl := act_mem (T := T) (V := regularBimodule B) a.2 y.2
      have hr := (homDualSmul T a y).2
      rw [← leftAction_val B A (homDualBimodule T) n q a y]
      refine pres_eq_of_val (H := homDualPresentation T) (n := q + n) hl hr fun z ↦ ?_
      refine (hval_act (T := T) (V := regularBimodule B)
        (x := (y.1 : (homBimod T (regularBimodule B)).rightModule.M)) a.2 y.2 z).trans ?_
      induction z using DirectSum.Decomposition.inductionOn T.rightModule.grading with
      | zero => simp only [map_zero]; rfl
      | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]; exact (map_add _ _ _).symm
      | @homogeneous p z =>
        refine Eq.trans ?_ (homDualBimodule_action_apply T n q p a y z).symm
        exact leftMulRegular_apply a _

/-- `Hom_B(T, B)` with the left action by postcomposition is the Stacks dual bimodule. -/
def hbIso (T : Bimodule A B) : homBimod T (regularBimodule B) ≅ homDualBimodule T :=
  isoOfRightIso B A (Iso.refl (homDualBimodule T).rightModule) fun b y ↦ hb_act T b y

end HB

/-! ### The step -/

section Step

variable {B L : DifferentialGradedAlgebra.{u, u} k} (U : Bimodule B L)

/-- `Hom_B(X, B)`, for a right `Bᵒᵖ ⊗ B`-module `X`. -/
abbrev Hh (X : DifferentialGradedModule.{u, u, u} (tensorAlgebra B B)) : Bimodule B B :=
  homBimod (ofTensorModule B B X) (regularBimodule B)

/-- `Hom_B(-, B)` on maps. -/
abbrev hh {X X' : DifferentialGradedModule.{u, u, u} (tensorAlgebra B B)} (f : X ⟶ X') :
    Hh X' ⟶ Hh X :=
  homHMap (regularBimodule B) (ofTensorHom B B f)

theorem exists_distTriang_hh {X Y Z : DifferentialGradedModule.{u, u, u} (tensorAlgebra B B)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : DifferentialGradedModule.IsAdmissibleShortExact f g) :
    ∃ w, Triangle.mk ((toDerivedCategory' B).map (hh g).rightHom)
      ((toDerivedCategory' B).map (hh f).rightHom) w ∈ distTriang _ :=
  ⟨_, (quasiIsomorphisms' B).Q.map_distinguished _ (associatedTriangle_mem_distTriang _ _ _
    (isAdmissibleShortExact_homHMap_right _ (ofTensorIsAdmissibleShortExact B B f g h)))⟩

/-- In an admissible sequence `X → Y → Z` with `π Hom_B(Z, B) = 0`, restriction
`Hom_B(Y, B) → Hom_B(X, B)` induces an isomorphism of functors after `π`. -/
theorem isIso_hh {X Y Z : DifferentialGradedModule.{u, u, u} (tensorAlgebra B B)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : DifferentialGradedModule.IsAdmissibleShortExact f g)
    (hZ : IsZero ((derivedTensorFunctor U).obj ((toDerivedCategory' B).obj (Hh Z).rightModule))) :
    IsIso (Functor.whiskerRight (derivedTensorNatTrans (hh f)) (derivedTensorFunctor U)) := by
  have := (derivedTensorFunctor_adj_derivedHomFunctor U).leftAdjoint_preservesColimits
  apply Part5.isIso_tensor_whiskerRight
  obtain ⟨w, hw⟩ := exists_distTriang_hh h
  exact (Triangle.isZero₁_iff_isIso₂ _ ((derivedTensorFunctor U).map_distinguished _ hw)).1 hZ

end Step

open Part23 Window

variable {D : RelationBlockData k} (s : State D) {R K : DifferentialGradedModule.{u, u, u} (dga D.L.toDGA)}
  [FiniteDimensional k R.M]
  (hK : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj K))
  (hKc : IsCompactObject.{u} ((toDerivedCategory' (dga D.L.toDGA)).obj K))
  (ρ : s.Z ⟶ YK R K)
  (hR : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj R))
  (hRπ : IsZero ((derivedTensorFunctor (colsB D.L.toDGA)).obj
    ((toDerivedCategory' (dga D.L.toDGA)).obj R)))

/-- **The intertwining isomorphism of the new state.** -/
def thetaStep (θ : derivedTensorFunctor s.X ⋙ derivedTensorFunctor (colsB D.L.toDGA) ≅
      derivedTensorFunctor (colsB D.L.toDGA) ⋙ substG D) :
    derivedTensorFunctor (cylState s hK hKc ρ).X ⋙ derivedTensorFunctor (colsB D.L.toDGA) ≅
      derivedTensorFunctor (colsB D.L.toDGA) ⋙ substG D :=
  let PP := derivedTensorFunctor (colsB D.L.toDGA)
  have h1 : IsIso (Functor.whiskerRight (derivedTensorNatTrans (hh (cylP ρ).kernelι)) PP) :=
    isIso_hh _ (cyl_isAdmissibleShortExact ρ) (isZero_π_HY _ _ hR hRπ)
  have h2 : IsIso (Functor.whiskerRight
      (derivedTensorNatTrans (hh (cylI (T := s.Z) (Y := YK R K)))) PP) :=
    isIso_hh _ (cyl_isAdmissibleShortExact₂ (T := s.Z) (Y := YK R K))
      (Functor.map_isZero _ ((isZero_q_obj_iff_acyclic _).2
        (acyclic_homMod_of_isZero _ _ (isZero_restrictScalars _ isZero_cylC))))
  Functor.isoWhiskerRight (dtIsoOfQI (hbIso _).inv (quasiIso_of_iso (hbIso _).symm)) PP ≪≫
    (asIso (Functor.whiskerRight (derivedTensorNatTrans (hh (cylP ρ).kernelι)) PP)).symm ≪≫
    asIso (Functor.whiskerRight (derivedTensorNatTrans (hh (cylI (T := s.Z) (Y := YK R K)))) PP) ≪≫
    Functor.isoWhiskerRight (dtIsoOfQI (hbIso _).hom (quasiIso_of_iso (hbIso _))) PP ≪≫ θ

end GorensteinSymmetry.Part4
