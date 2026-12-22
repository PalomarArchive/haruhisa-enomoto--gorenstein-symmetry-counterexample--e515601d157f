module

public import GorensteinSymmetry.Part5.DualBasis

/-! # Right Serre pairings and the essential image of the Serre functor -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule
open scoped DirectSum ZeroObject TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part5

universe u

namespace DualPairing

attribute [local instance] DifferentialGraded.tensorRawAddCommGroup
attribute [local instance 2000] DifferentialGraded.tensorRawAddCommMonoid
attribute [local instance] KDual.dualModule KDual.dualIsScalarTower

variable {k : Type u} [Field k]
variable {C : DifferentialGradedAlgebra.{u, u} k}

/-- A finite-cell P tensored with DC is right orthogonal to acyclics in `K(C)`. -/
theorem rightOrthogonal_acyclic_tensorDual_of_hasFiniteCellFiltration
    {P : DifferentialGradedModule C} (hP : HasFiniteCellFiltration P) :
    (acyclic' C).rightOrthogonal
      ((toHomotopyCategory C).obj (DifferentialGraded.Bimodule.tensorObj' (dualBimodule k C) P)) := by
  intro A f hA
  let eEval := (toHomotopyCategory C).mapIso
    (Hom.isoOfBijective (evalDualHom P) (evalDualHom_bijective_of_hasFiniteCellFiltration hP))
  have h0 : f ≫ eEval.hom = 0 := by
    apply (homotopyHomKDualEquiv A.as (homDualLeft P)).injective
    rw [map_zero]
    apply LinearMap.ext
    intro z
    have hbi := evalHomComplex_bijective_of_hasFiniteCellFiltration A.as hP
    let eH0 := kH0EquivOfBijective (evalHomComplex P A.as) hbi
    let eK := kH0HomComplexEquiv P A.as
    have hsub : Subsingleton ((toHomotopyCategory C).obj P ⟶ (toHomotopyCategory C).obj A.as) :=
      ⟨fun u v ↦ (leftOrthogonal_acyclic_of_hasFiniteCellFiltration hP u hA).trans
        (leftOrthogonal_acyclic_of_hasFiniteCellFiltration hP v hA).symm⟩
    have hz : z = 0 := (eH0.trans eK).injective (Subsingleton.elim _ _)
    rw [hz, map_zero]; rfl
  rw [← Category.comp_id f, ← eEval.hom_inv_id, ← Category.assoc, h0, zero_comp]

/-! ### `finiteCellRightSerreEquiv` and `rightSerrePairing_dualBimodule` -/

/-- For `P` with `HasFiniteCellFiltration P`, the canonical isomorphism in `D(C)` identifying
`S(Q P) = Q P ⊗_C^L DC` with `Q (kDualLeft k (homDualLeft P))`. -/
def derivedTensorIso {P : DifferentialGradedModule C} (hP : HasFiniteCellFiltration P) :
    (rightSerreFunctor k C).obj ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P) ≅
      (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj (KDual.kDualLeft k (homDualLeft P)) :=
  have := DifferentialGraded.Bimodule.isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal
    (dualBimodule k C) ((toHomotopyCategory C).obj P)
    (leftOrthogonal_acyclic_of_hasFiniteCellFiltration hP)
  asIso ((DifferentialGraded.Bimodule.derivedTensorFunctorCounit (dualBimodule k C)).app
      ((toHomotopyCategory C).obj P)) ≪≫
    (quasiIsomorphisms' C).Q.mapIso
      (((DifferentialGraded.Bimodule.tensorCompFunctor_quotient (dualBimodule k C)).app P).symm ≪≫
        (toHomotopyCategory C).mapIso
          (Hom.isoOfBijective (evalDualHom P) (evalDualHom_bijective_of_hasFiniteCellFiltration hP)))

theorem derivedTensorIso_naturality {P₁ P₂ : DifferentialGradedModule C}
    (hP₁ : HasFiniteCellFiltration P₁) (hP₂ : HasFiniteCellFiltration P₂) (φ : P₁ ⟶ P₂) :
    (rightSerreFunctor k C).map ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).map φ) ≫
        (derivedTensorIso hP₂).hom =
      (derivedTensorIso hP₁).hom ≫
        (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).map (kDualLeftMap (homDualLeftMap φ)) := by
  have := DifferentialGraded.Bimodule.isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal
    (dualBimodule k C) ((toHomotopyCategory C).obj P₁)
    (leftOrthogonal_acyclic_of_hasFiniteCellFiltration hP₁)
  have := DifferentialGraded.Bimodule.isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal
    (dualBimodule k C) ((toHomotopyCategory C).obj P₂)
    (leftOrthogonal_acyclic_of_hasFiniteCellFiltration hP₂)
  dsimp only [derivedTensorIso, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.symm_hom]
  have h1 := (DifferentialGraded.Bimodule.derivedTensorFunctorCounit (dualBimodule k C)).naturality
    ((toHomotopyCategory C).map φ)
  have h2 := (DifferentialGraded.Bimodule.tensorCompFunctor_quotient (dualBimodule k C)).inv.naturality φ
  have h3 : (toHomotopyCategory C).map
      ((DifferentialGraded.Bimodule.tensorCompFunctor (dualBimodule k C)).map φ) ≫
        (toHomotopyCategory C).map (evalDualHom P₂) =
      (toHomotopyCategory C).map (evalDualHom P₁) ≫
        (toHomotopyCategory C).map (kDualLeftMap (homDualLeftMap φ)) :=
    ((toHomotopyCategory C).map_comp _ _).symm.trans
      ((congrArg (toHomotopyCategory C).map (evalDualHom_naturality φ)).trans
        ((toHomotopyCategory C).map_comp _ _))
  have h4 : (DifferentialGraded.Bimodule.tensorFunctorToDerivedCategory (dualBimodule k C)).map
        ((toHomotopyCategory C).map φ) ≫
      (quasiIsomorphisms' C).Q.map
        (((DifferentialGraded.Bimodule.tensorCompFunctor_quotient (dualBimodule k C)).inv.app P₂) ≫
          (toHomotopyCategory C).map (evalDualHom P₂)) =
      (quasiIsomorphisms' C).Q.map
        (((DifferentialGraded.Bimodule.tensorCompFunctor_quotient (dualBimodule k C)).inv.app P₁) ≫
          (toHomotopyCategory C).map (evalDualHom P₁)) ≫
        (quasiIsomorphisms' C).Q.map ((toHomotopyCategory C).map (kDualLeftMap (homDualLeftMap φ))) := by
    change (quasiIsomorphisms' C).Q.map
        ((DifferentialGraded.Bimodule.tensorHomotopyFunctor (dualBimodule k C)).map
          ((toHomotopyCategory C).map φ)) ≫ _ = _
    rw [← (quasiIsomorphisms' C).Q.map_comp, ← (quasiIsomorphisms' C).Q.map_comp]
    congr 1
    rw [← Category.assoc]
    have h2' : (DifferentialGraded.Bimodule.tensorHomotopyFunctor (dualBimodule k C)).map
          ((toHomotopyCategory C).map φ) ≫
        (DifferentialGraded.Bimodule.tensorCompFunctor_quotient (dualBimodule k C)).inv.app P₂ =
        (DifferentialGraded.Bimodule.tensorCompFunctor_quotient (dualBimodule k C)).inv.app P₁ ≫
          (toHomotopyCategory C).map
            ((DifferentialGraded.Bimodule.tensorCompFunctor (dualBimodule k C)).map φ) := h2
    rw [h2', Category.assoc, h3]
    exact (Category.assoc _ _ _).symm
  rw [← Category.assoc]
  have h1' : (rightSerreFunctor k C).map ((quasiIsomorphisms' C).Q.map ((toHomotopyCategory C).map φ)) ≫
      (DifferentialGraded.Bimodule.derivedTensorFunctorCounit (dualBimodule k C)).app
        ((toHomotopyCategory C).obj P₂) =
      (DifferentialGraded.Bimodule.derivedTensorFunctorCounit (dualBimodule k C)).app
        ((toHomotopyCategory C).obj P₁) ≫
      (DifferentialGraded.Bimodule.tensorFunctorToDerivedCategory (dualBimodule k C)).map
        ((toHomotopyCategory C).map φ) := h1
  change ((rightSerreFunctor k C).map ((quasiIsomorphisms' C).Q.map ((toHomotopyCategory C).map φ)) ≫
      (DifferentialGraded.Bimodule.derivedTensorFunctorCounit (dualBimodule k C)).app
        ((toHomotopyCategory C).obj P₂)) ≫ _ = _
  rw [h1', Category.assoc]
  have h5 := congrArg ((DifferentialGraded.Bimodule.derivedTensorFunctorCounit (dualBimodule k C)).app
    ((toHomotopyCategory C).obj P₁) ≫ ·) h4
  exact h5.trans (Category.assoc _ _ _).symm

/-- `kDualLeft k (homDualLeft P)` is right orthogonal to acyclics whenever `HasFiniteCellFiltration P`. -/
theorem rightOrthogonal_acyclic_kDualHom_of_hasFiniteCellFiltration
    {P : DifferentialGradedModule C} (hP : HasFiniteCellFiltration P) :
    (acyclic' C).rightOrthogonal ((toHomotopyCategory C).obj (KDual.kDualLeft k (homDualLeft P))) :=
  (acyclic' C).rightOrthogonal.prop_of_iso
    ((toHomotopyCategory C).mapIso
      (Hom.isoOfBijective (evalDualHom P) (evalDualHom_bijective_of_hasFiniteCellFiltration hP)))
    (rightOrthogonal_acyclic_tensorDual_of_hasFiniteCellFiltration hP)

/-- `Q.map` as a `k`-linear equivalence from `Hom_{K(C)}(W, kDualLeft (homDualLeft P))` to `D(C)`. -/
def qMapEquivRight {P : DifferentialGradedModule C} (hP : HasFiniteCellFiltration P)
    (W : DifferentialGradedModule C) :
    ((toHomotopyCategory C).obj W ⟶
        (toHomotopyCategory C).obj (KDual.kDualLeft k (homDualLeft P))) ≃ₗ[k]
      ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj W ⟶
        (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj (KDual.kDualLeft k (homDualLeft P))) :=
  LinearEquiv.ofBijective ((quasiIsomorphisms' C).Q.mapLinearMap (R := k))
    (bijective_q_map_of_rightOrthogonal
      (rightOrthogonal_acyclic_kDualHom_of_hasFiniteCellFiltration hP)
      ((toHomotopyCategory C).obj W))

/-- `Q.map` as a `k`-linear equivalence from `Hom_{K(C)}(P, W)` to `D(C)`. -/
def qMapEquivLeft {P : DifferentialGradedModule C} (hP : HasFiniteCellFiltration P)
    (W : DifferentialGradedModule C) :
    ((toHomotopyCategory C).obj P ⟶ (toHomotopyCategory C).obj W) ≃ₗ[k]
      ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P ⟶
        (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj W) :=
  LinearEquiv.ofBijective ((quasiIsomorphisms' C).Q.mapLinearMap (R := k))
    (bijective_q_map_of_leftOrthogonal
      (leftOrthogonal_acyclic_of_hasFiniteCellFiltration hP)
      ((toHomotopyCategory C).obj W))

/-- The canonical right Serre duality equivalence for a finite-cell module `P` and any dg module `W`. -/
def finiteCellRightSerreEquivMod {P : DifferentialGradedModule C} (hP : HasFiniteCellFiltration P)
    (W : DifferentialGradedModule C) :
    ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj W ⟶
        (rightSerreFunctor k C).obj ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P)) ≃ₗ[k]
      Module.Dual k ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P ⟶
        (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj W) :=
  let e1 : ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj W ⟶
        (rightSerreFunctor k C).obj ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P)) ≃ₗ[k]
      ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj W ⟶
        (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj (KDual.kDualLeft k (homDualLeft P))) :=
    { toFun := fun f ↦ f ≫ (derivedTensorIso hP).hom
      invFun := fun f ↦ f ≫ (derivedTensorIso hP).inv
      left_inv := fun f ↦ by simp
      right_inv := fun f ↦ by simp
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  let eH : kH0 (DifferentialGraded.tensorComplex W (homDualLeft P)) ≃ₗ[k]
      ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P ⟶
        (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj W) :=
    ((kH0EquivOfBijective (evalHomComplex P W)
        (evalHomComplex_bijective_of_hasFiniteCellFiltration W hP)).trans
      (kH0HomComplexEquiv P W)).trans (qMapEquivLeft hP W)
  ((e1.trans (qMapEquivRight hP W).symm).trans (homotopyHomKDualEquiv W (homDualLeft P))).trans
    eH.symm.dualMap

theorem finiteCellRightSerreEquivMod_apply {P : DifferentialGradedModule C}
    (hP : HasFiniteCellFiltration P) (W : DifferentialGradedModule C)
    (f : (toHomotopyCategory C).obj W ⟶
      (toHomotopyCategory C).obj (KDual.kDualLeft k (homDualLeft P)))
    (z : kH0 (DifferentialGraded.tensorComplex W (homDualLeft P))) :
    finiteCellRightSerreEquivMod hP W
        ((quasiIsomorphisms' C).Q.map f ≫ (derivedTensorIso hP).inv)
        ((quasiIsomorphisms' C).Q.map (kH0HomComplexEquiv P W (kH0Map (evalHomComplex P W) z))) =
      homotopyHomKDualEquiv W (homDualLeft P) f z := by
  dsimp only [finiteCellRightSerreEquivMod, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ((quasiIsomorphisms' C).Q.map f ≫ (derivedTensorIso hP).inv) ≫ (derivedTensorIso hP).hom =
      (qMapEquivRight hP W) f := by
    simp [qMapEquivRight]
    rfl
  rw [h1, LinearEquiv.symm_apply_apply]
  have h2 : (quasiIsomorphisms' C).Q.map (kH0HomComplexEquiv P W (kH0Map (evalHomComplex P W) z)) =
      (((kH0EquivOfBijective (evalHomComplex P W)
          (evalHomComplex_bijective_of_hasFiniteCellFiltration W hP)).trans
        (kH0HomComplexEquiv P W)).trans (qMapEquivLeft hP W)) z := rfl
  rw [h2, LinearEquiv.symm_apply_apply]

/-- Naturality of `finiteCellRightSerreEquivMod` with respect to a dg morphism `u : W₁ ⟶ W₂`. -/
theorem finiteCellRightSerreEquivMod_naturality_right_dg {P : DifferentialGradedModule C}
    (hP : HasFiniteCellFiltration P) {W₁ W₂ : DifferentialGradedModule C} (u : W₁ ⟶ W₂)
    (f : (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj W₂ ⟶
      (rightSerreFunctor k C).obj ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P))
    (g : (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P ⟶
      (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj W₁) :
    finiteCellRightSerreEquivMod hP W₁
        ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).map u ≫ f) g =
      finiteCellRightSerreEquivMod hP W₂ f
        (g ≫ (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).map u) := by
  obtain ⟨f₀, hf₀⟩ := (qMapEquivRight hP W₂).surjective (f ≫ (derivedTensorIso hP).hom)
  have hf : f = (quasiIsomorphisms' C).Q.map f₀ ≫ (derivedTensorIso hP).inv := by
    have : f ≫ (derivedTensorIso hP).hom = (quasiIsomorphisms' C).Q.map f₀ := hf₀.symm
    simpa [Category.assoc] using congrArg (· ≫ (derivedTensorIso hP).inv) this
  let eH₁ := ((kH0EquivOfBijective (evalHomComplex P W₁)
      (evalHomComplex_bijective_of_hasFiniteCellFiltration W₁ hP)).trans
    (kH0HomComplexEquiv P W₁)).trans (qMapEquivLeft hP W₁)
  obtain ⟨z, rfl⟩ := eH₁.surjective g
  rw [hf]
  have hL : (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).map u ≫
      ((quasiIsomorphisms' C).Q.map f₀ ≫ (derivedTensorIso hP).inv) =
      (quasiIsomorphisms' C).Q.map ((toHomotopyCategory C).map u ≫ f₀) ≫ (derivedTensorIso hP).inv := by
    rw [← Category.assoc]; congr 1
    exact ((quasiIsomorphisms' C).Q.map_comp _ _).symm
  have hR : eH₁ z ≫ (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).map u =
      (quasiIsomorphisms' C).Q.map (kH0HomComplexEquiv P W₂
        (kH0Map (evalHomComplex P W₂) (kH0Map (tensorComplexMapLeft u (homDualLeft P)) z))) := by
    change (quasiIsomorphisms' C).Q.map (kH0HomComplexEquiv P W₁ (kH0Map (evalHomComplex P W₁) z)) ≫
        (quasiIsomorphisms' C).Q.map ((toHomotopyCategory C).map u) = _
    rw [← (quasiIsomorphisms' C).Q.map_comp, ← kH0HomComplexEquiv_naturality_right P u,
      ← LinearMap.comp_apply, ← kH0Map_comp, ← evalHomComplex_naturality_right P u, kH0Map_comp,
      LinearMap.comp_apply]
  rw [hL, hR]
  have hLHS := finiteCellRightSerreEquivMod_apply hP W₁ ((toHomotopyCategory C).map u ≫ f₀) z
  have hRHS := finiteCellRightSerreEquivMod_apply hP W₂ f₀
    (kH0Map (tensorComplexMapLeft u (homDualLeft P)) z)
  exact hLHS.trans ((homotopyHomKDualEquiv_naturality_left u (homDualLeft P) f₀ z).trans hRHS.symm)

/-- Naturality of `finiteCellRightSerreEquivMod` with respect to an ARBITRARY derived morphism
`u : Q W₁ ⟶ Q W₂`. -/
theorem finiteCellRightSerreEquivMod_naturality_right {P : DifferentialGradedModule C}
    (hP : HasFiniteCellFiltration P) {W₁ W₂ : DifferentialGradedModule C}
    (u : (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj W₁ ⟶
      (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj W₂)
    (f : (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj W₂ ⟶
      (rightSerreFunctor k C).obj ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P))
    (g : (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P ⟶
      (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj W₁) :
    finiteCellRightSerreEquivMod hP W₁ (u ≫ f) g =
      finiteCellRightSerreEquivMod hP W₂ f (g ≫ u) := by
  obtain ⟨PW, s, hs, hPW⟩ := exists_quasiIso_leftOrthogonal_acyclic C W₁
  have hsIso : IsIso ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).map s) :=
    isIso_q_map_toHomotopyCategory_map s hs
  let eS := asIso ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).map s)
  obtain ⟨vK, hvK⟩ := (bijective_q_map_of_leftOrthogonal hPW ((toHomotopyCategory C).obj W₂)).2
    (eS.hom ≫ u)
  let v : PW ⟶ W₂ := (toHomotopyCategory C).preimage vK
  have hv : (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).map v = eS.hom ≫ u := by
    change (quasiIsomorphisms' C).Q.map ((toHomotopyCategory C).map ((toHomotopyCategory C).preimage vK)) = _
    rw [(toHomotopyCategory C).map_preimage]
    exact hvK
  have hu : u = eS.inv ≫ (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).map v := by
    rw [hv, Iso.inv_hom_id_assoc]
  have h1 := finiteCellRightSerreEquivMod_naturality_right_dg hP s (u ≫ f) (g ≫ eS.inv)
  have h1' : finiteCellRightSerreEquivMod hP W₁ (u ≫ f) g =
      finiteCellRightSerreEquivMod hP PW
        ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).map v ≫ f) (g ≫ eS.inv) := by
    have hL : (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).map s ≫ (u ≫ f) =
        (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).map v ≫ f := by
      rw [← Category.assoc, hv]
      rfl
    have hR : (g ≫ eS.inv) ≫ (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).map s = g := by
      simp [eS]
    rw [hL, hR] at h1
    exact h1.symm
  rw [h1', finiteCellRightSerreEquivMod_naturality_right_dg hP v f (g ≫ eS.inv), Category.assoc, ← hu]

/-- Naturality of `finiteCellRightSerreEquivMod` in the first variable `P` for ANY derived morphism
`v : Q P₁ ⟶ Q P₂`. -/
theorem finiteCellRightSerreEquivMod_naturality_left {P₁ P₂ : DifferentialGradedModule C}
    (hP₁ : HasFiniteCellFiltration P₁) (hP₂ : HasFiniteCellFiltration P₂)
    (W : DifferentialGradedModule C)
    (v : (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P₁ ⟶
      (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P₂)
    (f : (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj W ⟶
      (rightSerreFunctor k C).obj ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P₁))
    (g : (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P₂ ⟶
      (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj W) :
    finiteCellRightSerreEquivMod hP₂ W (f ≫ (rightSerreFunctor k C).map v) g =
      finiteCellRightSerreEquivMod hP₁ W f (v ≫ g) := by
  obtain ⟨vK, hvK⟩ := (qMapEquivLeft hP₁ P₂).surjective v
  let φ : P₁ ⟶ P₂ := (toHomotopyCategory C).preimage vK
  have hφ : (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).map φ = v := by
    change (quasiIsomorphisms' C).Q.map ((toHomotopyCategory C).map ((toHomotopyCategory C).preimage vK)) = v
    rw [(toHomotopyCategory C).map_preimage]
    exact hvK
  subst hφ
  obtain ⟨f₀, hf₀⟩ := (qMapEquivRight hP₁ W).surjective (f ≫ (derivedTensorIso hP₁).hom)
  have hf : f = (quasiIsomorphisms' C).Q.map f₀ ≫ (derivedTensorIso hP₁).inv := by
    have : f ≫ (derivedTensorIso hP₁).hom = (quasiIsomorphisms' C).Q.map f₀ := hf₀.symm
    simpa [Category.assoc] using congrArg (· ≫ (derivedTensorIso hP₁).inv) this
  let eH₂ := ((kH0EquivOfBijective (evalHomComplex P₂ W)
      (evalHomComplex_bijective_of_hasFiniteCellFiltration W hP₂)).trans
    (kH0HomComplexEquiv P₂ W)).trans (qMapEquivLeft hP₂ W)
  obtain ⟨z, rfl⟩ := eH₂.surjective g
  rw [hf]
  have hL : ((quasiIsomorphisms' C).Q.map f₀ ≫ (derivedTensorIso hP₁).inv) ≫
      (rightSerreFunctor k C).map ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).map φ) =
      (quasiIsomorphisms' C).Q.map (f₀ ≫ (toHomotopyCategory C).map (kDualLeftMap (homDualLeftMap φ))) ≫
        (derivedTensorIso hP₂).inv := by
    have hn := derivedTensorIso_naturality hP₁ hP₂ φ
    have hn' : (derivedTensorIso hP₁).inv ≫
        (rightSerreFunctor k C).map ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).map φ) =
        (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).map (kDualLeftMap (homDualLeftMap φ)) ≫
          (derivedTensorIso hP₂).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [Category.assoc, hn', ← Category.assoc, (quasiIsomorphisms' C).Q.map_comp]
    rfl
  have hR : (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).map φ ≫ eH₂ z =
      (quasiIsomorphisms' C).Q.map (kH0HomComplexEquiv P₁ W
        (kH0Map (evalHomComplex P₁ W) (kH0Map (tensorComplexMapRight W (homDualLeftMap φ)) z))) := by
    change (quasiIsomorphisms' C).Q.map ((toHomotopyCategory C).map φ) ≫
        (quasiIsomorphisms' C).Q.map (kH0HomComplexEquiv P₂ W (kH0Map (evalHomComplex P₂ W) z)) = _
    rw [← (quasiIsomorphisms' C).Q.map_comp, ← kH0HomComplexEquiv_naturality_left φ W,
      ← LinearMap.comp_apply, ← kH0Map_comp, ← evalHomComplex_naturality_left φ W, kH0Map_comp,
      LinearMap.comp_apply]
  rw [hL, hR]
  have hLHS := finiteCellRightSerreEquivMod_apply hP₂ W
    (f₀ ≫ (toHomotopyCategory C).map (kDualLeftMap (homDualLeftMap φ))) z
  have hRHS := finiteCellRightSerreEquivMod_apply hP₁ W f₀
    (kH0Map (tensorComplexMapRight W (homDualLeftMap φ)) z)
  exact hLHS.trans ((homotopyHomKDualEquiv_naturality_right W (homDualLeftMap φ) f₀ z).trans hRHS.symm)

/-- The canonical right Serre duality equivalence for a finite-cell module `P` and ANY object
`W : derivedCategory' C`. -/
def finiteCellRightSerreEquiv {P : DifferentialGradedModule C} (hP : HasFiniteCellFiltration P)
    (W : derivedCategory' C) :
    (W ⟶ (rightSerreFunctor k C).obj ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P)) ≃ₗ[k]
      Module.Dual k ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P ⟶ W) :=
  let eW : (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj
      (((quasiIsomorphisms' C).Q.objPreimage W).as) ≅ W :=
    (quasiIsomorphisms' C).Q.objObjPreimageIso W
  let eLeft : (W ⟶ (rightSerreFunctor k C).obj
        ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P)) ≃ₗ[k]
      ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj
          (((quasiIsomorphisms' C).Q.objPreimage W).as) ⟶
        (rightSerreFunctor k C).obj
          ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P)) :=
    { toFun := fun f ↦ eW.hom ≫ f
      invFun := fun f ↦ eW.inv ≫ f
      left_inv := fun f ↦ by simp
      right_inv := fun f ↦ by simp
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  let eRight : ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P ⟶
        (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj
          (((quasiIsomorphisms' C).Q.objPreimage W).as)) ≃ₗ[k]
      ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P ⟶ W) :=
    { toFun := fun g ↦ g ≫ eW.hom
      invFun := fun g ↦ g ≫ eW.inv
      left_inv := fun g ↦ by simp
      right_inv := fun g ↦ by simp
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  (eLeft.trans (finiteCellRightSerreEquivMod hP (((quasiIsomorphisms' C).Q.objPreimage W).as))).trans
    eRight.symm.dualMap

theorem finiteCellRightSerreEquiv_naturality_right {P : DifferentialGradedModule C}
    (hP : HasFiniteCellFiltration P) {W₁ W₂ : derivedCategory' C} (u : W₁ ⟶ W₂)
    (f : W₂ ⟶ (rightSerreFunctor k C).obj ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P))
    (g : (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P ⟶ W₁) :
    finiteCellRightSerreEquiv hP W₁ (u ≫ f) g = finiteCellRightSerreEquiv hP W₂ f (g ≫ u) := by
  let eW₁ : (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj
      (((quasiIsomorphisms' C).Q.objPreimage W₁).as) ≅ W₁ :=
    (quasiIsomorphisms' C).Q.objObjPreimageIso W₁
  let eW₂ : (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj
      (((quasiIsomorphisms' C).Q.objPreimage W₂).as) ≅ W₂ :=
    (quasiIsomorphisms' C).Q.objObjPreimageIso W₂
  change finiteCellRightSerreEquivMod hP _ (eW₁.hom ≫ (u ≫ f)) (g ≫ eW₁.inv) =
    finiteCellRightSerreEquivMod hP _ (eW₂.hom ≫ f) ((g ≫ u) ≫ eW₂.inv)
  have h1 : eW₁.hom ≫ (u ≫ f) = (eW₁.hom ≫ u ≫ eW₂.inv) ≫ (eW₂.hom ≫ f) := by simp
  rw [h1, finiteCellRightSerreEquivMod_naturality_right hP (eW₁.hom ≫ u ≫ eW₂.inv)]
  simp [Category.assoc]

theorem finiteCellRightSerreEquiv_naturality_left {P₁ P₂ : DifferentialGradedModule C}
    (hP₁ : HasFiniteCellFiltration P₁) (hP₂ : HasFiniteCellFiltration P₂)
    (W : derivedCategory' C)
    (v : (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P₁ ⟶
      (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P₂)
    (f : W ⟶ (rightSerreFunctor k C).obj ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P₁))
    (g : (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P₂ ⟶ W) :
    finiteCellRightSerreEquiv hP₂ W (f ≫ (rightSerreFunctor k C).map v) g =
      finiteCellRightSerreEquiv hP₁ W f (v ≫ g) := by
  let eW : (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj
      (((quasiIsomorphisms' C).Q.objPreimage W).as) ≅ W :=
    (quasiIsomorphisms' C).Q.objObjPreimageIso W
  change finiteCellRightSerreEquivMod hP₂ _ (eW.hom ≫ (f ≫ (rightSerreFunctor k C).map v))
      (g ≫ eW.inv) =
    finiteCellRightSerreEquivMod hP₁ _ (eW.hom ≫ f) ((v ≫ g) ≫ eW.inv)
  rw [← Category.assoc eW.hom f,
    finiteCellRightSerreEquivMod_naturality_left hP₁ hP₂ _ v (eW.hom ≫ f) (g ≫ eW.inv),
    Category.assoc]

end DualPairing

/-- Helper: build the right Serre pairing on `X` from a chosen finite-cell retract `(P, i, r)`. -/
def rightSerrePairing_of_retract (k : Type u) [Field k]
    (C : DifferentialGradedAlgebra.{u, u} k)
    {X : derivedCategory' C} {P : DifferentialGradedModule C} (hP : HasFiniteCellFiltration P)
    (i : X ⟶ (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P)
    (r : (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj P ⟶ X)
    (hir : i ≫ r = 𝟙 X) :
    RightSerrePairing k X ((rightSerreFunctor k C).obj X) where
  equiv W _ :=
    let toLin : (W ⟶ (rightSerreFunctor k C).obj X) →ₗ[k] Module.Dual k (X ⟶ W) :=
      { toFun := fun f ↦
          { toFun := fun g ↦
              DualPairing.finiteCellRightSerreEquiv hP W
                (f ≫ (rightSerreFunctor k C).map i) (r ≫ g)
            map_add' := fun g₁ g₂ ↦ by rw [Preadditive.comp_add, map_add]
            map_smul' := fun c g ↦ by rw [Linear.comp_smul, map_smul]; rfl }
        map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ by
          simp only [Preadditive.add_comp, map_add, LinearMap.add_apply, LinearMap.coe_mk,
            AddHom.coe_mk]
        map_smul' := fun c f ↦ LinearMap.ext fun g ↦ by
          simp only [Linear.smul_comp, map_smul, LinearMap.smul_apply, LinearMap.coe_mk,
            AddHom.coe_mk, RingHom.id_apply] }
    let invLin : Module.Dual k (X ⟶ W) →ₗ[k] (W ⟶ (rightSerreFunctor k C).obj X) :=
      { toFun := fun α ↦
          (DualPairing.finiteCellRightSerreEquiv hP W).symm
            { toFun := fun h ↦ α (i ≫ h)
              map_add' := fun h₁ h₂ ↦ by rw [Preadditive.comp_add, map_add]
              map_smul' := fun c h ↦ by rw [Linear.comp_smul, map_smul]; rfl } ≫
            (rightSerreFunctor k C).map r
        map_add' := fun α₁ α₂ ↦ by
          rw [← Preadditive.add_comp, ← map_add]
          rfl
        map_smul' := fun c α ↦ by
          rw [← Linear.smul_comp, ← map_smul]
          rfl }
    LinearEquiv.ofLinearMap toLin invLin
      (LinearMap.ext fun α ↦ LinearMap.ext fun g ↦ by
        let u := (DualPairing.finiteCellRightSerreEquiv hP W).symm
          { toFun := fun h ↦ α (i ≫ h)
            map_add' := fun h₁ h₂ ↦ by rw [Preadditive.comp_add, map_add]
            map_smul' := fun c h ↦ by rw [Linear.comp_smul, map_smul]; rfl }
        change DualPairing.finiteCellRightSerreEquiv hP W
            ((u ≫ (rightSerreFunctor k C).map r) ≫ (rightSerreFunctor k C).map i) (r ≫ g) = α g
        rw [Category.assoc, ← (rightSerreFunctor k C).map_comp,
          DualPairing.finiteCellRightSerreEquiv_naturality_left hP hP W (r ≫ i) u (r ≫ g)]
        dsimp only [u]
        rw [LinearEquiv.apply_symm_apply]
        change α (i ≫ (r ≫ i) ≫ r ≫ g) = α g
        rw [← Category.assoc, ← Category.assoc i r, hir, Category.id_comp, ← Category.assoc,
          hir, Category.id_comp])
      (LinearMap.ext fun f ↦ by
        change (DualPairing.finiteCellRightSerreEquiv hP W).symm
            { toFun := fun h ↦ DualPairing.finiteCellRightSerreEquiv hP W
                (f ≫ (rightSerreFunctor k C).map i) (r ≫ (i ≫ h))
              map_add' := fun h₁ h₂ ↦ by
                rw [Preadditive.comp_add, Preadditive.comp_add, map_add]
              map_smul' := fun c h ↦ by
                rw [Linear.comp_smul, Linear.comp_smul, map_smul]; rfl } ≫
          (rightSerreFunctor k C).map r = f
        have heq : (DualPairing.finiteCellRightSerreEquiv hP W).symm
            { toFun := fun h ↦ DualPairing.finiteCellRightSerreEquiv hP W
                (f ≫ (rightSerreFunctor k C).map i) (r ≫ (i ≫ h))
              map_add' := fun h₁ h₂ ↦ by
                rw [Preadditive.comp_add, Preadditive.comp_add, map_add]
              map_smul' := fun c h ↦ by
                rw [Linear.comp_smul, Linear.comp_smul, map_smul]; rfl } =
            f ≫ (rightSerreFunctor k C).map i := by
          apply (DualPairing.finiteCellRightSerreEquiv hP W).injective
          rw [LinearEquiv.apply_symm_apply]
          apply LinearMap.ext
          intro h
          change DualPairing.finiteCellRightSerreEquiv hP W
              (f ≫ (rightSerreFunctor k C).map i) (r ≫ (i ≫ h)) =
            DualPairing.finiteCellRightSerreEquiv hP W (f ≫ (rightSerreFunctor k C).map i) h
          rw [← Category.assoc r i h,
            ← DualPairing.finiteCellRightSerreEquiv_naturality_left hP hP W (r ≫ i),
            Category.assoc, ← (rightSerreFunctor k C).map_comp, ← Category.assoc i r i,
            hir, Category.id_comp]
        rw [heq, Category.assoc, ← (rightSerreFunctor k C).map_comp, hir,
          CategoryTheory.Functor.map_id, Category.comp_id])
  naturality {W₁ W₂} _ _ u f g := by
    change DualPairing.finiteCellRightSerreEquiv hP W₁
        ((u ≫ f) ≫ (rightSerreFunctor k C).map i) (r ≫ g) =
      DualPairing.finiteCellRightSerreEquiv hP W₂
        (f ≫ (rightSerreFunctor k C).map i) (r ≫ (g ≫ u))
    rw [Category.assoc, ← Category.assoc r g u]
    exact DualPairing.finiteCellRightSerreEquiv_naturality_right hP u
      (f ≫ (rightSerreFunctor k C).map i) (r ≫ g)

/-- **Canonical right Serre pairing for every compact object `X ∈ per C`**:
`(W ⟶ X ⊗_C^L DC) ≃ₗ[k] Dual_k (X ⟶ W)`, naturally in `W` (and `X`). -/
def rightSerrePairing_dualBimodule (k : Type u) [Field k]
    (C : DifferentialGradedAlgebra.{u, u} k)
    (X : derivedCategory' C) (hX : IsCompactObject.{u} X) :
    RightSerrePairing k X ((rightSerreFunctor k C).obj X) :=
  let hEx := (isCompactObject_iff_exists_retract_hasFiniteCellFiltration C X).mp hX
  rightSerrePairing_of_retract k C hEx.choose_spec.1 hEx.choose_spec.2.choose
    hEx.choose_spec.2.choose_spec.choose hEx.choose_spec.2.choose_spec.choose_spec

/-- Naturality of `rightSerrePairing_dualBimodule` in the first variable `X`. -/
theorem rightSerrePairing_dualBimodule_naturality_left (k : Type u) [Field k]
    (C : DifferentialGradedAlgebra.{u, u} k)
    {X₁ X₂ W : derivedCategory' C} (hX₁ : IsCompactObject.{u} X₁)
    (hX₂ : IsCompactObject.{u} X₂) (hW : IsCompactObject.{u} W)
    (v : X₁ ⟶ X₂) (f : W ⟶ (rightSerreFunctor k C).obj X₁) (g : X₂ ⟶ W) :
    (rightSerrePairing_dualBimodule k C X₂ hX₂).equiv W hW
        (f ≫ (rightSerreFunctor k C).map v) g =
      (rightSerrePairing_dualBimodule k C X₁ hX₁).equiv W hW f (v ≫ g) := by
  let hEx₁ := (isCompactObject_iff_exists_retract_hasFiniteCellFiltration C X₁).mp hX₁
  let hP₁ := hEx₁.choose_spec.1
  let i₁ := hEx₁.choose_spec.2.choose
  let r₁ := hEx₁.choose_spec.2.choose_spec.choose
  let hir₁ : i₁ ≫ r₁ = 𝟙 X₁ := hEx₁.choose_spec.2.choose_spec.choose_spec
  let hEx₂ := (isCompactObject_iff_exists_retract_hasFiniteCellFiltration C X₂).mp hX₂
  let hP₂ := hEx₂.choose_spec.1
  let i₂ := hEx₂.choose_spec.2.choose
  let r₂ := hEx₂.choose_spec.2.choose_spec.choose
  let hir₂ : i₂ ≫ r₂ = 𝟙 X₂ := hEx₂.choose_spec.2.choose_spec.choose_spec
  change DualPairing.finiteCellRightSerreEquiv hP₂ W
      ((f ≫ (rightSerreFunctor k C).map v) ≫ (rightSerreFunctor k C).map i₂) (r₂ ≫ g) =
    DualPairing.finiteCellRightSerreEquiv hP₁ W
      (f ≫ (rightSerreFunctor k C).map i₁) (r₁ ≫ (v ≫ g))
  have h1 : (f ≫ (rightSerreFunctor k C).map v) ≫ (rightSerreFunctor k C).map i₂ =
      (f ≫ (rightSerreFunctor k C).map i₁) ≫ (rightSerreFunctor k C).map (r₁ ≫ v ≫ i₂) := by
    rw [Category.assoc, Category.assoc, ← (rightSerreFunctor k C).map_comp,
      ← (rightSerreFunctor k C).map_comp, ← Category.assoc i₁ r₁, hir₁, Category.id_comp]
  rw [h1, DualPairing.finiteCellRightSerreEquiv_naturality_left hP₁ hP₂ W (r₁ ≫ v ≫ i₂)]
  have h2 : (r₁ ≫ v ≫ i₂) ≫ r₂ ≫ g = r₁ ≫ v ≫ g := by
    simp only [Category.assoc]
    rw [← Category.assoc i₂ r₂, hir₂, Category.id_comp]
  rw [h2]

/-! ### Thick essential-image criterion for `HasCompactSerreEquiv` -/

/-- If `DC` is compact as a right `C`-module, then `rightSerreFunctor k C` preserves compact
objects. -/
theorem isCompactObject_rightSerreFunctor_obj (k : Type u) [Field k]
    (C : DifferentialGradedAlgebra.{u, u} k)
    (hDC : IsCompactObject.{u} ((quasiIsomorphisms' C).Q.obj
      ((toHomotopyCategory C).obj (dualBimodule k C).rightModule)))
    {X : derivedCategory' C} (hX : IsCompactObject.{u} X) :
    IsCompactObject.{u} ((rightSerreFunctor k C).obj X) := by
  exact isCompactObject_map_of_regular (rightSerreFunctor k C)
    (isCompactObject_of_iso (DifferentialGraded.Bimodule.derivedTensorRegularIso (dualBimodule k C)) hDC) hX

/-- Under `CompactHomFinite` and compactness of `DC`, `rightSerreFunctor k C` is fully faithful on
compact objects. -/
theorem rightSerreFunctor_map_bijective_of_isCompactObject (k : Type u) [Field k]
    (C : DifferentialGradedAlgebra.{u, u} k)
    (hfin : CompactHomFinite k C)
    (hDC : IsCompactObject.{u} ((quasiIsomorphisms' C).Q.obj
      ((toHomotopyCategory C).obj (dualBimodule k C).rightModule)))
    {X Y : derivedCategory' C} (hX : IsCompactObject.{u} X) (hY : IsCompactObject.{u} Y) :
    Function.Bijective ((rightSerreFunctor k C).map :
      (X ⟶ Y) → ((rightSerreFunctor k C).obj X ⟶ (rightSerreFunctor k C).obj Y)) := by
  have hSX : IsCompactObject.{u} ((rightSerreFunctor k C).obj X) :=
    isCompactObject_rightSerreFunctor_obj k C hDC hX
  have : FiniteDimensional k (X ⟶ Y) := hfin X Y hX hY
  let pX := rightSerrePairing_dualBimodule k C X hX
  let pY := rightSerrePairing_dualBimodule k C Y hY
  let e : (X ⟶ Y) ≃ₗ[k] ((rightSerreFunctor k C).obj X ⟶ (rightSerreFunctor k C).obj Y) :=
    ((Module.evalEquiv k (X ⟶ Y)).trans (pX.equiv Y hY).dualMap).trans
      (pY.equiv ((rightSerreFunctor k C).obj X) hSX).symm
  have he : ∀ v : X ⟶ Y, (rightSerreFunctor k C).map v = e v := by
    intro v
    apply (pY.equiv ((rightSerreFunctor k C).obj X) hSX).injective
    dsimp only [e, LinearEquiv.trans_apply]
    rw [LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro g
    change pY.equiv ((rightSerreFunctor k C).obj X) hSX ((rightSerreFunctor k C).map v) g =
      pX.equiv Y hY g v
    rw [← Category.id_comp ((rightSerreFunctor k C).map v),
      rightSerrePairing_dualBimodule_naturality_left k C hX hY hSX v
        (𝟙 ((rightSerreFunctor k C).obj X)) g,
      ← pX.naturality hY hSX g (𝟙 ((rightSerreFunctor k C).obj X)) v, Category.comp_id]
  have he' : ((rightSerreFunctor k C).map :
      (X ⟶ Y) → ((rightSerreFunctor k C).obj X ⟶ (rightSerreFunctor k C).obj Y)) = e :=
    funext he
  rw [he']
  exact e.bijective

/-- The Serre image of a thick subcategory of compact objects is thick.
Fullness gives closure under triangles. For retracts, lift the idempotent
by full faithfulness and split it among the compact objects. -/
theorem serre_image_of_generators {k : Type u} [Field k]
    {T : DifferentialGradedAlgebra.{u, u} k} (hfin : CompactHomFinite k T)
    (hDT : IsCompactObject.{u} ((toDerivedCategory' T).obj (dualBimodule k T).rightModule))
    (𝒰 : ObjectProperty (derivedCategory' T))
    [𝒰.IsTriangulated] [𝒰.IsStableUnderRetracts]
    (h𝒰_comp : 𝒰 ≤ IsCompactObject.{u})
    (G : ObjectProperty (derivedCategory' T))
    (hG : ∀ X, G X → ∃ Y, 𝒰 Y ∧ Nonempty ((rightSerreFunctor k T).obj Y ≅ X)) :
    ∀ X, G.triangEnvelope X → ∃ Y, 𝒰 Y ∧ Nonempty ((rightSerreFunctor k T).obj Y ≅ X) := by
  let K : ObjectProperty (derivedCategory' T) := IsCompactObject.{u}
  let S := rightSerreFunctor k T
  let F := 𝒰.ι ⋙ S
  have : F.Full := by
    constructor
    intro X Y f
    obtain ⟨g, hg⟩ := (rightSerreFunctor_map_bijective_of_isCompactObject k T hfin hDT
      (h𝒰_comp _ X.property) (h𝒰_comp _ Y.property)).2 f
    exact ⟨ObjectProperty.homMk g, hg⟩
  have ⟨_, _, _, hIdemK⟩ :=
    isClosedUnderIsomorphisms_isTriangulated_isSaturated_and_isIdempotentComplete_isCompactObject.{u}
      (D := derivedCategory' T)
  have : F.essImage.IsStableUnderRetracts := by
    refine ⟨fun {X X'} e ⟨⟨Y', hY'𝒰⟩, ⟨e'⟩⟩ ↦ ?_⟩
    change S.obj Y' ≅ X' at e'
    have hY' : K Y' := h𝒰_comp Y' hY'𝒰
    let p : S.obj Y' ⟶ S.obj Y' := e'.hom ≫ e.r ≫ e.i ≫ e'.inv
    have hp : p ≫ p = p := by
      dsimp only [p]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc e.i e.r, e.retract, Category.id_comp]
    obtain ⟨q, hq⟩ := (rightSerreFunctor_map_bijective_of_isCompactObject k T hfin hDT hY' hY').2 p
    have hq_idem : q ≫ q = q :=
      (rightSerreFunctor_map_bijective_of_isCompactObject k T hfin hDT hY' hY').1 (by
        rw [Functor.map_comp S, hq, hp])
    let qSub : (⟨Y', hY'⟩ : ObjectProperty.FullSubcategory K) ⟶ ⟨Y', hY'⟩ := ObjectProperty.homMk q
    have hqSub : qSub ≫ qSub = qSub := by
      ext
      exact hq_idem
    obtain ⟨Ysub, iqSub, rqSub, hiqrqSub, hrqiqSub⟩ :=
      @IsIdempotentComplete.idempotents_split _ _ hIdemK ⟨Y', hY'⟩ qSub hqSub
    let Y : derivedCategory' T := Ysub.obj
    let iq : Y ⟶ Y' := iqSub.hom
    let rq : Y' ⟶ Y := rqSub.hom
    have hiqrq : iq ≫ rq = 𝟙 Y := congrArg (fun u ↦ u.hom) hiqrqSub
    have hrqiq : rq ≫ iq = q := congrArg (fun u ↦ u.hom) hrqiqSub
    have hY𝒰 : 𝒰 Y := 𝒰.prop_of_retract ⟨iq, rq, hiqrq⟩ hY'𝒰
    refine ⟨⟨Y, hY𝒰⟩, ⟨{
      hom := S.map iq ≫ e'.hom ≫ e.r
      inv := e.i ≫ e'.inv ≫ S.map rq
      hom_inv_id := by
        have h1 : (S.map iq ≫ e'.hom ≫ e.r) ≫ (e.i ≫ e'.inv ≫ S.map rq) =
            S.map iq ≫ p ≫ S.map rq := by simp [p, Category.assoc]
        rw [h1, ← hq, ← Functor.map_comp S, ← Functor.map_comp S, ← hrqiq]
        have h2 : iq ≫ (rq ≫ iq) ≫ rq = 𝟙 Y := by
          rw [← Category.assoc, ← Category.assoc iq rq iq, hiqrq, Category.id_comp, hiqrq]
        rw [h2, CategoryTheory.Functor.map_id]
        rfl
      inv_hom_id := by
        have h1 : (e.i ≫ e'.inv ≫ S.map rq) ≫ (S.map iq ≫ e'.hom ≫ e.r) =
            e.i ≫ e'.inv ≫ p ≫ e'.hom ≫ e.r := by
          simp only [Category.assoc]
          rw [← Category.assoc (S.map rq) (S.map iq), ← Functor.map_comp S, hrqiq, hq]
        rw [h1]
        dsimp only [p]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc e.i e.r, e.retract, Category.id_comp] }⟩⟩
  have hle : G.triangEnvelope ≤ F.essImage := by
    rw [ObjectProperty.triangEnvelope_le_iff]
    intro X hX
    obtain ⟨Y, hY, e⟩ := hG X hX
    exact ⟨⟨Y, hY⟩, e⟩
  intro X hX
  obtain ⟨Y, e⟩ := hle X hX
  exact ⟨Y.obj, Y.property, e⟩

/-- If `CompactHomFinite k C`, `DC` is compact as a right `C`-module, and every generator in `G`
(whose `triangEnvelope` covers `IsCompactObject`) lies in the essential image of
`rightSerreFunctor k C` on compact objects, then `HasCompactSerreEquiv k C`. -/
theorem hasCompactSerreEquiv_of_essSurj_generators (k : Type u) [Field k]
    (C : DifferentialGradedAlgebra.{u, u} k)
    (hfin : CompactHomFinite k C)
    (hDC : IsCompactObject.{u} ((quasiIsomorphisms' C).Q.obj
      ((toHomotopyCategory C).obj (dualBimodule k C).rightModule)))
    (G : ObjectProperty (derivedCategory' C))
    (hG_gen : IsCompactObject.{u} ≤ G.triangEnvelope)
    (hG_im : ∀ X, G X → ∃ Y, IsCompactObject.{u} Y ∧
      Nonempty ((rightSerreFunctor k C).obj Y ≅ X)) :
    HasCompactSerreEquiv k C := by
  let K : ObjectProperty (derivedCategory' C) := IsCompactObject.{u}
  let S := rightSerreFunctor k C
  have ⟨_, htri, _, _⟩ :=
    isClosedUnderIsomorphisms_isTriangulated_isSaturated_and_isIdempotentComplete_isCompactObject.{u}
      (D := derivedCategory' C)
  have : K.IsTriangulated := htri
  have : K.IsStableUnderRetracts := ⟨fun r hY ↦ isCompactObject_of_retract hY r.i r.r r.retract⟩
  constructor
  · intro X hX
    obtain ⟨Y, hY, ⟨e⟩⟩ := serre_image_of_generators hfin hDC K le_rfl G hG_im X (hG_gen X hX)
    exact ⟨Y, hY, ⟨LeftSerrePairing.ofIso k
      (RightSerrePairing.toLeftSerrePairing k hfin hY (rightSerrePairing_dualBimodule k C Y hY))
      e (Iso.refl Y)⟩⟩
  · intro X hX
    exact ⟨S.obj X, isCompactObject_rightSerreFunctor_obj k C hDC hX,
      ⟨rightSerrePairing_dualBimodule k C X hX⟩⟩

/-! ### Base case `DifferentialGradedAlgebra.degreeZero k k` -/

/-- `D(degreeZero k k)` satisfies `CompactHomProper`. -/
theorem compactHomProper_degreeZero_field (k : Type u) [Field k] :
    CompactHomProper k (DifferentialGradedAlgebra.degreeZero k k) := by
  let A := DifferentialGradedAlgebra.degreeZero k k
  have hA : ∀ i : ℤ, i ≠ 0 → A.grading i = ⊥ :=
    fun _ hi ↦ DifferentialGradedAlgebra.degreeZeroGrading_eq_bot k k hi
  let G : ObjectProperty (derivedCategory' A) :=
    ObjectProperty.ofObj (fun _ : Unit ↦
      (toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).obj (regularModule A))
  refine compactHomProper_of_generators k A G (isCompactObject_le_thickObj_regular k A) ?_ ?_
  · rintro _ _ ⟨⟨⟩⟩ ⟨⟨⟩⟩ n
    by_cases hn : n = 0
    · subst hn
      let eShift : ((toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).obj (regularModule A) ⟶
          ((toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).obj (regularModule A))⟦(0 : ℤ)⟧) ≃ₗ[k]
          ((toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).obj (regularModule A) ⟶
          (toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).obj (regularModule A)) :=
        { toFun := fun f ↦ f ≫ (shiftFunctorZero (derivedCategory' A) ℤ).hom.app _
          invFun := fun f ↦ f ≫ (shiftFunctorZero (derivedCategory' A) ℤ).inv.app _
          left_inv := fun f ↦ by simp
          right_inv := fun f ↦ by simp
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      let eEndHom : End ((toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).obj (regularModule A)) ≃ₗ[k]
          ((toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).obj (regularModule A) ⟶
            (toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).obj (regularModule A)) :=
        { toFun := End.asHom
          invFun := End.of
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let eEnd : k ≃ₗ[k] ((toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).obj (regularModule A) ⟶
          (toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).obj (regularModule A)) :=
        (regularEndAlgEquiv A hA).toLinearEquiv.trans eEndHom
      exact (eEnd.trans eShift.symm).finiteDimensional
    · have hsubC : Subsingleton (A.Cohomology n) :=
        DifferentialGradedAlgebra.subsingleton_cohomology A hA hn
      have hsubH : Subsingleton
          ((toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).obj (regularModule A) ⟶
            ((toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).obj (regularModule A))⟦n⟧) :=
        (cohomologyEquivDerivedShiftHom A n).symm.subsingleton
      infer_instance
  · rintro _ _ ⟨⟨⟩⟩ ⟨⟨⟩⟩
    refine ⟨0, fun n hn ↦ ?_⟩
    have hn0 : n ≠ 0 := by
      intro h
      subst h
      simp at hn
    have hsubC : Subsingleton (A.Cohomology n) :=
      DifferentialGradedAlgebra.subsingleton_cohomology A hA hn0
    exact (cohomologyEquivDerivedShiftHom A n).symm.subsingleton

/-- For `A = degreeZero k k`, the right module `(dualBimodule k A).rightModule` is isomorphic to
`regularModule A`. -/
def dualBimodule_degreeZero_field_iso (k : Type u) [Field k] :
    regularModule (DifferentialGradedAlgebra.degreeZero k k) ≅
      (dualBimodule k (DifferentialGradedAlgebra.degreeZero k k)).rightModule := by
  let A := DifferentialGradedAlgebra.degreeZero k k
  have hA : ∀ i : ℤ, i ≠ 0 → A.grading i = ⊥ :=
    fun _ hi ↦ DifferentialGradedAlgebra.degreeZeroGrading_eq_bot k k hi
  let mkDual (c : k) : Module.Dual k (DifferentialGraded.LeftModule.regular A).M :=
    { toFun := fun x ↦ c * x
      map_add' := fun x y ↦ mul_add c x y
      map_smul' := fun r x ↦ by
        change c * (r * x) = r * (c * x)
        ring }
  have hmem0 : ∀ c : k, mkDual c ∈ KDual.dualPiece (DifferentialGraded.LeftModule.regular A) 0 := by
    intro c m hm x hx
    have hx0 : x = 0 := by
      have : x ∈ A.grading m := hx
      rw [hA m (by omega)] at this
      exact this
    change c * x = 0
    rw [hx0, mul_zero]
  let φ : regularModule A ⟶ (dualBimodule k A).rightModule :=
    { toFun :=
        { toFun := fun c ↦ ⟨mkDual c, Submodule.mem_iSup_of_mem 0 (hmem0 c)⟩
          map_add' := fun c₁ c₂ ↦ KDual.dualFun_injective (LinearMap.ext fun x ↦ add_mul c₁ c₂ x)
          map_smul' := fun r c ↦ KDual.dualFun_injective (LinearMap.ext fun x ↦ by
            change (r * c) * x = r * (c * x)
            ring) }
      map_smul := fun c b ↦ KDual.dualFun_injective (LinearMap.ext fun x ↦ by
        change (c * b) * x = c * (b * x)
        exact mul_assoc c b x)
      map_grading := fun n c hc ↦ by
        by_cases hn : n = 0
        · subst hn
          exact KDual.mem_kDualLeft_grading.mpr (hmem0 c)
        · have hc0 : c = 0 := by
            have : c ∈ A.grading n := hc
            rw [hA n hn] at this
            exact this
          subst hc0
          have hz : (⟨mkDual 0, Submodule.mem_iSup_of_mem 0 (hmem0 0)⟩ :
              (dualBimodule k A).rightModule.M) = 0 :=
            KDual.dualFun_injective (LinearMap.ext fun _ ↦ zero_mul _)
          change (⟨mkDual 0, Submodule.mem_iSup_of_mem 0 (hmem0 0)⟩ :
              (dualBimodule k A).rightModule.M) ∈ (dualBimodule k A).rightModule.grading n
          rw [hz]
          exact Submodule.zero_mem _
      map_d := LinearMap.ext fun c ↦ KDual.dualFun_injective (LinearMap.ext fun x ↦ by
        let z : (KDual.kDualLeft k (DifferentialGraded.LeftModule.regular A)).M :=
          ⟨mkDual c, Submodule.mem_iSup_of_mem 0 (hmem0 c)⟩
        change (0 : k) * x =
          KDual.dualFun ((KDual.kDualLeft k (DifferentialGraded.LeftModule.regular A)).d z) x
        rw [zero_mul, KDual.dualFun_d, KDual.dualD0_apply]
        have hd0 : DifferentialGraded.LeftModule.signedDifferential
            (DifferentialGraded.LeftModule.regular A) x = 0 := by
          induction x using DirectSum.Decomposition.inductionOn A.grading with
          | zero => simp
          | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
          | @homogeneous i x =>
            rw [DifferentialGraded.LeftModule.signedDifferential_apply_mem
              (DifferentialGraded.LeftModule.regular A) x.property]
            change (i.negOnePow : ℤ) • (0 : k) = 0
            simp
        rw [hd0, map_zero]) }
  refine Hom.isoOfBijective φ (Function.bijective_iff_has_inverse.mpr ⟨fun lam ↦
    KDual.dualFun lam (1 : k), fun c ↦ ?_, fun lam ↦ ?_⟩)
  · change c * (1 : k) = c
    exact mul_one c
  · apply KDual.dualFun_injective
    apply LinearMap.ext
    intro x
    change KDual.dualFun lam (1 : k) * x = KDual.dualFun lam x
    have hx : x = x • (1 : k) := by simp
    conv_rhs => rw [hx, map_smul]
    change KDual.dualFun lam (1 : k) * x = x * KDual.dualFun lam (1 : k)
    exact mul_comm _ _

/-- `D(degreeZero k k)` has a compact Serre equivalence. -/
theorem hasCompactSerreEquiv_degreeZero_field (k : Type u) [Field k] :
    HasCompactSerreEquiv k (DifferentialGradedAlgebra.degreeZero k k) := by
  let A := DifferentialGradedAlgebra.degreeZero k k
  let K : ObjectProperty (derivedCategory' A) := IsCompactObject.{u}
  let QReg := (toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).obj (regularModule A)
  have hQReg : IsCompactObject.{u} QReg := isCompactObject_q_regularModule A
  let eDC : QReg ≅ (toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).obj
      (dualBimodule k A).rightModule :=
    (toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).mapIso (dualBimodule_degreeZero_field_iso k)
  have ⟨hcliso, _, _, _⟩ :=
    isClosedUnderIsomorphisms_isTriangulated_isSaturated_and_isIdempotentComplete_isCompactObject.{u}
      (D := derivedCategory' A)
  have : K.IsClosedUnderIsomorphisms := hcliso
  have hDC : IsCompactObject.{u} ((quasiIsomorphisms' A).Q.obj
      ((toHomotopyCategory A).obj (dualBimodule k A).rightModule)) :=
    K.prop_of_iso eDC hQReg
  let G : ObjectProperty (derivedCategory' A) := ObjectProperty.ofObj (fun _ : Unit ↦ QReg)
  refine hasCompactSerreEquiv_of_essSurj_generators k A
    (compactHomProper_degreeZero_field k).1 hDC G (isCompactObject_le_thickObj_regular k A) ?_
  rintro _ ⟨⟨⟩⟩
  exact ⟨QReg, hQReg, ⟨DifferentialGraded.Bimodule.derivedTensorRegularIso (dualBimodule k A) ≪≫
    eDC.symm⟩⟩

end GorensteinSymmetry.Part5
