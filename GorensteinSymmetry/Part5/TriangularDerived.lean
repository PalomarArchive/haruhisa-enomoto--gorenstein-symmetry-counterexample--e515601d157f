module

public import GorensteinSymmetry.Part5.TriangularDGA
public import GorensteinSymmetry.Part5.SerrePairing
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedHomFunctor
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorHomAdjunction
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorTriangulated
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorLinear
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionTriangulated
public import StacksFrontier.Algebra.DifferentialGraded.Module.CanonicalDeltaFunctorStacksSign
public import StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleCompact
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryDevissage
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorFullyFaithful
public import StacksFrontier.CategoryTheory.Triangulated.LocallySmallCompactEnvelope

/-! # Derived recollement for upper triangular differential graded algebras

Building on the dg-module layer in `GorensteinSymmetry.Part5.TriangularDGA`, this file constructs
the derived functors for `T = triDGA A B M`:

* `iFunctor : D(A) ⥤ D(T)` (`(-) ⊗^L_A e₁ T`),
* `r1Functor : D(T) ⥤ D(A)` (`(-) · e₁`),
* `sFunctor : D(A) ⥤ D(T)` (restriction along `T → A`),
* `tFunctor : D(B) ⥤ D(T)` (restriction along `T → B`),
* `r2Functor : D(T) ⥤ D(B)` (`(-) · e₂`),

together with the adjunctions `iFunctor ⊣ r1Functor ⊣ sFunctor` and `tFunctor ⊣ r2Functor`, full
faithfulness of `iFunctor`, `sFunctor`, `tFunctor`, the canonical distinguished triangle
`t(r₂ W) ⟶ W ⟶ s(r₁ W) ⟶ t(r₂ W)⟦1⟧`, the orthogonalities `Hom(t V, s U) = 0` and
`Hom(i U, t V) = 0`, compactness preservation, and thick generation. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open scoped DirectSum

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part5.Triangular

universe u

variable {k : Type u} [Field k]
variable (A B : DifferentialGradedAlgebra.{u, u} k) (M : DifferentialGraded.Bimodule A B)

/-! ### Derived corner functors `r₁`, `r₂`, `s`, `t` and adjunctions `r₁ ⊣ s`, `t ⊣ r₂` -/

section DerivedCornerFunctors

/-- First corner functor on homotopy categories `K(T) ⥤ K(A)`. -/
def r1HomotopyFunctor : HomotopyCategory (triDGA A B M) ⥤ HomotopyCategory A :=
  CategoryTheory.Quotient.lift (homotopyRel (triDGA A B M))
    (res1Mod A B M ⋙ toHomotopyCategory A)
    (fun _ _ _ _ h ↦ CategoryTheory.Quotient.sound (homotopyRel A) ⟨res1Homotopy h.some⟩)

/-- Factorization of `r1HomotopyFunctor` through the homotopy quotient. -/
def r1HomotopyFunctorIso :
    toHomotopyCategory (triDGA A B M) ⋙ r1HomotopyFunctor A B M ≅
      res1Mod A B M ⋙ toHomotopyCategory A :=
  CategoryTheory.Quotient.lift.isLift _ _ _

/-- Second corner functor on homotopy categories `K(T) ⥤ K(B)`. -/
def r2HomotopyFunctor : HomotopyCategory (triDGA A B M) ⥤ HomotopyCategory B :=
  CategoryTheory.Quotient.lift (homotopyRel (triDGA A B M))
    (res2Mod A B M ⋙ toHomotopyCategory B)
    (fun _ _ _ _ h ↦ CategoryTheory.Quotient.sound (homotopyRel B) ⟨res2Homotopy h.some⟩)

/-- Factorization of `r2HomotopyFunctor` through the homotopy quotient. -/
def r2HomotopyFunctorIso :
    toHomotopyCategory (triDGA A B M) ⋙ r2HomotopyFunctor A B M ≅
      res2Mod A B M ⋙ toHomotopyCategory B :=
  CategoryTheory.Quotient.lift.isLift _ _ _

/-- Cochain inclusion `(res1Obj W).toCochainComplex ⟶ W.toCochainComplex`. -/
def res1CochainIncl (W : DifferentialGradedModule (triDGA A B M)) :
    (res1Obj W).toCochainComplex ⟶ W.toCochainComplex where
  f n := ModuleCat.ofHom
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    subst hij'
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    dsimp only [DifferentialGradedModule.toCochainComplex]
    simp only [ModuleCat.hom_comp, CochainComplex.of_d, ModuleCat.hom_ofHom,
      DifferentialGradedModule.gradedDifferential]
    rfl

/-- Cochain retraction `W.toCochainComplex ⟶ (res1Obj W).toCochainComplex` via `w ↦ w · e₁`. -/
def res1CochainRetr (W : DifferentialGradedModule (triDGA A B M)) :
    W.toCochainComplex ⟶ (res1Obj W).toCochainComplex :=
  (forgetToCochainComplex (triDGA A B M)).map (r1sUnit A B M W)

/-- Cochain inclusion `(res2Obj W).toCochainComplex ⟶ W.toCochainComplex`. -/
def res2CochainIncl (W : DifferentialGradedModule (triDGA A B M)) :
    (res2Obj W).toCochainComplex ⟶ W.toCochainComplex :=
  (forgetToCochainComplex (triDGA A B M)).map (tr2Counit A B M W)

/-- Cochain retraction `W.toCochainComplex ⟶ (res2Obj W).toCochainComplex` via `w ↦ w · e₂`. -/
def res2CochainRetr (W : DifferentialGradedModule (triDGA A B M)) :
    W.toCochainComplex ⟶ (res2Obj W).toCochainComplex where
  f n := ModuleCat.ofHom
    { toFun := fun x ↦ ⟨⟨MulOpposite.op (e2 A B M) • x.1, e2_smul_mem_corner2 W x.1⟩,
        show MulOpposite.op (e2 A B M) • x.1 ∈ W.grading n from by
          simpa only [add_zero] using W.smul_mem n 0 x.1 (e2 A B M) x.2 (e2_mem A B M)⟩
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (smul_add _ _ _))
      map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (smul_comm _ _ _)) }
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    subst hij'
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    apply Subtype.ext; apply Subtype.ext
    dsimp only [DifferentialGradedModule.toCochainComplex]
    simp only [ModuleCat.hom_comp, CochainComplex.of_d, ModuleCat.hom_ofHom,
      DifferentialGradedModule.gradedDifferential]
    exact d_smul_e2 W x.1

lemma quasiIso_of_cochain_retract {C₁ C₂ D₁ D₂ : CochainComplex (ModuleCat.{u} k) ℤ}
    (g : D₁ ⟶ D₂) (f : C₁ ⟶ C₂)
    (i₁ : C₁ ⟶ D₁) (r₁ : D₁ ⟶ C₁) (hi₁r₁ : i₁ ≫ r₁ = 𝟙 C₁)
    (i₂ : C₂ ⟶ D₂) (r₂ : D₂ ⟶ C₂) (hi₂r₂ : i₂ ≫ r₂ = 𝟙 C₂)
    (hcomm₁ : i₁ ≫ g = f ≫ i₂) (hcomm₂ : g ≫ r₂ = r₁ ≫ f)
    (hg : QuasiIso g) : QuasiIso f := by
  rw [quasiIso_iff] at hg ⊢
  intro n
  have := hg n
  rw [quasiIsoAt_iff_isIso_homologyMap] at this ⊢
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) n
  have e : IsIso (H.map g) := this
  refine ⟨⟨H.map i₂ ≫ inv (H.map g) ≫ H.map r₁, ?_, ?_⟩⟩
  · calc H.map f ≫ H.map i₂ ≫ inv (H.map g) ≫ H.map r₁
        = (H.map f ≫ H.map i₂) ≫ inv (H.map g) ≫ H.map r₁ := by simp [Category.assoc]
      _ = (H.map i₁ ≫ H.map g) ≫ inv (H.map g) ≫ H.map r₁ := by
            rw [← H.map_comp, ← hcomm₁, H.map_comp]
      _ = H.map i₁ ≫ (H.map g ≫ inv (H.map g)) ≫ H.map r₁ := by simp
      _ = H.map (i₁ ≫ r₁) := by simp [H.map_comp]
      _ = 𝟙 _ := by rw [hi₁r₁, H.map_id]
  · calc (H.map i₂ ≫ inv (H.map g) ≫ H.map r₁) ≫ H.map f
        = H.map i₂ ≫ inv (H.map g) ≫ (H.map r₁ ≫ H.map f) := by simp [Category.assoc]
      _ = H.map i₂ ≫ inv (H.map g) ≫ (H.map g ≫ H.map r₂) := by
            rw [← H.map_comp, ← hcomm₂, H.map_comp]
      _ = H.map i₂ ≫ (inv (H.map g) ≫ H.map g) ≫ H.map r₂ := by simp
      _ = H.map (i₂ ≫ r₂) := by simp [H.map_comp]
      _ = 𝟙 _ := by rw [hi₂r₂, H.map_id]

lemma quasiIsomorphisms_r1HomotopyFunctor_map
    {X Y : HomotopyCategory (triDGA A B M)} (f : X ⟶ Y)
    (hf : quasiIsomorphisms' (triDGA A B M) f) :
    quasiIsomorphisms' A ((r1HomotopyFunctor A B M).map f) := by
  obtain ⟨W₁⟩ := X
  obtain ⟨W₂⟩ := Y
  induction f using Quot.inductionOn with
  | h g =>
    exact (quasiIsomorphisms_map_iff' A (res1Map g)).mpr <|
      quasiIso_of_cochain_retract ((forgetToCochainComplex (triDGA A B M)).map g)
        ((forgetToCochainComplex A).map (res1Map g))
        (res1CochainIncl A B M W₁) (res1CochainRetr A B M W₁)
        (by
          ext n x
          exact Subtype.ext (Subtype.ext x.1.2))
        (res1CochainIncl A B M W₂) (res1CochainRetr A B M W₂)
        (by
          ext n x
          exact Subtype.ext (Subtype.ext x.1.2))
        (by ext n x; rfl)
        (by
          ext n x
          exact Subtype.ext (Subtype.ext (g.map_smul x.1 (e1 A B M)).symm))
        (hf g rfl)

lemma quasiIsomorphisms_isInvertedBy_r1 :
    (quasiIsomorphisms' (triDGA A B M)).IsInvertedBy
      (r1HomotopyFunctor A B M ⋙ (quasiIsomorphisms' A).Q) := fun _ _ f hf ↦
  Localization.inverts (quasiIsomorphisms' A).Q (quasiIsomorphisms' A) _
    (quasiIsomorphisms_r1HomotopyFunctor_map A B M f hf)

lemma quasiIsomorphisms_r2HomotopyFunctor_map
    {X Y : HomotopyCategory (triDGA A B M)} (f : X ⟶ Y)
    (hf : quasiIsomorphisms' (triDGA A B M) f) :
    quasiIsomorphisms' B ((r2HomotopyFunctor A B M).map f) := by
  obtain ⟨W₁⟩ := X
  obtain ⟨W₂⟩ := Y
  induction f using Quot.inductionOn with
  | h g =>
    exact (quasiIsomorphisms_map_iff' B (res2Map g)).mpr <|
      quasiIso_of_cochain_retract ((forgetToCochainComplex (triDGA A B M)).map g)
        ((forgetToCochainComplex B).map (res2Map g))
        (res2CochainIncl A B M W₁) (res2CochainRetr A B M W₁)
        (by ext n x; exact Subtype.ext (Subtype.ext x.1.2))
        (res2CochainIncl A B M W₂) (res2CochainRetr A B M W₂)
        (by ext n x; exact Subtype.ext (Subtype.ext x.1.2))
        (by ext n x; rfl)
        (by ext n x; exact Subtype.ext (Subtype.ext (g.map_smul x.1 (e2 A B M)).symm))
        (hf g rfl)

lemma quasiIsomorphisms_isInvertedBy_r2 :
    (quasiIsomorphisms' (triDGA A B M)).IsInvertedBy
      (r2HomotopyFunctor A B M ⋙ (quasiIsomorphisms' B).Q) := fun _ _ f hf ↦
  Localization.inverts (quasiIsomorphisms' B).Q (quasiIsomorphisms' B) _
    (quasiIsomorphisms_r2HomotopyFunctor_map A B M f hf)

/-- First corner functor on derived categories `r₁ : D(T) ⥤ D(A)`. -/
def r1Functor : derivedCategory' (triDGA A B M) ⥤ derivedCategory' A :=
  Localization.lift (r1HomotopyFunctor A B M ⋙ (quasiIsomorphisms' A).Q)
    (quasiIsomorphisms_isInvertedBy_r1 A B M) (quasiIsomorphisms' (triDGA A B M)).Q

/-- Factorization `Q_T ⋙ r₁ ≅ r1HomotopyFunctor ⋙ Q_A`. -/
def r1Factorization :
    (quasiIsomorphisms' (triDGA A B M)).Q ⋙ r1Functor A B M ≅
      r1HomotopyFunctor A B M ⋙ (quasiIsomorphisms' A).Q :=
  Localization.fac _ (quasiIsomorphisms_isInvertedBy_r1 A B M) _

/-- Second corner functor on derived categories `r₂ : D(T) ⥤ D(B)`. -/
def r2Functor : derivedCategory' (triDGA A B M) ⥤ derivedCategory' B :=
  Localization.lift (r2HomotopyFunctor A B M ⋙ (quasiIsomorphisms' B).Q)
    (quasiIsomorphisms_isInvertedBy_r2 A B M) (quasiIsomorphisms' (triDGA A B M)).Q

/-- Factorization `Q_T ⋙ r₂ ≅ r2HomotopyFunctor ⋙ Q_B`. -/
def r2Factorization :
    (quasiIsomorphisms' (triDGA A B M)).Q ⋙ r2Functor A B M ≅
      r2HomotopyFunctor A B M ⋙ (quasiIsomorphisms' B).Q :=
  Localization.fac _ (quasiIsomorphisms_isInvertedBy_r2 A B M) _

/-- Restriction along `T → A`: `s : D(A) ⥤ D(T)`. -/
abbrev sFunctor : derivedCategory' A ⥤ derivedCategory' (triDGA A B M) :=
  derivedRestriction (projA A B M)

/-- Restriction along `T → B`: `t : D(B) ⥤ D(T)`. -/
abbrev tFunctor : derivedCategory' B ⥤ derivedCategory' (triDGA A B M) :=
  derivedRestriction (projB A B M)

/-- Homotopy-level unit `𝟭 K(T) ⟶ r1HomotopyFunctor ⋙ restrictScalarsHomotopyFunctor projA`. -/
def r1sHomotopyUnit :
    𝟭 (HomotopyCategory (triDGA A B M)) ⟶
      r1HomotopyFunctor A B M ⋙ restrictScalarsHomotopyFunctor (projA A B M) :=
  CategoryTheory.Quotient.natTransLift (homotopyRel (triDGA A B M))
    (Functor.whiskerRight (res1AdjRestrictA A B M).unit (toHomotopyCategory (triDGA A B M)))

/-- Homotopy-level counit isomorphism
`restrictScalarsHomotopyFunctor projA ⋙ r1HomotopyFunctor ≅ 𝟭 K(A)`. -/
def r1sHomotopyCounitIso :
    restrictScalarsHomotopyFunctor (projA A B M) ⋙ r1HomotopyFunctor A B M ≅
      𝟭 (HomotopyCategory A) :=
  CategoryTheory.Quotient.natIsoLift (homotopyRel A)
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (restrictScalarsHomotopyFunctorIso (projA A B M))
        (r1HomotopyFunctor A B M) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (restrictScalarsFunctor (projA A B M))
        (r1HomotopyFunctorIso A B M) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (NatIso.ofComponents (r1sCounitIso A B M) fun {_ _} _ ↦
          DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl))
        (toHomotopyCategory A) ≪≫
      Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm)

/-- Homotopy-level unit isomorphism
`𝟭 K(B) ≅ restrictScalarsHomotopyFunctor projB ⋙ r2HomotopyFunctor`. -/
def tr2HomotopyUnitIso :
    𝟭 (HomotopyCategory B) ≅
      restrictScalarsHomotopyFunctor (projB A B M) ⋙ r2HomotopyFunctor A B M :=
  CategoryTheory.Quotient.natIsoLift (homotopyRel B)
    (Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight
        (NatIso.ofComponents (tr2UnitIso A B M) fun {_ _} _ ↦
          DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ Subtype.ext rfl))
        (toHomotopyCategory B) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (restrictScalarsFunctor (projB A B M))
        (r2HomotopyFunctorIso A B M).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (restrictScalarsHomotopyFunctorIso (projB A B M)).symm
        (r2HomotopyFunctor A B M) ≪≫
      Functor.associator _ _ _)

/-- Homotopy-level counit `r2HomotopyFunctor ⋙ restrictScalarsHomotopyFunctor projB ⟶ 𝟭 K(T)`. -/
def tr2HomotopyCounit :
    r2HomotopyFunctor A B M ⋙ restrictScalarsHomotopyFunctor (projB A B M) ⟶
      𝟭 (HomotopyCategory (triDGA A B M)) :=
  CategoryTheory.Quotient.natTransLift (homotopyRel (triDGA A B M))
    (Functor.whiskerRight (restrictBAdjRes2 A B M).counit (toHomotopyCategory (triDGA A B M)))

@[instance_reducible]
def liftingId (C : DifferentialGradedAlgebra.{u, u} k) :
    Localization.Lifting (quasiIsomorphisms' C).Q (quasiIsomorphisms' C)
      (quasiIsomorphisms' C).Q (𝟭 (derivedCategory' C)) :=
  ⟨Functor.rightUnitor _⟩

@[instance_reducible]
def liftingR1S :
    Localization.Lifting (quasiIsomorphisms' (triDGA A B M)).Q (quasiIsomorphisms' (triDGA A B M))
      ((r1HomotopyFunctor A B M ⋙ restrictScalarsHomotopyFunctor (projA A B M)) ⋙
        (quasiIsomorphisms' (triDGA A B M)).Q)
      (r1Functor A B M ⋙ sFunctor A B M) :=
  ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (r1Factorization A B M) (sFunctor A B M) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (r1HomotopyFunctor A B M)
      (derivedRestrictionFactorization (projA A B M)) ≪≫
    (Functor.associator _ _ _).symm⟩

@[instance_reducible]
def liftingSR1 :
    Localization.Lifting (quasiIsomorphisms' A).Q (quasiIsomorphisms' A)
      ((restrictScalarsHomotopyFunctor (projA A B M) ⋙ r1HomotopyFunctor A B M) ⋙
        (quasiIsomorphisms' A).Q)
      (sFunctor A B M ⋙ r1Functor A B M) :=
  ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedRestrictionFactorization (projA A B M)) (r1Functor A B M) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (restrictScalarsHomotopyFunctor (projA A B M))
      (r1Factorization A B M) ≪≫
    (Functor.associator _ _ _).symm⟩

@[instance_reducible]
def liftingTR2 :
    Localization.Lifting (quasiIsomorphisms' B).Q (quasiIsomorphisms' B)
      ((restrictScalarsHomotopyFunctor (projB A B M) ⋙ r2HomotopyFunctor A B M) ⋙
        (quasiIsomorphisms' B).Q)
      (tFunctor A B M ⋙ r2Functor A B M) :=
  ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedRestrictionFactorization (projB A B M)) (r2Functor A B M) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (restrictScalarsHomotopyFunctor (projB A B M))
      (r2Factorization A B M) ≪≫
    (Functor.associator _ _ _).symm⟩

@[instance_reducible]
def liftingR2T :
    Localization.Lifting (quasiIsomorphisms' (triDGA A B M)).Q (quasiIsomorphisms' (triDGA A B M))
      ((r2HomotopyFunctor A B M ⋙ restrictScalarsHomotopyFunctor (projB A B M)) ⋙
        (quasiIsomorphisms' (triDGA A B M)).Q)
      (r2Functor A B M ⋙ tFunctor A B M) :=
  ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (r2Factorization A B M) (tFunctor A B M) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (r2HomotopyFunctor A B M)
      (derivedRestrictionFactorization (projB A B M)) ≪≫
    (Functor.associator _ _ _).symm⟩

/-- Derived unit `𝟭 D(T) ⟶ r₁ ⋙ s`. -/
def r1sDerivedUnit :
    𝟭 (derivedCategory' (triDGA A B M)) ⟶ r1Functor A B M ⋙ sFunctor A B M :=
  letI := liftingId (triDGA A B M)
  letI := liftingR1S A B M
  Localization.liftNatTrans (quasiIsomorphisms' (triDGA A B M)).Q (quasiIsomorphisms' (triDGA A B M))
    (quasiIsomorphisms' (triDGA A B M)).Q
    ((r1HomotopyFunctor A B M ⋙ restrictScalarsHomotopyFunctor (projA A B M)) ⋙
      (quasiIsomorphisms' (triDGA A B M)).Q)
    (𝟭 _) (r1Functor A B M ⋙ sFunctor A B M)
    (Functor.whiskerRight (r1sHomotopyUnit A B M) (quasiIsomorphisms' (triDGA A B M)).Q)

/-- Derived counit isomorphism `s ⋙ r₁ ≅ 𝟭 D(A)`. -/
def r1sDerivedCounitIso :
    sFunctor A B M ⋙ r1Functor A B M ≅ 𝟭 (derivedCategory' A) :=
  letI := liftingSR1 A B M
  letI := liftingId A
  Localization.liftNatIso (quasiIsomorphisms' A).Q (quasiIsomorphisms' A)
    ((restrictScalarsHomotopyFunctor (projA A B M) ⋙ r1HomotopyFunctor A B M) ⋙
      (quasiIsomorphisms' A).Q)
    (quasiIsomorphisms' A).Q
    (sFunctor A B M ⋙ r1Functor A B M) (𝟭 _)
    (Functor.isoWhiskerRight (r1sHomotopyCounitIso A B M) (quasiIsomorphisms' A).Q)

/-- Derived unit isomorphism `𝟭 D(B) ≅ t ⋙ r₂`. -/
def tr2DerivedUnitIso :
    𝟭 (derivedCategory' B) ≅ tFunctor A B M ⋙ r2Functor A B M :=
  letI := liftingId B
  letI := liftingTR2 A B M
  Localization.liftNatIso (quasiIsomorphisms' B).Q (quasiIsomorphisms' B)
    (quasiIsomorphisms' B).Q
    ((restrictScalarsHomotopyFunctor (projB A B M) ⋙ r2HomotopyFunctor A B M) ⋙
      (quasiIsomorphisms' B).Q)
    (𝟭 _) (tFunctor A B M ⋙ r2Functor A B M)
    (Functor.isoWhiskerRight (tr2HomotopyUnitIso A B M) (quasiIsomorphisms' B).Q)

/-- Derived counit `r₂ ⋙ t ⟶ 𝟭 D(T)`. -/
def tr2DerivedCounit :
    r2Functor A B M ⋙ tFunctor A B M ⟶ 𝟭 (derivedCategory' (triDGA A B M)) :=
  letI := liftingR2T A B M
  letI := liftingId (triDGA A B M)
  Localization.liftNatTrans (quasiIsomorphisms' (triDGA A B M)).Q (quasiIsomorphisms' (triDGA A B M))
    ((r2HomotopyFunctor A B M ⋙ restrictScalarsHomotopyFunctor (projB A B M)) ⋙
      (quasiIsomorphisms' (triDGA A B M)).Q)
    (quasiIsomorphisms' (triDGA A B M)).Q
    (r2Functor A B M ⋙ tFunctor A B M) (𝟭 _)
    (Functor.whiskerRight (tr2HomotopyCounit A B M) (quasiIsomorphisms' (triDGA A B M)).Q)

lemma r1sDerivedUnit_app_Q (X : HomotopyCategory (triDGA A B M)) :
    (r1sDerivedUnit A B M).app ((quasiIsomorphisms' (triDGA A B M)).Q.obj X) =
      (quasiIsomorphisms' (triDGA A B M)).Q.map ((r1sHomotopyUnit A B M).app X) ≫
        (derivedRestrictionFactorization (projA A B M)).inv.app ((r1HomotopyFunctor A B M).obj X) ≫
        (sFunctor A B M).map ((r1Factorization A B M).inv.app X) := by
  let := liftingId (triDGA A B M)
  let := liftingR1S A B M
  simp [r1sDerivedUnit, liftingId, liftingR1S, Category.assoc]

lemma r1sDerivedCounit_app_Q (X : HomotopyCategory A) :
    (r1sDerivedCounitIso A B M).hom.app ((quasiIsomorphisms' A).Q.obj X) =
      (r1Functor A B M).map ((derivedRestrictionFactorization (projA A B M)).hom.app X) ≫
        (r1Factorization A B M).hom.app ((restrictScalarsHomotopyFunctor (projA A B M)).obj X) ≫
        (quasiIsomorphisms' A).Q.map ((r1sHomotopyCounitIso A B M).hom.app X) := by
  let := liftingSR1 A B M
  let := liftingId A
  simp [r1sDerivedCounitIso, liftingSR1, liftingId, Category.assoc]

lemma tr2DerivedUnit_app_Q (X : HomotopyCategory B) :
    (tr2DerivedUnitIso A B M).hom.app ((quasiIsomorphisms' B).Q.obj X) =
      (quasiIsomorphisms' B).Q.map ((tr2HomotopyUnitIso A B M).hom.app X) ≫
        (r2Factorization A B M).inv.app ((restrictScalarsHomotopyFunctor (projB A B M)).obj X) ≫
        (r2Functor A B M).map ((derivedRestrictionFactorization (projB A B M)).inv.app X) := by
  let := liftingId B
  let := liftingTR2 A B M
  simp [tr2DerivedUnitIso, liftingId, liftingTR2, Category.assoc]

lemma tr2DerivedCounit_app_Q (X : HomotopyCategory (triDGA A B M)) :
    (tr2DerivedCounit A B M).app ((quasiIsomorphisms' (triDGA A B M)).Q.obj X) =
      (tFunctor A B M).map ((r2Factorization A B M).hom.app X) ≫
        (derivedRestrictionFactorization (projB A B M)).hom.app ((r2HomotopyFunctor A B M).obj X) ≫
        (quasiIsomorphisms' (triDGA A B M)).Q.map ((tr2HomotopyCounit A B M).app X) := by
  let := liftingR2T A B M
  let := liftingId (triDGA A B M)
  simp [tr2DerivedCounit, liftingR2T, liftingId, Category.assoc]

lemma r1sHomotopyUnit_app (W : DifferentialGradedModule (triDGA A B M)) :
    (r1sHomotopyUnit A B M).app ⟨W⟩ = (toHomotopyCategory (triDGA A B M)).map (r1sUnit A B M W) :=
  rfl

lemma r1sHomotopyCounitIso_hom_app (U : DifferentialGradedModule A) :
    (r1sHomotopyCounitIso A B M).hom.app ⟨U⟩ =
      (toHomotopyCategory A).map (r1sCounitIso A B M U).hom := by
  simp [r1sHomotopyCounitIso, restrictScalarsHomotopyFunctorIso, r1HomotopyFunctorIso]
  rfl

lemma tr2HomotopyUnitIso_hom_app (V : DifferentialGradedModule B) :
    (tr2HomotopyUnitIso A B M).hom.app ⟨V⟩ =
      (toHomotopyCategory B).map (tr2UnitIso A B M V).hom := by
  simp [tr2HomotopyUnitIso, restrictScalarsHomotopyFunctorIso, r2HomotopyFunctorIso]
  rfl

lemma tr2HomotopyCounit_app (W : DifferentialGradedModule (triDGA A B M)) :
    (tr2HomotopyCounit A B M).app ⟨W⟩ =
      (toHomotopyCategory (triDGA A B M)).map (tr2Counit A B M W) :=
  rfl

/-- Derived adjunction `r₁ ⊣ s`. -/
def r1AdjS : r1Functor A B M ⊣ sFunctor A B M :=
  Adjunction.mkOfUnitCounit
    { unit := r1sDerivedUnit A B M
      counit := (r1sDerivedCounitIso A B M).hom
      left_triangle := by
        apply Localization.natTrans_ext (quasiIsomorphisms' (triDGA A B M)).Q
          (quasiIsomorphisms' (triDGA A B M))
        intro X
        obtain ⟨W⟩ := X
        have htri : (r1HomotopyFunctor A B M).map ((r1sHomotopyUnit A B M).app ⟨W⟩) ≫
            (r1sHomotopyCounitIso A B M).hom.app ((r1HomotopyFunctor A B M).obj ⟨W⟩) = 𝟙 _ := by
          change (toHomotopyCategory A).map (res1Map (r1sUnit A B M W)) ≫
              (r1sHomotopyCounitIso A B M).hom.app ⟨res1Obj W⟩ = 𝟙 _
          rw [r1sHomotopyCounitIso_hom_app, ← (toHomotopyCategory A).map_comp]
          have hmod := congrArg (fun τ ↦ τ.app W) (res1AdjRestrictA A B M).left_triangle
          change res1Map (r1sUnit A B M W) ≫ (r1sCounitIso A B M (res1Obj W)).hom = 𝟙 _ at hmod
          rw [hmod, CategoryTheory.Functor.map_id]
        have htriQ : (quasiIsomorphisms' A).Q.map
            ((r1HomotopyFunctor A B M).map ((r1sHomotopyUnit A B M).app ⟨W⟩)) ≫
            (quasiIsomorphisms' A).Q.map
              ((r1sHomotopyCounitIso A B M).hom.app ((r1HomotopyFunctor A B M).obj ⟨W⟩)) = 𝟙 _ := by
          rw [← (quasiIsomorphisms' A).Q.map_comp, htri, (quasiIsomorphisms' A).Q.map_id]
        have hnat1 := (r1Factorization A B M).hom.naturality ((r1sHomotopyUnit A B M).app ⟨W⟩)
        dsimp only [Functor.comp_obj, Functor.comp_map] at hnat1
        have hnat2 := (r1sDerivedCounitIso A B M).hom.naturality
          ((r1Factorization A B M).inv.app ⟨W⟩)
        dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat2
        change (r1Functor A B M).map ((r1sDerivedUnit A B M).app
            ((quasiIsomorphisms' (triDGA A B M)).Q.obj ⟨W⟩)) ≫
            𝟙 _ ≫ (r1sDerivedCounitIso A B M).hom.app
              ((r1Functor A B M).obj ((quasiIsomorphisms' (triDGA A B M)).Q.obj ⟨W⟩)) = 𝟙 _
        rw [Category.id_comp, r1sDerivedUnit_app_Q]
        simp only [(r1Functor A B M).map_comp, Category.assoc]
        rw [hnat2, r1sDerivedCounit_app_Q]
        simp only [Category.assoc]
        rw [← Category.assoc ((r1Functor A B M).map
            ((derivedRestrictionFactorization (projA A B M)).inv.app _)),
          ← (r1Functor A B M).map_comp, Iso.inv_hom_id_app,
          CategoryTheory.Functor.map_id, Category.id_comp]
        rw [← Category.assoc ((r1Functor A B M).map ((quasiIsomorphisms' (triDGA A B M)).Q.map _)),
          hnat1]
        simp only [Category.assoc, reassoc_of% htriQ]
        exact (r1Factorization A B M).hom_inv_id_app ⟨W⟩
      right_triangle := by
        apply Localization.natTrans_ext (quasiIsomorphisms' A).Q (quasiIsomorphisms' A)
        intro X
        obtain ⟨U⟩ := X
        have htri : (r1sHomotopyUnit A B M).app
            ((restrictScalarsHomotopyFunctor (projA A B M)).obj ⟨U⟩) ≫
            (restrictScalarsHomotopyFunctor (projA A B M)).map
              ((r1sHomotopyCounitIso A B M).hom.app ⟨U⟩) = 𝟙 _ := by
          have hmod := congrArg (fun τ ↦ τ.app U) (res1AdjRestrictA A B M).right_triangle
          change r1sUnit A B M (restrictScalars (projA A B M) U) ≫
              restrictScalarsHom (projA A B M) (r1sCounitIso A B M U).hom = 𝟙 _ at hmod
          rw [r1sHomotopyCounitIso_hom_app]
          change (toHomotopyCategory (triDGA A B M)).map
              (r1sUnit A B M (restrictScalars (projA A B M) U)) ≫
            (toHomotopyCategory (triDGA A B M)).map
              (restrictScalarsHom (projA A B M) (r1sCounitIso A B M U).hom) =
            (toHomotopyCategory (triDGA A B M)).map (𝟙 _)
          rw [← (toHomotopyCategory (triDGA A B M)).map_comp, hmod]
        have htriQ : (quasiIsomorphisms' (triDGA A B M)).Q.map
            ((r1sHomotopyUnit A B M).app
              ((restrictScalarsHomotopyFunctor (projA A B M)).obj ⟨U⟩)) ≫
            (quasiIsomorphisms' (triDGA A B M)).Q.map
              ((restrictScalarsHomotopyFunctor (projA A B M)).map
                ((r1sHomotopyCounitIso A B M).hom.app ⟨U⟩)) = 𝟙 _ := by
          rw [← (quasiIsomorphisms' (triDGA A B M)).Q.map_comp, htri,
            (quasiIsomorphisms' (triDGA A B M)).Q.map_id]
        have hnat1 := (r1sDerivedUnit A B M).naturality
          ((derivedRestrictionFactorization (projA A B M)).hom.app ⟨U⟩)
        dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat1
        have hnat2 := (derivedRestrictionFactorization (projA A B M)).inv.naturality
          ((r1sHomotopyCounitIso A B M).hom.app ⟨U⟩)
        dsimp only [Functor.comp_obj, Functor.comp_map] at hnat2
        change (r1sDerivedUnit A B M).app ((sFunctor A B M).obj ((quasiIsomorphisms' A).Q.obj ⟨U⟩)) ≫
            𝟙 _ ≫ (sFunctor A B M).map ((r1sDerivedCounitIso A B M).hom.app
              ((quasiIsomorphisms' A).Q.obj ⟨U⟩)) = 𝟙 _
        rw [Category.id_comp, r1sDerivedCounit_app_Q]
        simp only [(sFunctor A B M).map_comp]
        rw [← Category.assoc ((r1sDerivedUnit A B M).app _), ← hnat1]
        simp only [Category.assoc, r1sDerivedUnit_app_Q]
        rw [← Category.assoc ((sFunctor A B M).map ((r1Factorization A B M).inv.app _)),
          ← (sFunctor A B M).map_comp, Iso.inv_hom_id_app,
          CategoryTheory.Functor.map_id, Category.id_comp]
        rw [← hnat2]
        simp only [reassoc_of% htriQ]
        exact (derivedRestrictionFactorization (projA A B M)).hom_inv_id_app ⟨U⟩ }

/-- Derived adjunction `t ⊣ r₂`. -/
def tAdjR2 : tFunctor A B M ⊣ r2Functor A B M :=
  Adjunction.mkOfUnitCounit
    { unit := (tr2DerivedUnitIso A B M).hom
      counit := tr2DerivedCounit A B M
      left_triangle := by
        apply Localization.natTrans_ext (quasiIsomorphisms' B).Q (quasiIsomorphisms' B)
        intro X
        obtain ⟨V⟩ := X
        have htri : (restrictScalarsHomotopyFunctor (projB A B M)).map
            ((tr2HomotopyUnitIso A B M).hom.app ⟨V⟩) ≫
            (tr2HomotopyCounit A B M).app
              ((restrictScalarsHomotopyFunctor (projB A B M)).obj ⟨V⟩) = 𝟙 _ := by
          have hmod := congrArg (fun τ ↦ τ.app V) (restrictBAdjRes2 A B M).left_triangle
          change restrictScalarsHom (projB A B M) (tr2UnitIso A B M V).hom ≫
              tr2Counit A B M (restrictScalars (projB A B M) V) = 𝟙 _ at hmod
          rw [tr2HomotopyUnitIso_hom_app]
          change (toHomotopyCategory (triDGA A B M)).map
              (restrictScalarsHom (projB A B M) (tr2UnitIso A B M V).hom) ≫
            (toHomotopyCategory (triDGA A B M)).map
              (tr2Counit A B M (restrictScalars (projB A B M) V)) =
            (toHomotopyCategory (triDGA A B M)).map (𝟙 _)
          rw [← (toHomotopyCategory (triDGA A B M)).map_comp, hmod]
        have htriQ : (quasiIsomorphisms' (triDGA A B M)).Q.map
            ((restrictScalarsHomotopyFunctor (projB A B M)).map
              ((tr2HomotopyUnitIso A B M).hom.app ⟨V⟩)) ≫
            (quasiIsomorphisms' (triDGA A B M)).Q.map
              ((tr2HomotopyCounit A B M).app
                ((restrictScalarsHomotopyFunctor (projB A B M)).obj ⟨V⟩)) = 𝟙 _ := by
          rw [← (quasiIsomorphisms' (triDGA A B M)).Q.map_comp, htri,
            (quasiIsomorphisms' (triDGA A B M)).Q.map_id]
        have hnat1 := (derivedRestrictionFactorization (projB A B M)).hom.naturality
          ((tr2HomotopyUnitIso A B M).hom.app ⟨V⟩)
        dsimp only [Functor.comp_obj, Functor.comp_map] at hnat1
        have hnat2 := (tr2DerivedCounit A B M).naturality
          ((derivedRestrictionFactorization (projB A B M)).inv.app ⟨V⟩)
        dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat2
        change (tFunctor A B M).map ((tr2DerivedUnitIso A B M).hom.app
            ((quasiIsomorphisms' B).Q.obj ⟨V⟩)) ≫
            𝟙 _ ≫ (tr2DerivedCounit A B M).app
              ((tFunctor A B M).obj ((quasiIsomorphisms' B).Q.obj ⟨V⟩)) = 𝟙 _
        rw [Category.id_comp, tr2DerivedUnit_app_Q]
        simp only [(tFunctor A B M).map_comp, Category.assoc]
        rw [hnat2, tr2DerivedCounit_app_Q]
        simp only [Category.assoc]
        rw [← Category.assoc ((tFunctor A B M).map ((r2Factorization A B M).inv.app _)),
          ← (tFunctor A B M).map_comp, Iso.inv_hom_id_app,
          CategoryTheory.Functor.map_id, Category.id_comp]
        rw [← Category.assoc ((tFunctor A B M).map ((quasiIsomorphisms' B).Q.map _)),
          hnat1]
        simp only [Category.assoc, reassoc_of% htriQ]
        exact (derivedRestrictionFactorization (projB A B M)).hom_inv_id_app ⟨V⟩
      right_triangle := by
        apply Localization.natTrans_ext (quasiIsomorphisms' (triDGA A B M)).Q
          (quasiIsomorphisms' (triDGA A B M))
        intro X
        obtain ⟨W⟩ := X
        have htri : (tr2HomotopyUnitIso A B M).hom.app ((r2HomotopyFunctor A B M).obj ⟨W⟩) ≫
            (r2HomotopyFunctor A B M).map ((tr2HomotopyCounit A B M).app ⟨W⟩) = 𝟙 _ := by
          have hmod := congrArg (fun τ ↦ τ.app W) (restrictBAdjRes2 A B M).right_triangle
          change (tr2UnitIso A B M (res2Obj W)).hom ≫ res2Map (tr2Counit A B M W) = 𝟙 _ at hmod
          change (tr2HomotopyUnitIso A B M).hom.app ⟨res2Obj W⟩ ≫
              (toHomotopyCategory B).map (res2Map (tr2Counit A B M W)) = 𝟙 _
          rw [tr2HomotopyUnitIso_hom_app]
          change (toHomotopyCategory B).map (tr2UnitIso A B M (res2Obj W)).hom ≫
              (toHomotopyCategory B).map (res2Map (tr2Counit A B M W)) =
              (toHomotopyCategory B).map (𝟙 _)
          rw [← (toHomotopyCategory B).map_comp, hmod]
        have htriQ : (quasiIsomorphisms' B).Q.map
            ((tr2HomotopyUnitIso A B M).hom.app ((r2HomotopyFunctor A B M).obj ⟨W⟩)) ≫
            (quasiIsomorphisms' B).Q.map
              ((r2HomotopyFunctor A B M).map ((tr2HomotopyCounit A B M).app ⟨W⟩)) = 𝟙 _ := by
          rw [← (quasiIsomorphisms' B).Q.map_comp, htri, (quasiIsomorphisms' B).Q.map_id]
        have hnat1 := (tr2DerivedUnitIso A B M).hom.naturality ((r2Factorization A B M).hom.app ⟨W⟩)
        dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat1
        have hnat2 := (r2Factorization A B M).inv.naturality ((tr2HomotopyCounit A B M).app ⟨W⟩)
        dsimp only [Functor.comp_obj, Functor.comp_map] at hnat2
        change (tr2DerivedUnitIso A B M).hom.app ((r2Functor A B M).obj
            ((quasiIsomorphisms' (triDGA A B M)).Q.obj ⟨W⟩)) ≫
            𝟙 _ ≫ (r2Functor A B M).map ((tr2DerivedCounit A B M).app
              ((quasiIsomorphisms' (triDGA A B M)).Q.obj ⟨W⟩)) = 𝟙 _
        rw [Category.id_comp, tr2DerivedCounit_app_Q]
        simp only [(r2Functor A B M).map_comp]
        rw [← Category.assoc ((tr2DerivedUnitIso A B M).hom.app _), ← hnat1]
        simp only [Category.assoc, tr2DerivedUnit_app_Q]
        rw [← Category.assoc ((r2Functor A B M).map
            ((derivedRestrictionFactorization (projB A B M)).inv.app _)),
          ← (r2Functor A B M).map_comp, Iso.inv_hom_id_app,
          CategoryTheory.Functor.map_id, Category.id_comp]
        rw [← hnat2]
        simp only [reassoc_of% htriQ]
        exact (r2Factorization A B M).hom_inv_id_app ⟨W⟩ }

instance : IsIso (r1AdjS A B M).counit := by
  change IsIso (r1sDerivedCounitIso A B M).hom
  infer_instance

instance : IsIso (tAdjR2 A B M).unit := by
  change IsIso (tr2DerivedUnitIso A B M).hom
  infer_instance

/-- `s : D(A) ⥤ D(T)` is fully faithful. -/
def sFunctor_fullyFaithful : (sFunctor A B M).FullyFaithful :=
  (r1AdjS A B M).fullyFaithfulROfIsIsoCounit

/-- `t : D(B) ⥤ D(T)` is fully faithful. -/
def tFunctor_fullyFaithful : (tFunctor A B M).FullyFaithful :=
  (tAdjR2 A B M).fullyFaithfulLOfIsIsoUnit

/-- `r₁` commutes with shift, inherited from `r₁ ⊣ s`. -/
@[instance_reducible]
instance r1Functor_commShift : (r1Functor A B M).CommShift ℤ :=
  (r1AdjS A B M).leftAdjointCommShift ℤ

instance r1AdjS_commShift : (r1AdjS A B M).CommShift ℤ :=
  (r1AdjS A B M).commShift_of_rightAdjoint ℤ

/-- `r₁` is triangulated, inherited from `r₁ ⊣ s`. -/
instance r1Functor_isTriangulated : (r1Functor A B M).IsTriangulated :=
  (r1AdjS A B M).isTriangulated_leftAdjoint

/-- `r₂` commutes with shift, inherited from `t ⊣ r₂`. -/
@[instance_reducible]
instance r2Functor_commShift : (r2Functor A B M).CommShift ℤ :=
  (tAdjR2 A B M).rightAdjointCommShift ℤ

instance tAdjR2_commShift : (tAdjR2 A B M).CommShift ℤ :=
  (tAdjR2 A B M).commShift_of_leftAdjoint ℤ

/-- `r₂` is triangulated, inherited from `t ⊣ r₂`. -/
instance r2Functor_isTriangulated : (r2Functor A B M).IsTriangulated :=
  (tAdjR2 A B M).isTriangulated_rightAdjoint

end DerivedCornerFunctors

/-! ### Canonical distinguished triangle and orthogonality `t ⊥ s` -/

section CanonicalTriangle

/-- For every `W : D(T)`, there is a canonical distinguished triangle
`t(r₂ W) ⟶ W ⟶ s(r₁ W) ⟶ t(r₂ W)⟦1⟧` whose first two maps are the counit of `t ⊣ r₂` and the
unit of `r₁ ⊣ s`. -/
theorem exists_canonical_triangle (W : derivedCategory' (triDGA A B M)) :
    ∃ δ : (sFunctor A B M).obj ((r1Functor A B M).obj W) ⟶
        ((tFunctor A B M).obj ((r2Functor A B M).obj W))⟦(1 : ℤ)⟧,
      Triangle.mk ((tAdjR2 A B M).counit.app W) ((r1AdjS A B M).unit.app W) δ ∈
        distTriang (derivedCategory' (triDGA A B M)) := by
  let QT := (quasiIsomorphisms' (triDGA A B M)).Q
  let W₀ : DifferentialGradedModule (triDGA A B M) := (QT.objPreimage W).as
  let eW : QT.obj ⟨W₀⟩ ≅ W := QT.objObjPreimageIso W
  obtain ⟨d, _⟩ := exists_deltaFunctorStructure_δ_eq_neg (A := triDGA A B M)
  have hdist0 : Triangle.mk
      ((toDerivedCategory' (triDGA A B M)).map (tr2Counit A B M W₀))
      ((toDerivedCategory' (triDGA A B M)).map (r1sUnit A B M W₀))
      (d.δ (cornerShortComplex_shortExact A B M W₀)) ∈
      distTriang (derivedCategory' (triDGA A B M)) :=
    d.distinguished (cornerShortComplex_shortExact A B M W₀)
  let e1 : (tFunctor A B M).obj ((r2Functor A B M).obj (QT.obj ⟨W₀⟩)) ≅
      (toDerivedCategory' (triDGA A B M)).obj (restrictScalars (projB A B M) (res2Obj W₀)) :=
    (tFunctor A B M).mapIso ((r2Factorization A B M).app ⟨W₀⟩) ≪≫
      (derivedRestrictionFactorization (projB A B M)).app ((r2HomotopyFunctor A B M).obj ⟨W₀⟩)
  let e3 : (sFunctor A B M).obj ((r1Functor A B M).obj (QT.obj ⟨W₀⟩)) ≅
      (toDerivedCategory' (triDGA A B M)).obj (restrictScalars (projA A B M) (res1Obj W₀)) :=
    (sFunctor A B M).mapIso ((r1Factorization A B M).app ⟨W₀⟩) ≪≫
      (derivedRestrictionFactorization (projA A B M)).app ((r1HomotopyFunctor A B M).obj ⟨W₀⟩)
  let f1 : (tFunctor A B M).obj ((r2Functor A B M).obj W) ≅
      (toDerivedCategory' (triDGA A B M)).obj (restrictScalars (projB A B M) (res2Obj W₀)) :=
    (tFunctor A B M).mapIso ((r2Functor A B M).mapIso eW.symm) ≪≫ e1
  let f3 : (sFunctor A B M).obj ((r1Functor A B M).obj W) ≅
      (toDerivedCategory' (triDGA A B M)).obj (restrictScalars (projA A B M) (res1Obj W₀)) :=
    (sFunctor A B M).mapIso ((r1Functor A B M).mapIso eW.symm) ≪≫ e3
  let δ₀ : (toDerivedCategory' (triDGA A B M)).obj (restrictScalars (projA A B M) (res1Obj W₀)) ⟶
      ((toDerivedCategory' (triDGA A B M)).obj (restrictScalars (projB A B M) (res2Obj W₀)))⟦(1 : ℤ)⟧ :=
    d.δ (cornerShortComplex_shortExact A B M W₀)
  refine ⟨f3.hom ≫ δ₀ ≫ (CategoryTheory.shiftFunctor _ (1 : ℤ)).map f1.inv, ?_⟩
  refine isomorphic_distinguished _ hdist0 _ ?_
  refine Triangle.isoMk _ _ f1 eW.symm f3 ?_ ?_ ?_
  · have hnat := (tAdjR2 A B M).counit.naturality eW.inv
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat
    change (tAdjR2 A B M).counit.app W ≫ eW.inv =
      f1.hom ≫ (toDerivedCategory' (triDGA A B M)).map (tr2Counit A B M W₀)
    rw [← hnat]
    change (tFunctor A B M).map ((r2Functor A B M).map eW.inv) ≫
        (tr2DerivedCounit A B M).app (QT.obj ⟨W₀⟩) =
      ((tFunctor A B M).map ((r2Functor A B M).map eW.inv) ≫
        (tFunctor A B M).map ((r2Factorization A B M).hom.app ⟨W₀⟩) ≫
        (derivedRestrictionFactorization (projB A B M)).hom.app _) ≫
        QT.map ((tr2HomotopyCounit A B M).app ⟨W₀⟩)
    rw [tr2DerivedCounit_app_Q, Category.assoc, Category.assoc]
  · have hnat := (r1AdjS A B M).unit.naturality eW.inv
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat
    change (r1AdjS A B M).unit.app W ≫ f3.hom =
      eW.inv ≫ QT.map ((r1sHomotopyUnit A B M).app ⟨W₀⟩)
    change (r1AdjS A B M).unit.app W ≫
        (sFunctor A B M).map ((r1Functor A B M).map eW.inv) ≫
        (sFunctor A B M).map ((r1Factorization A B M).hom.app ⟨W₀⟩) ≫
        (derivedRestrictionFactorization (projA A B M)).hom.app _ =
      eW.inv ≫ QT.map ((r1sHomotopyUnit A B M).app ⟨W₀⟩)
    rw [← Category.assoc ((r1AdjS A B M).unit.app W), ← hnat, Category.assoc]
    change eW.inv ≫ (r1sDerivedUnit A B M).app (QT.obj ⟨W₀⟩) ≫
        (sFunctor A B M).map ((r1Factorization A B M).hom.app ⟨W₀⟩) ≫
        (derivedRestrictionFactorization (projA A B M)).hom.app _ =
      eW.inv ≫ QT.map ((r1sHomotopyUnit A B M).app ⟨W₀⟩)
    rw [r1sDerivedUnit_app_Q]
    simp only [Category.assoc]
    rw [← Category.assoc ((sFunctor A B M).map ((r1Factorization A B M).inv.app ⟨W₀⟩)),
      ← (sFunctor A B M).map_comp, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app]
    exact congrArg (eW.inv ≫ ·) (Category.comp_id _)
  · change (f3.hom ≫ δ₀ ≫ (CategoryTheory.shiftFunctor _ (1 : ℤ)).map f1.inv) ≫
        (CategoryTheory.shiftFunctor _ (1 : ℤ)).map f1.hom =
      f3.hom ≫ δ₀
    simp only [Category.assoc]
    rw [← (CategoryTheory.shiftFunctor _ (1 : ℤ)).map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]

/-- `r₁(t V)` is zero for every `V : D(B)`. -/
lemma r1Functor_tFunctor_isZero (V : derivedCategory' B) :
    IsZero ((r1Functor A B M).obj ((tFunctor A B M).obj V)) := by
  let QB := (quasiIsomorphisms' B).Q
  let V₀ : DifferentialGradedModule B := (QB.objPreimage V).as
  let eV : QB.obj ⟨V₀⟩ ≅ V := QB.objObjPreimageIso V
  let eIso : (r1Functor A B M).obj ((tFunctor A B M).obj V) ≅
      (toDerivedCategory' A).obj (res1Obj (restrictScalars (projB A B M) V₀)) :=
    (r1Functor A B M).mapIso ((tFunctor A B M).mapIso eV.symm) ≪≫
      (r1Functor A B M).mapIso ((derivedRestrictionFactorization (projB A B M)).app ⟨V₀⟩) ≪≫
      (r1Factorization A B M).app ((restrictScalarsHomotopyFunctor (projB A B M)).obj ⟨V₀⟩)
  have hsub : Subsingleton (res1Obj (restrictScalars (projB A B M) V₀)).M := by
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    have hx : x.1 = 0 := by
      let x' : V₀.M := x.1
      have h : MulOpposite.op (0 : B.A) • x' = x' := x.2
      simpa using h.symm
    have hy : y.1 = 0 := by
      let y' : V₀.M := y.1
      have h : MulOpposite.op (0 : B.A) • y' = y' := y.2
      simpa using h.symm
    exact hx.trans hy.symm
  have hzeroMod : IsZero (res1Obj (restrictScalars (projB A B M) V₀)) := by
    rw [Limits.IsZero.iff_id_eq_zero]
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
    exact Subsingleton.elim _ _
  have hzeroD : IsZero ((toDerivedCategory' A).obj (res1Obj (restrictScalars (projB A B M) V₀))) := by
    rw [Limits.IsZero.iff_id_eq_zero]
    rw [← (toDerivedCategory' A).map_id, (Limits.IsZero.iff_id_eq_zero _).mp hzeroMod]
    change (quasiIsomorphisms' A).Q.map ((toHomotopyCategory A).map 0) = 0
    have h0 : (toHomotopyCategory A).map (0 : res1Obj (restrictScalars (projB A B M) V₀) ⟶
        res1Obj (restrictScalars (projB A B M) V₀)) = 0 := rfl
    rw [h0, (quasiIsomorphisms' A).Q.map_zero]
  exact hzeroD.of_iso eIso

/-- Orthogonality: `Hom_{D(T)}(t V, s U) = 0`. -/
lemma subsingleton_t_s (V : derivedCategory' B) (U : derivedCategory' A) :
    Subsingleton ((tFunctor A B M).obj V ⟶ (sFunctor A B M).obj U) := by
  have h0 : IsZero ((r1Functor A B M).obj ((tFunctor A B M).obj V)) :=
    r1Functor_tFunctor_isZero A B M V
  exact ⟨fun f g ↦ ((r1AdjS A B M).homEquiv ((tFunctor A B M).obj V) U).symm.injective
    (h0.eq_of_src _ _)⟩

/-- `r₂(s U)` is zero for every `U : D(A)`. -/
lemma r2Functor_sFunctor_isZero (U : derivedCategory' A) :
    IsZero ((r2Functor A B M).obj ((sFunctor A B M).obj U)) := by
  let QA := (quasiIsomorphisms' A).Q
  let U₀ : DifferentialGradedModule A := (QA.objPreimage U).as
  let eU : QA.obj ⟨U₀⟩ ≅ U := QA.objObjPreimageIso U
  let eIso : (r2Functor A B M).obj ((sFunctor A B M).obj U) ≅
      (toDerivedCategory' B).obj (res2Obj (restrictScalars (projA A B M) U₀)) :=
    (r2Functor A B M).mapIso ((sFunctor A B M).mapIso eU.symm) ≪≫
      (r2Functor A B M).mapIso ((derivedRestrictionFactorization (projA A B M)).app ⟨U₀⟩) ≪≫
      (r2Factorization A B M).app ((restrictScalarsHomotopyFunctor (projA A B M)).obj ⟨U₀⟩)
  have hsub : Subsingleton (res2Obj (restrictScalars (projA A B M) U₀)).M := by
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    have hx : x.1 = 0 := by
      let x' : U₀.M := x.1
      have h : MulOpposite.op (0 : A.A) • x' = x' := x.2
      simpa using h.symm
    have hy : y.1 = 0 := by
      let y' : U₀.M := y.1
      have h : MulOpposite.op (0 : A.A) • y' = y' := y.2
      simpa using h.symm
    exact hx.trans hy.symm
  have hzeroMod : IsZero (res2Obj (restrictScalars (projA A B M) U₀)) := by
    rw [Limits.IsZero.iff_id_eq_zero]
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
    exact Subsingleton.elim _ _
  have hzeroD : IsZero ((toDerivedCategory' B).obj (res2Obj (restrictScalars (projA A B M) U₀))) := by
    rw [Limits.IsZero.iff_id_eq_zero]
    rw [← (toDerivedCategory' B).map_id, (Limits.IsZero.iff_id_eq_zero _).mp hzeroMod]
    change (quasiIsomorphisms' B).Q.map ((toHomotopyCategory B).map 0) = 0
    have h0 : (toHomotopyCategory B).map (0 : res2Obj (restrictScalars (projA A B M) U₀) ⟶
        res2Obj (restrictScalars (projA A B M) U₀)) = 0 := rfl
    rw [h0, (quasiIsomorphisms' B).Q.map_zero]
  exact hzeroD.of_iso eIso

end CanonicalTriangle

/-! ### The `(A, T)`-bimodule `e₁ T` and the left adjoint `i : D(A) ⥤ D(T)` to `r₁` -/

section LeftAdjointI

/-- Carrier of the `(A, T)`-bimodule `e₁ T = A ⊕ M`. -/
@[ext]
structure E1Carrier where
  a : A.A
  m : M.rightModule.M

namespace E1Carrier

variable {A B M}

instance : Zero (E1Carrier A B M) := ⟨⟨0, 0⟩⟩
instance : Add (E1Carrier A B M) := ⟨fun x y ↦ ⟨x.a + y.a, x.m + y.m⟩⟩
instance : Neg (E1Carrier A B M) := ⟨fun x ↦ ⟨-x.a, -x.m⟩⟩
instance : Sub (E1Carrier A B M) := ⟨fun x y ↦ ⟨x.a - y.a, x.m - y.m⟩⟩
instance : SMul ℕ (E1Carrier A B M) := ⟨fun n x ↦ ⟨n • x.a, n • x.m⟩⟩
instance : SMul ℤ (E1Carrier A B M) := ⟨fun n x ↦ ⟨n • x.a, n • x.m⟩⟩
instance : SMul k (E1Carrier A B M) := ⟨fun c x ↦ ⟨c • x.a, c • x.m⟩⟩

@[simp] lemma zero_a : (0 : E1Carrier A B M).a = 0 := rfl
@[simp] lemma zero_m : (0 : E1Carrier A B M).m = 0 := rfl
@[simp] lemma add_a (x y : E1Carrier A B M) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_m (x y : E1Carrier A B M) : (x + y).m = x.m + y.m := rfl
@[simp] lemma neg_a (x : E1Carrier A B M) : (-x).a = -x.a := rfl
@[simp] lemma neg_m (x : E1Carrier A B M) : (-x).m = -x.m := rfl
@[simp] lemma sub_a (x y : E1Carrier A B M) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_m (x y : E1Carrier A B M) : (x - y).m = x.m - y.m := rfl
@[simp] lemma smul_a (c : k) (x : E1Carrier A B M) : (c • x).a = c • x.a := rfl
@[simp] lemma smul_m (c : k) (x : E1Carrier A B M) : (c • x).m = c • x.m := rfl
@[simp] lemma nsmul_a (n : ℕ) (x : E1Carrier A B M) : (n • x).a = n • x.a := rfl
@[simp] lemma nsmul_m (n : ℕ) (x : E1Carrier A B M) : (n • x).m = n • x.m := rfl
@[simp] lemma zsmul_a (n : ℤ) (x : E1Carrier A B M) : (n • x).a = n • x.a := rfl
@[simp] lemma zsmul_m (n : ℤ) (x : E1Carrier A B M) : (n • x).m = n • x.m := rfl

instance : AddCommGroup (E1Carrier A B M) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  nsmul := (· • ·)
  nsmul_zero _ := by ext <;> simp
  nsmul_succ _ _ := by ext <;> simp [add_smul]
  zsmul := (· • ·)
  zsmul_zero' _ := by ext <;> simp
  zsmul_succ' _ _ := by ext <;> simp [add_smul]
  zsmul_neg' _ _ := by
    ext
    · exact SubNegMonoid.zsmul_neg' _ _
    · exact SubNegMonoid.zsmul_neg' _ _

instance : Module k (E1Carrier A B M) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_smul]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [smul_add]
  add_smul _ _ _ := by ext <;> simp [add_smul]
  zero_smul _ := by ext <;> simp

/-- Right action of `T` on `E1Carrier A B M`: `(a, m) · (a', m', b') = (a a', a m' + m b')`. -/
instance : SMul (triDGA A B M).Aᵐᵒᵖ (E1Carrier A B M) where
  smul t x :=
    ⟨x.a * t.unop.a, leftAct x.a t.unop.m + MulOpposite.op t.unop.b • x.m⟩

@[simp] lemma rsmul_a (t : (triDGA A B M).A) (x : E1Carrier A B M) :
    (MulOpposite.op t • x).a = x.a * t.a := rfl

@[simp] lemma rsmul_m (t : (triDGA A B M).A) (x : E1Carrier A B M) :
    (MulOpposite.op t • x).m = leftAct x.a t.m + MulOpposite.op t.b • x.m := rfl

instance : Module (triDGA A B M).Aᵐᵒᵖ (E1Carrier A B M) where
  one_smul x := by
    ext
    · change x.a * 1 = x.a; exact mul_one _
    · change leftAct x.a (0 : M.rightModule.M) + MulOpposite.op (1 : B.A) • x.m = x.m
      simp
  mul_smul t₁ t₂ x := by
    ext
    · change x.a * (t₂.unop.a * t₁.unop.a) = (x.a * t₂.unop.a) * t₁.unop.a
      exact (mul_assoc _ _ _).symm
    · change leftAct x.a (leftAct t₂.unop.a t₁.unop.m + MulOpposite.op t₁.unop.b • t₂.unop.m) +
        MulOpposite.op (t₂.unop.b * t₁.unop.b) • x.m =
        leftAct (x.a * t₂.unop.a) t₁.unop.m +
          MulOpposite.op t₁.unop.b • (leftAct x.a t₂.unop.m + MulOpposite.op t₂.unop.b • x.m)
      rw [leftAct_add_right, leftAct_mul, leftAct_commutes_right, smul_add, ← mul_smul,
        ← MulOpposite.op_mul, add_assoc]
  smul_zero t := by
    ext
    · change (0 : A.A) * t.unop.a = 0; exact zero_mul _
    · change leftAct (0 : A.A) t.unop.m + MulOpposite.op t.unop.b • (0 : M.rightModule.M) = 0
      simp
  smul_add t x y := by
    ext
    · change (x.a + y.a) * t.unop.a = x.a * t.unop.a + y.a * t.unop.a; exact add_mul _ _ _
    · change leftAct (x.a + y.a) t.unop.m + MulOpposite.op t.unop.b • (x.m + y.m) =
        (leftAct x.a t.unop.m + MulOpposite.op t.unop.b • x.m) +
        (leftAct y.a t.unop.m + MulOpposite.op t.unop.b • y.m)
      rw [leftAct_add_left, smul_add]
      abel
  add_smul t₁ t₂ x := by
    ext
    · change x.a * (t₁.unop.a + t₂.unop.a) = x.a * t₁.unop.a + x.a * t₂.unop.a; exact mul_add _ _ _
    · change leftAct x.a (t₁.unop.m + t₂.unop.m) +
        MulOpposite.op (t₁.unop.b + t₂.unop.b) • x.m =
        (leftAct x.a t₁.unop.m + MulOpposite.op t₁.unop.b • x.m) +
        (leftAct x.a t₂.unop.m + MulOpposite.op t₂.unop.b • x.m)
      rw [leftAct_add_right, MulOpposite.op_add, add_smul]
      abel
  zero_smul x := by
    ext
    · change x.a * 0 = 0; exact mul_zero _
    · change leftAct x.a (0 : M.rightModule.M) + MulOpposite.op (0 : B.A) • x.m = 0
      simp

instance : IsScalarTower k (triDGA A B M).Aᵐᵒᵖ (E1Carrier A B M) where
  smul_assoc c t x := by
    ext
    · change x.a * (c • t.unop.a) = c • (x.a * t.unop.a); exact mul_smul_comm c _ _
    · change leftAct x.a (c • t.unop.m) + MulOpposite.op (c • t.unop.b) • x.m =
        c • (leftAct x.a t.unop.m + MulOpposite.op t.unop.b • x.m)
      rw [leftAct_smul_right, MulOpposite.op_smul, smul_assoc, smul_add]

/-- Degree-`n` submodule of `E1Carrier A B M`. -/
def grading (A B : DifferentialGradedAlgebra.{u, u} k) (M : DifferentialGraded.Bimodule A B)
    (n : ℤ) : Submodule k (E1Carrier A B M) where
  carrier := {x | x.a ∈ A.grading n ∧ x.m ∈ M.rightModule.grading n}
  add_mem' hx hy := ⟨(A.grading n).add_mem hx.1 hy.1, (M.rightModule.grading n).add_mem hx.2 hy.2⟩
  zero_mem' := ⟨(A.grading n).zero_mem, (M.rightModule.grading n).zero_mem⟩
  smul_mem' c _ hx := ⟨(A.grading n).smul_mem c hx.1, (M.rightModule.grading n).smul_mem c hx.2⟩

/-- Direct sum decomposition of `E1Carrier A B M`. -/
@[instance_reducible]
def decomp (A B : DifferentialGradedAlgebra.{u, u} k) (M : DifferentialGraded.Bimodule A B) :
    DirectSum.Decomposition (grading A B M) where
  decompose' x :=
    DirectSum.map (fun n ↦
      { toFun := fun a ↦ ⟨⟨a.1, 0⟩, a.2, (M.rightModule.grading n).zero_mem⟩
        map_add' := fun _ _ ↦ by ext <;> simp
        map_zero' := by ext <;> simp })
      (DirectSum.decompose A.grading x.a) +
    DirectSum.map (fun n ↦
      { toFun := fun m ↦ ⟨⟨0, m.1⟩, (A.grading n).zero_mem, m.2⟩
        map_add' := fun _ _ ↦ by ext <;> simp
        map_zero' := by ext <;> simp })
      (DirectSum.decompose M.rightModule.grading x.m)
  left_inv x := by
    have h1 : ∀ y : ⨁ n, A.grading n,
        DirectSum.coeAddMonoidHom (grading A B M)
          (DirectSum.map (fun n ↦
            { toFun := fun a ↦ ⟨⟨a.1, 0⟩, a.2, (M.rightModule.grading n).zero_mem⟩
              map_add' := fun _ _ ↦ by ext <;> simp
              map_zero' := by ext <;> simp }) y) =
          ⟨DirectSum.coeAddMonoidHom A.grading y, 0⟩ := by
      intro y
      induction y using DirectSum.induction_on with
      | zero => simp; rfl
      | of n a => simp
      | add y₁ y₂ h₁ h₂ => simp [map_add, h₁, h₂]; ext <;> simp
    have h2 : ∀ y : ⨁ n, M.rightModule.grading n,
        DirectSum.coeAddMonoidHom (grading A B M)
          (DirectSum.map (fun n ↦
            { toFun := fun m ↦ ⟨⟨0, m.1⟩, (A.grading n).zero_mem, m.2⟩
              map_add' := fun _ _ ↦ by ext <;> simp
              map_zero' := by ext <;> simp }) y) =
          ⟨0, DirectSum.coeAddMonoidHom M.rightModule.grading y⟩ := by
      intro y
      induction y using DirectSum.induction_on with
      | zero => simp; rfl
      | of n m => simp
      | add y₁ y₂ h₁ h₂ => simp [map_add, h₁, h₂]; ext <;> simp
    rw [map_add, h1, h2]
    have ha : DirectSum.coeAddMonoidHom A.grading (DirectSum.decompose A.grading x.a) = x.a :=
      DirectSum.Decomposition.left_inv (ℳ := A.grading) x.a
    have hm : DirectSum.coeAddMonoidHom M.rightModule.grading
        (DirectSum.decompose M.rightModule.grading x.m) = x.m :=
      DirectSum.Decomposition.left_inv (ℳ := M.rightModule.grading) x.m
    rw [ha, hm]
    ext <;> simp
  right_inv y := by
    induction y using DirectSum.induction_on with
    | zero => simp [DirectSum.decompose_zero]
    | of n x =>
      have ha : DirectSum.decompose A.grading x.1.a =
          DirectSum.of (fun i ↦ A.grading i) n ⟨x.1.a, x.2.1⟩ :=
        DirectSum.decompose_of_mem A.grading x.2.1
      have hm : DirectSum.decompose M.rightModule.grading x.1.m =
          DirectSum.of (fun i ↦ M.rightModule.grading i) n ⟨x.1.m, x.2.2⟩ :=
        DirectSum.decompose_of_mem M.rightModule.grading x.2.2
      simp only [DirectSum.coeAddMonoidHom_of, ha, hm, DirectSum.map_of]
      rw [← map_add]
      congr 1
      ext <;> simp
    | add y₁ y₂ h₁ h₂ =>
      simp only [map_add, add_a, add_m]
      rw [DirectSum.decompose_add, DirectSum.decompose_add, map_add, map_add, add_add_add_comm]
      exact congrArg₂ (· + ·) h₁ h₂

/-- Differential on `E1Carrier A B M`: `d(a, m) = (d a, d m)`. -/
def diff (A B : DifferentialGradedAlgebra.{u, u} k) (M : DifferentialGraded.Bimodule A B) :
    E1Carrier A B M →ₗ[k] E1Carrier A B M where
  toFun x := ⟨A.d x.a, M.rightModule.d x.m⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] lemma diff_a (x : E1Carrier A B M) : (diff A B M x).a = A.d x.a := rfl
@[simp] lemma diff_m (x : E1Carrier A B M) : (diff A B M x).m = M.rightModule.d x.m := rfl

end E1Carrier

/-- Right dg `T`-module `e₁ T = A ⊕ M`. -/
@[reducible]
def e1RightMod : DifferentialGradedModule (triDGA A B M) where
  M := E1Carrier A B M
  grading := E1Carrier.grading A B M
  decomposition := E1Carrier.decomp A B M
  smul_mem n₁ n₂ x t hx ht := by
    refine ⟨?_, ?_⟩
    · change x.a * t.a ∈ A.grading (n₁ + n₂)
      exact SetLike.mul_mem_graded hx.1 ht.1
    · change leftAct x.a t.m + MulOpposite.op t.b • x.m ∈ M.rightModule.grading (n₁ + n₂)
      exact (M.rightModule.grading (n₁ + n₂)).add_mem
        (leftAct_mem hx.1 ht.2.1) (M.rightModule.smul_mem n₁ n₂ x.m t.b hx.2 ht.2.2)
  d := E1Carrier.diff A B M
  d_comp_d := LinearMap.ext fun x ↦ by
    ext
    · exact LinearMap.congr_fun A.d_comp_d x.a
    · exact LinearMap.congr_fun M.rightModule.d_comp_d x.m
  d_mem n x hx := ⟨A.d_mem n x.a hx.1, M.rightModule.d_mem n x.m hx.2⟩
  leibniz n₁ n₂ x t hx ht := by
    ext
    · change A.d (x.a * t.a) = A.d x.a * t.a + (n₁.negOnePow : ℤ) • (x.a * A.d t.a)
      exact A.leibniz n₁ n₂ x.a t.a hx.1 ht.1
    · change M.rightModule.d (leftAct x.a t.m + MulOpposite.op t.b • x.m) =
        (leftAct (A.d x.a) t.m + MulOpposite.op t.b • M.rightModule.d x.m) +
        (n₁.negOnePow : ℤ) • (leftAct x.a (M.rightModule.d t.m) + MulOpposite.op (B.d t.b) • x.m)
      rw [map_add, leftAct_leibniz hx.1 t.m, M.rightModule.leibniz n₁ n₂ x.m t.b hx.2 ht.2.2,
        smul_add]
      abel

/-- Left dg `A`-module structure on `e₁ T = A ⊕ M`. -/
def e1LeftMod : DifferentialGraded.LeftModule A := by
  letI : SMul A.A (E1Carrier A B M) := ⟨fun a x ↦ ⟨a * x.a, leftAct a x.m⟩⟩
  letI : Module A.A (E1Carrier A B M) :=
    { one_smul := fun x ↦ by ext; exact one_mul _; exact leftAct_one x.m
      mul_smul := fun a₁ a₂ x ↦ by
        ext
        · exact mul_assoc _ _ _
        · exact leftAct_mul a₁ a₂ x.m
      smul_zero := fun a ↦ by ext; exact mul_zero _; exact leftAct_zero_right a
      smul_add := fun a x y ↦ by ext; exact mul_add _ _ _; exact leftAct_add_right a x.m y.m
      add_smul := fun a₁ a₂ x ↦ by ext; exact add_mul _ _ _; exact leftAct_add_left a₁ a₂ x.m
      zero_smul := fun x ↦ by ext; exact zero_mul _; exact leftAct_zero_left x.m }
  haveI : IsScalarTower k A.A (E1Carrier A B M) :=
    IsScalarTower.of_algebraMap_smul fun c x ↦ by
      ext
      · exact (Algebra.smul_def c x.a).symm
      · change leftAct (algebraMap k A.A c) x.m = c • x.m
        rw [Algebra.algebraMap_eq_smul_one, leftAct_smul_left, leftAct_one]
  exact
    { M := E1Carrier A B M
      grading := E1Carrier.grading A B M
      decomposition := E1Carrier.decomp A B M
      smul_mem := fun m n a x ha hx ↦ ⟨SetLike.mul_mem_graded ha hx.1, leftAct_mem ha hx.2⟩
      d := E1Carrier.diff A B M
      d_comp_d := LinearMap.ext fun x ↦ by
        ext
        · exact LinearMap.congr_fun A.d_comp_d x.a
        · exact LinearMap.congr_fun M.rightModule.d_comp_d x.m
      d_mem := fun n x hx ↦ ⟨A.d_mem n x.a hx.1, M.rightModule.d_mem n x.m hx.2⟩
      leibniz := fun m n a x ha hx ↦ by
        ext
        · exact A.leibniz m n a x.a ha hx.1
        · exact leftAct_leibniz ha x.m }

/-- Left multiplication by `a ∈ A` on `e₁ T` as a `k`-linear map. -/
def e1LeftMulₗ (a : A.A) : E1Carrier A B M →ₗ[k] E1Carrier A B M where
  toFun x := ⟨a * x.a, leftAct a x.m⟩
  map_add' _ _ := by ext; exact mul_add _ _ _; exact leftAct_add_right a _ _
  map_smul' c x := by ext; exact mul_smul_comm c _ _; exact leftAct_smul_right c a x.m

/-- Left multiplication by homogeneous `a ∈ A.grading n` as a homogeneous right `T`-linear map. -/
def e1LeftMul {n : ℤ} (a : A.grading n) :
    HomogeneousMap (triDGA A B M) (e1RightMod A B M) (e1RightMod A B M) n :=
  ⟨e1LeftMulₗ A B M a.1, by
    rw [mem_homogeneousMapSubmodule]
    refine ⟨fun i (x : E1Carrier A B M) hx ↦ ?_, fun t (x : E1Carrier A B M) ↦ ?_⟩
    · rw [add_comm i n]
      exact ⟨SetLike.mul_mem_graded a.2 hx.1, leftAct_mem a.2 hx.2⟩
    · ext
      · change a.1 * (x.a * t.a) = (a.1 * x.a) * t.a; exact (mul_assoc _ _ _).symm
      · change leftAct a.1 (leftAct x.a t.m + MulOpposite.op t.b • x.m) =
          leftAct (a.1 * x.a) t.m + MulOpposite.op t.b • leftAct a.1 x.m
        rw [leftAct_add_right, leftAct_mul, leftAct_commutes_right]⟩

/-- Bimodule structure on `e₁ T` making it a dg `(A, T)`-bimodule. -/
def e1BimoduleStructure : BimoduleStructure A (triDGA A B M) (e1RightMod A B M) :=
  ⟨DifferentialGraded.LeftModule.leftAction A (e1LeftMod A B M)
      (e1RightMod A B M).toCochainComplex (Iso.refl _),
    fun n a ↦ ⟨e1LeftMul A B M a, fun p x ↦ by
      exact congrArg Subtype.val
        (DifferentialGraded.LeftModule.leftAction_apply A (e1LeftMod A B M)
          (e1RightMod A B M).toCochainComplex (Iso.refl _) n p a x)⟩⟩

/-- The dg `(A, T)`-bimodule `e₁ T`. -/
def e1Bimodule : DifferentialGraded.Bimodule A (triDGA A B M) where
  rightModule := e1RightMod A B M
  leftAction := e1BimoduleStructure A B M

/-- Embedding `E1Carrier A B M → (triDGA A B M).A` sending `(a, m) ↦ (a, m, 0)`. -/
def mkTri1 (x : E1Carrier A B M) : (triDGA A B M).A := ⟨x.a, x.m, 0⟩

@[simp] lemma mkTri1_a (x : E1Carrier A B M) : (mkTri1 A B M x).a = x.a := rfl
@[simp] lemma mkTri1_m (x : E1Carrier A B M) : (mkTri1 A B M x).m = x.m := rfl
@[simp] lemma mkTri1_b (x : E1Carrier A B M) : (mkTri1 A B M x).b = 0 := rfl

@[simp] lemma tri_d_a (t : (triDGA A B M).A) : ((triDGA A B M).d t).a = A.d t.a := rfl
@[simp] lemma tri_d_m (t : (triDGA A B M).A) : ((triDGA A B M).d t).m = M.rightModule.d t.m := rfl
@[simp] lemma tri_d_b (t : (triDGA A B M).A) : ((triDGA A B M).d t).b = B.d t.b := rfl

/-- Element `(1_A, 0)` of `e₁ T`, generating `e₁ T` as a right `T`-module. -/
def e1Gen : E1Carrier A B M := ⟨1, 0⟩

lemma e1Gen_mem : e1Gen A B M ∈ (e1RightMod A B M).grading 0 :=
  ⟨SetLike.one_mem_graded A.grading, (M.rightModule.grading 0).zero_mem⟩

lemma e1Gen_smul_eq (x : E1Carrier A B M) :
    MulOpposite.op (mkTri1 A B M x) • e1Gen A B M = x := by
  ext
  · change 1 * x.a = x.a; exact one_mul _
  · change leftAct (1 : A.A) x.m + MulOpposite.op (0 : B.A) • (0 : M.rightModule.M) = x.m
    simp

lemma e1Gen_smul_e1 : MulOpposite.op (e1 A B M) • e1Gen A B M = e1Gen A B M := by
  ext
  · change (1 : A.A) * 1 = 1; exact one_mul 1
  · change leftAct (1 : A.A) (0 : M.rightModule.M) +
      MulOpposite.op (0 : B.A) • (0 : M.rightModule.M) = 0
    simp

/-- Degree-`n` homogeneous `T`-linear maps `e₁ T → W` correspond to `(W e₁)_n`. -/
def e1HomogeneousEquiv (W : DifferentialGradedModule (triDGA A B M)) (n : ℤ) :
    (res1Obj W).grading n ≃ₗ[k] HomogeneousMap (triDGA A B M) (e1RightMod A B M) W n :=
  LinearEquiv.ofLinearMap
    { toFun := fun w ↦
        ⟨{ toFun := fun (x : E1Carrier A B M) ↦ MulOpposite.op (mkTri1 A B M x) • w.1.1
           map_add' := fun (x y : E1Carrier A B M) ↦ by
             have hadd : mkTri1 A B M (x + y) = mkTri1 A B M x + mkTri1 A B M y := by
               apply tri_ext <;> simp
             rw [hadd, MulOpposite.op_add, add_smul]
           map_smul' := fun c (x : E1Carrier A B M) ↦ by
             have hsm : mkTri1 A B M (c • x) = c • mkTri1 A B M x := by
               apply tri_ext <;> simp
             rw [RingHom.id_apply, hsm, MulOpposite.op_smul, smul_assoc] },
          by
            rw [mem_homogeneousMapSubmodule]
            refine ⟨fun i (x : E1Carrier A B M) hx ↦ ?_, fun t (x : E1Carrier A B M) ↦ ?_⟩
            · rw [add_comm i n]
              exact W.smul_mem n i w.1.1 (mkTri1 A B M x) w.2
                ⟨hx.1, hx.2, (B.grading i).zero_mem⟩
            · change MulOpposite.op (mkTri1 A B M (MulOpposite.op t • x)) • w.1.1 =
                MulOpposite.op t • (MulOpposite.op (mkTri1 A B M x) • w.1.1)
              rw [← mul_smul, ← MulOpposite.op_mul]
              have hmul : mkTri1 A B M x * t = mkTri1 A B M (MulOpposite.op t • x) := by
                apply tri_ext <;> simp
              rw [hmul]⟩
      map_add' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ smul_add _ _ _
      map_smul' := fun c _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ smul_comm _ c _ }
    { toFun := fun f ↦
        ⟨⟨f.1 (e1Gen A B M), by
            change MulOpposite.op (e1 A B M) • f.1 (e1Gen A B M) = f.1 (e1Gen A B M)
            rw [← f.2.2 (e1 A B M) (e1Gen A B M), e1Gen_smul_e1]⟩,
          show f.1 (e1Gen A B M) ∈ W.grading n from by
            simpa only [zero_add] using f.2.1 0 (e1Gen A B M) (e1Gen_mem A B M)⟩
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl) }
    (LinearMap.ext fun f ↦ Subtype.ext <| LinearMap.ext fun (x : E1Carrier A B M) ↦ by
      change MulOpposite.op (mkTri1 A B M x) • f.1 (e1Gen A B M) = f.1 x
      rw [← f.2.2 (mkTri1 A B M x) (e1Gen A B M), e1Gen_smul_eq])
    (LinearMap.ext fun w ↦ Subtype.ext <| Subtype.ext <| by
      change MulOpposite.op (e1 A B M) • w.1.1 = w.1.1
      exact w.1.2)

/-- `res1Obj W` presents the internal hom `Hom^•_T(e₁ T, W)` as a right dg `A`-module. -/
def e1HomModuleData (W : DifferentialGradedModule (triDGA A B M)) :
    HomModuleData A (triDGA A B M) (e1RightMod A B M) W (e1BimoduleStructure A B M) where
  module := res1Obj W
  homogeneousEquiv := e1HomogeneousEquiv A B M W
  map_d n f := Subtype.ext <| LinearMap.ext fun (x : E1Carrier A B M) ↦ by
    have hd : (triDGA A B M).d (mkTri1 A B M x) = mkTri1 A B M (E1Carrier.diff A B M x) := by
      apply tri_ext <;> simp
    have hleib := W.leibniz_apply n f.1.1 f.2 (mkTri1 A B M x)
    rw [hd, ← Int.cast_smul_eq_zsmul k, DifferentialGraded.intCast_negOnePow] at hleib
    change MulOpposite.op (mkTri1 A B M x) • W.d f.1.1 =
      W.d (MulOpposite.op (mkTri1 A B M x) • f.1.1) -
      DifferentialGraded.gradedSign k n •
        (MulOpposite.op (mkTri1 A B M (E1Carrier.diff A B M x)) • f.1.1)
    rw [hleib, add_sub_cancel_right]
  map_smul n m p f a x := by
    have hact : ((show (e1RightMod A B M).grading (p + m) from
        ((e1BimoduleStructure A B M).val.action m a).v p (p + m) (by omega) x) :
          E1Carrier A B M) = ⟨a.1 * x.1.a, leftAct a.1 x.1.m⟩ :=
      congrArg Subtype.val
        (DifferentialGraded.LeftModule.leftAction_apply A (e1LeftMod A B M)
          (e1RightMod A B M).toCochainComplex (Iso.refl _) m p a x)
    rw [hact]
    change MulOpposite.op (mkTri1 A B M x.1) •
        (MulOpposite.op (inlA A B M a.1) • f.1.1) =
      MulOpposite.op (mkTri1 A B M ⟨a.1 * x.1.a, leftAct a.1 x.1.m⟩) • f.1.1
    rw [← mul_smul, ← MulOpposite.op_mul]
    have hmul : inlA A B M a.1 * mkTri1 A B M x.1 =
        mkTri1 A B M ⟨a.1 * x.1.a, leftAct a.1 x.1.m⟩ := by
      apply tri_ext <;> simp
    rw [hmul]

/-- Natural isomorphism `homModuleFunctor (e₁ T) ≅ res1Mod` on dg modules. -/
def homModuleFunctorE1Iso :
    homModuleFunctor A (triDGA A B M) (e1RightMod A B M) (e1BimoduleStructure A B M) ≅
      res1Mod A B M :=
  NatIso.ofComponents
    (fun W ↦ HomModuleData.compare
      (homModulePresentation A (triDGA A B M) (e1RightMod A B M) (e1BimoduleStructure A B M) W)
      (e1HomModuleData A B M W))
    (fun {W₁ W₂} f ↦ Hom.ext_of_grading fun n g ↦ by
      let P₁ := homModulePresentation A (triDGA A B M) (e1RightMod A B M) (e1BimoduleStructure A B M) W₁
      let P₂ := homModulePresentation A (triDGA A B M) (e1RightMod A B M) (e1BimoduleStructure A B M) W₂
      let D₁ := e1HomModuleData A B M W₁
      let D₂ := e1HomModuleData A B M W₂
      let g' : P₁.module.grading n := ⟨g.1, g.2⟩
      have h1 : ((P₁.homogeneousEquiv n g').1 (e1Gen A B M)) =
          ((HomModuleData.compareHom P₁ D₁).toFun g'.1).1 :=
        congrArg Subtype.val (HomModuleData.compareHom_apply_grading P₁ D₁ n g').symm
      have hmap : ((homModuleFunctor A (triDGA A B M) (e1RightMod A B M)
          (e1BimoduleStructure A B M)).map f).toFun g'.1 =
        ((P₂.homogeneousEquiv (0 + n)).symm
          (homogeneousMapComp (triDGA A B M) (rfl : (0 : ℤ) + n = 0 + n)
            (cocycleOfHom (triDGA A B M) f).1 (P₁.homogeneousEquiv n g'))).1 :=
        homPostcompHomogeneousMap_apply A (triDGA A B M) (e1RightMod A B M)
          (e1BimoduleStructure A B M) P₁ P₂ 0 n (cocycleOfHom (triDGA A B M) f).1 g'
      apply Subtype.ext
      change ((HomModuleData.compareHom P₂ D₂).toFun
          (((homModuleFunctor A (triDGA A B M) (e1RightMod A B M)
            (e1BimoduleStructure A B M)).map f).toFun g'.1)).1 =
        f.toFun (((HomModuleData.compareHom P₁ D₁).toFun g'.1).1)
      rw [hmap]
      have h2 := congrArg Subtype.val
        (HomModuleData.compareHom_apply_grading P₂ D₂ (0 + n)
          ((P₂.homogeneousEquiv (0 + n)).symm
            (homogeneousMapComp (triDGA A B M) (rfl : (0 : ℤ) + n = 0 + n)
              (cocycleOfHom (triDGA A B M) f).1 (P₁.homogeneousEquiv n g')))).symm
      rw [← h2]
      change ((P₂.homogeneousEquiv (0 + n)
        ((P₂.homogeneousEquiv (0 + n)).symm
          (homogeneousMapComp (triDGA A B M) (rfl : (0 : ℤ) + n = 0 + n)
            (cocycleOfHom (triDGA A B M) f).1 (P₁.homogeneousEquiv n g')))).1 (e1Gen A B M)) =
        f.toFun (((HomModuleData.compareHom P₁ D₁).toFun g'.1).1)
      rw [LinearEquiv.apply_symm_apply, homogeneousMapComp_val, cocycleOfHom_val]
      exact congrArg f.toFun h1)

/-- Identification of internal Hom out of `e₁ T` with `r₁` on homotopy categories. -/
def homHomotopyFunctorE1Iso :
    homHomotopyCategoryFunctor A (triDGA A B M) (e1RightMod A B M) (e1BimoduleStructure A B M) ≅
      r1HomotopyFunctor A B M :=
  CategoryTheory.Quotient.natIsoLift _
    (homHomotopyDescent (e1RightMod A B M) (e1BimoduleStructure A B M) ≪≫
      Functor.isoWhiskerRight (homModuleFunctorE1Iso A B M) (toHomotopyCategory A) ≪≫
      (r1HomotopyFunctorIso A B M).symm)

/-- Factorization of `homToDerivedCategory` out of `e₁ T` through `r1Functor`. -/
def e1HomFactorization :
    (quasiIsomorphisms' (triDGA A B M)).Q ⋙ r1Functor A B M ≅
      homToDerivedCategory A (triDGA A B M) (e1RightMod A B M) (e1BimoduleStructure A B M) :=
  r1Factorization A B M ≪≫
    (Functor.isoWhiskerRight (homHomotopyFunctorE1Iso A B M) (quasiIsomorphisms' A).Q).symm

/-- Left adjoint `i : D(A) ⥤ D(T)` defined by `(-) ⊗^L_A e₁ T`. -/
abbrev iFunctor : derivedCategory' A ⥤ derivedCategory' (triDGA A B M) :=
  derivedTensorFunctor (e1Bimodule A B M)

/-- Derived adjunction `i ⊣ r₁`. -/
def iAdjR1 : iFunctor A B M ⊣ r1Functor A B M :=
  (derivedTensorFunctor_adj_derivedHomFunctor (e1Bimodule A B M)).ofNatIsoRight
    (DerivedHomData.functorIsoOfFactorization A (triDGA A B M)
      (e1RightMod A B M) (e1BimoduleStructure A B M)
      (derivedHomData A (triDGA A B M) (e1RightMod A B M) (e1BimoduleStructure A B M))
      (e1HomFactorization A B M))

/-- Orthogonality: `Hom_{D(T)}(i U, t V) = 0`. -/
lemma subsingleton_i_t (U : derivedCategory' A) (V : derivedCategory' B) :
    Subsingleton ((iFunctor A B M).obj U ⟶ (tFunctor A B M).obj V) := by
  have h0 : IsZero ((r1Functor A B M).obj ((tFunctor A B M).obj V)) :=
    r1Functor_tFunctor_isZero A B M V
  have : Subsingleton (U ⟶ (r1Functor A B M).obj ((tFunctor A B M).obj V)) :=
    ⟨fun f g ↦ h0.eq_of_tgt f g⟩
  exact ((iAdjR1 A B M).homEquiv U ((tFunctor A B M).obj V)).injective.subsingleton

/-! ### Retracts of `T = e₁ T ⊕ t(B)` and compactness preservation -/

/-- `e₁ T` is a retract of `regularModule T` as a right dg `T`-module. -/
def e1RightModRetractRegular : Retract (e1RightMod A B M) (regularModule (triDGA A B M)) where
  i :=
    { toFun :=
        { toFun := mkTri1 A B M
          map_add' := fun _ _ ↦ by apply tri_ext <;> simp
          map_smul' := fun _ _ ↦ by apply tri_ext <;> simp }
      map_smul := fun x t ↦ by apply tri_ext <;> simp
      map_grading := fun n x hx ↦ ⟨hx.1, hx.2, (B.grading n).zero_mem⟩
      map_d := LinearMap.ext fun x ↦ by apply tri_ext <;> simp }
  r :=
    { toFun :=
        { toFun := fun (t : (triDGA A B M).A) ↦ (⟨t.a, t.m⟩ : E1Carrier A B M)
          map_add' := fun _ _ ↦ by ext <;> rfl
          map_smul' := fun _ _ ↦ by ext <;> rfl }
      map_smul := fun _ _ ↦ by ext <;> rfl
      map_grading := fun _ _ ht ↦ ⟨ht.1, ht.2.1⟩
      map_d := LinearMap.ext fun _ ↦ by ext <;> rfl }
  retract := DifferentialGradedModule.Hom.ext <| LinearMap.ext fun (_ : E1Carrier A B M) ↦ by
    ext <;> rfl

/-- `t₀(B)` is a retract of `regularModule T` as a right dg `T`-module. -/
def tRegularBRetractRegular :
    Retract (restrictScalars (projB A B M) (regularModule B)) (regularModule (triDGA A B M)) where
  i :=
    { toFun :=
        { toFun := fun (b : B.A) ↦ inrB A B M b
          map_add' := fun _ _ ↦ by apply tri_ext <;> simp
          map_smul' := fun _ _ ↦ by apply tri_ext <;> simp }
      map_smul := fun (b : B.A) t ↦ by apply tri_ext <;> simp; rfl
      map_grading := fun n b hb ↦ ⟨(A.grading n).zero_mem, (M.rightModule.grading n).zero_mem, hb⟩
      map_d := LinearMap.ext fun (b : B.A) ↦ by apply tri_ext <;> simp; rfl }
  r :=
    { toFun :=
        { toFun := fun t ↦ t.b
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ ht ↦ ht.2.2
      map_d := rfl }
  retract := DifferentialGradedModule.Hom.ext <| LinearMap.ext fun _ ↦ rfl

/-- `i(A) ≅ e₁ T` in `D(T)`. -/
def iFunctor_regularA_iso :
    (iFunctor A B M).obj ((toDerivedCategory' A).obj (regularModule A)) ≅
      (toDerivedCategory' (triDGA A B M)).obj (e1RightMod A B M) :=
  derivedTensorIsoOfLeftOrthogonal (e1Bimodule A B M) (regularModule A)
    (leftOrthogonal_acyclic_toHomotopyCategory_regularModule A)
    (tensorRegularIso (e1Bimodule A B M)).val

/-- `i(A)` is compact in `D(T)`. -/
lemma isCompactObject_i_regularA :
    IsCompactObject.{u} ((iFunctor A B M).obj ((toDerivedCategory' A).obj (regularModule A))) := by
  have hreg : IsCompactObject.{u} ((toDerivedCategory' (triDGA A B M)).obj
      (regularModule (triDGA A B M))) :=
    isCompactObject_q_regularModule (triDGA A B M)
  have he1 : IsCompactObject.{u} ((toDerivedCategory' (triDGA A B M)).obj (e1RightMod A B M)) :=
    isCompactObject_of_retract hreg
      ((toDerivedCategory' (triDGA A B M)).map (e1RightModRetractRegular A B M).i)
      ((toDerivedCategory' (triDGA A B M)).map (e1RightModRetractRegular A B M).r)
      (by rw [← (toDerivedCategory' (triDGA A B M)).map_comp,
          (e1RightModRetractRegular A B M).retract,
          (toDerivedCategory' (triDGA A B M)).map_id])
  exact isCompactObject_of_iso (iFunctor_regularA_iso A B M) he1

/-- `t(B)` is compact in `D(T)`. -/
lemma isCompactObject_t_regularB :
    IsCompactObject.{u} ((tFunctor A B M).obj ((toDerivedCategory' B).obj (regularModule B))) := by
  have hreg : IsCompactObject.{u} ((toDerivedCategory' (triDGA A B M)).obj
      (regularModule (triDGA A B M))) :=
    isCompactObject_q_regularModule (triDGA A B M)
  have ht0 : IsCompactObject.{u} ((toDerivedCategory' (triDGA A B M)).obj
      (restrictScalars (projB A B M) (regularModule B))) :=
    isCompactObject_of_retract hreg
      ((toDerivedCategory' (triDGA A B M)).map (tRegularBRetractRegular A B M).i)
      ((toDerivedCategory' (triDGA A B M)).map (tRegularBRetractRegular A B M).r)
      (by rw [← (toDerivedCategory' (triDGA A B M)).map_comp,
          (tRegularBRetractRegular A B M).retract,
          (toDerivedCategory' (triDGA A B M)).map_id])
  exact isCompactObject_of_iso
    ((derivedRestrictionFactorization (projB A B M)).app ((toHomotopyCategory B).obj (regularModule B)))
    ht0

/-- `i : D(A) ⥤ D(T)` preserves compact objects. -/
lemma isCompactObject_iFunctor {U : derivedCategory' A} (hU : IsCompactObject.{u} U) :
    IsCompactObject.{u} ((iFunctor A B M).obj U) := by
  exact isCompactObject_map_of_regular (iFunctor A B M) (isCompactObject_i_regularA A B M) hU

/-- `t : D(B) ⥤ D(T)` preserves compact objects. -/
lemma isCompactObject_tFunctor {V : derivedCategory' B} (hV : IsCompactObject.{u} V) :
    IsCompactObject.{u} ((tFunctor A B M).obj V) := by
  exact isCompactObject_map_of_regular (tFunctor A B M) (isCompactObject_t_regularB A B M) hV

end LeftAdjointI

end GorensteinSymmetry.Part5.Triangular
