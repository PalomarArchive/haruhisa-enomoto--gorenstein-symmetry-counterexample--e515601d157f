module

public import GorensteinSymmetry.DG.TriangleHom
public import GorensteinSymmetry.Part5.TriangularSerre
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # Shifted Hom spaces and orthogonality to a thick subcategory -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open GorensteinSymmetry.Part5.Triangular
open scoped ZeroObject

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part5

universe u

variable {k : Type u} [Field k]

/-- Finite biproducts exist in `derivedCategory' C`. -/
theorem hasFiniteBiproducts_derivedCategory' (C : DifferentialGradedAlgebra.{u, u} k) :
    HasFiniteBiproducts (derivedCategory' C) := by
  have : HasFiniteCoproducts (derivedCategory' C) :=
    hasFiniteCoproducts_of_has_binary_and_initial
  exact HasFiniteBiproducts.of_hasFiniteCoproducts

attribute [local instance] hasFiniteBiproducts_derivedCategory'

/-- Any triangulated `ObjectProperty` on `derivedCategory' C` is closed under finite biproducts. -/
lemma mem_of_biproduct {C : DifferentialGradedAlgebra.{u, u} k}
    (P : ObjectProperty (derivedCategory' C)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    {J : Type} [Fintype J] (F : J → derivedCategory' C) (hF : ∀ j : J, P (F j)) :
    P (⨁ F) := by
  have : P.IsClosedUnderFiniteCoproducts :=
    ⟨fun _ _ ↦ P.isClosedUnderColimitsOfShape_of_preservesColimitsOfShape_ι _⟩
  exact P.prop_of_isColimit_cofan (biproduct.isColimit F) hF

/-- Finite biproduct of compact objects in `derivedCategory' C` is compact. -/
lemma isCompactObject_biproduct {C : DifferentialGradedAlgebra.{u, u} k}
    {J : Type} [Fintype J] (F : J → derivedCategory' C)
    (hF : ∀ j : J, IsCompactObject.{u} (F j)) :
    IsCompactObject.{u} (⨁ F) := by
  let K : ObjectProperty (derivedCategory' C) := IsCompactObject.{u}
  have ⟨hcliso, htri, _, _⟩ :=
    isClosedUnderIsomorphisms_isTriangulated_isSaturated_and_isIdempotentComplete_isCompactObject.{u}
      (D := derivedCategory' C)
  have : K.IsClosedUnderIsomorphisms := hcliso
  have : K.IsTriangulated := htri
  exact mem_of_biproduct K F hF

/-- `k`-linear equivalence `(X ⟶ Y) ≃ₗ[k] (X' ⟶ Y)` induced by `eX : X ≅ X'`. -/
def homIsoLeftEquiv {D : Type*} [Category D] [Preadditive D] [Linear k D]
    {X X' Y : D} (eX : X ≅ X') : (X ⟶ Y) ≃ₗ[k] (X' ⟶ Y) where
  toFun f := eX.inv ≫ f
  invFun f := eX.hom ≫ f
  left_inv f := by simp
  right_inv f := by simp
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- `k`-linear equivalence `(X ⟶ Y⟦n⟧) ≃ₗ[k] (X⟦-n⟧ ⟶ Y)`. -/
def homShiftToLeftLinearEquiv {C : DifferentialGradedAlgebra.{u, u} k}
    (X Y : derivedCategory' C) (n : ℤ) :
    (X ⟶ Y⟦n⟧) ≃ₗ[k] (X⟦-n⟧ ⟶ Y) where
  toEquiv := ((shiftEquiv (derivedCategory' C) n).symm.toAdjunction.homEquiv X Y).symm
  map_add' f₁ f₂ := by
    change (f₁ + f₂)⟦-n⟧' ≫ (shiftEquiv (derivedCategory' C) n).unitInv.app Y =
      f₁⟦-n⟧' ≫ (shiftEquiv (derivedCategory' C) n).unitInv.app Y +
      f₂⟦-n⟧' ≫ (shiftEquiv (derivedCategory' C) n).unitInv.app Y
    simp
  map_smul' c f := by
    change (c • f)⟦-n⟧' ≫ (shiftEquiv (derivedCategory' C) n).unitInv.app Y =
      c • (f⟦-n⟧' ≫ (shiftEquiv (derivedCategory' C) n).unitInv.app Y)
    simp

/-- `k`-linear equivalence `(X⟦m⟧ ⟶ Y) ≃ₗ[k] (X ⟶ Y⟦-m⟧)`. -/
def homShiftToRightLinearEquiv {C : DifferentialGradedAlgebra.{u, u} k}
    (X Y : derivedCategory' C) (m : ℤ) :
    (X⟦m⟧ ⟶ Y) ≃ₗ[k] (X ⟶ Y⟦-m⟧) where
  toEquiv := (shiftEquiv (derivedCategory' C) m).toAdjunction.homEquiv X Y
  map_add' f₁ f₂ := by
    change (shiftEquiv (derivedCategory' C) m).unit.app X ≫ (f₁ + f₂)⟦-m⟧' =
      (shiftEquiv (derivedCategory' C) m).unit.app X ≫ f₁⟦-m⟧' +
      (shiftEquiv (derivedCategory' C) m).unit.app X ≫ f₂⟦-m⟧'
    simp
  map_smul' c f := by
    change (shiftEquiv (derivedCategory' C) m).unit.app X ≫ (c • f)⟦-m⟧' =
      c • ((shiftEquiv (derivedCategory' C) m).unit.app X ≫ f⟦-m⟧')
    simp

/-- `k`-linear equivalence `(X⟦m⟧ ⟶ Y⟦n⟧) ≃ₗ[k] (X ⟶ Y⟦n - m⟧)`. -/
def homShiftSubLinearEquiv {C : DifferentialGradedAlgebra.{u, u} k}
    (X Y : derivedCategory' C) (m n : ℤ) :
    (X⟦m⟧ ⟶ Y⟦n⟧) ≃ₗ[k] (X ⟶ Y⟦n - m⟧) :=
  (homShiftToRightLinearEquiv X (Y⟦n⟧) m).trans
    (homIsoRightEquiv
      ((shiftFunctorAdd' (derivedCategory' C) n (-m) (n - m) (by omega)).symm.app Y))

/-- `k`-linear equivalence `(X ⟶ Y⟦m⟧⟦n⟧) ≃ₗ[k] (X ⟶ Y⟦m + n⟧)`. -/
def homShiftAddLinearEquiv {C : DifferentialGradedAlgebra.{u, u} k}
    (X Y : derivedCategory' C) (m n : ℤ) :
    (X ⟶ (Y⟦m⟧)⟦n⟧) ≃ₗ[k] (X ⟶ Y⟦m + n⟧) :=
  homIsoRightEquiv ((shiftFunctorAdd' (derivedCategory' C) m n (m + n) rfl).symm.app Y)

/-- `k`-linear equivalence `(X ⟶ Y) ≃ₗ[k] (X⟦m⟧ ⟶ Y⟦m⟧)` via `shiftFunctor`. -/
def homShiftCancelLinearEquiv {C : DifferentialGradedAlgebra.{u, u} k}
    (X Y : derivedCategory' C) (m : ℤ) :
    (X ⟶ Y) ≃ₗ[k] (X⟦m⟧ ⟶ Y⟦m⟧) where
  toEquiv := (shiftEquiv (derivedCategory' C) m).fullyFaithfulFunctor.homEquiv
  map_add' _ _ := (shiftFunctor (derivedCategory' C) m).map_add
  map_smul' _ _ := (shiftFunctor (derivedCategory' C) m).map_smul _ _

/-- Any adjunction whose left adjoint is `k`-linear induces a `k`-linear equivalence
`(X ⟶ R Y) ≃ₗ[k] (L X ⟶ Y)` via `adj.homEquiv.symm`. -/
def adjSymmLinearEquiv {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [L.Linear k]
    (adj : L ⊣ R) (X : C) (Y : D) : (X ⟶ R.obj Y) ≃ₗ[k] (L.obj X ⟶ Y) where
  toEquiv := (adj.homEquiv X Y).symm
  map_add' f g := by
    change L.map (f + g) ≫ adj.counit.app Y = L.map f ≫ adj.counit.app Y + L.map g ≫ adj.counit.app Y
    rw [L.map_add, Preadditive.add_comp]
  map_smul' c f := by
    change L.map (c • f) ≫ adj.counit.app Y = c • (L.map f ≫ adj.counit.app Y)
    rw [L.map_smul, Linear.smul_comp]

/-- If `X` and `ΛX` are compact and `p : LeftSerrePairing k X ΛX`, then under `CompactHomFinite`
we have `X ≅ (rightSerreFunctor k C).obj ΛX`. -/
def iso_rightSerreFunctor_of_leftSerrePairing {C : DifferentialGradedAlgebra.{u, u} k}
    (hfin : CompactHomFinite k C) {X ΛX : derivedCategory' C}
    (hX : IsCompactObject.{u} X) (hΛX : IsCompactObject.{u} ΛX)
    (p : LeftSerrePairing k X ΛX) :
    X ≅ (rightSerreFunctor k C).obj ΛX := by
  exact rightSerrePairing_iso_rightSerreFunctor hΛX hX (p.toRightSerrePairing k hfin hX)

private lemma thick_leftOrthogonal {C : Type*} [Category* C] [Preadditive C]
    (P : ObjectProperty C) : P.leftOrthogonal.IsStableUnderRetracts := by
  refine ⟨fun {U V} r hV _ f h ↦ ?_⟩
  simpa using congrArg (r.i ≫ ·) (hV (r.r ≫ f) h)

private lemma thick_rightOrthogonal {C : Type*} [Category* C] [Preadditive C]
    (P : ObjectProperty C) : P.rightOrthogonal.IsStableUnderRetracts := by
  refine ⟨fun {U V} r hV _ f h ↦ ?_⟩
  simpa using congrArg (· ≫ r.r) (hV (f ≫ r.i) h)

/-- Orthogonality to all shifts of X persists on the thick subcategory it generates. -/
lemma thickObj_rightOrth {C : DifferentialGradedAlgebra.{u, u} k}
    {X W : derivedCategory' C} (h : ∀ i : ℤ, Subsingleton (X⟦i⟧ ⟶ W)) :
    ∀ U : derivedCategory' C, thickObj k X U → ∀ i : ℤ, Subsingleton (U⟦i⟧ ⟶ W) := by
  let P := (ObjectProperty.ofObj (fun _ : Unit ↦ W)).shiftClosure ℤ
  have := thick_leftOrthogonal P
  have hle : thickObj k X ≤ P.leftOrthogonal := by
    unfold thickObj
    rw [ObjectProperty.triangEnvelope_le_iff]
    rintro _ ⟨⟨⟩⟩ _ f ⟨_, n, e, ⟨⟨⟩⟩⟩
    rw [← cancel_mono e.hom, zero_comp]
    exact ((orthogonal_shifts_iff X W).mp h n).elim _ _
  intro U hU i
  have hW : P W := ObjectProperty.le_shiftClosure _ _ (ObjectProperty.ofObj_apply _ ())
  exact subsingleton_of_forall_eq 0 fun f ↦ (ObjectProperty.le_shift P.leftOrthogonal i U (hle U hU)) f hW

/-- Dually, it suffices to test left orthogonality against shifted generators. -/
lemma leftOrth_triangEnvelope {C : DifferentialGradedAlgebra.{u, u} k}
    (Z : derivedCategory' C) (G : ObjectProperty (derivedCategory' C))
    (hG : ∀ X : derivedCategory' C, G X → ∀ n : ℤ, Subsingleton (Z ⟶ X⟦n⟧)) :
    ∀ X : derivedCategory' C, G.triangEnvelope X → Subsingleton (Z ⟶ X) := by
  let P := (ObjectProperty.ofObj (fun _ : Unit ↦ Z)).shiftClosure ℤ
  have := thick_rightOrthogonal P
  have hle : G.triangEnvelope ≤ P.rightOrthogonal := by
    rw [ObjectProperty.triangEnvelope_le_iff]
    rintro X hX _ f ⟨_, n, e, ⟨⟨⟩⟩⟩
    rw [← cancel_epi e.inv, comp_zero]
    exact ((orthogonal_shifts_iff Z X).mpr (hG X hX) n).elim _ _
  have hZ : P Z := ObjectProperty.le_shiftClosure _ _ (ObjectProperty.ofObj_apply _ ())
  exact fun X hX ↦ subsingleton_of_forall_eq 0 fun f ↦ hle _ hX f hZ

/-- Decomposing `Subsingleton (W ⊞ w ⟶ (W ⊞ w)⟦i⟧)` into its four blocks. -/
lemma subsingleton_biprod_shift {C : DifferentialGradedAlgebra.{u, u} k}
    {W w : derivedCategory' C} {i : ℤ}
    (hWW : Subsingleton (W ⟶ W⟦i⟧))
    (hWw : Subsingleton (W ⟶ w⟦i⟧))
    (hwW : Subsingleton (w ⟶ W⟦i⟧))
    (hww : Subsingleton (w ⟶ w⟦i⟧)) :
    Subsingleton (W ⊞ w ⟶ (W ⊞ w)⟦i⟧) := by
  refine subsingleton_of_forall_eq 0 fun f ↦ ?_
  apply biprod.hom_ext'
  · apply ((shiftEquiv _ i).symm.toAdjunction.homEquiv _ _).symm.injective
    apply biprod.hom_ext
    · exact ((subsingleton_shift_hom_iff _ _ _).mpr (by simpa only [neg_neg] using hWW)).elim _ _
    · exact ((subsingleton_shift_hom_iff _ _ _).mpr (by simpa only [neg_neg] using hWw)).elim _ _
  · apply ((shiftEquiv _ i).symm.toAdjunction.homEquiv _ _).symm.injective
    apply biprod.hom_ext
    · exact ((subsingleton_shift_hom_iff _ _ _).mpr (by simpa only [neg_neg] using hwW)).elim _ _
    · exact ((subsingleton_shift_hom_iff _ _ _).mpr (by simpa only [neg_neg] using hww)).elim _ _

end GorensteinSymmetry.Part5
