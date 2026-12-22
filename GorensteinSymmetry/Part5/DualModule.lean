module

public import GorensteinSymmetry.Part5.SerrePairing
public import StacksFrontier.Algebra.DifferentialGraded.Module.CompactFiniteCellFiltration.CompactObjects
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorLinear
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorTriangulated
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorUnit
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorPureSpan
public import StacksFrontier.Algebra.DifferentialGraded.Module.CharacterDual
public import StacksFrontier.Algebra.DifferentialGraded.Module.BalancedTensor
public import StacksFrontier.Algebra.DifferentialGraded.Module.DegreeZeroAlgebra
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedEquivalenceCompactGenerator
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryHom
public import StacksFrontier.Algebra.DifferentialGraded.Module.DistinguishedTriangle
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Properness on compact objects and the dual bimodule

We construct the restricted graded dual of a left dg module. Applied to
the regular bimodule it gives the kernel of the right Serre functor. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule
open scoped DirectSum ZeroObject TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part5

universe u

/-! ### Compact generation by `C` and `CompactHomProper` -/

/-- Every Hom space between compact objects of `D(C)` is finite-dimensional and vanishes in all
sufficiently large positive or negative shifts. -/
def CompactHomProper (k : Type u) [Field k] (C : DifferentialGradedAlgebra.{u, u} k) : Prop :=
  CompactHomFinite k C ∧
  ∀ X Y : derivedCategory' C, IsCompactObject.{u} X → IsCompactObject.{u} Y →
    ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) < |n| → Subsingleton (X ⟶ Y⟦n⟧)

/-- Auxiliary linear equivalence `(X ⟶ (Y⟦m⟧)⟦n⟧) ≃ₗ[k] (X ⟶ Y⟦m + n⟧)`. -/
private def homShiftShiftEquiv {k : Type u} [Field k] {C : DifferentialGradedAlgebra.{u, u} k}
    (X Y : derivedCategory' C) (m n : ℤ) :
    (X ⟶ (Y⟦m⟧)⟦n⟧) ≃ₗ[k] (X ⟶ Y⟦m + n⟧) :=
  let e : (Y⟦m⟧)⟦n⟧ ≅ Y⟦m + n⟧ := (shiftFunctorAdd' (derivedCategory' C) m n (m + n) rfl).symm.app Y
  { toFun := fun f ↦ f ≫ e.hom
    invFun := fun f ↦ f ≫ e.inv
    left_inv := fun f ↦ by simp
    right_inv := fun f ↦ by simp
    map_add' := fun _ _ ↦ by simp
    map_smul' := fun _ _ ↦ by simp }

/-- Auxiliary linear equivalence `(X ⟶ Y⟦n⟧) ≃ₗ[k] (X⟦-n⟧ ⟶ Y)`. -/
private def homShiftToLeftEquiv {k : Type u} [Field k] {C : DifferentialGradedAlgebra.{u, u} k}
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

/-- Auxiliary linear equivalence `(X⟦m⟧ ⟶ Y⟦n⟧) ≃ₗ[k] (X ⟶ Y⟦n - m⟧)`. -/
private def homShiftLeftEquiv {k : Type u} [Field k] {C : DifferentialGradedAlgebra.{u, u} k}
    (X Y : derivedCategory' C) (m n : ℤ) :
    (X⟦m⟧ ⟶ Y⟦n⟧) ≃ₗ[k] (X ⟶ Y⟦n - m⟧) :=
  let e1 : (X⟦m⟧ ⟶ Y⟦n⟧) ≃ₗ[k] (X ⟶ (Y⟦n⟧)⟦-m⟧) :=
    { toEquiv := (shiftEquiv (derivedCategory' C) m).toAdjunction.homEquiv X (Y⟦n⟧)
      map_add' := fun f₁ f₂ ↦ by
        change (shiftEquiv (derivedCategory' C) m).unit.app X ≫ (f₁ + f₂)⟦-m⟧' =
          (shiftEquiv (derivedCategory' C) m).unit.app X ≫ f₁⟦-m⟧' +
          (shiftEquiv (derivedCategory' C) m).unit.app X ≫ f₂⟦-m⟧'
        simp
      map_smul' := fun c f ↦ by
        change (shiftEquiv (derivedCategory' C) m).unit.app X ≫ (c • f)⟦-m⟧' =
          c • ((shiftEquiv (derivedCategory' C) m).unit.app X ≫ f⟦-m⟧')
        simp }
  let e2 : (X ⟶ (Y⟦n⟧)⟦-m⟧) ≃ₗ[k] (X ⟶ Y⟦n - m⟧) :=
    let iso : (Y⟦n⟧)⟦-m⟧ ≅ Y⟦n - m⟧ :=
      (shiftFunctorAdd' (derivedCategory' C) n (-m) (n - m) (by omega)).symm.app Y
    { toFun := fun f ↦ f ≫ iso.hom
      invFun := fun f ↦ f ≫ iso.inv
      left_inv := fun f ↦ by simp
      right_inv := fun f ↦ by simp
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  e1.trans e2

/-- If a sequence `V₁ -f→ V₂ -g→ V₃` of `k`-vector spaces satisfies `ker g ≤ range f` and
`V₁, V₃` are finite-dimensional, then `V₂` is finite-dimensional. -/
private theorem finiteDimensional_of_exact_k {k : Type u} [Field k]
    {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    [AddCommGroup V₃] [Module k V₃]
    (f : V₁ →ₗ[k] V₂) (g : V₂ →ₗ[k] V₃) (hex : LinearMap.ker g ≤ LinearMap.range f)
    [FiniteDimensional k V₁] [FiniteDimensional k V₃] :
    FiniteDimensional k V₂ := by
  have hfin_range_f : FiniteDimensional k (LinearMap.range f) :=
    FiniteDimensional.of_surjective f.rangeRestrict fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  have hfin_ker_g : FiniteDimensional k (LinearMap.ker g) :=
    FiniteDimensional.of_injective (Submodule.inclusion hex) (Submodule.inclusion_injective hex)
  have hfin_range_g : FiniteDimensional k (LinearMap.range g) := inferInstance
  have hfin_quot : FiniteDimensional k (V₂ ⧸ LinearMap.ker g) :=
    LinearEquiv.finiteDimensional g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

/-- For fixed `X`, the property of `Y` that `Hom(X, Y⟦n⟧)` is finite-dimensional for all `n` and
vanishes for `|n|` large is triangulated and stable under retracts. -/
private def homProperRight {k : Type u} [Field k] {C : DifferentialGradedAlgebra.{u, u} k}
    (X : derivedCategory' C) : ObjectProperty (derivedCategory' C) :=
  fun Y ↦ (∀ n : ℤ, FiniteDimensional k (X ⟶ Y⟦n⟧)) ∧
    ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) < |n| → Subsingleton (X ⟶ Y⟦n⟧)

private theorem homProperRight_isStableUnderRetracts {k : Type u} [Field k]
    {C : DifferentialGradedAlgebra.{u, u} k} (X : derivedCategory' C) :
    (homProperRight (k := k) X).IsStableUnderRetracts := by
  refine ⟨fun {Y Z} e ⟨hfin, N, hbdd⟩ ↦ ⟨fun n ↦ ?_, N, fun n hn ↦ ?_⟩⟩
  · have hZ := hfin n
    let ι : (X ⟶ Y⟦n⟧) →ₗ[k] (X ⟶ Z⟦n⟧) :=
      { toFun := fun f ↦ f ≫ e.i⟦n⟧'
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
    refine FiniteDimensional.of_injective ι fun f₁ f₂ h ↦ ?_
    have h' := congrArg (· ≫ e.r⟦n⟧') h
    have hret : e.i⟦n⟧' ≫ e.r⟦n⟧' = 𝟙 (Y⟦n⟧) := by
      rw [← Functor.map_comp, e.retract, CategoryTheory.Functor.map_id]
    simpa only [ι, LinearMap.coe_mk, AddHom.coe_mk, Category.assoc, hret,
      Category.comp_id] using h'
  · have hZ := hbdd n hn
    refine ⟨fun f₁ f₂ ↦ ?_⟩
    have h : f₁ ≫ e.i⟦n⟧' = f₂ ≫ e.i⟦n⟧' := Subsingleton.elim _ _
    have h' := congrArg (· ≫ e.r⟦n⟧') h
    have hret : e.i⟦n⟧' ≫ e.r⟦n⟧' = 𝟙 (Y⟦n⟧) := by
      rw [← Functor.map_comp, e.retract, CategoryTheory.Functor.map_id]
    simpa only [Category.assoc, hret, Category.comp_id] using h'

private theorem homProperRight_isTriangulated {k : Type u} [Field k]
    {C : DifferentialGradedAlgebra.{u, u} k} (X : derivedCategory' C) :
    (homProperRight (k := k) X).IsTriangulated := by
  have : (homProperRight (k := k) X).IsStableUnderRetracts :=
    homProperRight_isStableUnderRetracts X
  have : (homProperRight (k := k) X).IsClosedUnderIsomorphisms := inferInstance
  have : (homProperRight (k := k) X).ContainsZero := by
    refine ⟨⟨0, isZero_zero _, fun n ↦ ?_, 0, fun n _ ↦ ?_⟩⟩
    · have : Subsingleton (X ⟶ (0 : derivedCategory' C)⟦n⟧) :=
        ⟨fun a b ↦ (Functor.map_isZero _ (isZero_zero _)).eq_of_tgt a b⟩
      infer_instance
    · exact ⟨fun a b ↦ (Functor.map_isZero _ (isZero_zero _)).eq_of_tgt a b⟩
  have : (homProperRight (k := k) X).IsStableUnderShift ℤ := by
    refine ⟨fun m ↦ ⟨fun Y ⟨hfin, N, hbdd⟩ ↦ ⟨fun n ↦ ?_, N + m.natAbs, fun n hn ↦ ?_⟩⟩⟩
    · have := hfin (m + n)
      exact (homShiftShiftEquiv X Y m n).symm.finiteDimensional
    · have hmn : (N : ℤ) < |m + n| := by
        have h1 : |n| ≤ |m + n| + |m| := by
          have := abs_add_le (m + n) (-m)
          simpa [add_assoc] using this
        have h2 : (m.natAbs : ℤ) = |m| := Int.natCast_natAbs m
        push_cast at hn
        omega
      have := hbdd (m + n) hmn
      exact (homShiftShiftEquiv X Y m n).toEquiv.subsingleton
  have : (homProperRight (k := k) X).IsTriangulatedClosed₂ := by
    refine ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT ⟨hfin₁, N₁, hbdd₁⟩
        ⟨hfin₃, N₃, hbdd₃⟩ ↦ ⟨fun n ↦ ?_, max N₁ N₃, fun n hn ↦ ?_⟩
    · let f : (X⟦-n⟧ ⟶ T.obj₁) →ₗ[k] (X⟦-n⟧ ⟶ T.obj₂) :=
        { toFun := fun u ↦ u ≫ T.mor₁
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      let g : (X⟦-n⟧ ⟶ T.obj₂) →ₗ[k] (X⟦-n⟧ ⟶ T.obj₃) :=
        { toFun := fun u ↦ u ≫ T.mor₂
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      have hex : LinearMap.ker g ≤ LinearMap.range f := by
        intro u hu
        obtain ⟨v, hv⟩ := Triangle.coyoneda_exact₂ T hT u hu
        exact ⟨v, hv.symm⟩
      have h1 : FiniteDimensional k (X⟦-n⟧ ⟶ T.obj₁) :=
        have := hfin₁ n
        (homShiftToLeftEquiv X T.obj₁ n).finiteDimensional
      have h3 : FiniteDimensional k (X⟦-n⟧ ⟶ T.obj₃) :=
        have := hfin₃ n
        (homShiftToLeftEquiv X T.obj₃ n).finiteDimensional
      have h2 : FiniteDimensional k (X⟦-n⟧ ⟶ T.obj₂) :=
        finiteDimensional_of_exact_k f g hex
      exact (homShiftToLeftEquiv X T.obj₂ n).symm.finiteDimensional
    · have h1 : Subsingleton (X⟦-n⟧ ⟶ T.obj₁) :=
        have := hbdd₁ n (lt_of_le_of_lt (by omega) hn)
        (homShiftToLeftEquiv X T.obj₁ n).symm.toEquiv.subsingleton
      have h3 : Subsingleton (X⟦-n⟧ ⟶ T.obj₃) :=
        have := hbdd₃ n (lt_of_le_of_lt (by omega) hn)
        (homShiftToLeftEquiv X T.obj₃ n).symm.toEquiv.subsingleton
      have h2 : Subsingleton (X⟦-n⟧ ⟶ T.obj₂) := by
        refine ⟨fun u₁ u₂ ↦ ?_⟩
        suffices ∀ u : X⟦-n⟧ ⟶ T.obj₂, u = 0 by rw [this u₁, this u₂]
        intro u
        have hu : u ≫ T.mor₂ = 0 := Subsingleton.elim _ _
        obtain ⟨v, hv⟩ := Triangle.coyoneda_exact₂ T hT u hu
        have hv0 : v = 0 := Subsingleton.elim _ _
        rw [hv, hv0, zero_comp]
      exact (homShiftToLeftEquiv X T.obj₂ n).toEquiv.subsingleton
  exact {}

/-- For fixed `Y`, the property of `X` that `Hom(X, Y⟦n⟧)` is finite-dimensional for all `n` and
vanishes for `|n|` large is triangulated and stable under retracts. -/
private def homProperLeft {k : Type u} [Field k] {C : DifferentialGradedAlgebra.{u, u} k}
    (Y : derivedCategory' C) : ObjectProperty (derivedCategory' C) :=
  fun X ↦ (∀ n : ℤ, FiniteDimensional k (X ⟶ Y⟦n⟧)) ∧
    ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) < |n| → Subsingleton (X ⟶ Y⟦n⟧)

private theorem homProperLeft_isStableUnderRetracts {k : Type u} [Field k]
    {C : DifferentialGradedAlgebra.{u, u} k} (Y : derivedCategory' C) :
    (homProperLeft (k := k) Y).IsStableUnderRetracts := by
  refine ⟨fun {X Z} e ⟨hfin, N, hbdd⟩ ↦ ⟨fun n ↦ ?_, N, fun n hn ↦ ?_⟩⟩
  · have hZ := hfin n
    let ι : (X ⟶ Y⟦n⟧) →ₗ[k] (Z ⟶ Y⟦n⟧) :=
      { toFun := fun f ↦ e.r ≫ f
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
    refine FiniteDimensional.of_injective ι fun f₁ f₂ h ↦ ?_
    have h' := congrArg (e.i ≫ ·) h
    simpa only [ι, LinearMap.coe_mk, AddHom.coe_mk, ← Category.assoc, e.retract,
      Category.id_comp] using h'
  · have hZ := hbdd n hn
    refine ⟨fun f₁ f₂ ↦ ?_⟩
    have h : e.r ≫ f₁ = e.r ≫ f₂ := Subsingleton.elim _ _
    have h' := congrArg (e.i ≫ ·) h
    simpa only [← Category.assoc, e.retract, Category.id_comp] using h'

private theorem homProperLeft_isTriangulated {k : Type u} [Field k]
    {C : DifferentialGradedAlgebra.{u, u} k} (Y : derivedCategory' C) :
    (homProperLeft (k := k) Y).IsTriangulated := by
  have : (homProperLeft (k := k) Y).IsStableUnderRetracts :=
    homProperLeft_isStableUnderRetracts Y
  have : (homProperLeft (k := k) Y).IsClosedUnderIsomorphisms := inferInstance
  have : (homProperLeft (k := k) Y).ContainsZero := by
    refine ⟨⟨0, isZero_zero _, fun n ↦ ?_, 0, fun n _ ↦ ?_⟩⟩
    · have : Subsingleton ((0 : derivedCategory' C) ⟶ Y⟦n⟧) :=
        ⟨fun a b ↦ (isZero_zero _).eq_of_src a b⟩
      infer_instance
    · exact ⟨fun a b ↦ (isZero_zero _).eq_of_src a b⟩
  have : (homProperLeft (k := k) Y).IsStableUnderShift ℤ := by
    refine ⟨fun m ↦ ⟨fun X ⟨hfin, N, hbdd⟩ ↦ ⟨fun n ↦ ?_, N + m.natAbs, fun n hn ↦ ?_⟩⟩⟩
    · have := hfin (n - m)
      exact (homShiftLeftEquiv X Y m n).symm.finiteDimensional
    · have hmn : (N : ℤ) < |n - m| := by
        have h1 : |n| ≤ |n - m| + |m| := by
          have := abs_add_le (n - m) m
          simpa [sub_add_cancel] using this
        have h2 : (m.natAbs : ℤ) = |m| := Int.natCast_natAbs m
        push_cast at hn
        omega
      have := hbdd (n - m) hmn
      exact (homShiftLeftEquiv X Y m n).toEquiv.subsingleton
  have : (homProperLeft (k := k) Y).IsTriangulatedClosed₂ := by
    refine ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT ⟨hfin₁, N₁, hbdd₁⟩
        ⟨hfin₃, N₃, hbdd₃⟩ ↦ ⟨fun n ↦ ?_, max N₁ N₃, fun n hn ↦ ?_⟩
    · let f : (T.obj₃ ⟶ Y⟦n⟧) →ₗ[k] (T.obj₂ ⟶ Y⟦n⟧) :=
        { toFun := fun u ↦ T.mor₂ ≫ u
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      let g : (T.obj₂ ⟶ Y⟦n⟧) →ₗ[k] (T.obj₁ ⟶ Y⟦n⟧) :=
        { toFun := fun u ↦ T.mor₁ ≫ u
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      have hex : LinearMap.ker g ≤ LinearMap.range f := by
        intro u hu
        obtain ⟨v, hv⟩ := Triangle.yoneda_exact₂ T hT u hu
        exact ⟨v, hv.symm⟩
      have := hfin₁ n
      have := hfin₃ n
      exact finiteDimensional_of_exact_k f g hex
    · have h1 : Subsingleton (T.obj₁ ⟶ Y⟦n⟧) := hbdd₁ n (lt_of_le_of_lt (by omega) hn)
      have h3 : Subsingleton (T.obj₃ ⟶ Y⟦n⟧) := hbdd₃ n (lt_of_le_of_lt (by omega) hn)
      refine ⟨fun u₁ u₂ ↦ ?_⟩
      suffices ∀ u : T.obj₂ ⟶ Y⟦n⟧, u = 0 by rw [this u₁, this u₂]
      intro u
      have hu : T.mor₁ ≫ u = 0 := Subsingleton.elim _ _
      obtain ⟨v, hv⟩ := Triangle.yoneda_exact₂ T hT u hu
      have hv0 : v = 0 := Subsingleton.elim _ _
      rw [hv, hv0, comp_zero]
  exact {}

/-- Dévissage criterion for `CompactHomProper k C`: it suffices to check finite-dimensionality and
boundedness of shifted Hom spaces on a set of generators `G` whose `triangEnvelope` covers
`IsCompactObject`. -/
theorem compactHomProper_of_generators (k : Type u) [Field k]
    (C : DifferentialGradedAlgebra.{u, u} k)
    (G : ObjectProperty (derivedCategory' C))
    (hG_gen : IsCompactObject.{u} ≤ G.triangEnvelope)
    (hG_fin : ∀ X Y, G X → G Y → ∀ n : ℤ, FiniteDimensional k (X ⟶ Y⟦n⟧))
    (hG_bdd : ∀ X Y, G X → G Y → ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) < |n| → Subsingleton (X ⟶ Y⟦n⟧)) :
    CompactHomProper k C := by
  have hR : ∀ X, G X → ∀ Y, G.triangEnvelope Y → homProperRight (k := k) X Y := by
    intro X hX
    have := homProperRight_isStableUnderRetracts (k := k) X
    have := homProperRight_isTriangulated (k := k) X
    exact (ObjectProperty.triangEnvelope_le_iff _).mpr fun Y hY ↦
      ⟨hG_fin X Y hX hY, hG_bdd X Y hX hY⟩
  have hBoth : ∀ Y, G.triangEnvelope Y → ∀ X, G.triangEnvelope X → homProperLeft (k := k) Y X := by
    intro Y hY
    have := homProperLeft_isStableUnderRetracts (k := k) Y
    have := homProperLeft_isTriangulated (k := k) Y
    exact (ObjectProperty.triangEnvelope_le_iff _).mpr fun X hX ↦ hR X hX Y hY
  refine ⟨fun X Y hX hY ↦ ?_, fun X Y hX hY ↦ (hBoth Y (hG_gen Y hY) X (hG_gen X hX)).2⟩
  have h0 : FiniteDimensional k (X ⟶ Y⟦(0 : ℤ)⟧) :=
    (hBoth Y (hG_gen Y hY) X (hG_gen X hX)).1 0
  let e0 : Y⟦(0 : ℤ)⟧ ≅ Y := (shiftFunctorZero (derivedCategory' C) ℤ).app Y
  let eqv : (X ⟶ Y⟦(0 : ℤ)⟧) ≃ₗ[k] (X ⟶ Y) :=
    { toFun := fun f ↦ f ≫ e0.hom
      invFun := fun f ↦ f ≫ e0.inv
      left_inv := fun f ↦ by simp
      right_inv := fun f ↦ by simp
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  exact eqv.finiteDimensional

/-! ### The graded `k`-dual `kDualLeft`, `dualBimodule k C`, and `rightSerreFunctor` -/

namespace KDual

variable {k : Type u} [Field k] {C : DifferentialGradedAlgebra.{u, u} k}

/-- Right action of `C` on `Module.Dual k M.M` for a left dg `C`-module `M`:
`(λ · a)(x) = λ(a · x)`. -/
def dualSMul (M : DifferentialGraded.LeftModule C) (a : C.Aᵐᵒᵖ) (l : Module.Dual k M.M) :
    Module.Dual k M.M :=
  l.comp (DistribSMul.toLinearMap k M.M a.unop)

@[simp] theorem dualSMul_apply (M : DifferentialGraded.LeftModule C) (a : C.Aᵐᵒᵖ)
    (l : Module.Dual k M.M) (x : M.M) : dualSMul M a l x = l (a.unop • x) := rfl

/-- `Module.Dual k M.M` as a right `C`-module. -/
@[instance_reducible]
def dualModule {M : DifferentialGraded.LeftModule C} : Module C.Aᵐᵒᵖ (Module.Dual k M.M) where
  smul := dualSMul M
  one_smul l := by
    ext x
    change l ((1 : C.Aᵐᵒᵖ).unop • x) = l x
    rw [MulOpposite.unop_one, one_smul]
  mul_smul a b l := by
    ext x
    change l ((a * b : C.Aᵐᵒᵖ).unop • x) = l (b.unop • (a.unop • x))
    rw [MulOpposite.unop_mul, mul_smul]
  smul_zero _ := by ext x; rfl
  smul_add _ _ _ := by ext x; rfl
  add_smul a b l := by
    ext x
    change l ((a + b : C.Aᵐᵒᵖ).unop • x) = l (a.unop • x) + l (b.unop • x)
    rw [MulOpposite.unop_add, add_smul, map_add]
  zero_smul l := by
    ext x
    change l ((0 : C.Aᵐᵒᵖ).unop • x) = 0
    rw [MulOpposite.unop_zero, zero_smul, map_zero]

attribute [local instance] dualModule

theorem dualIsScalarTower {M : DifferentialGraded.LeftModule C} :
    IsScalarTower k C.Aᵐᵒᵖ (Module.Dual k M.M) :=
  IsScalarTower.of_algebraMap_smul fun r l ↦ by
    ext x
    change l ((algebraMap k C.Aᵐᵒᵖ r).unop • x) = r • l x
    rw [show (algebraMap k C.Aᵐᵒᵖ r).unop = algebraMap k C.A r from rfl,
      IsScalarTower.algebraMap_smul, map_smul]

attribute [local instance] dualIsScalarTower

/-- The degree-`n` piece of the graded `k`-dual: functionals supported on `M^{-n}`. -/
def dualPiece (M : DifferentialGraded.LeftModule C) (n : ℤ) : Submodule k (Module.Dual k M.M) where
  carrier := {l | ∀ m : ℤ, m ≠ -n → ∀ x ∈ M.grading m, l x = 0}
  zero_mem' _ _ _ _ := rfl
  add_mem' {l l'} hl hl' m hm x hx := by
    simp only [LinearMap.add_apply, hl m hm x hx, hl' m hm x hx, add_zero]
  smul_mem' r l hl m hm x hx := by
    simp only [LinearMap.smul_apply, hl m hm x hx, smul_zero]

theorem eq_zero_of_mem_iSup_ne_dualPiece {M : DifferentialGraded.LeftModule C} {n : ℤ}
    {l : Module.Dual k M.M} (hl : l ∈ ⨆ m, ⨆ (_ : m ≠ n), dualPiece M m)
    {x : M.M} (hx : x ∈ M.grading (-n)) : l x = 0 := by
  induction hl using Submodule.iSup_induction' with
  | mem m z hz =>
    by_cases hmn : m = n
    · rw [hmn] at hz
      simp only [ne_eq, not_true_eq_false, iSup_false, Submodule.mem_bot] at hz
      rw [hz]; rfl
    · rw [iSup_pos hmn] at hz
      exact hz (-n) (fun h ↦ hmn (by omega)) x hx
  | zero => rfl
  | add y z _ _ ihy ihz => simp only [LinearMap.add_apply, ihy, ihz, add_zero]

theorem dualPiece_iSupIndep (M : DifferentialGraded.LeftModule C) : iSupIndep (dualPiece M) := by
  rw [iSupIndep_def]
  intro n
  rw [Submodule.disjoint_def]
  intro l hl hl'
  ext x
  refine DifferentialGraded.LeftModule.induction_homogeneous (M := M) (p := fun y ↦ l y = 0) x
    (fun m y hy ↦ ?_) (map_zero l) (fun y z hy hz ↦ by rw [map_add, hy, hz, add_zero])
  by_cases hm : m = -n
  · exact eq_zero_of_mem_iSup_ne_dualPiece hl' (hm ▸ hy)
  · exact hl m hm y hy

/-- The carrier of the graded `k`-dual as a `k`-submodule. -/
def dualCarrier (M : DifferentialGraded.LeftModule C) : Submodule k (Module.Dual k M.M) :=
  ⨆ n, dualPiece M n

theorem map_mem_dualCarrier {M N : DifferentialGraded.LeftModule C}
    (f : Module.Dual k M.M →+ Module.Dual k N.M)
    (h : ∀ n, ∀ l ∈ dualPiece M n, f l ∈ dualCarrier N)
    {l : Module.Dual k M.M} (hl : l ∈ dualCarrier M) : f l ∈ dualCarrier N := by
  induction hl using Submodule.iSup_induction' with
  | mem n z hz => exact h n z hz
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add z z' _ _ ihz ihz' => rw [map_add]; exact Submodule.add_mem _ ihz ihz'

theorem dualSMul_mem_dualPiece (M : DifferentialGraded.LeftModule C) {n m : ℤ}
    {l : Module.Dual k M.M} (hl : l ∈ dualPiece M n) {a : C.A} (ha : a ∈ C.grading m) :
    dualSMul M (MulOpposite.op a) l ∈ dualPiece M (n + m) := by
  intro j hj x hx
  rw [dualSMul_apply]
  exact hl (m + j) (by omega) _ (M.smul_mem m j a x ha hx)

theorem dualSMul_mem_dualCarrier_of_mem (M : DifferentialGraded.LeftModule C) {m : ℤ} {a : C.A}
    (ha : a ∈ C.grading m) {l : Module.Dual k M.M} (hl : l ∈ dualCarrier M) :
    dualSMul M (MulOpposite.op a) l ∈ dualCarrier M :=
  map_mem_dualCarrier (AddMonoidHom.mk' (dualSMul M (MulOpposite.op a)) fun _ _ ↦ by ext; rfl)
    (fun n z hz ↦ Submodule.mem_iSup_of_mem (n + m) (dualSMul_mem_dualPiece M hz ha)) hl

theorem dualSMul_mem_dualCarrier (M : DifferentialGraded.LeftModule C) (a : C.Aᵐᵒᵖ)
    {l : Module.Dual k M.M} (hl : l ∈ dualCarrier M) : dualSMul M a l ∈ dualCarrier M := by
  classical
  have hsum := DirectSum.sum_support_decompose C.grading a.unop
  let φ : C.A →+ Module.Dual k M.M :=
    AddMonoidHom.mk' (fun b ↦ dualSMul M (MulOpposite.op b) l) fun b c ↦ by
      ext x; simp [dualSMul, add_smul]
  have key : dualSMul M a l =
      ∑ m ∈ DFinsupp.support (DirectSum.decompose C.grading a.unop),
        dualSMul M (MulOpposite.op ((DirectSum.decompose C.grading a.unop) m : C.A)) l := by
    have h0 : dualSMul M a l = φ a.unop := rfl
    rw [h0]
    conv_lhs => rw [← hsum]
    rw [map_sum]
    rfl
  rw [key]
  exact Submodule.sum_mem _ fun m _ ↦
    dualSMul_mem_dualCarrier_of_mem M ((DirectSum.decompose C.grading a.unop) m).property hl

/-- The carrier of the graded `k`-dual as a right `C`-submodule. -/
def dualSub (M : DifferentialGraded.LeftModule C) : Submodule C.Aᵐᵒᵖ (Module.Dual k M.M) where
  carrier := {l | l ∈ dualCarrier M}
  zero_mem' := (dualCarrier M).zero_mem
  add_mem' ha hb := (dualCarrier M).add_mem ha hb
  smul_mem' a _ hl := dualSMul_mem_dualCarrier M a hl

theorem dualSub_restrictScalars (M : DifferentialGraded.LeftModule C) :
    (dualSub M).restrictScalars k = dualCarrier M :=
  SetLike.coe_injective rfl

/-- The dual differential on `Module.Dual k M.M`: precomposition with `signedDifferential M`. -/
def dualD0 (M : DifferentialGraded.LeftModule C) :
    Module.Dual k M.M →ₗ[k] Module.Dual k M.M :=
  (DifferentialGraded.LeftModule.signedDifferential M).dualMap

@[simp] theorem dualD0_apply (M : DifferentialGraded.LeftModule C) (l : Module.Dual k M.M)
    (x : M.M) : dualD0 M l x = l (DifferentialGraded.LeftModule.signedDifferential M x) := rfl

theorem dualD0_mem_dualPiece (M : DifferentialGraded.LeftModule C) {n : ℤ}
    {l : Module.Dual k M.M} (hl : l ∈ dualPiece M n) :
    dualD0 M l ∈ dualPiece M (n + 1) := by
  intro j hj x hx
  rw [dualD0_apply, DifferentialGraded.LeftModule.signedDifferential_apply_mem M hx, map_zsmul,
    hl (j + 1) (by omega) _ (M.d_mem j x hx), smul_zero]

theorem dualD0_mem_dualCarrier (M : DifferentialGraded.LeftModule C) {l : Module.Dual k M.M}
    (hl : l ∈ dualCarrier M) : dualD0 M l ∈ dualCarrier M :=
  map_mem_dualCarrier (dualD0 M).toAddMonoidHom
    (fun n _ hz ↦ Submodule.mem_iSup_of_mem (n + 1) (dualD0_mem_dualPiece M hz)) hl

theorem dualD0_comp_dualD0 (M : DifferentialGraded.LeftModule C) :
    (dualD0 M).comp (dualD0 M) = 0 := by
  ext l x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, dualD0_apply]
  have h := LinearMap.congr_fun (DifferentialGraded.LeftModule.signedDifferential_comp_self M) x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h
  rw [h, map_zero]

theorem dualD0_dualSMul (M : DifferentialGraded.LeftModule C) {n m : ℤ}
    {l : Module.Dual k M.M} (hl : l ∈ dualPiece M n) {a : C.A} (ha : a ∈ C.grading m) :
    dualD0 M (dualSMul M (MulOpposite.op a) l) =
      dualSMul M (MulOpposite.op a) (dualD0 M l) +
        (n.negOnePow : ℤ) • dualSMul M (MulOpposite.op (C.d a)) l := by
  ext y
  refine DifferentialGraded.LeftModule.induction_homogeneous (M := M)
    (p := fun z ↦ dualD0 M (dualSMul M (MulOpposite.op a) l) z =
      (dualSMul M (MulOpposite.op a) (dualD0 M l) +
        (n.negOnePow : ℤ) • dualSMul M (MulOpposite.op (C.d a)) l) z)
    y (fun j z hz ↦ ?_) (by simp) (fun z z' hz hz' ↦ by rw [map_add, map_add, hz, hz'])
  set u := l ((C.d a) • z) with hu
  set v := l (a • M.d z) with hv
  have hlhs : dualD0 M (dualSMul M (MulOpposite.op a) l) z = (j.negOnePow : ℤ) • v := by
    rw [dualD0_apply, DifferentialGraded.LeftModule.signedDifferential_apply_mem M hz, map_zsmul]
    rfl
  have e1 : dualSMul M (MulOpposite.op a) (dualD0 M l) z =
      ((m + j).negOnePow : ℤ) • u + (j.negOnePow : ℤ) • v := by
    rw [dualSMul_apply, dualD0_apply]
    simp only [MulOpposite.unop_op]
    rw [DifferentialGraded.LeftModule.signedDifferential_apply_mem M (M.smul_mem m j a z ha hz),
      map_zsmul, M.leibniz m j a z ha hz, map_add, map_zsmul, smul_add, smul_smul,
      DifferentialGraded.LeftModule.negOnePow_split]
  have e2 : ((n.negOnePow : ℤ) • dualSMul M (MulOpposite.op (C.d a)) l) z =
      (n.negOnePow : ℤ) • u := rfl
  have hrhs : (dualSMul M (MulOpposite.op a) (dualD0 M l) +
      (n.negOnePow : ℤ) • dualSMul M (MulOpposite.op (C.d a)) l) z =
      (((m + j).negOnePow : ℤ) + (n.negOnePow : ℤ)) • u + (j.negOnePow : ℤ) • v := by
    rw [LinearMap.add_apply, e1, e2, add_smul]
    abel
  rw [hlhs, hrhs]
  by_cases hc : m + 1 + j = -n
  · rw [DifferentialGraded.LeftModule.negOnePow_cancel hc, zero_smul, zero_add]
  · have hu0 : u = 0 := by
      rw [hu]
      exact hl (m + 1 + j) hc _ (M.smul_mem (m + 1) j (C.d a) z (C.d_mem m a ha) hz)
    rw [hu0, smul_zero, zero_add]

/-- The graded `k`-dual `Hom_k(M, k)` of a left differential graded `C`-module `M`, as a right
differential graded `C`-module. -/
def kDualLeft (k : Type u) [Field k] {C : DifferentialGradedAlgebra.{u, u} k}
    (M : DifferentialGraded.LeftModule C) : DifferentialGradedModule C where
  M := ↥(dualSub M)
  isScalarTower := IsScalarTower.of_algebraMap_smul fun r x ↦ Subtype.ext
    (IsScalarTower.algebraMap_smul C.Aᵐᵒᵖ r (x : Module.Dual k M.M))
  grading := Submodule.inducedGrading (dualPiece M) ((dualSub M).restrictScalars k)
  decomposition := Submodule.inducedGrading.decompositionOfEqISup (dualPiece M)
    (dualPiece_iSupIndep M) ((dualSub M).restrictScalars k) (dualSub_restrictScalars M)
  smul_mem _ _ _ _ hx ha :=
    Submodule.mem_inducedGrading.mpr
      (dualSMul_mem_dualPiece M (Submodule.mem_inducedGrading.mp hx) ha)
  d := LinearMap.restrict (dualD0 M) (p := (dualSub M).restrictScalars k)
    (q := (dualSub M).restrictScalars k) (fun _ hx ↦ dualD0_mem_dualCarrier M hx)
  d_comp_d := LinearMap.ext fun x ↦ Subtype.ext
    (LinearMap.congr_fun (dualD0_comp_dualD0 M) (x : Module.Dual k M.M))
  d_mem _ _ hx :=
    Submodule.mem_inducedGrading.mpr
      (dualD0_mem_dualPiece M (Submodule.mem_inducedGrading.mp hx))
  leibniz _ _ _ _ hx ha :=
    Subtype.ext (dualD0_dualSMul M (Submodule.mem_inducedGrading.mp hx) ha)

/-- Reading a point of `kDualLeft k M` as a `k`-linear functional on `M.M`. -/
def dualFun {M : DifferentialGraded.LeftModule C} (x : (kDualLeft k M).M) : Module.Dual k M.M :=
  (show ↥(dualSub M) from x).val

theorem dualFun_injective {M : DifferentialGraded.LeftModule C} :
    Function.Injective (dualFun (M := M)) :=
  fun _ _ h ↦ Subtype.ext (p := fun l ↦ l ∈ dualCarrier M) h

theorem dualFun_mem {M : DifferentialGraded.LeftModule C} (x : (kDualLeft k M).M) :
    dualFun x ∈ dualCarrier M :=
  (show ↥(dualSub M) from x).property

@[simp] theorem dualFun_zero {M : DifferentialGraded.LeftModule C} :
    dualFun (0 : (kDualLeft k M).M) = 0 := rfl

@[simp] theorem dualFun_add {M : DifferentialGraded.LeftModule C} (x y : (kDualLeft k M).M) :
    dualFun (x + y) = dualFun x + dualFun y := rfl

@[simp] theorem dualFun_smul {M : DifferentialGraded.LeftModule C} (r : k)
    (x : (kDualLeft k M).M) : dualFun (r • x) = r • dualFun x := rfl

theorem mem_kDualLeft_grading {M : DifferentialGraded.LeftModule C} {n : ℤ}
    {x : (kDualLeft k M).M} : x ∈ (kDualLeft k M).grading n ↔ dualFun x ∈ dualPiece M n :=
  Submodule.mem_inducedGrading

theorem dualFun_d {M : DifferentialGraded.LeftModule C} (x : (kDualLeft k M).M) :
    dualFun ((kDualLeft k M).d x) = dualD0 M (dualFun x) := rfl

theorem dualFun_op_smul {M : DifferentialGraded.LeftModule C} (a : C.A) (x : (kDualLeft k M).M) :
    dualFun (MulOpposite.op a • x) = dualSMul M (MulOpposite.op a) (dualFun x) := rfl

/-- Construct a point of `kDualLeft k M` from a functional in `dualCarrier M`. -/
def dualOf {M : DifferentialGraded.LeftModule C} (l : Module.Dual k M.M)
    (hl : l ∈ dualCarrier M) : (kDualLeft k M).M := ⟨l, hl⟩

@[simp] theorem dualFun_dualOf {M : DifferentialGraded.LeftModule C} (l : Module.Dual k M.M)
    (hl : l ∈ dualCarrier M) : dualFun (dualOf l hl) = l := rfl

/-- Extend a functional on `M.grading (-n)` by zero to `M.M`. -/
def extendDual (M : DifferentialGraded.LeftModule C) (n : ℤ)
    (μ : Module.Dual k (M.grading (-n))) : Module.Dual k M.M :=
  μ.comp ((DirectSum.component k ℤ (fun i ↦ M.grading i) (-n)).comp
    (DirectSum.decomposeLinearEquiv M.grading).toLinearMap)

@[simp] theorem extendDual_apply (M : DifferentialGraded.LeftModule C) (n : ℤ)
    (μ : Module.Dual k (M.grading (-n))) (x : M.M) :
    extendDual M n μ x = μ ((DirectSum.decompose M.grading x) (-n)) := rfl

theorem extendDual_mem (M : DifferentialGraded.LeftModule C) (n : ℤ)
    (μ : Module.Dual k (M.grading (-n))) : extendDual M n μ ∈ dualPiece M n := by
  intro m hm y hy
  rw [extendDual_apply, show (DirectSum.decompose M.grading y) (-n) = 0 from
    Subtype.ext (DirectSum.decompose_of_mem_ne M.grading hy hm), map_zero]

/-- Degree-`n` piece of `kDualLeft k M` is `Module.Dual k (M.grading (-n))`. -/
def dualGradingEquiv (M : DifferentialGraded.LeftModule C) (n : ℤ) :
    (kDualLeft k M).grading n ≃ₗ[k] Module.Dual k (M.grading (-n)) where
  toFun x := (dualFun (x : (kDualLeft k M).M)).comp (M.grading (-n)).subtype
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun μ := ⟨dualOf (extendDual M n μ) (Submodule.mem_iSup_of_mem n (extendDual_mem M n μ)),
    mem_kDualLeft_grading.mpr (extendDual_mem M n μ)⟩
  left_inv x := by
    apply Subtype.ext
    apply dualFun_injective
    ext y
    refine DifferentialGraded.LeftModule.induction_homogeneous (M := M)
      (p := fun z ↦ extendDual M n ((dualFun (x : (kDualLeft k M).M)).comp
        (M.grading (-n)).subtype) z = dualFun (x : (kDualLeft k M).M) z) y
      (fun m z hz ↦ ?_) (by simp) (fun z z' hz hz' ↦ by rw [map_add, map_add, hz, hz'])
    by_cases hm : m = -n
    · subst hm
      rw [extendDual_apply, show (DirectSum.decompose M.grading z) (-n) = ⟨z, hz⟩ from
        Subtype.ext (DirectSum.decompose_of_mem_same M.grading hz)]
      rfl
    · rw [extendDual_mem M n _ m hm z hz, (mem_kDualLeft_grading.mp x.property) m hm z hz]
  right_inv μ := by
    ext ⟨y, hy⟩
    change extendDual M n μ y = μ ⟨y, hy⟩
    rw [extendDual_apply, show (DirectSum.decompose M.grading y) (-n) = ⟨y, hy⟩ from
      Subtype.ext (DirectSum.decompose_of_mem_same M.grading hy)]

/-! #### The left `C`-action on `kDualLeft k (LeftModule.regular C)` -/

/-- Parity operator on `C` is multiplicative: `parity(a * b) = parity(a) * parity(b)`. -/
theorem parity_mul (C : DifferentialGradedAlgebra.{u, u} k) (a b : C.A) :
    DirectSum.parity C.grading (a * b) =
      DirectSum.parity C.grading a * DirectSum.parity C.grading b := by
  induction a using DirectSum.Decomposition.inductionOn C.grading with
  | zero => simp
  | add a₁ a₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
  | @homogeneous r a =>
    induction b using DirectSum.Decomposition.inductionOn C.grading with
    | zero => simp
    | add b₁ b₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
    | @homogeneous s b =>
      rw [DirectSum.parity_apply_of_mem C.grading a.property,
        DirectSum.parity_apply_of_mem C.grading b.property,
        DirectSum.parity_apply_of_mem C.grading (SetLike.mul_mem_graded a.property b.property),
        Int.negOnePow_add, Units.val_mul, smul_mul_smul_comm]

theorem parity_one (C : DifferentialGradedAlgebra.{u, u} k) :
    DirectSum.parity C.grading (1 : C.A) = 1 := by
  rw [DirectSum.parity_apply_of_mem C.grading (SetLike.one_mem_graded C.grading)]
  simp

/-- Left `C`-action on `Module.Dual k C.A`: `(a • λ)(x) = λ(x * parity(a))`. -/
def leftDualSMul (C : DifferentialGradedAlgebra.{u, u} k) (a : C.A) (l : Module.Dual k C.A) :
    Module.Dual k C.A where
  toFun x := l (x * DirectSum.parity C.grading a)
  map_add' x y := by rw [add_mul, map_add]
  map_smul' r x := by rw [smul_mul_assoc, map_smul, RingHom.id_apply]

@[simp] theorem leftDualSMul_apply (C : DifferentialGradedAlgebra.{u, u} k) (a : C.A)
    (l : Module.Dual k C.A) (x : C.A) :
    leftDualSMul C a l x = l (x * DirectSum.parity C.grading a) := rfl

theorem leftDualSMul_mem_dualPiece (C : DifferentialGradedAlgebra.{u, u} k) {r n : ℤ}
    {a : C.A} (ha : a ∈ C.grading r) {l : Module.Dual k C.A}
    (hl : l ∈ dualPiece (DifferentialGraded.LeftModule.regular C) n) :
    leftDualSMul C a l ∈ dualPiece (DifferentialGraded.LeftModule.regular C) (r + n) := by
  intro j hj x hx
  rw [leftDualSMul_apply, DirectSum.parity_apply_of_mem C.grading ha, mul_smul_comm, map_zsmul,
    hl (j + r) (by omega) _ (SetLike.mul_mem_graded hx ha), smul_zero]

theorem leftDualSMul_mem_dualCarrier_of_mem (C : DifferentialGradedAlgebra.{u, u} k) {r : ℤ}
    {a : C.A} (ha : a ∈ C.grading r) {l : Module.Dual k C.A}
    (hl : l ∈ dualCarrier (DifferentialGraded.LeftModule.regular C)) :
    leftDualSMul C a l ∈ dualCarrier (DifferentialGraded.LeftModule.regular C) :=
  map_mem_dualCarrier (M := DifferentialGraded.LeftModule.regular C)
    (N := DifferentialGraded.LeftModule.regular C)
    (AddMonoidHom.mk' (leftDualSMul C a) fun _ _ ↦ by ext; rfl)
    (fun n _ hz ↦ Submodule.mem_iSup_of_mem (r + n) (leftDualSMul_mem_dualPiece C ha hz)) hl

theorem leftDualSMul_mem_dualCarrier (C : DifferentialGradedAlgebra.{u, u} k) (a : C.A)
    {l : Module.Dual k C.A} (hl : l ∈ dualCarrier (DifferentialGraded.LeftModule.regular C)) :
    leftDualSMul C a l ∈ dualCarrier (DifferentialGraded.LeftModule.regular C) := by
  classical
  have hsum := DirectSum.sum_support_decompose C.grading a
  let φ : C.A →+ Module.Dual k C.A :=
    AddMonoidHom.mk' (fun b ↦ leftDualSMul C b l) fun b c ↦ by
      ext x; simp [leftDualSMul, map_add, mul_add]
  have key : leftDualSMul C a l =
      ∑ m ∈ DFinsupp.support (DirectSum.decompose C.grading a),
        leftDualSMul C ((DirectSum.decompose C.grading a) m : C.A) l := by
    have h0 : leftDualSMul C a l = φ a := rfl
    rw [h0]
    conv_lhs => rw [← hsum]
    rw [map_sum]
    rfl
  rw [key]
  exact Submodule.sum_mem _ fun m _ ↦
    leftDualSMul_mem_dualCarrier_of_mem C ((DirectSum.decompose C.grading a) m).property hl

/-- Left Leibniz rule for `dualD0` and `leftDualSMul`. -/
theorem dualD0_leftDualSMul (C : DifferentialGradedAlgebra.{u, u} k) {r : ℤ}
    {a : C.A} (ha : a ∈ C.grading r) (l : Module.Dual k C.A) :
    dualD0 (DifferentialGraded.LeftModule.regular C) (leftDualSMul C a l) =
      leftDualSMul C (C.d a) l +
        (r.negOnePow : ℤ) •
          leftDualSMul C a (dualD0 (DifferentialGraded.LeftModule.regular C) l) := by
  ext y
  refine DifferentialGraded.LeftModule.induction_homogeneous
    (M := DifferentialGraded.LeftModule.regular C)
    (p := fun z ↦ dualD0 (DifferentialGraded.LeftModule.regular C) (leftDualSMul C a l) z =
      (leftDualSMul C (C.d a) l +
        (r.negOnePow : ℤ) •
          leftDualSMul C a (dualD0 (DifferentialGraded.LeftModule.regular C) l)) z)
    y (fun j z hz ↦ ?_) (by simp) (fun z z' hz hz' ↦ by rw [map_add, map_add, hz, hz'])
  have hL : dualD0 (DifferentialGraded.LeftModule.regular C) (leftDualSMul C a l) z =
      ((j + r).negOnePow : ℤ) • l (C.d z * a) := by
    rw [dualD0_apply, DifferentialGraded.LeftModule.signedDifferential_apply_mem _ hz, map_zsmul,
      leftDualSMul_apply, DirectSum.parity_apply_of_mem C.grading ha, mul_smul_comm, map_zsmul,
      smul_smul, Int.negOnePow_add, Units.val_mul]
  have hR1 : leftDualSMul C (C.d a) l z = -((r.negOnePow : ℤ) • l (z * C.d a)) := by
    rw [leftDualSMul_apply, DirectSum.parity_apply_of_mem C.grading (C.d_mem r a ha),
      mul_smul_comm, map_zsmul, Int.negOnePow_succ, Units.val_neg, neg_smul]
  have hR2 : ((r.negOnePow : ℤ) •
      leftDualSMul C a (dualD0 (DifferentialGraded.LeftModule.regular C) l)) z =
      ((j + r).negOnePow : ℤ) • l (C.d z * a) + (r.negOnePow : ℤ) • l (z * C.d a) := by
    rw [LinearMap.smul_apply, leftDualSMul_apply, dualD0_apply,
      DirectSum.parity_apply_of_mem C.grading ha, mul_smul_comm, map_zsmul, map_zsmul, smul_smul,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul,
      DifferentialGraded.LeftModule.signedDifferential_apply_mem _ (SetLike.mul_mem_graded hz ha),
      map_zsmul, C.leibniz j r z a hz ha, map_add, map_zsmul, smul_add, smul_smul,
      show ((j + r).negOnePow : ℤ) * (j.negOnePow : ℤ) = (r.negOnePow : ℤ) by
        rw [Int.negOnePow_add, Units.val_mul, mul_comm (j.negOnePow : ℤ), mul_assoc,
          ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]]
  rw [LinearMap.add_apply, hL, hR1, hR2]
  abel

/-- Left `C`-module structure on `↥(dualSub (LeftModule.regular C))`. -/
@[instance_reducible]
def dualLeftModuleInst (C : DifferentialGradedAlgebra.{u, u} k) :
    Module C.A (kDualLeft k (DifferentialGraded.LeftModule.regular C)).M where
  smul a x := dualOf (leftDualSMul C a (dualFun x)) (leftDualSMul_mem_dualCarrier C a (dualFun_mem x))
  one_smul x := dualFun_injective (by
    ext y; change (dualFun x) (y * DirectSum.parity C.grading 1) = dualFun x y
    rw [parity_one, mul_one])
  mul_smul a b x := dualFun_injective (by
    ext y
    change (dualFun x) (y * DirectSum.parity C.grading (a * b)) =
      (dualFun x) ((y * DirectSum.parity C.grading a) * DirectSum.parity C.grading b)
    rw [parity_mul, mul_assoc])
  smul_zero _ := dualFun_injective (by ext y; rfl)
  smul_add _ _ _ := dualFun_injective (by ext y; rfl)
  add_smul a b x := dualFun_injective (by
    ext y
    change (dualFun x) (y * DirectSum.parity C.grading (a + b)) =
      (dualFun x) (y * DirectSum.parity C.grading a) +
        (dualFun x) (y * DirectSum.parity C.grading b)
    rw [map_add, mul_add, map_add])
  zero_smul x := dualFun_injective (by
    ext y
    change (dualFun x) (y * DirectSum.parity C.grading 0) = 0
    rw [map_zero, mul_zero, map_zero])

/-- `kDualLeft k (LeftModule.regular C)` equipped with its left dg `C`-module structure. -/
def dualLeftModule (k : Type u) [Field k] (C : DifferentialGradedAlgebra.{u, u} k) :
    DifferentialGraded.LeftModule C :=
  letI : Module C.A (kDualLeft k (DifferentialGraded.LeftModule.regular C)).M :=
    dualLeftModuleInst C
  { M := (kDualLeft k (DifferentialGraded.LeftModule.regular C)).M
    isScalarTower := IsScalarTower.of_algebraMap_smul fun r x ↦ dualFun_injective (by
      ext y
      change (dualFun x) (y * DirectSum.parity C.grading (algebraMap k C.A r)) = r • dualFun x y
      have hr : algebraMap k C.A r ∈ C.grading 0 := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact (C.grading 0).smul_mem r (SetLike.one_mem_graded C.grading)
      rw [DirectSum.parity_apply_of_mem C.grading hr, Int.negOnePow_zero, Units.val_one, one_smul,
        ← Algebra.commutes, ← Algebra.smul_def, map_smul])
    grading := (kDualLeft k (DifferentialGraded.LeftModule.regular C)).grading
    decomposition := (kDualLeft k (DifferentialGraded.LeftModule.regular C)).decomposition
    smul_mem r n a x ha hx :=
      mem_kDualLeft_grading.mpr
        (leftDualSMul_mem_dualPiece C ha (mem_kDualLeft_grading.mp hx))
    d := (kDualLeft k (DifferentialGraded.LeftModule.regular C)).d
    d_comp_d := (kDualLeft k (DifferentialGraded.LeftModule.regular C)).d_comp_d
    d_mem := (kDualLeft k (DifferentialGraded.LeftModule.regular C)).d_mem
    leibniz r n a x ha _ := Subtype.ext (dualD0_leftDualSMul C ha (dualFun x)) }

end KDual

/-- The `k`-dual `(C, C)`-bimodule `DC = Hom_k(C, k)` with degree-`n` piece `Dual_k(C^{-n})`. -/
def dualBimodule (k : Type u) [Field k] (C : DifferentialGradedAlgebra.{u, u} k) :
    DifferentialGraded.Bimodule C C where
  rightModule := KDual.kDualLeft k (DifferentialGraded.LeftModule.regular C)
  leftAction :=
    let L := KDual.dualLeftModule k C
    let hIso : L.toCochainComplex C ≅
        (KDual.kDualLeft k (DifferentialGraded.LeftModule.regular C)).toCochainComplex :=
      Iso.refl _
    ⟨DifferentialGraded.LeftModule.leftAction C L _ hIso, fun n a ↦ by
      let : Module C.A (KDual.kDualLeft k (DifferentialGraded.LeftModule.regular C)).M :=
        KDual.dualLeftModuleInst C
      refine ⟨⟨{
          toFun := fun x ↦ (a : C.A) • x
          map_add' := fun x y ↦ smul_add (a : C.A) x y
          map_smul' := fun r x ↦ by
            refine KDual.dualFun_injective (LinearMap.ext fun y ↦ ?_)
            change (r • KDual.dualFun x) (y * DirectSum.parity C.grading a) =
              r • KDual.dualFun x (y * DirectSum.parity C.grading a)
            rfl },
        fun p x hx ↦ by
          have hmem := L.smul_mem n p (a : C.A) x a.property hx
          rwa [add_comm] at hmem,
        fun b x ↦ KDual.dualFun_injective (LinearMap.ext fun y ↦ by
          change (KDual.dualFun x) (b * (y * DirectSum.parity C.grading a)) =
            (KDual.dualFun x) ((b * y) * DirectSum.parity C.grading a)
          rw [mul_assoc])⟩,
        fun p x ↦ by
          have h := DifferentialGraded.LeftModule.leftAction_apply C L _ hIso n p a x
          exact congrArg Subtype.val h⟩⟩

/-- The right Serre functor `(-) ⊗_C^L DC : D(C) ⥤ D(C)`. -/
abbrev rightSerreFunctor (k : Type u) [Field k] (C : DifferentialGradedAlgebra.{u, u} k) :
    derivedCategory' C ⥤ derivedCategory' C :=
  DifferentialGraded.Bimodule.derivedTensorFunctor (dualBimodule k C)

end GorensteinSymmetry.Part5
