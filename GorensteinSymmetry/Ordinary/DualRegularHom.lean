module

public import GorensteinSymmetry.Ordinary.PerfectProjDim
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-! # Cohomological Hom identifications for projective and injective modules

For an abelian category `C` with its standard derived category:
* If `P : C` is projective, taking `H^0` gives a natural bijection
  `((DerivedCategory.singleFunctor C 0).obj P ⟶ X) ≃ (P ⟶ (DerivedCategory.homologyFunctor C 0).obj X)`.
* If `I : C` is injective, taking `H^0` gives a natural bijection
  `(X ⟶ (DerivedCategory.singleFunctor C 0).obj I) ≃ ((DerivedCategory.homologyFunctor C 0).obj X ⟶ I)`.

Specializing to `C = ModuleCat.{u} S` with `P = S` and `I = DualRegLeft k S` yields the natural
`k`-linear duality

  `(X ⟶ (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of S (DualRegLeft k S)))`
  `  ≃ₗ[k] Module.Dual k (regularObj S ⟶ X)`

for every object `X : DerivedCategory (ModuleCat.{u} S)`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory

namespace GorensteinSymmetry.Ordinary

universe u

section GeneralAbelian

variable {C : Type (u + 1)} [Category.{u} C] [Abelian C]

attribute [local instance] HasDerivedCategory.standard

/-- `from_singleFunctor_obj_eq_zero_of_projective` lifted to arbitrary `X` with `X.IsLE n`. -/
lemma hom_from_singleFunctor_eq_zero_of_projective_of_isLE {P : C} [Projective P]
    {X : DerivedCategory C} {n : ℤ} (hn : n < 0) [X.IsLE n]
    (f : (singleFunctor C 0).obj P ⟶ X) : f = 0 := by
  obtain ⟨L, _, ⟨eL⟩⟩ := X.exists_iso_Q_obj_of_isLE n
  have h0 : (singleFunctorIsoCompQ C 0).inv.app P ≫ f ≫ eL.hom = 0 :=
    from_singleFunctor_obj_eq_zero_of_projective _ n hn
  have h1 : f ≫ eL.hom = 0 := by
    simpa using congrArg (fun g ↦ (singleFunctorIsoCompQ C 0).hom.app P ≫ g) h0
  exact (cancel_mono eL.hom).mp (by simpa using h1)

/-- `to_singleFunctor_obj_eq_zero_of_injective` lifted to arbitrary `X` with `X.IsGE n`. -/
lemma hom_to_singleFunctor_eq_zero_of_injective_of_isGE {I : C} [Injective I]
    {X : DerivedCategory C} {n : ℤ} (hn : 0 < n) [X.IsGE n]
    (f : X ⟶ (singleFunctor C 0).obj I) : f = 0 := by
  obtain ⟨K, _, ⟨eK⟩⟩ := X.exists_iso_Q_obj_of_isGE n
  have h0 : eK.inv ≫ f ≫ (singleFunctorIsoCompQ C 0).hom.app I = 0 :=
    to_singleFunctor_obj_eq_zero_of_injective _ n hn
  have h1 : f ≫ (singleFunctorIsoCompQ C 0).hom.app I = 0 := by
    simpa using congrArg (fun g ↦ eK.hom ≫ g) h0
  exact (cancel_mono ((singleFunctorIsoCompQ C 0).hom.app I)).mp (by simpa using h1)

lemma bijective_comp_right_iso {D : Type*} [Category D] {A B B' : D} (e : B ≅ B') :
    Function.Bijective (fun f : A ⟶ B ↦ f ≫ e.hom) :=
  ⟨fun _ _ h ↦ (cancel_mono e.hom).mp h, fun g ↦ ⟨g ≫ e.inv, by simp⟩⟩

lemma bijective_comp_left_iso {D : Type*} [Category D] {A A' B : D} (e : A ≅ A') :
    Function.Bijective (fun f : A' ⟶ B ↦ e.hom ≫ f) :=
  ⟨fun _ _ h ↦ (cancel_epi e.hom).mp h, fun g ↦ ⟨e.inv ≫ g, by simp⟩⟩

/-- If `X` is concentrated in degree `0`, then `homologyFunctor C 0` is bijective on morphisms
from `(singleFunctor C 0).obj A` to `X`. -/
lemma bijective_homologyFunctor_map_to_concentrated {A : C} {X : DerivedCategory C}
    [X.IsGE 0] [X.IsLE 0] :
    Function.Bijective (fun f : (singleFunctor C 0).obj A ⟶ X ↦
      (homologyFunctor C 0).map f) := by
  obtain ⟨Y, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X 0
  have h1 : Function.Bijective
      (fun f : (singleFunctor C 0).obj A ⟶ (singleFunctor C 0).obj Y ↦
        (homologyFunctor C 0).map f) := by
    constructor
    · intro f₁ f₂ h
      dsimp only at h
      obtain ⟨g₁, rfl⟩ := (singleFunctor C 0).map_surjective f₁
      obtain ⟨g₂, rfl⟩ := (singleFunctor C 0).map_surjective f₂
      have hnat₁ := (singleFunctorCompHomologyFunctorIso C 0).hom.naturality g₁
      have hnat₂ := (singleFunctorCompHomologyFunctorIso C 0).hom.naturality g₂
      dsimp at hnat₁ hnat₂
      have hg : g₁ = g₂ := (cancel_epi ((singleFunctorCompHomologyFunctorIso C 0).hom.app A)).mp <| by
        rw [← hnat₁, ← hnat₂, h]
      rw [hg]
    · intro h
      let g : A ⟶ Y := (singleFunctorCompHomologyFunctorIso C 0).inv.app A ≫ h ≫
        (singleFunctorCompHomologyFunctorIso C 0).hom.app Y
      refine ⟨(singleFunctor C 0).map g, ?_⟩
      have hnat := (singleFunctorCompHomologyFunctorIso C 0).hom.naturality g
      dsimp at hnat
      apply (cancel_mono ((singleFunctorCompHomologyFunctorIso C 0).hom.app Y)).mp
      rw [hnat]
      dsimp only [g]
      simp
  have h2 : (fun f : (singleFunctor C 0).obj A ⟶ X ↦ (homologyFunctor C 0).map f) =
      (fun g : (homologyFunctor C 0).obj ((singleFunctor C 0).obj A) ⟶
          (homologyFunctor C 0).obj ((singleFunctor C 0).obj Y) ↦
        g ≫ ((homologyFunctor C 0).mapIso e).inv) ∘
      (fun f : (singleFunctor C 0).obj A ⟶ (singleFunctor C 0).obj Y ↦
        (homologyFunctor C 0).map f) ∘
      (fun f : (singleFunctor C 0).obj A ⟶ X ↦ f ≫ e.hom) := by
    funext f; simp [← Functor.map_comp]
  rw [h2]
  exact (bijective_comp_right_iso ((homologyFunctor C 0).mapIso e).symm).comp
    (h1.comp (bijective_comp_right_iso e))

/-- If `X` is concentrated in degree `0`, then `homologyFunctor C 0` is bijective on morphisms
from `X` to `(singleFunctor C 0).obj A`. -/
lemma bijective_homologyFunctor_map_from_concentrated {A : C} {X : DerivedCategory C}
    [X.IsGE 0] [X.IsLE 0] :
    Function.Bijective (fun f : X ⟶ (singleFunctor C 0).obj A ↦
      (homologyFunctor C 0).map f) := by
  obtain ⟨Y, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X 0
  have h1 : Function.Bijective
      (fun f : (singleFunctor C 0).obj Y ⟶ (singleFunctor C 0).obj A ↦
        (homologyFunctor C 0).map f) := by
    constructor
    · intro f₁ f₂ h
      dsimp only at h
      obtain ⟨g₁, rfl⟩ := (singleFunctor C 0).map_surjective f₁
      obtain ⟨g₂, rfl⟩ := (singleFunctor C 0).map_surjective f₂
      have hnat₁ := (singleFunctorCompHomologyFunctorIso C 0).hom.naturality g₁
      have hnat₂ := (singleFunctorCompHomologyFunctorIso C 0).hom.naturality g₂
      dsimp at hnat₁ hnat₂
      have hg : g₁ = g₂ := (cancel_epi ((singleFunctorCompHomologyFunctorIso C 0).hom.app Y)).mp <| by
        rw [← hnat₁, ← hnat₂, h]
      rw [hg]
    · intro h
      let g : Y ⟶ A := (singleFunctorCompHomologyFunctorIso C 0).inv.app Y ≫ h ≫
        (singleFunctorCompHomologyFunctorIso C 0).hom.app A
      refine ⟨(singleFunctor C 0).map g, ?_⟩
      have hnat := (singleFunctorCompHomologyFunctorIso C 0).hom.naturality g
      dsimp at hnat
      apply (cancel_mono ((singleFunctorCompHomologyFunctorIso C 0).hom.app A)).mp
      rw [hnat]
      dsimp only [g]
      simp
  have h2 : (fun f : X ⟶ (singleFunctor C 0).obj A ↦ (homologyFunctor C 0).map f) =
      (fun g : (homologyFunctor C 0).obj ((singleFunctor C 0).obj Y) ⟶
          (homologyFunctor C 0).obj ((singleFunctor C 0).obj A) ↦
        ((homologyFunctor C 0).mapIso e).hom ≫ g) ∘
      (fun f : (singleFunctor C 0).obj Y ⟶ (singleFunctor C 0).obj A ↦
        (homologyFunctor C 0).map f) ∘
      (fun f : X ⟶ (singleFunctor C 0).obj A ↦ e.inv ≫ f) := by
    funext f; simp [← Functor.map_comp]
  rw [h2]
  exact (bijective_comp_left_iso ((homologyFunctor C 0).mapIso e)).comp
    (h1.comp (bijective_comp_left_iso e.symm))

private lemma isZero_homology_of_isGE (X : DerivedCategory C) (n i : ℤ) [X.IsGE n] (hi : i < n) :
    IsZero ((homologyFunctor C i).obj X) :=
  (DerivedCategory.isGE_iff X n).mp inferInstance i hi

private lemma isZero_homology_of_isLE (X : DerivedCategory C) (n i : ℤ) [X.IsLE n] (hi : n < i) :
    IsZero ((homologyFunctor C i).obj X) :=
  (DerivedCategory.isLE_iff X n).mp inferInstance i hi

private lemma isIso_of_exact_zeros {A B : C} (f : A ⟶ B)
    {X Y : C} {u : X ⟶ A} {v : B ⟶ Y}
    (hX : IsZero X) (hY : IsZero Y)
    (h1 : (ShortComplex.mk u f (hX.eq_of_src _ _)).Exact)
    (h2 : (ShortComplex.mk f v (hY.eq_of_tgt _ _)).Exact) : IsIso f := by
  have hmono : Mono f := h1.mono_g (hX.eq_of_src _ _)
  have hepi : Epi f := h2.epi_f (hY.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi f

private lemma isZero_of_exact_zeros {A B D : C} {u : A ⟶ B} {v : B ⟶ D}
    (hA : IsZero A) (hD : IsZero D)
    (hex : (ShortComplex.mk u v (hA.eq_of_src _ _)).Exact) : IsZero B := by
  have hmono : Mono v := hex.mono_g (hA.eq_of_src _ _)
  have hv0 : v = 0 := hD.eq_of_tgt _ _
  rw [IsZero.iff_id_eq_zero]
  exact (cancel_mono v).mp (by simp [hv0])

/-- For any projective `P : C` and any `X : DerivedCategory C`, applying `homologyFunctor C 0`
is bijective on `((singleFunctor C 0).obj P ⟶ X)`. -/
theorem bijective_homologyFunctor_map_of_projective (P : C) [Projective P] (X : DerivedCategory C) :
    Function.Bijective (fun f : (singleFunctor C 0).obj P ⟶ X ↦
      (homologyFunctor C 0).map f) := by
  let t := DerivedCategory.TStructure.t (C := C)
  let Y := (t.truncGE 0).obj X
  let Z := (t.truncLT 1).obj Y
  let π₀ : X ⟶ Y := (t.truncGEπ 0).app X
  have hT₀ := t.triangleLTGE_distinguished 0 X
  have hLT₀_neg : ((t.truncLT 0).obj X).IsLE (-1) :=
    t.isLE_truncLT_obj X 0 (-1) (by omega)
  have hLT₀_shift : (((t.truncLT 0).obj X)⟦(1 : ℤ)⟧).IsLE (-2) :=
    t.isLE_shift ((t.truncLT 0).obj X) (-1) 1 (-2) (by omega)
  have hπ₀_bij : Function.Bijective (fun f : (singleFunctor C 0).obj P ⟶ X ↦ f ≫ π₀) := by
    constructor
    · intro f₁ f₂ hf
      dsimp only at hf
      have hsub : (f₁ - f₂) ≫ π₀ = 0 := by rw [Preadditive.sub_comp, hf, sub_self]
      obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT₀ (f₁ - f₂) hsub
      have hg0 : g = 0 := @hom_from_singleFunctor_eq_zero_of_projective_of_isLE _ _ _ _ _
        ((t.truncLT 0).obj X) (-1) (by omega) hLT₀_neg g
      exact sub_eq_zero.mp (by rw [hg, hg0, zero_comp])
    · intro g
      have h0 : g ≫ (t.truncGEδLT 0).app X = 0 :=
        @hom_from_singleFunctor_eq_zero_of_projective_of_isLE _ _ _ _ _
          (((t.truncLT 0).obj X)⟦(1 : ℤ)⟧) (-2) (by omega) hLT₀_shift
          (g ≫ (t.truncGEδLT 0).app X)
      obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₃ _ hT₀ g h0
      exact ⟨f, hf.symm⟩
  let ι₁ : Z ⟶ Y := (t.truncLTι 1).app Y
  have hT₁ := t.triangleLTGE_distinguished 1 Y
  have hP_le : t.IsLE ((singleFunctor C 0).obj P) 0 := inferInstance
  have hGE₁ : t.IsGE ((t.truncGE 1).obj Y) 1 := inferInstance
  have hGE₁_neg : t.IsGE (((t.truncGE 1).obj Y)⟦(-1 : ℤ)⟧) 2 :=
    t.isGE_shift ((t.truncGE 1).obj Y) 1 (-1) 2 (by omega)
  have hι₁_bij : Function.Bijective (fun f : (singleFunctor C 0).obj P ⟶ Z ↦ f ≫ ι₁) := by
    constructor
    · intro f₁ f₂ hf
      dsimp only at hf
      have hsub : (f₁ - f₂) ≫ ι₁ = 0 := by rw [Preadditive.sub_comp, hf, sub_self]
      have hT₁_rot := Pretriangulated.inv_rot_of_distTriang _ hT₁
      obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT₁_rot (f₁ - f₂) hsub
      have hg0 : g = 0 := t.zero_of_isLE_of_isGE g 0 2 (by omega) hP_le hGE₁_neg
      exact sub_eq_zero.mp (by rw [hg, hg0, zero_comp])
    · intro g
      have h0 : g ≫ (t.truncGEπ 1).app Y = 0 :=
        t.zero_of_isLE_of_isGE (g ≫ (t.truncGEπ 1).app Y) 0 1 (by omega) hP_le hGE₁
      obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₂ _ hT₁ g h0
      exact ⟨f, hf.symm⟩
  have hZ_le : Z.IsLE 0 := t.isLE_truncLT_obj Y 1 0 (by omega)
  have hZ_ge : Z.IsGE 0 := by
    rw [DerivedCategory.isGE_iff]
    intro i hi
    have hY_zero : IsZero ((homologyFunctor C i).obj Y) :=
      isZero_homology_of_isGE Y 0 i hi
    have hGE_zero : IsZero ((homologyFunctor C (i - 1)).obj ((t.truncGE 1).obj Y)) :=
      isZero_homology_of_isGE ((t.truncGE 1).obj Y) 1 (i - 1) (by omega)
    have hH_exact := (homologyFunctor C 0).homologySequence_exact₁ _ hT₁ (i - 1) i (by omega)
    exact isZero_of_exact_zeros hGE_zero hY_zero hH_exact
  have hπ₀_H0 : IsIso ((homologyFunctor C 0).map π₀) := by
    have h0 : IsZero ((homologyFunctor C 0).obj ((t.truncLT 0).obj X)) :=
      isZero_homology_of_isLE ((t.truncLT 0).obj X) (-1) 0 (by omega)
    have h1 : IsZero ((homologyFunctor C 1).obj ((t.truncLT 0).obj X)) :=
      isZero_homology_of_isLE ((t.truncLT 0).obj X) (-1) 1 (by omega)
    have hex1 := (homologyFunctor C 0).homologySequence_exact₂ _ hT₀ 0
    have hex2 := (homologyFunctor C 0).homologySequence_exact₃ _ hT₀ 0 1 (by omega)
    exact isIso_of_exact_zeros ((homologyFunctor C 0).map π₀) h0 h1 hex1 hex2
  have hι₁_H0 : IsIso ((homologyFunctor C 0).map ι₁) := by
    have h0 : IsZero ((homologyFunctor C (-1)).obj ((t.truncGE 1).obj Y)) :=
      isZero_homology_of_isGE ((t.truncGE 1).obj Y) 1 (-1) (by omega)
    have h1 : IsZero ((homologyFunctor C 0).obj ((t.truncGE 1).obj Y)) :=
      isZero_homology_of_isGE ((t.truncGE 1).obj Y) 1 0 (by omega)
    have hex1 := (homologyFunctor C 0).homologySequence_exact₁ _ hT₁ (-1) 0 (by omega)
    have hex2 := (homologyFunctor C 0).homologySequence_exact₂ _ hT₁ 0
    exact isIso_of_exact_zeros ((homologyFunctor C 0).map ι₁) h0 h1 hex1 hex2
  have hZ_bij : Function.Bijective (fun f : (singleFunctor C 0).obj P ⟶ Z ↦
      (homologyFunctor C 0).map f) := bijective_homologyFunctor_map_to_concentrated
  have hY_bij : Function.Bijective (fun f : (singleFunctor C 0).obj P ⟶ Y ↦
      (homologyFunctor C 0).map f) := by
    have hcomp_bij : Function.Bijective
        ((fun f : (singleFunctor C 0).obj P ⟶ Y ↦ (homologyFunctor C 0).map f) ∘
         (fun g : (singleFunctor C 0).obj P ⟶ Z ↦ g ≫ ι₁)) := by
      have hEq : ((fun f : (singleFunctor C 0).obj P ⟶ Y ↦ (homologyFunctor C 0).map f) ∘
          (fun g : (singleFunctor C 0).obj P ⟶ Z ↦ g ≫ ι₁)) =
          (fun h : (homologyFunctor C 0).obj ((singleFunctor C 0).obj P) ⟶ (homologyFunctor C 0).obj Z ↦
            h ≫ (asIso ((homologyFunctor C 0).map ι₁)).hom) ∘
          (fun g : (singleFunctor C 0).obj P ⟶ Z ↦ (homologyFunctor C 0).map g) := by
        funext g; simp
      rw [hEq]
      exact (bijective_comp_right_iso (asIso ((homologyFunctor C 0).map ι₁))).comp hZ_bij
    exact (Function.Bijective.of_comp_iff
      (f := fun f : (singleFunctor C 0).obj P ⟶ Y ↦ (homologyFunctor C 0).map f) hι₁_bij).mp hcomp_bij
  have hX_comp : Function.Bijective
      ((fun h : (homologyFunctor C 0).obj ((singleFunctor C 0).obj P) ⟶ (homologyFunctor C 0).obj X ↦
          h ≫ (asIso ((homologyFunctor C 0).map π₀)).hom) ∘
       (fun f : (singleFunctor C 0).obj P ⟶ X ↦ (homologyFunctor C 0).map f)) := by
    have hEq : ((fun h : (homologyFunctor C 0).obj ((singleFunctor C 0).obj P) ⟶ (homologyFunctor C 0).obj X ↦
          h ≫ (asIso ((homologyFunctor C 0).map π₀)).hom) ∘
        (fun f : (singleFunctor C 0).obj P ⟶ X ↦ (homologyFunctor C 0).map f)) =
        (fun g : (singleFunctor C 0).obj P ⟶ Y ↦ (homologyFunctor C 0).map g) ∘
        (fun f : (singleFunctor C 0).obj P ⟶ X ↦ f ≫ π₀) := by
      funext f; simp
    rw [hEq]; exact hY_bij.comp hπ₀_bij
  exact (Function.Bijective.of_comp_iff'
    (bijective_comp_right_iso (asIso ((homologyFunctor C 0).map π₀)))
    (fun f : (singleFunctor C 0).obj P ⟶ X ↦ (homologyFunctor C 0).map f)).mp hX_comp

/-- For any injective `I : C` and any `X : DerivedCategory C`, applying `homologyFunctor C 0`
is bijective on `(X ⟶ (singleFunctor C 0).obj I)`. -/
theorem bijective_homologyFunctor_map_of_injective (I : C) [Injective I] (X : DerivedCategory C) :
    Function.Bijective (fun f : X ⟶ (singleFunctor C 0).obj I ↦
      (homologyFunctor C 0).map f) := by
  let t := DerivedCategory.TStructure.t (C := C)
  let Y := (t.truncLT 1).obj X
  let Z := (t.truncGE 0).obj Y
  let ι₁ : Y ⟶ X := (t.truncLTι 1).app X
  have hT₁ := t.triangleLTGE_distinguished 1 X
  have hGE₁ : ((t.truncGE 1).obj X).IsGE 1 := inferInstance
  have hGE₁_neg : (((t.truncGE 1).obj X)⟦(-1 : ℤ)⟧).IsGE 2 :=
    t.isGE_shift ((t.truncGE 1).obj X) 1 (-1) 2 (by omega)
  have hι₁_bij : Function.Bijective (fun f : X ⟶ (singleFunctor C 0).obj I ↦ ι₁ ≫ f) := by
    constructor
    · intro f₁ f₂ hf
      dsimp only at hf
      have hsub : ι₁ ≫ (f₁ - f₂) = 0 := by rw [Preadditive.comp_sub, hf, sub_self]
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hT₁ (f₁ - f₂) hsub
      have hg0 : g = 0 := @hom_to_singleFunctor_eq_zero_of_injective_of_isGE _ _ _ _ _
        ((t.truncGE 1).obj X) 1 (by omega) hGE₁ g
      exact sub_eq_zero.mp (by rw [hg, hg0, comp_zero])
    · intro g
      have hT₁_rot := Pretriangulated.inv_rot_of_distTriang _ hT₁
      have h0' : (((t.triangleLTGE 1).obj X).invRotate).mor₁ ≫ g = 0 :=
        @hom_to_singleFunctor_eq_zero_of_injective_of_isGE _ _ _ _ _
          (((t.truncGE 1).obj X)⟦(-1 : ℤ)⟧) 2 (by omega) hGE₁_neg
          ((((t.triangleLTGE 1).obj X).invRotate).mor₁ ≫ g)
      obtain ⟨f, hf⟩ := Triangle.yoneda_exact₂ _ hT₁_rot g h0'
      exact ⟨f, hf.symm⟩
  let π₀ : Y ⟶ Z := (t.truncGEπ 0).app Y
  have hT₀ := t.triangleLTGE_distinguished 0 Y
  have hI_ge : t.IsGE ((singleFunctor C 0).obj I) 0 := inferInstance
  have hLT₀ : t.IsLE ((t.truncLT 0).obj Y) (-1) := t.isLE_truncLT_obj Y 0 (-1) (by omega)
  have hLT₀_shift : t.IsLE (((t.truncLT 0).obj Y)⟦(1 : ℤ)⟧) (-2) :=
    t.isLE_shift ((t.truncLT 0).obj Y) (-1) 1 (-2) (by omega)
  have hπ₀_bij : Function.Bijective (fun f : Z ⟶ (singleFunctor C 0).obj I ↦ π₀ ≫ f) := by
    constructor
    · intro f₁ f₂ hf
      dsimp only at hf
      have hsub : π₀ ≫ (f₁ - f₂) = 0 := by rw [Preadditive.comp_sub, hf, sub_self]
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ hT₀ (f₁ - f₂) hsub
      have hg0 : g = 0 := t.zero_of_isLE_of_isGE g (-2) 0 (by omega) hLT₀_shift hI_ge
      exact sub_eq_zero.mp (by rw [hg, hg0, comp_zero])
    · intro g
      have h0 : (t.truncLTι 0).app Y ≫ g = 0 :=
        t.zero_of_isLE_of_isGE ((t.truncLTι 0).app Y ≫ g) (-1) 0 (by omega) hLT₀ hI_ge
      obtain ⟨f, hf⟩ := Triangle.yoneda_exact₂ _ hT₀ g h0
      exact ⟨f, hf.symm⟩
  have hY_le : Y.IsLE 0 := t.isLE_truncLT_obj X 1 0 (by omega)
  have hZ_ge : Z.IsGE 0 := inferInstance
  have hZ_le : Z.IsLE 0 := by
    rw [DerivedCategory.isLE_iff]
    intro i hi
    have hY_zero : IsZero ((homologyFunctor C i).obj Y) :=
      isZero_homology_of_isLE Y 0 i hi
    have hLT_zero : IsZero ((homologyFunctor C (i + 1)).obj ((t.truncLT 0).obj Y)) :=
      isZero_homology_of_isLE ((t.truncLT 0).obj Y) (-1) (i + 1) (by omega)
    have hH_exact := (homologyFunctor C 0).homologySequence_exact₃ _ hT₀ i (i + 1) (by omega)
    exact isZero_of_exact_zeros hY_zero hLT_zero hH_exact
  have hι₁_H0 : IsIso ((homologyFunctor C 0).map ι₁) := by
    have h0 : IsZero ((homologyFunctor C (-1)).obj ((t.truncGE 1).obj X)) :=
      isZero_homology_of_isGE ((t.truncGE 1).obj X) 1 (-1) (by omega)
    have h1 : IsZero ((homologyFunctor C 0).obj ((t.truncGE 1).obj X)) :=
      isZero_homology_of_isGE ((t.truncGE 1).obj X) 1 0 (by omega)
    have hex1 := (homologyFunctor C 0).homologySequence_exact₁ _ hT₁ (-1) 0 (by omega)
    have hex2 := (homologyFunctor C 0).homologySequence_exact₂ _ hT₁ 0
    exact isIso_of_exact_zeros ((homologyFunctor C 0).map ι₁) h0 h1 hex1 hex2
  have hπ₀_H0 : IsIso ((homologyFunctor C 0).map π₀) := by
    have h0 : IsZero ((homologyFunctor C 0).obj ((t.truncLT 0).obj Y)) :=
      isZero_homology_of_isLE ((t.truncLT 0).obj Y) (-1) 0 (by omega)
    have h1 : IsZero ((homologyFunctor C 1).obj ((t.truncLT 0).obj Y)) :=
      isZero_homology_of_isLE ((t.truncLT 0).obj Y) (-1) 1 (by omega)
    have hex1 := (homologyFunctor C 0).homologySequence_exact₂ _ hT₀ 0
    have hex2 := (homologyFunctor C 0).homologySequence_exact₃ _ hT₀ 0 1 (by omega)
    exact isIso_of_exact_zeros ((homologyFunctor C 0).map π₀) h0 h1 hex1 hex2
  have hZ_bij : Function.Bijective (fun f : Z ⟶ (singleFunctor C 0).obj I ↦
      (homologyFunctor C 0).map f) := bijective_homologyFunctor_map_from_concentrated
  have hY_bij : Function.Bijective (fun f : Y ⟶ (singleFunctor C 0).obj I ↦
      (homologyFunctor C 0).map f) := by
    have hcomp_bij : Function.Bijective
        ((fun f : Y ⟶ (singleFunctor C 0).obj I ↦ (homologyFunctor C 0).map f) ∘
         (fun g : Z ⟶ (singleFunctor C 0).obj I ↦ π₀ ≫ g)) := by
      have hEq : ((fun f : Y ⟶ (singleFunctor C 0).obj I ↦ (homologyFunctor C 0).map f) ∘
          (fun g : Z ⟶ (singleFunctor C 0).obj I ↦ π₀ ≫ g)) =
          (fun h : (homologyFunctor C 0).obj Z ⟶ (homologyFunctor C 0).obj ((singleFunctor C 0).obj I) ↦
            (asIso ((homologyFunctor C 0).map π₀)).hom ≫ h) ∘
          (fun g : Z ⟶ (singleFunctor C 0).obj I ↦ (homologyFunctor C 0).map g) := by
        funext g; simp
      rw [hEq]
      exact (bijective_comp_left_iso (asIso ((homologyFunctor C 0).map π₀))).comp hZ_bij
    exact (Function.Bijective.of_comp_iff
      (f := fun f : Y ⟶ (singleFunctor C 0).obj I ↦ (homologyFunctor C 0).map f) hπ₀_bij).mp hcomp_bij
  have hX_comp : Function.Bijective
      ((fun h : (homologyFunctor C 0).obj X ⟶ (homologyFunctor C 0).obj ((singleFunctor C 0).obj I) ↦
          (asIso ((homologyFunctor C 0).map ι₁)).hom ≫ h) ∘
       (fun f : X ⟶ (singleFunctor C 0).obj I ↦ (homologyFunctor C 0).map f)) := by
    have hEq : ((fun h : (homologyFunctor C 0).obj X ⟶ (homologyFunctor C 0).obj ((singleFunctor C 0).obj I) ↦
          (asIso ((homologyFunctor C 0).map ι₁)).hom ≫ h) ∘
        (fun f : X ⟶ (singleFunctor C 0).obj I ↦ (homologyFunctor C 0).map f)) =
        (fun g : Y ⟶ (singleFunctor C 0).obj I ↦ (homologyFunctor C 0).map g) ∘
        (fun f : X ⟶ (singleFunctor C 0).obj I ↦ ι₁ ≫ f) := by
      funext f; simp
    rw [hEq]; exact hY_bij.comp hι₁_bij
  exact (Function.Bijective.of_comp_iff'
    (bijective_comp_left_iso (asIso ((homologyFunctor C 0).map ι₁)))
    (fun f : X ⟶ (singleFunctor C 0).obj I ↦ (homologyFunctor C 0).map f)).mp hX_comp

end GeneralAbelian

section DualRegularLeftHom

variable {k : Type u} [Field k] {S : Type u} [Ring S] [Algebra k S]

attribute [local instance] HasDerivedCategory.standard

/-- `DualRegLeft k S` is an injective left `S`-module. -/
lemma injective_dualRegLeft : Injective (ModuleCat.of S (DualRegLeft k S)) := by
  let E := opOpEquivModuleCat S
  have : E.functor.Additive := {}
  let eDualLin : (E.functor.obj (ModuleCat.of S (DualRegLeft k S))) ≃ₗ[(Sᵐᵒᵖ)ᵐᵒᵖ]
      DualMod k Sᵐᵒᵖ Sᵐᵒᵖ :=
    { toFun := fun φ ↦ ⟨{
        toFun := fun x ↦ φ.toLinearMap x.unop
        map_add' := fun _ _ ↦ map_add φ.toLinearMap _ _
        map_smul' := fun c _ ↦ map_smul φ.toLinearMap c _ }⟩
      invFun := fun ψ ↦ ⟨{
        toFun := fun x ↦ ψ.toLinearMap (MulOpposite.op x)
        map_add' := fun _ _ ↦ map_add ψ.toLinearMap _ _
        map_smul' := fun c _ ↦ map_smul ψ.toLinearMap c _ }⟩
      left_inv := fun φ ↦ DualRegLeft.ext <| LinearMap.ext fun _ ↦ rfl
      right_inv := fun ψ ↦ DualMod.ext <| LinearMap.ext fun _ ↦ rfl
      map_add' := fun _ _ ↦ DualMod.ext <| LinearMap.ext fun _ ↦ rfl
      map_smul' := fun r φ ↦ DualMod.ext <| LinearMap.ext fun x ↦ by
        change φ.toLinearMap (x.unop * r.unop.unop) = φ.toLinearMap (x.unop * r.unop.unop)
        rfl }
  let eDual : E.functor.obj (ModuleCat.of S (DualRegLeft k S)) ≅
      ModuleCat.of (Sᵐᵒᵖ)ᵐᵒᵖ (DualMod k Sᵐᵒᵖ Sᵐᵒᵖ) :=
    eDualLin.toModuleIso
  have hI : Injective (ModuleCat.of (Sᵐᵒᵖ)ᵐᵒᵖ (DualMod k Sᵐᵒᵖ Sᵐᵒᵖ)) :=
    DualMod.injective_dualMod_regular (k := k) (R := Sᵐᵒᵖ)
  have hEI : Injective (E.functor.obj (ModuleCat.of S (DualRegLeft k S))) :=
    Injective.of_iso eDual.symm hI
  exact (injective_iff_hasInjectiveDimensionLE_zero _).mpr
    ((hasInjectiveDimensionLE_equiv_iff E 0 (ModuleCat.of S (DualRegLeft k S))).mp
      ((injective_iff_hasInjectiveDimensionLE_zero _).mp hEI))

/-- Natural `k`-linear equivalence `(M ⟶ DualRegLeft k S) ≃ₗ[k] Module.Dual k (ModuleCat.of S S ⟶ M)`
in `ModuleCat.{u} S`. -/
def moduleHomDualRegLeftEquiv (M : ModuleCat.{u} S) :
    (M ⟶ ModuleCat.of S (DualRegLeft k S)) ≃ₗ[k] Module.Dual k (ModuleCat.of S S ⟶ M) where
  toFun f :=
    { toFun := fun g ↦ (f.hom (g.hom (1 : S))).toLinearMap (1 : S)
      map_add' := fun g₁ g₂ ↦ by
        change (f.hom (g₁.hom 1 + g₂.hom 1)).toLinearMap 1 = _
        rw [map_add]; rfl
      map_smul' := fun c g ↦ by
        change (f.hom (algebraMap k S c • g.hom 1)).toLinearMap 1 =
          c • (f.hom (g.hom 1)).toLinearMap 1
        rw [f.hom.map_smul]
        change (f.hom (g.hom 1)).toLinearMap (1 * algebraMap k S c) = _
        rw [one_mul, Algebra.algebraMap_eq_smul_one, map_smul] }
  invFun φ := ModuleCat.ofHom
    { toFun := fun m ↦ ⟨{
        toFun := fun s ↦ φ (ModuleCat.ofHom (LinearMap.toSpanSingleton S M (s • m)))
        map_add' := fun s₁ s₂ ↦ by
          have h : LinearMap.toSpanSingleton S M ((s₁ + s₂) • m) =
              LinearMap.toSpanSingleton S M (s₁ • m) + LinearMap.toSpanSingleton S M (s₂ • m) :=
            LinearMap.ext fun x ↦ by simp [add_smul, smul_add]
          change φ (ModuleCat.ofHom _) = φ (ModuleCat.ofHom _) + φ (ModuleCat.ofHom _)
          rw [h, ← map_add]; rfl
        map_smul' := fun c s ↦ by
          have h : ModuleCat.ofHom (LinearMap.toSpanSingleton S M ((c • s) • m)) =
              c • ModuleCat.ofHom (LinearMap.toSpanSingleton S M (s • m)) := by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro x
            change x • ((c • s) • m) = algebraMap k S c • (x • (s • m))
            rw [Algebra.smul_def, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_assoc, Algebra.commutes]
          rw [h, φ.map_smul]; rfl }⟩
      map_add' := fun m₁ m₂ ↦ DualRegLeft.ext <| LinearMap.ext fun s ↦ by
        have h : LinearMap.toSpanSingleton S M (s • (m₁ + m₂)) =
            LinearMap.toSpanSingleton S M (s • m₁) + LinearMap.toSpanSingleton S M (s • m₂) :=
          LinearMap.ext fun x ↦ by simp [smul_add]
        change φ (ModuleCat.ofHom _) = φ (ModuleCat.ofHom _) + φ (ModuleCat.ofHom _)
        rw [h, ← map_add]; rfl
      map_smul' := fun r m ↦ DualRegLeft.ext <| LinearMap.ext fun s ↦ by
        change φ (ModuleCat.ofHom (LinearMap.toSpanSingleton S M (s • (r • m)))) =
          φ (ModuleCat.ofHom (LinearMap.toSpanSingleton S M ((s * r) • m)))
        rw [mul_smul] }
  left_inv f := by
    ext m s
    change (f.hom (LinearMap.toSpanSingleton S M (s • m) 1)).toLinearMap 1 = (f.hom m).toLinearMap s
    simp only [LinearMap.toSpanSingleton_apply, one_smul]
    rw [f.hom.map_smul]
    change (f.hom m).toLinearMap (1 * s) = (f.hom m).toLinearMap s
    rw [one_mul]
  right_inv φ := LinearMap.ext fun g ↦ by
    change φ (ModuleCat.ofHom (LinearMap.toSpanSingleton S M ((1 : S) • g.hom 1))) = φ g
    congr 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp [LinearMap.toSpanSingleton_apply, ← g.hom.map_smul]
  map_add' f₁ f₂ := LinearMap.ext fun g ↦ rfl
  map_smul' c f := LinearMap.ext fun g ↦ by
    change ((c • f).hom (g.hom 1)).toLinearMap 1 = c • (f.hom (g.hom 1)).toLinearMap 1
    have hcf : (c • f).hom (g.hom 1) = c • f.hom (g.hom 1) := rfl
    rw [hcf]
    rfl

/-- Naturality of `moduleHomDualRegLeftEquiv`. -/
lemma moduleHomDualRegLeftEquiv_naturality {M N : ModuleCat.{u} S} (u : M ⟶ N)
    (f : N ⟶ ModuleCat.of S (DualRegLeft k S)) (g : ModuleCat.of S S ⟶ M) :
    moduleHomDualRegLeftEquiv (k := k) M (u ≫ f) g =
      moduleHomDualRegLeftEquiv (k := k) N f (g ≫ u) := rfl

lemma homologyFunctor_map_smul {X Y : DerivedCategory (ModuleCat.{u} S)} (c : k) (f : X ⟶ Y) :
    (homologyFunctor (ModuleCat.{u} S) 0).map (c • f) =
      c • (homologyFunctor (ModuleCat.{u} S) 0).map f := by
  have hsmul : ∀ (Z : DerivedCategory (ModuleCat.{u} S)),
      (homologyFunctor (ModuleCat.{u} S) 0).map (c • 𝟙 Z) =
        c • 𝟙 ((homologyFunctor (ModuleCat.{u} S) 0).obj Z) := fun Z ↦ by
    let K := DerivedCategory.Q.objPreimage Z
    let e : DerivedCategory.Q.obj K ≅ Z := DerivedCategory.Q.objObjPreimageIso Z
    have h1 : c • 𝟙 Z = e.inv ≫ DerivedCategory.Q.map (c • 𝟙 K) ≫ e.hom := by
      rw [Functor.map_smul, DerivedCategory.Q.map_id, Linear.smul_comp, Linear.comp_smul,
        Category.id_comp, Iso.inv_hom_id]
    rw [h1, Functor.map_comp, Functor.map_comp]
    have hfac := (homologyFunctorFactors (ModuleCat.{u} S) 0).hom.naturality (c • 𝟙 K)
    have hfac' : (homologyFunctor (ModuleCat.{u} S) 0).map (DerivedCategory.Q.map (c • 𝟙 K)) =
        (homologyFunctorFactors (ModuleCat.{u} S) 0).hom.app K ≫
          (HomologicalComplex.homologyFunctor (ModuleCat.{u} S) (.up ℤ) 0).map (c • 𝟙 K) ≫
            (homologyFunctorFactors (ModuleCat.{u} S) 0).inv.app K := by
      rw [← Category.assoc, ← hfac]; simp
    have hHC : (HomologicalComplex.homologyFunctor (ModuleCat.{u} S) (.up ℤ) 0).map (c • 𝟙 K) =
        c • 𝟙 ((HomologicalComplex.homologyFunctor (ModuleCat.{u} S) (.up ℤ) 0).obj K) := by
      change HomologicalComplex.homologyMap (c • 𝟙 K) 0 = c • 𝟙 (K.homology 0)
      rw [← cancel_epi (K.homologyπ 0), HomologicalComplex.homologyπ_naturality,
        Linear.comp_smul, Category.comp_id]
      have hcyc : HomologicalComplex.cyclesMap (c • 𝟙 K) 0 = c • 𝟙 (K.cycles 0) := by
        rw [← cancel_mono (K.iCycles 0), HomologicalComplex.cyclesMap_i, Linear.smul_comp,
          Category.id_comp]
        change K.iCycles 0 ≫ (c • 𝟙 (K.X 0)) = c • K.iCycles 0
        rw [Linear.comp_smul, Category.comp_id]
      rw [hcyc, Linear.smul_comp, Category.id_comp]
    rw [hfac', hHC, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id_app,
      Linear.smul_comp, Linear.comp_smul]
    congr 1
    simp [← Functor.map_comp]
  have hcf : c • f = (c • 𝟙 X) ≫ f := by rw [Linear.smul_comp, Category.id_comp]
  rw [hcf, Functor.map_comp, hsmul X, Linear.smul_comp, Category.id_comp]

/-- The `k`-linear equivalence
`(X ⟶ singleFunctor 0 (DualRegLeft k S)) ≃ₗ[k] Module.Dual k (regularObj S ⟶ X)`
in `DerivedCategory (ModuleCat.{u} S)`. -/
def derivedHomDualRegLeftEquiv (X : DerivedCategory (ModuleCat.{u} S)) :
    (X ⟶ (singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S (DualRegLeft k S))) ≃ₗ[k]
      Module.Dual k (regularObj S ⟶ X) := by
  have : Projective (ModuleCat.of S S) :=
    ModuleCat.projective_of_free (Module.Free.chooseBasis S S)
  have : Injective (ModuleCat.of S (DualRegLeft k S)) := injective_dualRegLeft (k := k)
  let eI : (homologyFunctor (ModuleCat.{u} S) 0).obj
      ((singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S (DualRegLeft k S))) ≅
      ModuleCat.of S (DualRegLeft k S) :=
    (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} S) 0).app _
  let eS : (homologyFunctor (ModuleCat.{u} S) 0).obj (regularObj S) ≅ ModuleCat.of S S :=
    (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} S) 0).app _
  let eH_inj : (X ⟶ (singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S (DualRegLeft k S))) ≃ₗ[k]
      ((homologyFunctor (ModuleCat.{u} S) 0).obj X ⟶ ModuleCat.of S (DualRegLeft k S)) :=
    LinearEquiv.ofBijective
      { toFun := fun f ↦ (homologyFunctor (ModuleCat.{u} S) 0).map f ≫ eI.hom
        map_add' := fun f₁ f₂ ↦ by simp
        map_smul' := fun c f ↦ by
          dsimp only [RingHom.id_apply]
          rw [homologyFunctor_map_smul, Linear.smul_comp]
          apply ModuleCat.hom_ext
          ext x s
          change (((homologyFunctor (ModuleCat.{u} S) 0).map f ≫ eI.hom).hom x).toLinearMap
            (s * algebraMap k S c) =
            c • (((homologyFunctor (ModuleCat.{u} S) 0).map f ≫ eI.hom).hom x).toLinearMap s
          rw [← Algebra.commutes, ← Algebra.smul_def, map_smul] }
      ((bijective_comp_right_iso eI).comp
        (bijective_homologyFunctor_map_of_injective (ModuleCat.of S (DualRegLeft k S)) X))
  let eH_proj : (regularObj S ⟶ X) ≃ₗ[k]
      (ModuleCat.of S S ⟶ (homologyFunctor (ModuleCat.{u} S) 0).obj X) :=
    LinearEquiv.ofBijective
      { toFun := fun g ↦ eS.inv ≫ (homologyFunctor (ModuleCat.{u} S) 0).map g
        map_add' := fun g₁ g₂ ↦ by simp
        map_smul' := fun c g ↦ by
          dsimp only [RingHom.id_apply]
          rw [homologyFunctor_map_smul, Linear.comp_smul] }
      ((bijective_comp_left_iso eS.symm).comp
        (bijective_homologyFunctor_map_of_projective (ModuleCat.of S S) X))
  exact (eH_inj.trans
    (moduleHomDualRegLeftEquiv (k := k) ((homologyFunctor (ModuleCat.{u} S) 0).obj X))).trans
    eH_proj.dualMap

/-- Naturality of `derivedHomDualRegLeftEquiv` in `X`. -/
lemma derivedHomDualRegLeftEquiv_naturality {X Y : DerivedCategory (ModuleCat.{u} S)}
    (u : X ⟶ Y)
    (f : Y ⟶ (singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S (DualRegLeft k S)))
    (g : regularObj S ⟶ X) :
    derivedHomDualRegLeftEquiv (k := k) X (u ≫ f) g =
      derivedHomDualRegLeftEquiv (k := k) Y f (g ≫ u) := by
  dsimp only [derivedHomDualRegLeftEquiv, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    LinearEquiv.ofBijective_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Functor.map_comp, Functor.map_comp, Category.assoc]
  rfl

end DualRegularLeftHom

end GorensteinSymmetry.Ordinary
