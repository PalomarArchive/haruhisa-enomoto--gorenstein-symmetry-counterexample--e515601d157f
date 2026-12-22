module

public import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-! # Hom tests for distinguished triangles

Orthogonality to the cone is equivalent to bijectivity on Hom into all shifts
of the test object. We use this both for window kernels and for Serre gluing. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace GorensteinSymmetry

variable {C : Type*} [Category C] [HasShift C ℤ]

lemma subsingleton_shift_hom_iff (X Y : C) (n : ℤ) :
    Subsingleton (X⟦n⟧ ⟶ Y) ↔ Subsingleton (X ⟶ Y⟦-n⟧) :=
  ((shiftEquiv C n).toAdjunction.homEquiv X Y).subsingleton_congr

lemma subsingleton_hom_shift_shift (X Y : C) (a b c : ℤ) (h : a + b = c) :
    Subsingleton (X ⟶ Y⟦a⟧⟦b⟧) ↔ Subsingleton (X ⟶ Y⟦c⟧) :=
  ((Iso.refl X).homCongr ((shiftFunctorAdd' C a b c h).app Y)).subsingleton_congr.symm

omit [HasShift C ℤ] in
lemma bijective_comp_of_iso {A B Y₁ Y₂ : C} (f : A ⟶ B) (e : Y₁ ≅ Y₂)
    (h : Function.Bijective (fun β : B ⟶ Y₂ ↦ f ≫ β)) :
    Function.Bijective (fun β : B ⟶ Y₁ ↦ f ≫ β) := by
  apply (Function.Bijective.of_comp_iff' ((Iso.refl A).homCongr e).bijective _).mp
  simpa only [Function.comp_def, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
    Category.assoc] using h.comp ((Iso.refl B).homCongr e).bijective

lemma orthogonal_shifts_iff (X Y : C) :
    (∀ n : ℤ, Subsingleton (X⟦n⟧ ⟶ Y)) ↔ ∀ n : ℤ, Subsingleton (X ⟶ Y⟦n⟧) := by
  refine ⟨fun h q ↦ ?_, fun h n ↦ (subsingleton_shift_hom_iff X Y n).2 (h (-n))⟩
  have := (subsingleton_shift_hom_iff X Y (-q)).1 (h (-q))
  rwa [neg_neg] at this

variable [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

lemma bijective_precomp_of_orthogonal {T : Triangle C} (hT : T ∈ distTriang C) (Y : C)
    (h : Subsingleton (T.obj₃ ⟶ Y)) (hm : Subsingleton (T.obj₃⟦(-1 : ℤ)⟧ ⟶ Y)) :
    Function.Bijective (fun β : T.obj₂ ⟶ Y ↦ T.mor₁ ≫ β) := by
  refine ⟨fun β₁ β₂ hβ ↦ ?_, fun α ↦ ?_⟩
  · have hβ' : T.mor₁ ≫ (β₁ - β₂) = 0 := by
      rw [Preadditive.comp_sub, sub_eq_zero]; exact hβ
    obtain ⟨γ, hγ⟩ := Triangle.yoneda_exact₂ T hT _ hβ'
    rwa [h.elim γ 0, comp_zero, sub_eq_zero] at hγ
  · obtain ⟨β, hβ⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) α (hm.elim _ _)
    exact ⟨β, hβ.symm⟩

lemma bijective_postcomp_of_orthogonal {T : Triangle C} (hT : T ∈ distTriang C) (X : C)
    (h : Subsingleton (X ⟶ T.obj₃)) (hm : Subsingleton (X ⟶ T.obj₃⟦(-1 : ℤ)⟧)) :
    Function.Bijective (fun α : X ⟶ T.obj₁ ↦ α ≫ T.mor₁) := by
  refine ⟨fun α₁ α₂ hα ↦ ?_, fun β ↦ ?_⟩
  · have hα' : (α₁ - α₂) ≫ T.mor₁ = 0 := by
      rw [Preadditive.sub_comp, sub_eq_zero]; exact hα
    obtain ⟨γ, hγ⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) _ hα'
    rwa [hm.elim γ 0, zero_comp, sub_eq_zero] at hγ
  · obtain ⟨α, hα⟩ := Triangle.coyoneda_exact₂ T hT β (h.elim _ _)
    exact ⟨α, hα.symm⟩

/-- The cone is left orthogonal to all shifts of Y iff the first map
of the triangle induces bijections into all shifts of Y. -/
theorem cone_orthogonal_iff (T : Triangle C) (hT : T ∈ distTriang C) (Y : C) :
    (∀ n : ℤ, Subsingleton (T.obj₃ ⟶ Y⟦n⟧)) ↔
      ∀ q : ℤ, Function.Bijective (fun β : T.obj₂ ⟶ Y⟦q⟧ ↦ T.mor₁ ≫ β) := by
  constructor
  · intro h q
    apply bijective_precomp_of_orthogonal hT _ (h q)
    rw [subsingleton_shift_hom_iff, subsingleton_hom_shift_shift _ _ q (-(-1)) (q + 1)
      (by omega)]
    exact h _
  · intro h q
    constructor
    suffices ∀ γ : T.obj₃ ⟶ Y⟦q⟧, γ = 0 from fun γ₁ γ₂ ↦ (this γ₁).trans (this γ₂).symm
    intro γ
    have h0 : T.mor₂ ≫ γ = 0 := (h q).1 (by
      change T.mor₁ ≫ T.mor₂ ≫ γ = T.mor₁ ≫ 0
      rw [← Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, zero_comp, comp_zero])
    obtain ⟨δ, rfl⟩ := Triangle.yoneda_exact₃ T hT γ h0
    let adj := (shiftEquiv C (1 : ℤ)).toAdjunction
    have hb := bijective_comp_of_iso T.mor₁
      ((shiftFunctorAdd' C q (-1) (q - 1) (by omega)).app Y).symm (h (q - 1))
    obtain ⟨ε, hε⟩ := hb.2 (adj.homEquiv _ _ δ)
    have hδ : δ = T.mor₁⟦(1 : ℤ)⟧' ≫ (adj.homEquiv _ _).symm ε := by
      apply (adj.homEquiv _ _).injective
      erw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
      exact hε.symm
    rw [hδ, ← Category.assoc, comp_distTriang_mor_zero₃₁ _ hT, zero_comp]

/-- **An object is right orthogonal to all shifts of the cone of `f` iff precomposition with
`f` is bijective on maps to all its shifts.** -/
theorem orthogonal_iff_bijective (T : Triangle C) (hT : T ∈ distTriang C) (Y : C) :
    (∀ n : ℤ, Subsingleton (T.obj₃⟦n⟧ ⟶ Y)) ↔
      ∀ q : ℤ, Function.Bijective (fun β : T.obj₂ ⟶ Y⟦q⟧ ↦ T.mor₁ ≫ β) := by
  rw [orthogonal_shifts_iff, cone_orthogonal_iff _ hT]

end GorensteinSymmetry
