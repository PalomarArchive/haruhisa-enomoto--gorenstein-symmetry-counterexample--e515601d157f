module

public import GorensteinSymmetry.Part5.DualBimodule
public import GorensteinSymmetry.Part5.CornerComparison
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorPlainIso
public import StacksFrontier.Algebra.DifferentialGraded.Module.WeakGeneratorIsoCriterion

/-! # Triangular DGA recollement, `CompactHomProper`, and `HasCompactSerreEquiv`

This file completes the derived recollement for a triangular differential graded algebra
`T = triDGA A B M` and proves the transfer theorems for `CompactHomProper` and
`HasCompactSerreEquiv`:
* `r1CompIIso : iFunctor A B M ⋙ r1Functor A B M ≅ 𝟭 _` and `iFunctor_fullyFaithful`.
* `r2CompIIso : iFunctor A B M ⋙ r2Functor A B M ≅ derivedTensorFunctor M` and
  `exists_fundamental_triangle`: `t(U ⊗^L_A M) ⟶ i U ⟶ s U ⟶ t(U ⊗^L_A M)⟦1⟧`.
* `isCompactObject_le_thick_i_t`, compactness preservation for `s`, `r₁`, `r₂`, and
  `compactHomProper_triDGA`.
* `iso_of_compact_hom_equiv`: Yoneda isomorphism criterion for compact objects in `D(C)`.
* `hasCompactSerreEquiv_triDGA`, `leftSerrePairing_sFunctor`, and
  `exists_leftSerre_tFunctor_triangle`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGraded.Bimodule
open scoped ZeroObject

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part5.Triangular

universe u

variable {k : Type u} [Field k]

/-! ### Section 1: `k`-linearity of the recollement functors and `i ⋙ r₁ ≅ 𝟭 _` -/

section LinearityAndR1I

variable (A B : DifferentialGradedAlgebra.{u, u} k) (M : DifferentialGraded.Bimodule A B)

instance : (res1Mod A B M).Linear k where
  map_smul _ _ := rfl

instance : (res2Mod A B M).Linear k where
  map_smul _ _ := rfl

instance instLinearRestrictScalars {C D : DifferentialGradedAlgebra.{u, u} k} (φ : C.Hom D) :
    (restrictScalarsFunctor φ).Linear k where
  map_smul _ _ := rfl

instance : (r1HomotopyFunctor A B M).Linear k := by
  rw [Functor.linear_iff]
  intro X r
  have h1 : (toHomotopyCategory (triDGA A B M)).map (r • 𝟙 X.as) = r • 𝟙 X := by
    rw [(toHomotopyCategory (triDGA A B M)).map_smul, CategoryTheory.Functor.map_id]; rfl
  rw [← h1]
  have hn := (r1HomotopyFunctorIso A B M).hom.naturality (r • 𝟙 X.as)
  have hn' : (r1HomotopyFunctor A B M).map ((toHomotopyCategory (triDGA A B M)).map (r • 𝟙 X.as)) =
      (r1HomotopyFunctorIso A B M).hom.app X.as ≫
        (toHomotopyCategory A).map ((res1Mod A B M).map (r • 𝟙 X.as)) ≫
        (r1HomotopyFunctorIso A B M).inv.app X.as := by
    have h2 := congrArg (· ≫ (r1HomotopyFunctorIso A B M).inv.app X.as) hn
    simpa [Category.assoc] using h2
  rw [hn', (res1Mod A B M).map_smul, CategoryTheory.Functor.map_id,
    (toHomotopyCategory A).map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp,
    Linear.comp_smul]
  exact congrArg (r • ·) ((congrArg ((r1HomotopyFunctorIso A B M).hom.app X.as ≫ ·)
    (Category.id_comp _)).trans ((r1HomotopyFunctorIso A B M).hom_inv_id_app X.as))

instance : (r2HomotopyFunctor A B M).Linear k := by
  rw [Functor.linear_iff]
  intro X r
  have h1 : (toHomotopyCategory (triDGA A B M)).map (r • 𝟙 X.as) = r • 𝟙 X := by
    rw [(toHomotopyCategory (triDGA A B M)).map_smul, CategoryTheory.Functor.map_id]; rfl
  rw [← h1]
  have hn := (r2HomotopyFunctorIso A B M).hom.naturality (r • 𝟙 X.as)
  have hn' : (r2HomotopyFunctor A B M).map ((toHomotopyCategory (triDGA A B M)).map (r • 𝟙 X.as)) =
      (r2HomotopyFunctorIso A B M).hom.app X.as ≫
        (toHomotopyCategory B).map ((res2Mod A B M).map (r • 𝟙 X.as)) ≫
        (r2HomotopyFunctorIso A B M).inv.app X.as := by
    have h2 := congrArg (· ≫ (r2HomotopyFunctorIso A B M).inv.app X.as) hn
    simpa [Category.assoc] using h2
  rw [hn', (res2Mod A B M).map_smul, CategoryTheory.Functor.map_id,
    (toHomotopyCategory B).map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp,
    Linear.comp_smul]
  exact congrArg (r • ·) ((congrArg ((r2HomotopyFunctorIso A B M).hom.app X.as ≫ ·)
    (Category.id_comp _)).trans ((r2HomotopyFunctorIso A B M).hom_inv_id_app X.as))

instance instLinearRestrictScalarsHomotopy {C D : DifferentialGradedAlgebra.{u, u} k} (φ : C.Hom D) :
    (restrictScalarsHomotopyFunctor φ).Linear k := by
  rw [Functor.linear_iff]
  intro X r
  have h1 : (toHomotopyCategory D).map (r • 𝟙 X.as) = r • 𝟙 X := by
    rw [(toHomotopyCategory D).map_smul, CategoryTheory.Functor.map_id]; rfl
  rw [← h1]
  have hiso := restrictScalarsHomotopyFunctorIso φ
  have hn := hiso.hom.naturality (r • 𝟙 X.as)
  have hn' : (restrictScalarsHomotopyFunctor φ).map ((toHomotopyCategory D).map (r • 𝟙 X.as)) =
      hiso.hom.app X.as ≫ (toHomotopyCategory C).map ((restrictScalarsFunctor φ).map (r • 𝟙 X.as)) ≫
        hiso.inv.app X.as := by
    have h2 := congrArg (· ≫ hiso.inv.app X.as) hn
    rw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id] at h2
    exact h2.trans (Category.assoc _ _ _)
  rw [hn', (restrictScalarsFunctor φ).map_smul, CategoryTheory.Functor.map_id,
    (toHomotopyCategory C).map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp,
    Linear.comp_smul]
  exact congrArg (r • ·) ((congrArg (hiso.hom.app X.as ≫ ·) (Category.id_comp _)).trans
    (hiso.hom_inv_id_app X.as))

instance : (r1Functor A B M).Linear k := by
  have : Localization.Lifting (quasiIsomorphisms' (triDGA A B M)).Q
      (quasiIsomorphisms' (triDGA A B M))
      (r1HomotopyFunctor A B M ⋙ (quasiIsomorphisms' A).Q) (r1Functor A B M) :=
    ⟨r1Factorization A B M⟩
  exact (Localization.functor_linear_iff (quasiIsomorphisms' (triDGA A B M)).Q
    (quasiIsomorphisms' (triDGA A B M)) k
    (r1HomotopyFunctor A B M ⋙ (quasiIsomorphisms' A).Q) (r1Functor A B M)).mp inferInstance

instance : (r2Functor A B M).Linear k := by
  have : Localization.Lifting (quasiIsomorphisms' (triDGA A B M)).Q
      (quasiIsomorphisms' (triDGA A B M))
      (r2HomotopyFunctor A B M ⋙ (quasiIsomorphisms' B).Q) (r2Functor A B M) :=
    ⟨r2Factorization A B M⟩
  exact (Localization.functor_linear_iff (quasiIsomorphisms' (triDGA A B M)).Q
    (quasiIsomorphisms' (triDGA A B M)) k
    (r2HomotopyFunctor A B M ⋙ (quasiIsomorphisms' B).Q) (r2Functor A B M)).mp inferInstance

instance instLinearDerivedRestriction {C D : DifferentialGradedAlgebra.{u, u} k} (φ : C.Hom D) :
    (derivedRestriction φ).Linear k := by
  have : Localization.Lifting (quasiIsomorphisms' D).Q (quasiIsomorphisms' D)
      (restrictScalarsHomotopyFunctor φ ⋙ (quasiIsomorphisms' C).Q)
      (derivedRestriction φ) :=
    ⟨derivedRestrictionFactorization φ⟩
  exact (Localization.functor_linear_iff (quasiIsomorphisms' D).Q (quasiIsomorphisms' D) k
    (restrictScalarsHomotopyFunctor φ ⋙ (quasiIsomorphisms' C).Q)
    (derivedRestriction φ)).mp inferInstance

/-- `k`-linear equivalence from any adjunction between `k`-linear functors. -/
def adjHomLinearEquiv {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.Additive] [L.Linear k] [R.Linear k]
    (adj : L ⊣ R) (X : C) (Y : D) : (L.obj X ⟶ Y) ≃ₗ[k] (X ⟶ R.obj Y) where
  toEquiv := adj.homEquiv X Y
  map_add' f g := by
    change adj.unit.app X ≫ R.map (f + g) = adj.unit.app X ≫ R.map f + adj.unit.app X ≫ R.map g
    rw [R.map_add, Preadditive.comp_add]
  map_smul' c f := by
    change adj.unit.app X ≫ R.map (c • f) = c • (adj.unit.app X ≫ R.map f)
    rw [R.map_smul, Linear.comp_smul]

/-- Composite adjunction `(i ⋙ r₁) ⊣ 𝟭 D(A)`, deduced from `i ⊣ r₁`, `r₁ ⊣ s`, and
`s ⋙ r₁ ≅ 𝟭 D(A)`. -/
def r1CompIAdjId : (iFunctor A B M ⋙ r1Functor A B M) ⊣ 𝟭 (derivedCategory' A) :=
  ((iAdjR1 A B M).comp (r1AdjS A B M)).ofNatIsoRight (r1sDerivedCounitIso A B M)

/-- Canonical natural isomorphism `i ⋙ r₁ ≅ 𝟭 D(A)` whose inverse is `(iAdjR1 A B M).unit`. -/
def r1CompIIso : iFunctor A B M ⋙ r1Functor A B M ≅ 𝟭 (derivedCategory' A) :=
  let adj := r1CompIAdjId A B M
  NatIso.ofComponents (fun U ↦
    { hom := adj.counit.app U
      inv := adj.unit.app U
      hom_inv_id :=
        (adj.counit.naturality (adj.unit.app U)).symm.trans (adj.left_triangle_components U)
      inv_hom_id := adj.right_triangle_components U })
    (fun f ↦ adj.counit.naturality f)

/-- The unit of `i ⊣ r₁` is a natural isomorphism. -/
instance isIso_iAdjR1_unit : IsIso (iAdjR1 A B M).unit := by
  have heq : (iAdjR1 A B M).unit = (r1CompIIso A B M).inv := by
    ext U
    have h1 : (r1CompIAdjId A B M).unit.app U =
        ((r1CompIAdjId A B M).homEquiv U ((iFunctor A B M ⋙ r1Functor A B M).obj U))
          (𝟙 ((iFunctor A B M ⋙ r1Functor A B M).obj U)) := by
      rw [Adjunction.homEquiv_unit]
      exact (Category.comp_id _).symm
    have h2 : ((r1CompIAdjId A B M).homEquiv U ((iFunctor A B M ⋙ r1Functor A B M).obj U))
        (𝟙 ((iFunctor A B M ⋙ r1Functor A B M).obj U)) =
        (iAdjR1 A B M).unit.app U ≫
          (r1Functor A B M).map ((r1AdjS A B M).unit.app ((iFunctor A B M).obj U)) ≫
            (r1sDerivedCounitIso A B M).hom.app ((r1Functor A B M).obj ((iFunctor A B M).obj U)) := by
      dsimp only [r1CompIAdjId]
      rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv, Equiv.trans_apply,
        Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
      have hsid : (sFunctor A B M).map (𝟙 ((iFunctor A B M ⋙ r1Functor A B M).obj U)) = 𝟙 _ :=
        (sFunctor A B M).map_id _
      have hcid : (r1AdjS A B M).unit.app ((iFunctor A B M).obj U) ≫
          𝟙 ((sFunctor A B M).obj ((iFunctor A B M ⋙ r1Functor A B M).obj U)) =
          (r1AdjS A B M).unit.app ((iFunctor A B M).obj U) :=
        Category.comp_id _
      rw [hsid, hcid, Category.assoc]
      rfl
    have htri : (r1Functor A B M).map ((r1AdjS A B M).unit.app ((iFunctor A B M).obj U)) ≫
        (r1sDerivedCounitIso A B M).hom.app ((r1Functor A B M).obj ((iFunctor A B M).obj U)) =
        𝟙 ((r1Functor A B M).obj ((iFunctor A B M).obj U)) :=
      (r1AdjS A B M).left_triangle_components ((iFunctor A B M).obj U)
    change (iAdjR1 A B M).unit.app U = (r1CompIAdjId A B M).unit.app U
    rw [h1, h2, htri]
    exact (Category.comp_id _).symm
  rw [heq]
  infer_instance

/-- `i : D(A) ⥤ D(T)` is fully faithful. -/
def iFunctor_fullyFaithful : (iFunctor A B M).FullyFaithful :=
  (iAdjR1 A B M).fullyFaithfulLOfIsIsoUnit

end LinearityAndR1I

/-! ### Section 2: The fundamental triangle -/

section R2CompI

variable (A B : DifferentialGradedAlgebra.{u, u} k) (M : DifferentialGraded.Bimodule A B)

/-- The fundamental distinguished triangle `t(U ⊗^L_A M) ⟶ i U ⟶ s U ⟶ t(U ⊗^L_A M)⟦1⟧`
for every `U : derivedCategory' A`. -/
theorem exists_fundamental_triangle (U : derivedCategory' A) :
    ∃ (f : (tFunctor A B M).obj ((derivedTensorFunctor M).obj U) ⟶ (iFunctor A B M).obj U)
      (g : (iFunctor A B M).obj U ⟶ (sFunctor A B M).obj U)
      (h : (sFunctor A B M).obj U ⟶ ((tFunctor A B M).obj ((derivedTensorFunctor M).obj U))⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang (derivedCategory' (triDGA A B M)) := by
  obtain ⟨δ, hT⟩ := exists_canonical_triangle A B M ((iFunctor A B M).obj U)
  let e₁ : (tFunctor A B M).obj ((r2Functor A B M).obj ((iFunctor A B M).obj U)) ≅
      (tFunctor A B M).obj ((derivedTensorFunctor M).obj U) :=
    (tFunctor A B M).mapIso ((r2CompIIso A B M).app U)
  let e₃ : (sFunctor A B M).obj ((r1Functor A B M).obj ((iFunctor A B M).obj U)) ≅
      (sFunctor A B M).obj U :=
    (sFunctor A B M).mapIso ((r1CompIIso A B M).app U)
  let f : (tFunctor A B M).obj ((derivedTensorFunctor M).obj U) ⟶ (iFunctor A B M).obj U :=
    e₁.inv ≫ (tAdjR2 A B M).counit.app ((iFunctor A B M).obj U)
  let g : (iFunctor A B M).obj U ⟶ (sFunctor A B M).obj U :=
    (r1AdjS A B M).unit.app ((iFunctor A B M).obj U) ≫ e₃.hom
  let h : (sFunctor A B M).obj U ⟶ ((tFunctor A B M).obj ((derivedTensorFunctor M).obj U))⟦(1 : ℤ)⟧ :=
    e₃.inv ≫ δ ≫ e₁.hom⟦(1 : ℤ)⟧'
  refine ⟨f, g, h, isomorphic_distinguished _ hT _ ?_⟩
  exact Triangle.isoMk _ _ e₁.symm (Iso.refl _) e₃.symm
    (by simp [f]) (by simp [g]) (by simp [h, Category.assoc])

end R2CompI

/-! ### Section 3: Compact generation by `{i A, t B}`, compactness preservation, and `CompactHomProper` -/

section CompactAndProper

variable (A B : DifferentialGradedAlgebra.{u, u} k) (M : DifferentialGraded.Bimodule A B)

/-- The canonical short exact sequence `0 ⟶ t₀(B) ⟶ T ⟶ e₁ T ⟶ 0` in `Mod(T)` splits as a
distinguished triangle `t(B) ⟶ T ⟶ i(A) ⟶ t(B)⟦1⟧` in `D(T)`. -/
theorem exists_regular_decomposition_triangle :
    ∃ (f : (tFunctor A B M).obj ((toDerivedCategory' B).obj (regularModule B)) ⟶
        (toDerivedCategory' (triDGA A B M)).obj (regularModule (triDGA A B M)))
      (g : (toDerivedCategory' (triDGA A B M)).obj (regularModule (triDGA A B M)) ⟶
        (iFunctor A B M).obj ((toDerivedCategory' A).obj (regularModule A)))
      (h : (iFunctor A B M).obj ((toDerivedCategory' A).obj (regularModule A)) ⟶
        ((tFunctor A B M).obj ((toDerivedCategory' B).obj (regularModule B)))⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang (derivedCategory' (triDGA A B M)) := by
  let tB := restrictScalars (projB A B M) (regularModule B)
  let T := regularModule (triDGA A B M)
  let e1T := e1RightMod A B M
  let ι : tB ⟶ T := (tRegularBRetractRegular A B M).i
  let π : T ⟶ e1T := (e1RightModRetractRegular A B M).r
  have hses : IsAdmissibleShortExact ι π :=
    { injective := fun b₁ b₂ h ↦ congrArg (fun t : (triDGA A B M).A ↦ t.b) h
      surjective := fun x ↦ ⟨mkTri1 A B M x, by ext <;> rfl⟩
      exact := Submodule.ext fun t ↦ by
        constructor
        · rintro ⟨b, rfl⟩
          change (⟨(inrB A B M b).a, (inrB A B M b).m⟩ : E1Carrier A B M) = 0
          ext <;> rfl
        · intro ht
          have ha : t.a = 0 := congrArg (fun x : E1Carrier A B M ↦ x.a) ht
          have hm : t.m = 0 := congrArg (fun x : E1Carrier A B M ↦ x.m) ht
          refine ⟨t.b, ?_⟩
          apply tri_ext
          · exact ha.symm
          · exact hm.symm
          · rfl
      admissibleMono := ⟨⟨(tRegularBRetractRegular A B M).r.toFun,
        (tRegularBRetractRegular A B M).r.map_smul,
        (tRegularBRetractRegular A B M).r.map_grading⟩, fun _ ↦ rfl⟩
      admissibleEpi := ⟨⟨(e1RightModRetractRegular A B M).i.toFun,
        (e1RightModRetractRegular A B M).i.map_smul,
        (e1RightModRetractRegular A B M).i.map_grading⟩, fun _ ↦ by ext <;> rfl⟩ }
  have hdist := (quasiIsomorphisms' (triDGA A B M)).Q.map_distinguished _
    (associatedTriangle_mem_distTriang (triDGA A B M) ι π hses)
  let e₁ : (toDerivedCategory' (triDGA A B M)).obj tB ≅
      (tFunctor A B M).obj ((toDerivedCategory' B).obj (regularModule B)) :=
    ((derivedRestrictionFactorization (projB A B M)).app
      ((toHomotopyCategory B).obj (regularModule B))).symm
  let e₃ : (toDerivedCategory' (triDGA A B M)).obj e1T ≅
      (iFunctor A B M).obj ((toDerivedCategory' A).obj (regularModule A)) :=
    (iFunctor_regularA_iso A B M).symm
  let Δ := (quasiIsomorphisms' (triDGA A B M)).Q.mapTriangle.obj
    (associatedTriangle (triDGA A B M) ι π hses)
  let f₀ : (toDerivedCategory' (triDGA A B M)).obj tB ⟶ (toDerivedCategory' (triDGA A B M)).obj T :=
    Δ.mor₁
  let g₀ : (toDerivedCategory' (triDGA A B M)).obj T ⟶ (toDerivedCategory' (triDGA A B M)).obj e1T :=
    Δ.mor₂
  let h₀ : (toDerivedCategory' (triDGA A B M)).obj e1T ⟶
      ((toDerivedCategory' (triDGA A B M)).obj tB)⟦(1 : ℤ)⟧ := Δ.mor₃
  refine ⟨e₁.inv ≫ f₀, g₀ ≫ e₃.hom, e₃.inv ≫ h₀ ≫ e₁.hom⟦(1 : ℤ)⟧',
    isomorphic_distinguished _ hdist _ ?_⟩
  exact Triangle.isoMk _ _ e₁.symm (Iso.refl _) e₃.symm
    (Category.comp_id _)
    (by
      change (g₀ ≫ e₃.hom) ≫ e₃.inv = 𝟙 _ ≫ g₀
      rw [Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id])
    (by
      change (e₃.inv ≫ h₀ ≫ e₁.hom⟦(1 : ℤ)⟧') ≫ e₁.inv⟦(1 : ℤ)⟧' = e₃.inv ≫ h₀
      rw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.comp_id])

/-- Every compact object of `D(T)` lies in `thick(i(A), t(B))`. -/
theorem isCompactObject_le_thick_i_t :
    IsCompactObject.{u} ≤
      (ObjectProperty.ofObj (fun b : Bool ↦
        cond b ((iFunctor A B M).obj ((toDerivedCategory' A).obj (regularModule A)))
          ((tFunctor A B M).obj ((toDerivedCategory' B).obj (regularModule B))))).triangEnvelope := by
  let G := ObjectProperty.ofObj (fun b : Bool ↦
    cond b ((iFunctor A B M).obj ((toDerivedCategory' A).obj (regularModule A)))
      ((tFunctor A B M).obj ((toDerivedCategory' B).obj (regularModule B))))
  have hI : G.triangEnvelope ((iFunctor A B M).obj ((toDerivedCategory' A).obj (regularModule A))) :=
    ObjectProperty.le_triangEnvelope G _ ⟨true⟩
  have hT : G.triangEnvelope ((tFunctor A B M).obj ((toDerivedCategory' B).obj (regularModule B))) :=
    ObjectProperty.le_triangEnvelope G _ ⟨false⟩
  obtain ⟨f, g, h, hdist⟩ := exists_regular_decomposition_triangle A B M
  have hReg : G.triangEnvelope ((toDerivedCategory' (triDGA A B M)).obj
      (regularModule (triDGA A B M))) :=
    G.triangEnvelope.ext_of_isTriangulatedClosed₂ _ hdist hT hI
  have hle : thickObj k ((toDerivedCategory' (triDGA A B M)).obj
      (regularModule (triDGA A B M))) ≤ G.triangEnvelope :=
    (ObjectProperty.triangEnvelope_le_iff _).mpr <| by
      rintro Z ⟨⟨⟩⟩
      exact hReg
  exact (isCompactObject_le_thickObj_regular k (triDGA A B M)).trans hle

/-- If `M.rightModule` is compact in `D(B)`, then `derivedTensorFunctor M` preserves compact objects. -/
lemma isCompactObject_derivedTensorFunctor
    (hM : IsCompactObject.{u} ((toDerivedCategory' B).obj M.rightModule))
    {U : derivedCategory' A} (hU : IsCompactObject.{u} U) :
    IsCompactObject.{u} ((derivedTensorFunctor M).obj U) := by
  exact isCompactObject_map_of_regular (derivedTensorFunctor M)
    (isCompactObject_of_iso (derivedTensorRegularIso M) hM) hU

/-- If `M.rightModule` is compact in `D(B)`, then `s : D(A) ⥤ D(T)` preserves compact objects. -/
lemma isCompactObject_sFunctor
    (hM : IsCompactObject.{u} ((toDerivedCategory' B).obj M.rightModule))
    {U : derivedCategory' A} (hU : IsCompactObject.{u} U) :
    IsCompactObject.{u} ((sFunctor A B M).obj U) := by
  let K : ObjectProperty (derivedCategory' (triDGA A B M)) := IsCompactObject.{u}
  have ⟨_, htri, _, _⟩ :=
    isClosedUnderIsomorphisms_isTriangulated_isSaturated_and_isIdempotentComplete_isCompactObject.{u}
      (D := derivedCategory' (triDGA A B M))
  have : K.IsTriangulated := htri
  obtain ⟨f, g, h, hdist⟩ := exists_fundamental_triangle A B M U
  exact K.ext_of_isTriangulatedClosed₃ _ hdist
    (isCompactObject_tFunctor A B M (isCompactObject_derivedTensorFunctor A B M hM hU))
    (isCompactObject_iFunctor A B M hU)

/-- `r₁ : D(T) ⥤ D(A)` preserves compact objects (unconditionally). -/
lemma isCompactObject_r1Functor
    {W : derivedCategory' (triDGA A B M)} (hW : IsCompactObject.{u} W) :
    IsCompactObject.{u} ((r1Functor A B M).obj W) := by
  let K : ObjectProperty (derivedCategory' A) := IsCompactObject.{u}
  have ⟨_, htri, _, _⟩ :=
    isClosedUnderIsomorphisms_isTriangulated_isSaturated_and_isIdempotentComplete_isCompactObject.{u}
      (D := derivedCategory' A)
  have : K.IsTriangulated := htri
  obtain ⟨f, g, h, hdist⟩ := exists_regular_decomposition_triangle A B M
  have hdist' := (r1Functor A B M).map_distinguished _ hdist
  have h1 : K ((r1Functor A B M).obj
      ((tFunctor A B M).obj ((toDerivedCategory' B).obj (regularModule B)))) :=
    K.prop_of_isZero (r1Functor_tFunctor_isZero A B M _)
  have h3 : K ((r1Functor A B M).obj
      ((iFunctor A B M).obj ((toDerivedCategory' A).obj (regularModule A)))) :=
    isCompactObject_of_iso ((r1CompIIso A B M).app _) (isCompactObject_q_regularModule A)
  have hreg : IsCompactObject.{u} ((r1Functor A B M).obj
      ((toDerivedCategory' (triDGA A B M)).obj (regularModule (triDGA A B M)))) :=
    K.ext_of_isTriangulatedClosed₂ _ hdist' h1 h3
  exact isCompactObject_map_of_regular (r1Functor A B M) hreg hW

/-- Helper: transport `Hom(X, Y)` along an isomorphism `eY : Y ≅ Y'` as a `k`-linear equivalence. -/
def homIsoRightEquiv {C : Type*} [Category C] [Preadditive C] [Linear k C]
    {X Y Y' : C} (eY : Y ≅ Y') : (X ⟶ Y) ≃ₗ[k] (X ⟶ Y') where
  toFun f := f ≫ eY.hom
  invFun f := f ≫ eY.inv
  left_inv f := by simp
  right_inv f := by simp
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- An adjunction reduces both finiteness and boundedness to the same Hom test. -/
private lemma proper_adj {C D : DifferentialGradedAlgebra.{u, u} k}
    {L : derivedCategory' C ⥤ derivedCategory' D} {R : derivedCategory' D ⥤ derivedCategory' C}
    [L.Additive] [R.Additive] [L.Linear k] [R.Linear k] [R.CommShift ℤ]
    (a : L ⊣ R) (hC : CompactHomProper k C) {X : derivedCategory' C} {Y : derivedCategory' D}
    (hX : IsCompactObject.{u} X) (hY : IsCompactObject.{u} (R.obj Y)) :
    (∀ n : ℤ, FiniteDimensional k (L.obj X ⟶ Y⟦n⟧)) ∧
    ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) < |n| → Subsingleton (L.obj X ⟶ Y⟦n⟧) := by
  let e (n : ℤ) : (L.obj X ⟶ Y⟦n⟧) ≃ₗ[k] (X ⟶ (R.obj Y)⟦n⟧) :=
    (adjHomLinearEquiv a X _).trans (homIsoRightEquiv ((R.commShiftIso n).app Y))
  obtain ⟨N, hN⟩ := hC.2 _ _ hX hY
  refine ⟨fun n ↦ ?_, N, fun n hn ↦ ?_⟩
  · have := hC.1 _ _ hX (isCompactObject_shift hY n)
    exact (e n).symm.finiteDimensional
  · have := hN n hn
    exact (e n).injective.subsingleton

/-- **Transfer of `CompactHomProper` to a triangular DGA**: if `A` and `B` are compact
Hom-proper and `M` is compact as a right `B`-module, then `triDGA A B M` is compact Hom-proper. -/
theorem compactHomProper_triDGA
    (hA : CompactHomProper k A) (hB : CompactHomProper k B)
    (hM : IsCompactObject.{u} ((toDerivedCategory' B).obj M.rightModule)) :
    CompactHomProper k (triDGA A B M) := by
  let regA := (toDerivedCategory' A).obj (regularModule A)
  let regB := (toDerivedCategory' B).obj (regularModule B)
  let G : ObjectProperty (derivedCategory' (triDGA A B M)) :=
    ObjectProperty.ofObj (fun b : Bool ↦
      cond b ((iFunctor A B M).obj regA) ((tFunctor A B M).obj regB))
  have hregA : IsCompactObject.{u} regA := isCompactObject_q_regularModule A
  have hregB : IsCompactObject.{u} regB := isCompactObject_q_regularModule B
  have htest (X Y) (hX : G X) (hY : G Y) :
      (∀ n : ℤ, FiniteDimensional k (X ⟶ Y⟦n⟧)) ∧
      ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) < |n| → Subsingleton (X ⟶ Y⟦n⟧) := by
    obtain ⟨b⟩ := hX
    cases b
    · refine proper_adj (tAdjR2 A B M) hB hregB ?_
      obtain ⟨b⟩ := hY
      cases b
      · exact isCompactObject_of_iso ((tr2DerivedUnitIso A B M).app regB).symm hregB
      · exact isCompactObject_of_iso ((r2CompIIso A B M).app regA ≪≫ derivedTensorRegularIso M) hM
    · refine proper_adj (iAdjR1 A B M) hA hregA (isCompactObject_r1Functor A B M ?_)
      obtain ⟨b⟩ := hY
      cases b
      · exact isCompactObject_tFunctor A B M hregB
      · exact isCompactObject_iFunctor A B M hregA
  exact compactHomProper_of_generators k _ G (isCompactObject_le_thick_i_t A B M)
    (fun X Y hX hY ↦ (htest X Y hX hY).1) (fun X Y hX hY ↦ (htest X Y hX hY).2)

end CompactAndProper

/-! ### Section 4: Yoneda compact isomorphism criterion and `hasCompactSerreEquiv_triDGA` -/

section SerreTransfer

/-- If `f : X ⟶ Y` in `D(C)` induces a bijection on `Hom(Q(C)⟦n⟧, -)` for all `n : ℤ`, then `f`
is an isomorphism. -/
theorem isIso_of_bijective_regularShift_hom {C : DifferentialGradedAlgebra.{u, u} k}
    {X Y : derivedCategory' C} (f : X ⟶ Y)
    (hbij : ∀ n : ℤ, Function.Bijective (fun g : ((toDerivedCategory' C).obj (regularModule C))⟦n⟧ ⟶ X ↦ g ≫ f)) :
    IsIso f := by
  apply (isWeakTriangulatedGenerator_q_regularModule C).isIso_of_bijective_comp_shiftClosure f
  rintro W ⟨_, n, e, ⟨⟩⟩
  apply (Function.Bijective.of_comp_iff _ (e.symm.homCongr (Iso.refl X)).bijective).mp
  simpa only [Function.comp_def, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id,
    Category.assoc] using (e.symm.homCongr (Iso.refl Y)).bijective.comp (hbij n)

/-- **Compact Yoneda isomorphism criterion**: if `X` is compact in `D(C)`, `Y : D(C)` is
arbitrary, and `(W ⟶ Y) ≃ (W ⟶ X)` naturally for all compact `W ∈ per C`, then `X ≅ Y`. -/
def iso_of_compact_hom_equiv {C : DifferentialGradedAlgebra.{u, u} k}
    {X Y : derivedCategory' C} (hX : IsCompactObject.{u} X)
    (e : ∀ W : derivedCategory' C, IsCompactObject.{u} W → (W ⟶ Y) ≃ (W ⟶ X))
    (hnat : ∀ {W₁ W₂ : derivedCategory' C} (h₁ : IsCompactObject.{u} W₁)
      (h₂ : IsCompactObject.{u} W₂) (u : W₁ ⟶ W₂) (f : W₂ ⟶ Y),
      e W₁ h₁ (u ≫ f) = u ≫ e W₂ h₂ f) :
    X ≅ Y := by
  let φ : X ⟶ Y := (e X hX).symm (𝟙 X)
  have hinv : ∀ (W : derivedCategory' C) (hW : IsCompactObject.{u} W) (g : W ⟶ X),
      e W hW (g ≫ φ) = g := fun W hW g ↦ by
    rw [hnat hW hX g φ]
    change g ≫ (e X hX) ((e X hX).symm (𝟙 X)) = g
    rw [Equiv.apply_symm_apply, Category.comp_id]
  have hbij : ∀ (W : derivedCategory' C) (hW : IsCompactObject.{u} W),
      Function.Bijective (fun g : W ⟶ X ↦ g ≫ φ) := fun W hW ↦ by
    have heq : (fun g : W ⟶ X ↦ g ≫ φ) = (e W hW).symm := by
      funext g
      apply (e W hW).injective
      rw [hinv W hW g, Equiv.apply_symm_apply]
    rw [heq]
    exact (e W hW).symm.bijective
  haveI : IsIso φ := isIso_of_bijective_regularShift_hom φ fun n ↦
    hbij _ (isCompactObject_shift (n := n) (isCompactObject_q_regularModule C))
  exact asIso φ

/-- Any compact right Serre partner of a compact object `X` is isomorphic to `rightSerreFunctor k C X`. -/
def rightSerrePairing_iso_rightSerreFunctor {C : DifferentialGradedAlgebra.{u, u} k}
    {X SX : derivedCategory' C} (hX : IsCompactObject.{u} X) (hSX : IsCompactObject.{u} SX)
    (p : RightSerrePairing k X SX) :
    SX ≅ (rightSerreFunctor k C).obj X :=
  let pS := rightSerrePairing_dualBimodule k C X hX
  iso_of_compact_hom_equiv hSX
    (fun W hW ↦ ((pS.equiv W hW).trans (p.equiv W hW).symm).toEquiv)
    (fun h₁ h₂ u f ↦ by
      apply (p.equiv _ h₁).injective
      dsimp only [LinearEquiv.coe_toEquiv, LinearEquiv.trans_apply]
      rw [LinearEquiv.apply_symm_apply]
      apply LinearMap.ext
      intro g
      rw [p.naturality h₁ h₂ u, LinearEquiv.apply_symm_apply, pS.naturality h₁ h₂ u])

/-- If `C` satisfies `HasCompactSerreEquiv k C`, then `DC` is compact as a right `C`-module. -/
lemma isCompactObject_dualBimodule_of_hasCompactSerreEquiv
    {C : DifferentialGradedAlgebra.{u, u} k} (hC : HasCompactSerreEquiv k C) :
    IsCompactObject.{u} ((toDerivedCategory' C).obj (dualBimodule k C).rightModule) := by
  let regC := (toDerivedCategory' C).obj (regularModule C)
  have hregC : IsCompactObject.{u} regC := isCompactObject_q_regularModule C
  obtain ⟨SC, hSC, ⟨pC⟩⟩ := hC.2 regC hregC
  exact isCompactObject_of_iso
    (rightSerrePairing_iso_rightSerreFunctor hregC hSC pC ≪≫
      derivedTensorRegularIso (dualBimodule k C)).symm hSC

/-- Compute a restriction of a Serre object by a pair of adjunctions. If
`L ⊣ R`, `J ⊣ P` and `J ⋙ R ⊣ H`, then `P(S(L X)) ≅ H(S X)`. The proof
only needs the indicated right Serre pairing and compactness on test objects. -/
def serreRestriction {A B T : DifferentialGradedAlgebra.{u, u} k}
    {L : derivedCategory' B ⥤ derivedCategory' T} {R : derivedCategory' T ⥤ derivedCategory' B}
    [L.Additive] [R.Additive] [L.Linear k] [R.Linear k] (a : L ⊣ R)
    {J : derivedCategory' A ⥤ derivedCategory' T} {P : derivedCategory' T ⥤ derivedCategory' A}
    (b : J ⊣ P) {H : derivedCategory' B ⥤ derivedCategory' A} (c : J ⋙ R ⊣ H)
    (hJ : ∀ {W}, IsCompactObject.{u} W → IsCompactObject.{u} (J.obj W))
    (hJR : ∀ {W}, IsCompactObject.{u} W → IsCompactObject.{u} ((J ⋙ R).obj W))
    {X Y : derivedCategory' B} (p : RightSerrePairing k X Y)
    (hL : IsCompactObject.{u} (L.obj X)) (hH : IsCompactObject.{u} (H.obj Y)) :
    H.obj Y ≅ P.obj ((rightSerreFunctor k T).obj (L.obj X)) := by
  let q := rightSerrePairing_dualBimodule k T _ hL
  let F := J ⋙ R
  let e (W : derivedCategory' A) := adjHomLinearEquiv (k := k) a X (J.obj W)
  refine iso_of_compact_hom_equiv hH (fun W hW ↦ ?_) ?_
  · exact (b.homEquiv W _).symm.trans <|
      (q.equiv _ (hJ hW)).toEquiv.trans <|
        (e W).symm.dualMap.toEquiv.trans <|
          (p.equiv _ (hJR hW)).symm.toEquiv.trans (c.homEquiv W Y)
  · intro W₁ W₂ h₁ h₂ u f
    let g : F.obj W₂ ⟶ Y := (p.equiv _ (hJR h₂)).symm
      ((e W₂).symm.dualMap (q.equiv _ (hJ h₂) ((b.homEquiv _ _).symm f)))
    apply (c.homEquiv W₁ Y).symm.injective
    dsimp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv]
    rw [Equiv.symm_apply_apply, c.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
    apply (p.equiv _ (hJR h₁)).injective
    rw [LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro x
    change q.equiv _ (hJ h₁) ((b.homEquiv _ _).symm (u ≫ f)) ((a.homEquiv _ _).symm x) =
      p.equiv _ (hJR h₁) (F.map u ≫ g) x
    rw [b.homEquiv_naturality_left_symm, q.naturality (hJ h₁) (hJ h₂),
      p.naturality (hJR h₁) (hJR h₂) (F.map u)]
    dsimp only [g]
    rw [LinearEquiv.apply_symm_apply]
    change _ = q.equiv _ (hJ h₂) _ ((a.homEquiv _ _).symm (x ≫ R.map (J.map u)))
    rw [a.homEquiv_naturality_right_symm]

section TriSerre

variable (A B : DifferentialGradedAlgebra.{u, u} k) (M : DifferentialGraded.Bimodule A B)

/-- Helper: finite binary biproduct of compact objects in `D(C)` is compact. -/
lemma isCompactObject_biprod {C : DifferentialGradedAlgebra.{u, u} k}
    {X Y : derivedCategory' C} (hX : IsCompactObject.{u} X) (hY : IsCompactObject.{u} Y) :
    IsCompactObject.{u} (X ⊞ Y) := by
  let K : ObjectProperty (derivedCategory' C) := IsCompactObject.{u}
  have ⟨_, htri, _, _⟩ :=
    isClosedUnderIsomorphisms_isTriangulated_isSaturated_and_isIdempotentComplete_isCompactObject.{u}
      (D := derivedCategory' C)
  have : K.IsTriangulated := htri
  have : K.IsClosedUnderFiniteCoproducts :=
    ⟨fun _ _ ↦ K.isClosedUnderColimitsOfShape_of_preservesColimitsOfShape_ι _⟩
  exact K.prop_of_isColimit_cofan
    (BinaryCofan.isColimitMk (fun s ↦ biprod.desc s.inl s.inr)
      (fun _ ↦ biprod.inl_desc _ _) (fun _ ↦ biprod.inr_desc _ _)
      (fun s m h₁ h₂ ↦ by apply biprod.hom_ext' <;> simp [h₁, h₂]))
    (fun j ↦ by cases j <;> assumption)

/-- Restrict to the first row, where the right Serre object is supported at s. -/
def serreIso_i_of_pairing
    (hM : IsCompactObject.{u} ((toDerivedCategory' B).obj M.rightModule))
    {X Y : derivedCategory' A} (p : RightSerrePairing k X Y)
    (hX : IsCompactObject.{u} X) (hY : IsCompactObject.{u} Y) :
    (sFunctor A B M).obj Y ≅ (rightSerreFunctor k (triDGA A B M)).obj ((iFunctor A B M).obj X) :=
  serreRestriction (iAdjR1 A B M) Adjunction.id
    ((r1AdjS A B M).ofNatIsoLeft (Functor.leftUnitor _).symm) (fun h ↦ h)
    (isCompactObject_r1Functor A B M) p (isCompactObject_iFunctor A B M hX)
      (isCompactObject_sFunctor A B M hM hY)

/-- The second corner of the right Serre object of t X. -/
def serreIso_t_of_pairing {X Y : derivedCategory' B} (p : RightSerrePairing k X Y)
    (hX : IsCompactObject.{u} X) (hY : IsCompactObject.{u} Y) :
    Y ≅ (r2Functor A B M).obj ((rightSerreFunctor k (triDGA A B M)).obj ((tFunctor A B M).obj X)) :=
  serreRestriction (tAdjR2 A B M) (tAdjR2 A B M)
    (Adjunction.id.ofNatIsoLeft (tr2DerivedUnitIso A B M)) (isCompactObject_tFunctor A B M)
    (fun {W} h ↦ isCompactObject_of_iso ((tr2DerivedUnitIso A B M).app W).symm h) p
    (isCompactObject_tFunctor A B M hX) hY

/-- Under the hypotheses of `hasCompactSerreEquiv_triDGA`, `DT` is compact in `D(T)`. -/
lemma isCompactObject_dualBimodule_triDGA
    (hA : HasCompactSerreEquiv k A) (hB : HasCompactSerreEquiv k B)
    (hM : IsCompactObject.{u} ((toDerivedCategory' B).obj M.rightModule))
    (hFM : IsCompactObject.{u}
      ((derivedHomData A B M.rightModule M.leftAction).functor.obj
        ((rightSerreFunctor k B).obj ((toDerivedCategory' B).obj (regularModule B))))) :
    IsCompactObject.{u} ((toDerivedCategory' (triDGA A B M)).obj
      (dualBimodule k (triDGA A B M)).rightModule) := by
  let T := triDGA A B M
  let S := rightSerreFunctor k T
  let regA := (toDerivedCategory' A).obj (regularModule A)
  let regB := (toDerivedCategory' B).obj (regularModule B)
  have hA₀ := isCompactObject_q_regularModule A
  have hB₀ := isCompactObject_q_regularModule B
  let pA := rightSerrePairing_dualBimodule k A regA hA₀
  let pB := rightSerrePairing_dualBimodule k B regB hB₀
  have hSA := isCompactObject_rightSerreFunctor_obj k A
    (isCompactObject_dualBimodule_of_hasCompactSerreEquiv hA) hA₀
  have hSB := isCompactObject_rightSerreFunctor_obj k B
    (isCompactObject_dualBimodule_of_hasCompactSerreEquiv hB) hB₀
  let K : ObjectProperty (derivedCategory' T) := IsCompactObject.{u}
  have ⟨_, htri, _, _⟩ :=
    isClosedUnderIsomorphisms_isTriangulated_isSaturated_and_isIdempotentComplete_isCompactObject.{u}
      (D := derivedCategory' T)
  have : K.IsTriangulated := htri
  -- The regular triangle reduces the problem to the two rows.
  obtain ⟨f, g, h, hd⟩ := exists_regular_decomposition_triangle A B M
  apply isCompactObject_of_iso (derivedTensorRegularIso (dualBimodule k T)).symm
  refine K.ext_of_isTriangulatedClosed₂ _ (S.map_distinguished _ hd) ?_
    (isCompactObject_of_iso (serreIso_i_of_pairing A B M hM pA hA₀ hSA).symm (isCompactObject_sFunctor A B M hM hSA))
  -- For the second row the two corners are RHom_B(M, DB) and DB.
  let E := S.obj ((tFunctor A B M).obj regB)
  obtain ⟨δ, hdE⟩ := exists_canonical_triangle A B M E
  let e₁ := serreRestriction (tAdjR2 A B M) (iAdjR1 A B M)
    ((derivedTensorFunctor_adj_derivedHomFunctor M).ofNatIsoLeft (r2CompIIso A B M).symm)
    (isCompactObject_iFunctor A B M)
    (fun {W} hW ↦ isCompactObject_of_iso ((r2CompIIso A B M).app W)
      (isCompactObject_derivedTensorFunctor A B M hM hW))
    pB (isCompactObject_tFunctor A B M hB₀) hFM
  exact K.ext_of_isTriangulatedClosed₂ _ hdE
    (isCompactObject_tFunctor A B M (isCompactObject_of_iso (serreIso_t_of_pairing A B M pB hB₀ hSB).symm hSB))
    (isCompactObject_sFunctor A B M hM (isCompactObject_of_iso e₁.symm hFM))

/-- For every compact `X ∈ per A` with compact left Serre partner `ΛX`, `S_T(i(ΛX)) ≅ s(X)`. -/
def rightSerreFunctor_i_iso_s
    (hfinA : CompactHomFinite k A)
    (hM : IsCompactObject.{u} ((toDerivedCategory' B).obj M.rightModule))
    {X ΛX : derivedCategory' A} (hX : IsCompactObject.{u} X) (hΛX : IsCompactObject.{u} ΛX)
    (pX : LeftSerrePairing k X ΛX) :
    (sFunctor A B M).obj X ≅ (rightSerreFunctor k (triDGA A B M)).obj ((iFunctor A B M).obj ΛX) := by
  exact serreIso_i_of_pairing A B M hM (pX.toRightSerrePairing k hfinA hX) hΛX hX

/-- `LeftSerrePairing k (s X) (i ΛX)` for compact `X ∈ per A` with left Serre partner `ΛX`. -/
def leftSerrePairing_sFunctor
    (hfinA : CompactHomFinite k A)
    (hfinT : CompactHomFinite k (triDGA A B M))
    (hM : IsCompactObject.{u} ((toDerivedCategory' B).obj M.rightModule))
    {X ΛX : derivedCategory' A} (hX : IsCompactObject.{u} X) (hΛX : IsCompactObject.{u} ΛX)
    (pX : LeftSerrePairing k X ΛX) :
    LeftSerrePairing k ((sFunctor A B M).obj X) ((iFunctor A B M).obj ΛX) :=
  let hiΛ : IsCompactObject.{u} ((iFunctor A B M).obj ΛX) := isCompactObject_iFunctor A B M hΛX
  let pR := rightSerrePairing_dualBimodule k (triDGA A B M) ((iFunctor A B M).obj ΛX) hiΛ
  LeftSerrePairing.ofIso k (pR.toLeftSerrePairing k hfinT hiΛ)
    (rightSerreFunctor_i_iso_s A B M hfinA hM hX hΛX pX).symm (Iso.refl _)

/-- For every compact `Y ∈ per B` with compact left Serre partner `ΛY`,
`r₂(S_T(t(ΛY))) ≅ Y` in `D(B)`. -/
def r2_rightSerreFunctor_t_iso
    (hfinB : CompactHomFinite k B)
    {Y ΛY : derivedCategory' B} (hY : IsCompactObject.{u} Y) (hΛY : IsCompactObject.{u} ΛY)
    (pY : LeftSerrePairing k Y ΛY) :
    Y ≅ (r2Functor A B M).obj ((rightSerreFunctor k (triDGA A B M)).obj ((tFunctor A B M).obj ΛY)) := by
  exact serreIso_t_of_pairing A B M (pY.toRightSerrePairing k hfinB hY) hΛY hY

/-- **Transfer of `HasCompactSerreEquiv` to a triangular DGA**: if `A` and `B` satisfy
`CompactHomProper` and `HasCompactSerreEquiv`, `M` is compact in `D(B)`, and `RHom_B(M, DB)` is
compact in `D(A)`, then `triDGA A B M` satisfies `HasCompactSerreEquiv`. -/
theorem hasCompactSerreEquiv_triDGA
    (hPropA : CompactHomProper k A) (hPropB : CompactHomProper k B)
    (hSerreA : HasCompactSerreEquiv k A) (hSerreB : HasCompactSerreEquiv k B)
    (hM : IsCompactObject.{u} ((toDerivedCategory' B).obj M.rightModule))
    (hFM : IsCompactObject.{u}
      ((derivedHomData A B M.rightModule M.leftAction).functor.obj
        ((rightSerreFunctor k B).obj ((toDerivedCategory' B).obj (regularModule B))))) :
    HasCompactSerreEquiv k (triDGA A B M) := by
  let regA := (toDerivedCategory' A).obj (regularModule A)
  let regB := (toDerivedCategory' B).obj (regularModule B)
  have hregA : IsCompactObject.{u} regA := isCompactObject_q_regularModule A
  have hregB : IsCompactObject.{u} regB := isCompactObject_q_regularModule B
  have hDT : IsCompactObject.{u} ((toDerivedCategory' (triDGA A B M)).obj
      (dualBimodule k (triDGA A B M)).rightModule) :=
    isCompactObject_dualBimodule_triDGA A B M hSerreA hSerreB hM hFM
  have hfinT : CompactHomFinite k (triDGA A B M) :=
    (compactHomProper_triDGA A B M hPropA hPropB hM).1
  obtain ⟨ΛA, hΛA, ⟨pA⟩⟩ := hSerreA.1 regA hregA
  obtain ⟨ΛB, hΛB, ⟨pB⟩⟩ := hSerreB.1 regB hregB
  let E_B := (rightSerreFunctor k (triDGA A B M)).obj ((tFunctor A B M).obj ΛB)
  let G : ObjectProperty (derivedCategory' (triDGA A B M)) :=
    ObjectProperty.ofObj (fun b : Bool ↦ cond b ((sFunctor A B M).obj regA) E_B)
  refine hasCompactSerreEquiv_of_essSurj_generators k (triDGA A B M) hfinT hDT G ?_ ?_
  · have hsA_mem : G.triangEnvelope ((sFunctor A B M).obj regA) :=
      ObjectProperty.le_triangEnvelope G _ ⟨true⟩
    have hEB_mem : G.triangEnvelope E_B :=
      ObjectProperty.le_triangEnvelope G _ ⟨false⟩
    have hs_compact : ∀ U : derivedCategory' A, IsCompactObject.{u} U →
        G.triangEnvelope ((sFunctor A B M).obj U) := by
      exact mem_of_map_regular (sFunctor A B M) G.triangEnvelope hsA_mem
    have hEB_comp : IsCompactObject.{u} E_B :=
      isCompactObject_rightSerreFunctor_obj k (triDGA A B M) hDT
        (isCompactObject_tFunctor A B M hΛB)
    have hr1EB_comp : IsCompactObject.{u} ((r1Functor A B M).obj E_B) :=
      isCompactObject_r1Functor A B M hEB_comp
    obtain ⟨δE, hdistE⟩ := exists_canonical_triangle A B M E_B
    have ht_r2EB_mem : G.triangEnvelope ((tFunctor A B M).obj ((r2Functor A B M).obj E_B)) :=
      G.triangEnvelope.ext_of_isTriangulatedClosed₁ _ hdistE hEB_mem (hs_compact _ hr1EB_comp)
    have htB_mem : G.triangEnvelope ((tFunctor A B M).obj regB) :=
      G.triangEnvelope.prop_of_iso
        ((tFunctor A B M).mapIso (r2_rightSerreFunctor_t_iso A B M hPropB.1 hregB hΛB pB)).symm
        ht_r2EB_mem
    have ht_compact : ∀ V : derivedCategory' B, IsCompactObject.{u} V →
        G.triangEnvelope ((tFunctor A B M).obj V) := by
      exact mem_of_map_regular (tFunctor A B M) G.triangEnvelope htB_mem
    obtain ⟨fA, gA, hA', hdistA⟩ := exists_fundamental_triangle A B M regA
    have hiA_mem : G.triangEnvelope ((iFunctor A B M).obj regA) :=
      G.triangEnvelope.ext_of_isTriangulatedClosed₂ _ hdistA
        (ht_compact _ (isCompactObject_derivedTensorFunctor A B M hM hregA)) hsA_mem
    have hIT_le :
        (ObjectProperty.ofObj (fun b : Bool ↦
          cond b ((iFunctor A B M).obj regA) ((tFunctor A B M).obj regB))).triangEnvelope ≤
          G.triangEnvelope :=
      (ObjectProperty.triangEnvelope_le_iff _).mpr <| by
        rintro _ ⟨b⟩
        cases b
        · exact htB_mem
        · exact hiA_mem
    exact (isCompactObject_le_thick_i_t A B M).trans hIT_le
  · rintro _ ⟨b⟩
    cases b
    · exact ⟨(tFunctor A B M).obj ΛB, isCompactObject_tFunctor A B M hΛB, ⟨Iso.refl _⟩⟩
    · exact ⟨(iFunctor A B M).obj ΛA, isCompactObject_iFunctor A B M hΛA,
        ⟨(rightSerreFunctor_i_iso_s A B M hPropA.1 hM hregA hΛA pA).symm⟩⟩

/-- For every compact `Y ∈ per B` with compact left Serre partner `ΛY`, there exists a compact
left Serre partner `ΛtY` of `t(Y)` and a compact `V ∈ per A` fitting in a distinguished triangle
`i(V) ⟶ ΛtY ⟶ t(ΛY) ⟶ i(V)⟦1⟧`. -/
theorem exists_leftSerre_tFunctor_triangle
    (hPropA : CompactHomProper k A) (hPropB : CompactHomProper k B)
    (hSerreA : HasCompactSerreEquiv k A) (hSerreB : HasCompactSerreEquiv k B)
    (hM : IsCompactObject.{u} ((toDerivedCategory' B).obj M.rightModule))
    (hFM : IsCompactObject.{u}
      ((derivedHomData A B M.rightModule M.leftAction).functor.obj
        ((rightSerreFunctor k B).obj ((toDerivedCategory' B).obj (regularModule B)))))
    {Y ΛY : derivedCategory' B} (hY : IsCompactObject.{u} Y) (hΛY : IsCompactObject.{u} ΛY)
    (pY : LeftSerrePairing k Y ΛY) :
    ∃ (ΛtY : derivedCategory' (triDGA A B M)) (V : derivedCategory' A),
      IsCompactObject.{u} ΛtY ∧ IsCompactObject.{u} V ∧
      Nonempty (LeftSerrePairing k ((tFunctor A B M).obj Y) ΛtY) ∧
      ∃ (f : (iFunctor A B M).obj V ⟶ ΛtY)
        (g : ΛtY ⟶ (tFunctor A B M).obj ΛY)
        (h : (tFunctor A B M).obj ΛY ⟶ ((iFunctor A B M).obj V)⟦(1 : ℤ)⟧),
        Triangle.mk f g h ∈ distTriang (derivedCategory' (triDGA A B M)) := by
  let S := rightSerreFunctor k (triDGA A B M)
  have hDT : IsCompactObject.{u} ((toDerivedCategory' (triDGA A B M)).obj
      (dualBimodule k (triDGA A B M)).rightModule) :=
    isCompactObject_dualBimodule_triDGA A B M hSerreA hSerreB hM hFM
  have hfinT : CompactHomFinite k (triDGA A B M) :=
    (compactHomProper_triDGA A B M hPropA hPropB hM).1
  have htΛ : IsCompactObject.{u} ((tFunctor A B M).obj ΛY) := isCompactObject_tFunctor A B M hΛY
  let E := S.obj ((tFunctor A B M).obj ΛY)
  have hE : IsCompactObject.{u} E := isCompactObject_rightSerreFunctor_obj k (triDGA A B M) hDT htΛ
  have hr1E : IsCompactObject.{u} ((r1Functor A B M).obj E) := isCompactObject_r1Functor A B M hE
  obtain ⟨W, hW, ⟨pW⟩⟩ := hSerreA.1 ((r1Functor A B M).obj E) hr1E
  have hiW : IsCompactObject.{u} ((iFunctor A B M).obj W) := isCompactObject_iFunctor A B M hW
  let eW : (sFunctor A B M).obj ((r1Functor A B M).obj E) ≅ S.obj ((iFunctor A B M).obj W) :=
    rightSerreFunctor_i_iso_s A B M hPropA.1 hM hr1E hW pW
  let eY : (tFunctor A B M).obj Y ≅ (tFunctor A B M).obj ((r2Functor A B M).obj E) :=
    (tFunctor A B M).mapIso (r2_rightSerreFunctor_t_iso A B M hPropB.1 hY hΛY pY)
  obtain ⟨δE, hdistE⟩ := exists_canonical_triangle A B M E
  let gLift : S.obj ((tFunctor A B M).obj ΛY) ⟶ S.obj ((iFunctor A B M).obj W) :=
    (r1AdjS A B M).unit.app E ≫ eW.hom
  obtain ⟨u, hu⟩ :=
    (rightSerreFunctor_map_bijective_of_isCompactObject k (triDGA A B M) hfinT hDT htΛ hiW).2 gLift
  obtain ⟨C, gC, hC, hTu⟩ := distinguished_cocone_triangle u
  let K : ObjectProperty (derivedCategory' (triDGA A B M)) := IsCompactObject.{u}
  have ⟨_, htri, _, _⟩ :=
    isClosedUnderIsomorphisms_isTriangulated_isSaturated_and_isIdempotentComplete_isCompactObject.{u}
      (D := derivedCategory' (triDGA A B M))
  have : K.IsTriangulated := htri
  have hCcomp : IsCompactObject.{u} C := K.ext_of_isTriangulatedClosed₃ _ hTu htΛ hiW
  have hTinv := inv_rot_of_distTriang _ hTu
  have hTinv2 := inv_rot_of_distTriang _ hTinv
  let ΛtY := C⟦(-1 : ℤ)⟧
  have hΛtY : IsCompactObject.{u} ΛtY := isCompactObject_shift (n := (-1 : ℤ)) hCcomp
  have hSTinv : S.mapTriangle.obj (Triangle.mk u gC hC).invRotate ∈
      distTriang (derivedCategory' (triDGA A B M)) := S.map_distinguished _ hTinv
  have h1 := rot_of_distTriang _ hSTinv
  have h2 := rot_of_distTriang _ hdistE
  let a : (S.mapTriangle.obj (Triangle.mk u gC hC).invRotate).rotate.obj₁ ⟶
      (Triangle.mk ((tAdjR2 A B M).counit.app E) ((r1AdjS A B M).unit.app E) δE).rotate.obj₁ :=
    𝟙 E
  let b : (S.mapTriangle.obj (Triangle.mk u gC hC).invRotate).rotate.obj₂ ⟶
      (Triangle.mk ((tAdjR2 A B M).counit.app E) ((r1AdjS A B M).unit.app E) δE).rotate.obj₂ :=
    eW.inv
  have hcomm : (S.mapTriangle.obj (Triangle.mk u gC hC).invRotate).rotate.mor₁ ≫ b =
      a ≫ (Triangle.mk ((tAdjR2 A B M).counit.app E) ((r1AdjS A B M).unit.app E) δE).rotate.mor₁ := by
    change S.map u ≫ eW.inv = 𝟙 E ≫ (r1AdjS A B M).unit.app E
    rw [hu, Category.id_comp]
    simp [gLift]
  obtain ⟨c, hc₂, hc₃⟩ := complete_distinguished_triangle_morphism _ _ h1 h2 a b hcomm
  have haIso : IsIso a := by dsimp only [a]; exact inferInstanceAs (IsIso (𝟙 E))
  have hbIso : IsIso b := by dsimp only [b]; infer_instance
  have hcIso : IsIso c := isIso₃_of_isIso₁₂
    (Triangle.homMk _ _ a b c hcomm hc₂ hc₃) h1 h2 haIso hbIso
  let eSC1 : (S.obj ΛtY)⟦(1 : ℤ)⟧ ≅ ((tFunctor A B M).obj ((r2Functor A B M).obj E))⟦(1 : ℤ)⟧ :=
    asIso c
  let eSΛ : S.obj ΛtY ≅ (tFunctor A B M).obj Y :=
    (shiftEquiv (derivedCategory' (triDGA A B M)) (1 : ℤ)).unitIso.app (S.obj ΛtY) ≪≫
      (CategoryTheory.shiftFunctor (derivedCategory' (triDGA A B M)) (-1 : ℤ)).mapIso eSC1 ≪≫
      ((shiftEquiv (derivedCategory' (triDGA A B M)) (1 : ℤ)).unitIso.app _).symm ≪≫ eY.symm
  let pΛ : LeftSerrePairing k ((tFunctor A B M).obj Y) ΛtY :=
    LeftSerrePairing.ofIso k
      ((rightSerrePairing_dualBimodule k (triDGA A B M) ΛtY hΛtY).toLeftSerrePairing k hfinT hΛtY)
      eSΛ (Iso.refl ΛtY)
  let V := W⟦(-1 : ℤ)⟧
  have hV : IsCompactObject.{u} V := isCompactObject_shift (n := (-1 : ℤ)) hW
  let eV : ((iFunctor A B M).obj W)⟦(-1 : ℤ)⟧ ≅ (iFunctor A B M).obj V :=
    (((iFunctor A B M).commShiftIso (-1 : ℤ)).app W).symm
  let T2 := (Triangle.mk u gC hC).invRotate.invRotate
  refine ⟨ΛtY, V, hΛtY, hV, ⟨pΛ⟩, eV.inv ≫ T2.mor₁, T2.mor₂, T2.mor₃ ≫ eV.hom⟦(1 : ℤ)⟧',
    isomorphic_distinguished _ hTinv2 _ ?_⟩
  exact Triangle.isoMk _ _ eV.symm (Iso.refl _) (Iso.refl _)
    (by exact Category.comp_id _)
    (by exact (Category.comp_id _).trans (Category.id_comp _).symm)
    (by
      change (T2.mor₃ ≫ eV.hom⟦(1 : ℤ)⟧') ≫ eV.inv⟦(1 : ℤ)⟧' = 𝟙 _ ≫ T2.mor₃
      rw [Category.id_comp, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.comp_id])

end TriSerre

end SerreTransfer

end GorensteinSymmetry.Part5.Triangular
