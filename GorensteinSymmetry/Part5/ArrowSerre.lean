module

public import GorensteinSymmetry.Part5.ArrowRows

/-! # The left Serre partner of the first row

A map to the right Serre object corresponds to a trace. We extend the trace
from the second corner and use orthogonality to identify the first corner. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open GorensteinSymmetry.Part5.Triangular
open scoped ZeroObject

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part5

universe u
variable {k : Type u} [Field k]

attribute [local instance] hasFiniteBiproducts_derivedCategory'

private lemma bijective_map_comp {C D : Type*} [Category* C] [Category* D]
    {I : C ⥤ D} {R : D ⥤ C} (adj : I ⊣ R) {U : C} {Y : D} (a : I.obj U ⟶ Y)
    (ha : IsIso (adj.homEquiv _ _ a)) (W : C) :
    Function.Bijective (fun f : W ⟶ U ↦ I.map f ≫ a) := by
  apply (Function.Bijective.of_comp_iff' (adj.homEquiv W Y).bijective _).mp
  convert ((Iso.refl W).homCongr (asIso (adj.homEquiv _ _ a))).bijective using 1
  funext f
  simp only [Function.comp_apply, Adjunction.homEquiv_naturality_left, Iso.homCongr_apply,
    Iso.refl_inv, Category.id_comp, asIso_hom]

private lemma isIso_map_of_bijective {B T : DifferentialGradedAlgebra.{u, u} k}
    {I : derivedCategory' B ⥤ derivedCategory' T} {R : derivedCategory' T ⥤ derivedCategory' B}
    (adj : I ⊣ R) {X Y : derivedCategory' T} (f : X ⟶ Y)
    (h : ∀ W : derivedCategory' B, IsCompactObject.{u} W →
      Function.Bijective (fun g : I.obj W ⟶ X ↦ g ≫ f)) : IsIso (R.map f) := by
  refine isIso_of_bijective_regularShift_hom _ fun n ↦ ?_
  apply (Function.Bijective.of_comp_iff _ (adj.homEquiv _ X).bijective).mp
  simpa only [Function.comp_def, Adjunction.homEquiv_naturality_right] using
    (adj.homEquiv _ Y).bijective.comp (h _ (isCompactObject_shift (isCompactObject_q_regularModule B) n))

/-- Transport bijectivity across a right Serre pairing. -/
private lemma bijective_precomp_serre {T : DifferentialGradedAlgebra.{u, u} k}
    {E SE X Y : derivedCategory' T} (p : RightSerrePairing k E SE)
    (hX : IsCompactObject.{u} X) (hY : IsCompactObject.{u} Y) (u : X ⟶ Y)
    (h : Function.Bijective (fun x : E ⟶ X ↦ x ≫ u)) :
    Function.Bijective (fun y : Y ⟶ SE ↦ u ≫ y) := by
  apply (Function.Bijective.of_comp_iff' (p.equiv X hX).bijective _).mp
  let e := LinearEquiv.ofBijective (Linear.rightComp k E u) h
  convert e.dualMap.bijective.comp (p.equiv Y hY).bijective using 1
  funext y
  exact LinearMap.ext (p.naturality hX hY u y)

/-- Extend the trace of a left Serre pairing along `j`. If `j` identifies the
maps into the row `t` and `b` has invertible adjunct, this already determines
the required isomorphism on that row. -/
private lemma exists_serre_map_on_row {B T : DifferentialGradedAlgebra.{u, u} k}
    {t : derivedCategory' B ⥤ derivedCategory' T} [t.Additive] [t.Linear k]
    {r : derivedCategory' T ⥤ derivedCategory' B} (adj : t ⊣ r)
    (ht : ∀ {W}, IsCompactObject.{u} W → IsCompactObject.{u} (t.obj W))
    (hProp : CompactHomFinite k B)
    {V R : derivedCategory' B} (hR : IsCompactObject.{u} R) (pV : LeftSerrePairing k R V)
    {E L SE : derivedCategory' T} (hL : IsCompactObject.{u} L) (pE : RightSerrePairing k E SE)
    (j : E ⟶ t.obj V) (b : t.obj R ⟶ L) (hb : IsIso (adj.homEquiv _ _ b))
    (hj : ∀ W, Function.Bijective (fun x : V ⟶ W ↦ j ≫ t.map x))
    (hinj : Function.Injective (fun f : t.obj V ⟶ L ↦ j ≫ f)) :
    ∃ θ : L ⟶ SE, ∀ W : derivedCategory' B, IsCompactObject.{u} W →
      Function.Bijective (fun f : t.obj W ⟶ L ↦ f ≫ θ) := by
  let l : (V ⟶ R) →ₗ[k] (E ⟶ L) :=
    (Linear.leftComp k L j).comp ((Linear.rightComp k _ b).comp (t.mapLinearMap k))
  have hl : Function.Injective l := hinj.comp (bijective_map_comp adj b hb V).1
  let tr : Module.Dual k (V ⟶ R) := (Module.Dual.eval k (R ⟶ R) (𝟙 R)).comp (pV.equiv R hR).toLinearMap
  obtain ⟨τ, hτ⟩ := LinearMap.dualMap_surjective_of_injective hl tr
  let θ := (pE.equiv L hL).symm τ
  refine ⟨θ, fun W hW ↦ ?_⟩
  have : FiniteDimensional k (W ⟶ R) := hProp W R hW hR
  let e := LinearEquiv.ofBijective ((Linear.leftComp k (t.obj W) j).comp (t.mapLinearMap k))
    (hj W)
  apply (Function.Bijective.of_comp_iff _ (bijective_map_comp adj b hb W)).mp
  apply (Function.Bijective.of_comp_iff' (e.dualMap.bijective.comp
    (pE.equiv _ (ht hW)).bijective) _).mp
  convert (pV.equiv W hW).dualMap.bijective.comp (Module.evalEquiv k (W ⟶ R)).bijective using 1
  funext u
  apply LinearMap.ext
  intro x
  change pE.equiv _ (ht hW) ((t.map u ≫ b) ≫ θ) (j ≫ t.map x) = pV.equiv W hW x u
  rw [pE.naturality (ht hW) hL, Category.assoc, ← Category.assoc (t.map x),
    ← t.map_comp, show pE.equiv L hL θ = τ from (pE.equiv L hL).apply_symm_apply τ]
  have he : τ (j ≫ t.map (x ≫ u) ≫ b) = pV.equiv R hR (x ≫ u) (𝟙 R) :=
    LinearMap.congr_fun hτ (x ≫ u)
  rw [he, pV.naturality hW hR, Category.comp_id]

variable (B : DifferentialGradedAlgebra.{u, u} k) (N : DifferentialGraded.Bimodule B B)

private lemma bijective_i_map_comp {D : derivedCategory' B ⥤ derivedCategory' (arrowDGA B N)}
    (φ : iFunctor B B (arrowBimod B N) ⟶ D)
    (hφ : IsIso (Functor.whiskerRight φ (r1Functor B B (arrowBimod B N))))
    (W U : derivedCategory' B) :
    Function.Bijective (fun f : W ⟶ U ↦ (iFunctor B B (arrowBimod B N)).map f ≫ φ.app U) := by
  apply bijective_map_comp (iAdjR1 B B _)
  have : IsIso ((r1Functor B B (arrowBimod B N)).map (φ.app U)) :=
    NatIso.isIso_app_of_isIso (Functor.whiskerRight φ _) U
  rw [Adjunction.homEquiv_apply]
  infer_instance

/-- Under the two adjunctions, testing the second inclusion against `Z U`
amounts to applying the functor `Z ⋙ r₂` to a map into U. -/
lemma bijective_into_Z_iff {V Q : derivedCategory' B}
    (η : V ⟶ (r2Functor B B (arrowBimod B N)).obj ((ZFunctor B N).obj Q))
    (U : derivedCategory' B) :
    Function.Bijective (fun g : (iFunctor B B (arrowBimod B N)).obj Q ⟶ (ZFunctor B N).obj U ↦
      ((tFunctor B B (arrowBimod B N)).map η ≫ iota2 B N Q) ≫ g) ↔
    Function.Bijective (fun w : Q ⟶ U ↦ η ≫
      (r2Functor B B (arrowBimod B N)).map ((ZFunctor B N).map w)) := by
  let a := tAdjR2 B B (arrowBimod B N)
  rw [← Function.Bijective.of_comp_iff _ (bijective_i_map_comp B N (phi2 B N)
    (isIso_r1_phi2 B N) Q U), ← Function.Bijective.of_comp_iff' (a.homEquiv V _).bijective]
  have hi : a.homEquiv _ _ (iota2 B N Q ≫ (phi2 B N).app Q) = 𝟙 _ := by
    rw [Adjunction.homEquiv_naturality_right]
    dsimp only [a, iota2]
    rw [Equiv.apply_symm_apply, Category.assoc, ← r2I_iso_hom_snd B N Q,
      Iso.inv_hom_id_assoc, biprod.inr_snd]
  apply iff_of_eq
  congr 1
  funext w
  dsimp only [Function.comp_apply]
  rw [(phi2 B N).naturality w, Category.assoc, Adjunction.homEquiv_naturality_left,
    ← Category.assoc, Adjunction.homEquiv_naturality_right, hi, Category.id_comp]

/-- For a triangle E → t V → i Q with second arrow through the second summand,
the left Serre identification on the second row extends across the first row
as soon as E is left orthogonal to the objects Z U. -/
private lemma serre_iso_of_orthogonal (hProp : CompactHomFinite k B)
    {Q V R : derivedCategory' B} (hR : IsCompactObject.{u} R) (pV : LeftSerrePairing k R V)
    (hL : IsCompactObject.{u} ((LFunctor B N).obj R))
    {E SE : derivedCategory' (arrowDGA B N)} (pE : RightSerrePairing k E SE)
    (η : V ⟶ (r2Functor B B (arrowBimod B N)).obj ((ZFunctor B N).obj Q))
    (j : E ⟶ (tFunctor B B (arrowBimod B N)).obj V)
    {δ : (iFunctor B B (arrowBimod B N)).obj Q ⟶ E⟦(1 : ℤ)⟧}
    (htri : Triangle.mk j ((tFunctor B B (arrowBimod B N)).map η ≫ iota2 B N Q) δ ∈
      distTriang (derivedCategory' (arrowDGA B N)))
    (hZ : ∀ W : derivedCategory' B, IsCompactObject.{u} W →
      ∀ n : ℤ, Subsingleton (E ⟶ ((ZFunctor B N).obj W)⟦n⟧)) :
    Nonempty ((LFunctor B N).obj R ≅ SE) := by
  let M := arrowBimod B N
  let t := tFunctor B B M
  let i := iFunctor B B M
  have hj (W : derivedCategory' B) : Function.Bijective (fun x : V ⟶ W ↦ j ≫ t.map x) := by
    refine (bijective_precomp_of_orthogonal htri (t.obj W) (subsingleton_i_t B B M Q W) ?_).comp
      ((tFunctor_fullyFaithful B B M).map_bijective V W)
    rw [subsingleton_shift_hom_iff]
    exact ((Iso.refl _).homCongr ((t.commShiftIso _).app W)).subsingleton_congr.mp
      (subsingleton_i_t B B M Q _)
  have hinj : Function.Injective (fun f : t.obj V ⟶ (LFunctor B N).obj R ↦ j ≫ f) := by
    intro f g h
    have hzero : j ≫ (f - g) = 0 := by rw [Preadditive.comp_sub, sub_eq_zero]; exact h
    obtain ⟨u, hu⟩ := Triangle.yoneda_exact₂ _ htri _ hzero
    obtain ⟨v, rfl⟩ := (bijective_i_map_comp B N (phi1 B N) (isIso_r1_phi1 B N) Q R).2 u
    change f - g = (t.map η ≫ iota2 B N Q) ≫ i.map v ≫ (phi1 B N).app R at hu
    apply sub_eq_zero.mp
    rw [hu, (phi1 B N).naturality, Category.assoc, ← Category.assoc (iota2 B N Q),
      iota2_comp_phi1, zero_comp, comp_zero]
  obtain ⟨θ, hθ⟩ := exists_serre_map_on_row (tAdjR2 B B M) (isCompactObject_tFunctor B B M)
    hProp hR pV hL pE j _ (isIso_tAdjR2_homEquiv_iota1_comp_phi1 B N R) hj hinj
  have : IsIso θ := by
    refine isIso_of_r1_r2_isIso θ (isIso_map_of_bijective (iAdjR1 B B M) θ ?_)
      (isIso_map_of_bijective (tAdjR2 B B M) θ hθ)
    intro W hW
    obtain ⟨δ', hd⟩ := exists_triangle3 B N W
    have h₀ : Subsingleton (E ⟶ (ZFunctor B N).obj W) :=
      ((Iso.refl _).homCongr ((shiftFunctorZero _ ℤ).app _)).subsingleton_congr.mp (hZ W hW 0)
    have hi := bijective_precomp_serre pE (isCompactObject_tFunctor B B M hW)
      (isCompactObject_iFunctor B B M hW) (iota1 B N W)
      (bijective_postcomp_of_orthogonal hd E h₀ (hZ W hW (-1)))
    apply (Function.Bijective.of_comp_iff' hi _).mp
    simpa only [Function.comp_def, Category.assoc] using
      (hθ W hW).comp (bijective_iota1 B N W R (Iso.refl _))
  exact ⟨asIso θ⟩

lemma rightOrth_shift {C : Type*} [Category* C] [HasShift C ℤ] {P Y : C} (n : ℤ)
    (h : ∀ i : ℤ, Subsingleton (P⟦i⟧ ⟶ Y)) : ∀ i : ℤ, Subsingleton (P⟦i⟧ ⟶ Y⟦n⟧) := by
  intro i
  rw [subsingleton_shift_hom_iff, subsingleton_hom_shift_shift _ _ n (-i) (n - i) (by omega)]
  exact (orthogonal_shifts_iff P Y).mp h _

/-- Constructing a left Serre partner `E ∈ 𝒰` of `L'(regB)` in `D(arrowDGA B X̃)`. -/
lemma exists_leftSerre_L_regB
    {B : DifferentialGradedAlgebra.{u, u} k}
    (hProp : CompactHomProper k B) (hSerre : HasCompactSerreEquiv k B)
    (P : derivedCategory' B)
    (G_new F_new : derivedCategory' B ⥤ derivedCategory' B)
    [G_new.Additive] [G_new.Linear k]
    (adjGF_new : G_new ⊣ F_new)
    (hGnew_comp : ∀ U : derivedCategory' B, IsCompactObject.{u} U →
      IsCompactObject.{u} (G_new.obj U))
    (hFnew_comp : ∀ U : derivedCategory' B, IsCompactObject.{u} U →
      IsCompactObject.{u} (F_new.obj U))
    (hK_eq_leftOrth : ∀ X : derivedCategory' B, IsCompactObject.{u} X →
      (∀ Y : derivedCategory' B, IsCompactObject.{u} Y →
        (∀ i : ℤ, Subsingleton (P⟦i⟧ ⟶ Y)) → ∀ i : ℤ, Subsingleton (X ⟶ Y⟦i⟧)) →
      thickObj k P X)
    (hCounitIso_new : ∀ Y : derivedCategory' B, IsCompactObject.{u} Y →
      (∀ i : ℤ, Subsingleton (P⟦i⟧ ⟶ Y)) → IsIso (adjGF_new.counit.app Y))
    (Xtilde : DifferentialGraded.Bimodule B B)
    (eXtilde : derivedTensorFunctor Xtilde ≅ rightSerreFunctor k B ⋙ G_new)
    (hLreg : IsCompactObject.{u}
      ((LFunctor B Xtilde).obj ((toDerivedCategory' B).obj (regularModule B))))
    (hPropT : CompactHomProper k (arrowDGA B Xtilde))
    (𝒰 : ObjectProperty (derivedCategory' (arrowDGA B Xtilde)))
    [𝒰.IsTriangulated] [𝒰.IsClosedUnderIsomorphisms]
    (hL'_in_𝒰 : ∀ X : derivedCategory' B, IsCompactObject.{u} X →
      𝒰 ((LFunctor B Xtilde).obj X))
    (ht_in_𝒰 : ∀ X : derivedCategory' B, thickObj k P X →
      𝒰 ((tFunctor B B (arrowBimod B Xtilde)).obj X)) :
    ∃ E : derivedCategory' (arrowDGA B Xtilde),
      𝒰 E ∧ Nonempty (LeftSerrePairing k
        ((LFunctor B Xtilde).obj ((toDerivedCategory' B).obj (regularModule B))) E) := by
  let M := arrowBimod B Xtilde
  let T := arrowDGA B Xtilde
  let S_B := rightSerreFunctor k B
  let Z' := ZFunctor B Xtilde
  let iF := iFunctor B B M
  let tF := tFunctor B B M
  let r2 := r2Functor B B M
  let regB := (toDerivedCategory' B).obj (regularModule B)
  have hregB : IsCompactObject.{u} regB := isCompactObject_q_regularModule B
  have hDB : IsCompactObject.{u} ((toDerivedCategory' B).obj (dualBimodule k B).rightModule) :=
    isCompactObject_dualBimodule_of_hasCompactSerreEquiv hSerre
  have hSBcomp : ∀ U : derivedCategory' B, IsCompactObject.{u} U →
      IsCompactObject.{u} (S_B.obj U) := fun _ hU ↦
    isCompactObject_rightSerreFunctor_obj k B hDB hU
  let e_r2Z : Z' ⋙ r2 ≅ S_B ⋙ G_new := r2CompZIso B Xtilde ≪≫ eXtilde
  -- Step 1: Choose `V`, `H_V`, `Q` and build the natural equivalence `Φ A : (H_V ⟶ A) ≃ₗ[k] (V ⟶ G_new A)`.
  obtain ⟨V, hV, ⟨pV⟩⟩ := hSerre.1 regB hregB
  have hFregB : IsCompactObject.{u} (F_new.obj regB) := hFnew_comp regB hregB
  obtain ⟨H_V, hHV, ⟨pHV⟩⟩ := hSerre.1 (F_new.obj regB) hFregB
  obtain ⟨Q, hQ, ⟨pQ⟩⟩ := hSerre.1 H_V hHV
  let eSQ : H_V ≅ S_B.obj Q := iso_rightSerreFunctor_of_leftSerrePairing hProp.1 hHV hQ pQ
  let Φ (A : derivedCategory' B) (hA : IsCompactObject.{u} A) :
      (H_V ⟶ A) ≃ₗ[k] (V ⟶ G_new.obj A) :=
    (pHV.equiv A hA).trans <|
      (adjSymmLinearEquiv (k := k) adjGF_new A regB).symm.dualMap.trans
        (pV.equiv (G_new.obj A) (hGnew_comp A hA)).symm
  have hΦ_nat : ∀ {A₁ A₂ : derivedCategory' B} (h₁ : IsCompactObject.{u} A₁)
      (h₂ : IsCompactObject.{u} A₂) (u : A₁ ⟶ A₂) (f : H_V ⟶ A₁),
      Φ A₂ h₂ (f ≫ u) = Φ A₁ h₁ f ≫ G_new.map u := by
    intro A₁ A₂ h₁ h₂ u f
    apply (pV.equiv (G_new.obj A₂) (hGnew_comp A₂ h₂)).injective
    apply LinearMap.ext; intro g
    rw [pV.naturality (hGnew_comp A₁ h₁) (hGnew_comp A₂ h₂) (G_new.map u)]
    dsimp only [Φ, LinearEquiv.trans_apply]
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    simp only [LinearEquiv.dualMap_apply, adjSymmLinearEquiv, LinearEquiv.coe_symm_mk]
    change pHV.equiv A₂ h₂ (f ≫ u) ((adjGF_new.homEquiv A₂ regB) g) =
      pHV.equiv A₁ h₁ f ((adjGF_new.homEquiv A₁ regB) (G_new.map u ≫ g))
    rw [Adjunction.homEquiv_naturality_left, pHV.naturality h₁ h₂ u]
  let η₀ : V ⟶ G_new.obj H_V := Φ H_V hHV (𝟙 H_V)
  have hΦ_eq : ∀ (A : derivedCategory' B) (hA : IsCompactObject.{u} A) (u : H_V ⟶ A),
      Φ A hA u = η₀ ≫ G_new.map u := fun A hA u ↦ by
    have h := hΦ_nat hHV hA u (𝟙 H_V)
    rwa [Category.id_comp] at h
  -- Step 2: Set `η : V ⟶ r₂(Z' Q)` and show `C_η ∈ thickObj k P`.
  let e_η : G_new.obj H_V ≅ r2.obj (Z'.obj Q) :=
    G_new.mapIso eSQ ≪≫ (e_r2Z.app Q).symm
  let η : V ⟶ r2.obj (Z'.obj Q) := η₀ ≫ e_η.hom
  obtain ⟨C_η, q_η, δ_η, htri_η⟩ := distinguished_cocone_triangle η
  let KB : ObjectProperty (derivedCategory' B) := IsCompactObject.{u}
  have ⟨hclisoB, htriKB, _, _⟩ :=
    isClosedUnderIsomorphisms_isTriangulated_isSaturated_and_isIdempotentComplete_isCompactObject.{u}
      (D := derivedCategory' B)
  have : KB.IsClosedUnderIsomorphisms := hclisoB
  have : KB.IsTriangulated := htriKB
  have hr2ZQ_comp : IsCompactObject.{u} (r2.obj (Z'.obj Q)) :=
    KB.prop_of_iso e_η (hGnew_comp H_V hHV)
  have hC_η_comp : IsCompactObject.{u} C_η :=
    KB.ext_of_isTriangulatedClosed₃ _ htri_η hV hr2ZQ_comp
  have hC_η_K : thickObj k P C_η := by
    refine hK_eq_leftOrth C_η hC_η_comp fun Y' hY' hY'R ↦ ?_
    apply (cone_orthogonal_iff _ htri_η Y').mpr
    intro j
    have hbij_R : ∀ (W : derivedCategory' B) (hW : IsCompactObject.{u} W),
        (∀ i : ℤ, Subsingleton (P⟦i⟧ ⟶ W)) →
        Function.Bijective (fun f : r2.obj (Z'.obj Q) ⟶ W ↦ η ≫ f) := by
      intro W hW hWR
      have : IsIso (adjGF_new.counit.app W) := hCounitIso_new W hW hWR
      let eW : (r2.obj (Z'.obj Q) ⟶ W) ≃ (V ⟶ W) :=
        (homIsoLeftEquiv (k := k) e_η.symm).toEquiv.trans <|
          (adjGF_new.homEquiv H_V W).trans <|
            (Φ (F_new.obj W) (hFnew_comp W hW)).toEquiv.trans
              (homIsoRightEquiv (k := k) (asIso (adjGF_new.counit.app W))).toEquiv
      have heq : (fun f : r2.obj (Z'.obj Q) ⟶ W ↦ η ≫ f) = eW := by
        funext f
        change η ≫ f = Φ (F_new.obj W) (hFnew_comp W hW)
          ((adjGF_new.homEquiv H_V W) (e_η.hom ≫ f)) ≫ adjGF_new.counit.app W
        rw [hΦ_eq (F_new.obj W) (hFnew_comp W hW), Category.assoc, Category.assoc]
        change η₀ ≫ e_η.hom ≫ f =
          η₀ ≫ (adjGF_new.homEquiv H_V W).symm (adjGF_new.homEquiv H_V W (e_η.hom ≫ f))
        rw [Equiv.symm_apply_apply]
      rw [heq]
      exact eW.bijective
    exact hbij_R _ (isCompactObject_shift hY' j) (rightOrth_shift j hY'R)
  -- Step 3: Form `α = t(η) ≫ ι₂ Q : t(V) ⟶ i(Q)` and `E = C_α⟦-1⟧ ∈ 𝒰` via the octahedron axiom.
  let α : tF.obj V ⟶ iF.obj Q := tF.map η ≫ iota2 B Xtilde Q
  obtain ⟨C_α, q_α, δ_α, htri_α⟩ := distinguished_cocone_triangle α
  obtain ⟨δ₁Q, htri1Q⟩ := exists_triangle1 B Xtilde Q
  have htri_tη := tF.map_distinguished _ htri_η
  have hC_α_𝒰 : 𝒰 C_α := by
    let o := Triangulated.someOctahedron (rfl : tF.map η ≫ iota2 B Xtilde Q = α)
      htri_tη htri1Q htri_α
    exact 𝒰.ext_of_isTriangulatedClosed₂ _ o.mem (ht_in_𝒰 C_η hC_η_K) (hL'_in_𝒰 Q hQ)
  let E : derivedCategory' T := C_α⟦(-1 : ℤ)⟧
  have hE_𝒰 : 𝒰 E := ObjectProperty.le_shift 𝒰 (-1 : ℤ) C_α hC_α_𝒰
  have hE_comp : IsCompactObject.{u} E := by
    let KT : ObjectProperty (derivedCategory' T) := IsCompactObject.{u}
    have ⟨_, htriK, _, _⟩ :=
      isClosedUnderIsomorphisms_isTriangulated_isSaturated_and_isIdempotentComplete_isCompactObject.{u}
        (D := derivedCategory' T)
    have : KT.IsTriangulated := htriK
    have hCα_comp : IsCompactObject.{u} C_α :=
      KT.ext_of_isTriangulatedClosed₃ _ htri_α
        (isCompactObject_tFunctor B B M hV) (isCompactObject_iFunctor B B M hQ)
    exact isCompactObject_shift hCα_comp (-1 : ℤ)
  have hE_tri := inv_rot_of_distTriang _ htri_α
  let j : E ⟶ tF.obj V := (Triangle.mk α q_α δ_α).invRotate.mor₁
  -- Precomposition with α is a bijection into each Z U, so E is orthogonal to them.
  have hα (U : derivedCategory' B) (hU : IsCompactObject.{u} U) :
      Function.Bijective (fun g : iF.obj Q ⟶ Z'.obj U ↦ α ≫ g) := by
    apply (bijective_into_Z_iff B Xtilde η U).mpr
    have hSB := rightSerreFunctor_map_bijective_of_isCompactObject k B hProp.1 hDB hQ hU
    let e : (Q ⟶ U) ≃ (V ⟶ r2.obj (Z'.obj U)) :=
      (Equiv.ofBijective S_B.map hSB).trans <|
        (homIsoLeftEquiv (k := k) eSQ.symm).toEquiv.trans <|
          (Φ (S_B.obj U) (hSBcomp U hU)).toEquiv.trans
            (homIsoRightEquiv (k := k) (e_r2Z.app U).symm).toEquiv
    convert e.bijective using 1
    funext w
    change (η₀ ≫ G_new.map eSQ.hom ≫ (e_r2Z.app Q).inv) ≫ r2.map (Z'.map w) =
      Φ (S_B.obj U) (hSBcomp U hU) (eSQ.hom ≫ S_B.map w) ≫ (e_r2Z.app U).inv
    have hnat : (e_r2Z.app Q).inv ≫ r2.map (Z'.map w) =
        G_new.map (S_B.map w) ≫ (e_r2Z.app U).inv := (e_r2Z.inv.naturality w).symm
    rw [hΦ_eq, Category.assoc, Category.assoc, hnat, Functor.map_comp,
      Category.assoc, Category.assoc]
  have hZ (W : derivedCategory' B) (hW : IsCompactObject.{u} W) (n : ℤ) :
      Subsingleton (E ⟶ (Z'.obj W)⟦n⟧) := by
    have h := (orthogonal_iff_bijective _ htri_α (Z'.obj W)).mpr fun m ↦
      bijective_comp_of_iso α ((Z'.commShiftIso m).app W).symm
        (hα _ (isCompactObject_shift hW m))
    exact rightOrth_shift n h (-1)
  let pR := rightSerrePairing_dualBimodule k T E hE_comp
  obtain ⟨e⟩ := serre_iso_of_orthogonal B Xtilde hProp.1 hregB pV hLreg pR η j hE_tri hZ
  exact ⟨E, hE_𝒰, ⟨LeftSerrePairing.ofIso k (pR.toLeftSerrePairing k hPropT.1 hE_comp)
    e.symm (Iso.refl E)⟩⟩

end GorensteinSymmetry.Part5
