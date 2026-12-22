module

public import GorensteinSymmetry.Part5.DegreeZeroField
public import GorensteinSymmetry.Part5.UniversalExtension
public import GorensteinSymmetry.Part5.TiltingToCounterexample

/-! # Amplitude reduction for compact silting objects with Serre witness

This file reduces a compact silting object `u : derivedCategory' C` with arbitrary finite
negative Hom-amplitude to a tilting object (`d = 0`) by iterating an upper-triangular DGA
extension `T = triDGA (degreeZero k k) C M₀` where `M₀` presents `(Λu)[-1]`, then feeds the
resulting tilting witness to `hasCounterexample_of_tilting_with_serre_witness`.

The approximation in `UniversalExtension` lowers the amplitude and identifies
the generated thick subcategory. The two rows transfer its Serre partners
and the asymmetric witness. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open GorensteinSymmetry.Part5.Triangular
open scoped ZeroObject

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part5

universe u

/-! ### Thick Serre-closure criterion and the amplitude-reduction step -/

section AmplitudeStep

variable (k : Type u) [Field k]

/-- If `T` satisfies `CompactHomFinite` and `HasCompactSerreEquiv`, `𝒰` is a thick subcategory of
compact objects in `D(T)`, `G` is a set of generators with `𝒰 ≤ G.triangEnvelope`, and every
generator `X ∈ G` has a left Serre partner `ΛX ∈ 𝒰`, then every object of `𝒰` has a left Serre
partner in `𝒰`. -/
lemma thick_leftSerre_of_generators
    {T : DifferentialGradedAlgebra.{u, u} k}
    (hfin : CompactHomFinite k T) (hSerre : HasCompactSerreEquiv k T)
    (𝒰 : ObjectProperty (derivedCategory' T))
    [𝒰.IsTriangulated] [𝒰.IsStableUnderRetracts]
    (h𝒰_comp : 𝒰 ≤ IsCompactObject.{u})
    (G : ObjectProperty (derivedCategory' T))
    (h𝒰_le : 𝒰 ≤ G.triangEnvelope)
    (hG : ∀ X : derivedCategory' T, G X →
      IsCompactObject.{u} X ∧ ∃ ΛX : derivedCategory' T, 𝒰 ΛX ∧ Nonempty (LeftSerrePairing k X ΛX)) :
    ∀ W : derivedCategory' T, 𝒰 W →
      ∃ ΛW : derivedCategory' T, 𝒰 ΛW ∧ Nonempty (LeftSerrePairing k W ΛW) := by
  let K : ObjectProperty (derivedCategory' T) := IsCompactObject.{u}
  let S := rightSerreFunctor k T
  have hDT : IsCompactObject.{u} ((toDerivedCategory' T).obj (dualBimodule k T).rightModule) :=
    isCompactObject_dualBimodule_of_hasCompactSerreEquiv hSerre
  have hGle : ∀ X, G X → ∃ Y, 𝒰 Y ∧ Nonempty (S.obj Y ≅ X) := fun X hGX ↦ by
    obtain ⟨hX, Y, hY, ⟨p⟩⟩ := hG X hGX
    exact ⟨Y, hY, ⟨(iso_rightSerreFunctor_of_leftSerrePairing hfin hX (h𝒰_comp _ hY) p).symm⟩⟩
  intro W hW
  obtain ⟨Y, hY𝒰, ⟨e⟩⟩ :=
    serre_image_of_generators hfin hDT 𝒰 h𝒰_comp G hGle W (h𝒰_le W hW)
  have hY : K Y := h𝒰_comp Y hY𝒰
  exact ⟨Y, hY𝒰, ⟨LeftSerrePairing.ofIso k
    (RightSerrePairing.toLeftSerrePairing k hfin hY (rightSerrePairing_dualBimodule k T Y hY))
    e (Iso.refl Y)⟩⟩

/-- **Single amplitude-reduction step (`d + 1 → d`):**
Given a compact silting object `u : D(C)` with negative Hom-amplitude `≤ d + 1`, left-Serre-closed
`thickObj k u`, and asymmetric compact witness `Z`, constructs an upper-triangular DGA extension
`T = triDGA (degreeZero k k) C M₀` together with `u' = W ⊞ w` and `Z' = t Z` satisfying the same
hypotheses with negative Hom-amplitude `≤ d`. -/
theorem exists_amplitude_reduction_step (d : ℕ)
    {C : DifferentialGradedAlgebra.{u, u} k}
    (hProp : CompactHomProper k C)
    (hSerre : HasCompactSerreEquiv k C)
    (u : derivedCategory' C) (hu : IsCompactObject.{u} u)
    (hpos : ∀ i : ℤ, 0 < i → Subsingleton (u ⟶ u⟦i⟧))
    (hlow : ∀ i : ℤ, i < -((d + 1 : ℕ) : ℤ) → Subsingleton (u ⟶ u⟦i⟧))
    (hΛ : ∀ W : derivedCategory' C, thickObj k u W →
      ∃ ΛW : derivedCategory' C, thickObj k u ΛW ∧ Nonempty (LeftSerrePairing k W ΛW))
    (Z : derivedCategory' C) (hZcomp : IsCompactObject.{u} Z)
    (hZleft : ∀ W : derivedCategory' C, thickObj k u W → Subsingleton (Z ⟶ W))
    (hZnotRight : ¬ ∀ i : ℤ, Subsingleton (u⟦i⟧ ⟶ Z)) :
    ∃ (T : DifferentialGradedAlgebra.{u, u} k),
      CompactHomProper k T ∧
      HasCompactSerreEquiv k T ∧
      ∃ (u' : derivedCategory' T),
        IsCompactObject.{u} u' ∧
        (∀ i : ℤ, 0 < i → Subsingleton (u' ⟶ u'⟦i⟧)) ∧
        (∀ i : ℤ, i < -(d : ℤ) → Subsingleton (u' ⟶ u'⟦i⟧)) ∧
        (∀ W : derivedCategory' T, thickObj k u' W →
          ∃ ΛW : derivedCategory' T, thickObj k u' ΛW ∧ Nonempty (LeftSerrePairing k W ΛW)) ∧
        ∃ (Z' : derivedCategory' T),
          IsCompactObject.{u} Z' ∧
          (∀ W : derivedCategory' T, thickObj k u' W → Subsingleton (Z' ⟶ W)) ∧
          (¬ ∀ i : ℤ, Subsingleton (u'⟦i⟧ ⟶ Z')) := by
  classical
  let A := DifferentialGradedAlgebra.degreeZero k k
  let regA := (toDerivedCategory' A).obj (regularModule A)
  have hregA : IsCompactObject.{u} regA := isCompactObject_q_regularModule A
  have hPropA : CompactHomProper k A := compactHomProper_degreeZero_field k
  have hSerreA : HasCompactSerreEquiv k A := hasCompactSerreEquiv_degreeZero_field k
  have hu_mem : thickObj k u u := ObjectProperty.le_triangEnvelope _ _ ⟨()⟩
  obtain ⟨Λu, hΛu_mem, ⟨p_u⟩⟩ := hΛ u hu_mem
  have hΛu_comp : IsCompactObject.{u} Λu := isCompactObject_of_mem_thickObj k hu hΛu_mem
  -- Represent `(Λu)⟦-1⟧` by a dg `C`-module `M_dg` and form the triangular DGA `T`.
  let M_dg : DifferentialGradedModule.{u, u, u} C :=
    ((quasiIsomorphisms' C).Q.objPreimage (Λu⟦(-1 : ℤ)⟧)).as
  let eM_dg : (toDerivedCategory' C).obj M_dg ≅ Λu⟦(-1 : ℤ)⟧ :=
    (quasiIsomorphisms' C).Q.objObjPreimageIso (Λu⟦(-1 : ℤ)⟧)
  let M₀ := degreeZeroLeftBimodule k C M_dg
  let T := triDGA A C M₀
  have : HasFiniteBiproducts (derivedCategory' T) := hasFiniteBiproducts_derivedCategory' T
  have hM₀ : IsCompactObject.{u} ((toDerivedCategory' C).obj M₀.rightModule) :=
    isCompactObject_of_iso eM_dg (isCompactObject_shift hΛu_comp (-1))
  have hFM₀ : IsCompactObject.{u}
      ((derivedHomData A C M₀.rightModule M₀.leftAction).functor.obj
        ((rightSerreFunctor k C).obj ((toDerivedCategory' C).obj (regularModule C)))) :=
    isCompactObject_derivedHom_degreeZeroLeftBimodule k hProp hSerre M_dg hM₀
  have hPropT : CompactHomProper k T := compactHomProper_triDGA A C M₀ hPropA hProp hM₀
  have hSerreT : HasCompactSerreEquiv k T :=
    hasCompactSerreEquiv_triDGA A C M₀ hPropA hProp hSerreA hSerre hM₀ hFM₀
  let iF := iFunctor A C M₀
  let sF := sFunctor A C M₀
  let tF := tFunctor A C M₀
  let v : derivedCategory' T := sF.obj regA
  let v' : derivedCategory' T := iF.obj regA
  have hv : IsCompactObject.{u} v := isCompactObject_sFunctor A C M₀ hM₀ hregA
  have htu : IsCompactObject.{u} (tF.obj u) := isCompactObject_tFunctor A C M₀ hu
  -- Fundamental triangle `v' —g₀→ v —ε→ t(Λu) —δ₀→ v'⟦1⟧`.
  obtain ⟨f₀, g₀, h₀, hfund0⟩ := exists_fundamental_triangle A C M₀ regA
  let eTen : (tF.obj ((derivedTensorFunctor M₀).obj regA))⟦(1 : ℤ)⟧ ≅ tF.obj Λu :=
    ((tF.commShiftIso (1 : ℤ)).app _).symm ≪≫
      tF.mapIso ((shiftFunctor (derivedCategory' C) (1 : ℤ)).mapIso
        (derivedTensorRegularIso M₀ ≪≫ eM_dg)) ≪≫
      tF.mapIso ((shiftFunctorCompIsoId (derivedCategory' C) (-1) 1 (by omega)).app Λu)
  let ε : v ⟶ tF.obj Λu := h₀ ≫ eTen.hom
  let δ₀ : tF.obj Λu ⟶ v'⟦(1 : ℤ)⟧ := eTen.inv ≫ (-f₀⟦(1 : ℤ)⟧')
  have hfund : Triangle.mk g₀ ε δ₀ ∈ distTriang (derivedCategory' T) := by
    have hrot := rot_of_distTriang _ hfund0
    refine isomorphic_distinguished _ hrot _ ?_
    refine Triangle.isoMk _ _ (Iso.refl v') (Iso.refl v) eTen.symm ?_ ?_ ?_
    · change g₀ ≫ 𝟙 v = 𝟙 v' ≫ g₀
      exact (Category.comp_id g₀).trans (Category.id_comp g₀).symm
    · change ε ≫ eTen.inv = 𝟙 v ≫ h₀
      dsimp only [ε]
      simp
    · change δ₀ ≫ (𝟙 v')⟦(1 : ℤ)⟧' = eTen.inv ≫ (-f₀⟦(1 : ℤ)⟧')
      dsimp only [δ₀]
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
  -- The fundamental triangle represents Hom from Λu on the second row.
  have hε (X : derivedCategory' C) :
      Function.Bijective (fun x : Λu ⟶ X ↦ ε ≫ tF.map x) := by
    have h₀ (n : ℤ) : Subsingleton (v'⟦n⟧ ⟶ tF.obj X) :=
      (((iF.commShiftIso n).app regA).homCongr (Iso.refl _)).subsingleton_congr.mp
        (subsingleton_i_t A C M₀ _ X)
    refine (bijective_precomp_of_orthogonal (rot_of_distTriang _ hfund) _
      (h₀ 1) ?_).comp ((tFunctor_fullyFaithful A C M₀).map_bijective Λu X)
    exact (((shiftEquiv _ (1 : ℤ)).unitIso.app v').homCongr (Iso.refl _)).subsingleton_congr.mp
      (subsingleton_i_t A C M₀ _ X)
  have h (n : ℤ) (hn : n < 0 ∨ (d : ℤ) + 1 < n) : Subsingleton (u⟦n⟧ ⟶ u) := by
    rw [subsingleton_shift_hom_iff]
    rcases hn with hn | hn
    · exact hpos _ (by omega)
    · exact hlow _ (by omega)
  have hvv (n : ℤ) (hn : n ≠ 0) : Subsingleton (v ⟶ v⟦n⟧) :=
    ((Iso.refl _).homCongr ((sF.commShiftIso n).app regA)).subsingleton_congr.mp
      ((sFunctor_fullyFaithful A C M₀).homEquiv.subsingleton_congr.mp
        (subsingleton_regularShift_degreeZero_field k hn))
  have htv (X : derivedCategory' C) (n : ℤ) : Subsingleton (tF.obj X ⟶ v⟦n⟧) :=
    ((Iso.refl _).homCongr ((sF.commShiftIso n).app regA)).subsingleton_congr.mp
      (subsingleton_t_s A C M₀ X _)
  obtain ⟨u', hu', hvan, hgen⟩ := reduce_by_exceptional_row (d := d) hProp.1 hPropT.1 hu p_u h
    (tFunctor_fullyFaithful A C M₀) htu hv hvv (htv u) ε hε
  let Z' := tF.obj Z
  let 𝒰' : ObjectProperty (derivedCategory' T) := thickObj k u'
  let G' : ObjectProperty (derivedCategory' T) :=
    ObjectProperty.ofObj (fun b : Bool ↦ cond b (tF.obj u) v)
  have h𝒰'_tu : 𝒰' (tF.obj u) := hgen.ge _ (G'.le_triangEnvelope _ ⟨true⟩)
  have h𝒰'_v : 𝒰' v := hgen.ge _ (G'.le_triangEnvelope _ ⟨false⟩)
  have h𝒰'_t := mem_of_map_generator tF 𝒰' h𝒰'_tu
  have h𝒰'_v' : 𝒰' v' := 𝒰'.ext_of_isTriangulatedClosed₁ _ hfund h𝒰'_v (h𝒰'_t Λu hΛu_mem)
  have h𝒰'_i := mem_of_map_regular iF 𝒰' h𝒰'_v'
  -- Left Serre closure `hΛ'` on `𝒰'`.
  have hΛ' : ∀ X : derivedCategory' T, 𝒰' X →
      ∃ ΛX : derivedCategory' T, 𝒰' ΛX ∧ Nonempty (LeftSerrePairing k X ΛX) := by
    refine thick_leftSerre_of_generators k hPropT.1 hSerreT 𝒰'
      (fun X hX ↦ isCompactObject_of_mem_thickObj k hu' hX) G' hgen.le ?_
    rintro _ ⟨b⟩
    cases b
    · -- Generator `v = sF regA`
      obtain ⟨ΛA, hΛA, ⟨pA⟩⟩ := hSerreA.1 regA hregA
      exact ⟨hv, iF.obj ΛA, h𝒰'_i ΛA hΛA,
        ⟨leftSerrePairing_sFunctor A C M₀ hPropA.1 hPropT.1 hM₀ hregA hΛA pA⟩⟩
    · -- Generator `tF u`
      obtain ⟨Λtu, V, hΛtu_comp, hV_comp, ⟨p_tu⟩, f₁, g₁, h₁, hdist₁⟩ :=
        exists_leftSerre_tFunctor_triangle A C M₀ hPropA hProp hSerreA hSerre hM₀ hFM₀ hu hΛu_comp p_u
      have hΛtu_𝒰' : 𝒰' Λtu :=
        𝒰'.ext_of_isTriangulatedClosed₂ _ hdist₁ (h𝒰'_i V hV_comp) (h𝒰'_t Λu hΛu_mem)
      exact ⟨htu, Λtu, hΛtu_𝒰', ⟨p_tu⟩⟩
  -- The witness transfers by full faithfulness and orthogonality of the rows.
  have hZ'left : ∀ X : derivedCategory' T, 𝒰' X → Subsingleton (Z' ⟶ X) := by
    intro X hX
    refine leftOrth_triangEnvelope Z' G' ?_ X (hgen.le X hX)
    rintro _ ⟨b⟩ n
    cases b
    · exact htv Z n
    · exact ((Iso.refl _).homCongr ((tF.commShiftIso n).app u)).subsingleton_congr.mp
        ((tFunctor_fullyFaithful A C M₀).homEquiv.subsingleton_congr.mp
          (hZleft _ (ObjectProperty.le_shift (thickObj k u) n u hu_mem)))
  refine ⟨T, hPropT, hSerreT, u', hu', fun i hi ↦ hvan i (.inl hi),
    fun i hi ↦ hvan i (.inr hi), hΛ', Z', isCompactObject_tFunctor A C M₀ hZcomp,
    hZ'left, fun hAll ↦ hZnotRight fun i ↦ ?_⟩
  have ht : Subsingleton ((tF.obj u)⟦i⟧ ⟶ tF.obj Z) := thickObj_rightOrth hAll _ h𝒰'_tu i
  exact (tFunctor_fullyFaithful A C M₀).homEquiv.subsingleton_congr.mpr
    ((((tF.commShiftIso i).app u).homCongr (Iso.refl _)).subsingleton_congr.mpr ht)

end AmplitudeStep

/-! ### Induction on negative Hom-amplitude and main theorem -/

section MainTheorem

variable (k : Type u) [Field k]

/-- Auxiliary theorem by induction on the negative Hom-amplitude bound `d : ℕ`. -/
theorem hasCounterexample_of_silting_witness_aux :
    ∀ (d : ℕ) {C : DifferentialGradedAlgebra.{u, u} k},
      CompactHomProper k C →
      HasCompactSerreEquiv k C →
      ∀ (u : derivedCategory' C), IsCompactObject.{u} u →
        (∀ i : ℤ, 0 < i → Subsingleton (u ⟶ u⟦i⟧)) →
        (∀ i : ℤ, i < -(d : ℤ) → Subsingleton (u ⟶ u⟦i⟧)) →
        (∀ W : derivedCategory' C, thickObj k u W →
          ∃ ΛW : derivedCategory' C, thickObj k u ΛW ∧ Nonempty (LeftSerrePairing k W ΛW)) →
        ∀ (Z : derivedCategory' C), IsCompactObject.{u} Z →
          (∀ W : derivedCategory' C, thickObj k u W → Subsingleton (Z ⟶ W)) →
          (¬ ∀ i : ℤ, Subsingleton (u⟦i⟧ ⟶ Z)) →
          HasCounterexample k
  | 0, _, hProp, _, u, hu, hpos, hlow, hΛ, Z, hZcomp, hZleft, hZnotRight => by
    have hvan : ∀ i : ℤ, i ≠ 0 → ∀ f : u ⟶ u⟦i⟧, f = 0 := by
      intro i hi f
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · exact (hlow i (by simpa using hlt)).elim f 0
      · exact (hpos i hgt).elim f 0
    exact hasCounterexample_of_tilting_with_serre_witness hProp.1 u hu hvan hΛ Z hZcomp hZleft
      hZnotRight
  | n + 1, _, hProp, hSerre, u, hu, hpos, hlow, hΛ, Z, hZcomp, hZleft, hZnotRight => by
    obtain ⟨T, hPropT, hSerreT, u', hu', hpos', hlow', hΛ', Z', hZ'comp, hZ'left, hZ'notRight⟩ :=
      exists_amplitude_reduction_step k n hProp hSerre u hu hpos hlow hΛ Z hZcomp hZleft hZnotRight
    exact hasCounterexample_of_silting_witness_aux n hPropT hSerreT u' hu' hpos' hlow' hΛ' Z'
      hZ'comp hZ'left hZ'notRight

/-- **Main Part 5 amplitude-reduction theorem:**
Given a compact Hom-proper dg `k`-algebra `C` with compact Serre equivalence, a compact silting
object `u : D(C)` whose thick subcategory `𝒰 = thickObj k u` is closed under left Serre partners,
and a compact witness `Z` with `Z ∈ ⊥𝒰` and `Z ∉ 𝒰^⊥`, there exists a finite-dimensional
`k`-algebra refuting the Gorenstein Symmetry Conjecture (`HasCounterexample k`). -/
theorem hasCounterexample_of_silting_witness
    {C : DifferentialGradedAlgebra.{u, u} k}
    (hProp : CompactHomProper k C)
    (hSerre : HasCompactSerreEquiv k C)
    (u : derivedCategory' C) (hu : IsCompactObject.{u} u)
    (hpos : ∀ i : ℤ, 0 < i → Subsingleton (u ⟶ u⟦i⟧))
    (hΛ : ∀ W : derivedCategory' C, thickObj k u W →
      ∃ ΛW : derivedCategory' C, thickObj k u ΛW ∧ Nonempty (LeftSerrePairing k W ΛW))
    (Z : derivedCategory' C) (hZcomp : IsCompactObject.{u} Z)
    (hZleft : ∀ W : derivedCategory' C, thickObj k u W → Subsingleton (Z ⟶ W))
    (hZnotRight : ¬ ∀ i : ℤ, Subsingleton (u⟦i⟧ ⟶ Z)) :
    HasCounterexample k := by
  obtain ⟨N, hN⟩ := hProp.2 u u hu hu
  have hlow : ∀ i : ℤ, i < -(N : ℤ) → Subsingleton (u ⟶ u⟦i⟧) := fun i hi ↦
    hN i (by rw [abs_of_neg (by omega)]; omega)
  exact hasCounterexample_of_silting_witness_aux k N hProp hSerre u hu hpos hlow hΛ Z hZcomp
    hZleft hZnotRight

end MainTheorem

end GorensteinSymmetry.Part5
