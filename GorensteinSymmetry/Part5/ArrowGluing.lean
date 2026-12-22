module

public import GorensteinSymmetry.Part5.ArrowSerre
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorRegularRight
public import StacksFrontier.Algebra.DifferentialGraded.Module.Triangulated

/-! # Arrow gluing: from Part 4 data to a Gorenstein symmetry counterexample

Given the smooth-proper dg algebra `B`, presilting object `P`, bimodule `X_G` with right adjoint
`F`, and omitted local object `Y ∈ ℛ \ F(ℛ)` produced by Part 4 (`Part4Output k`), this file
constructs the single upper-triangular gluing `T = triDGA B B (B ⊕ X̃)` (where `X̃` presents
`G_new ∘ S_B` for a suitable negative shift `G_new = G[m]` of `G`), exhibits a compact silting
object `u = L'(B) ⊞ s(P)[r]` with left-Serre-closed thick subcategory and asymmetric compact
witness `Z = Z'(Λ_B Y)`, and invokes `hasCounterexample_of_silting_witness` to conclude
`HasCounterexample k`.

Main declarations:
* `Part4Output`: the interface bundling the output of Part 4.
* `hasCounterexample_of_part4Output`: Part 5 main theorem yielding `HasCounterexample k`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open GorensteinSymmetry.Part5.Triangular
open scoped ZeroObject

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part5

universe u

/-! ### Section 1: `Part4Output` interface and general helpers -/

/-- The output of Part 4: a compact Hom-proper dg `k`-algebra `B` with compact Serre equivalence,
silting regular module, compact presilting object `P`, a dg `(B, B)`-bimodule `X_G` with right
adjoint `F` to `G = (-) ⊗^L_B X_G` preserving compactness and `ℛ = P^⊥`, with counit invertible
on `ℛ`, and a compact object `Y ∈ ℛ` lying outside the essential image of `F` on compact objects
of `ℛ`. -/
structure Part4Output (k : Type u) [Field k] where
  B : DifferentialGradedAlgebra.{u, u} k
  hProp : CompactHomProper k B
  hSerre : HasCompactSerreEquiv k B
  hSiltingB : ∀ i : ℤ, 0 < i →
    Subsingleton ((toDerivedCategory' B).obj (regularModule B) ⟶
      ((toDerivedCategory' B).obj (regularModule B))⟦i⟧)
  P : derivedCategory' B
  hPcomp : IsCompactObject.{u} P
  hPpresilt : ∀ i : ℤ, 0 < i → Subsingleton (P ⟶ P⟦i⟧)
  X_G : DifferentialGraded.Bimodule B B
  F : derivedCategory' B ⥤ derivedCategory' B
  adjGF : derivedTensorFunctor X_G ⊣ F
  hGcomp : ∀ U : derivedCategory' B, IsCompactObject.{u} U →
    IsCompactObject.{u} ((derivedTensorFunctor X_G).obj U)
  hFcomp : ∀ U : derivedCategory' B, IsCompactObject.{u} U →
    IsCompactObject.{u} (F.obj U)
  hK_eq_leftOrth : ∀ X : derivedCategory' B, IsCompactObject.{u} X →
    (∀ Y : derivedCategory' B, IsCompactObject.{u} Y →
      (∀ i : ℤ, Subsingleton (P⟦i⟧ ⟶ Y)) → ∀ i : ℤ, Subsingleton (X ⟶ Y⟦i⟧)) →
    thickObj k P X
  hF_preserves_R : ∀ Y : derivedCategory' B, IsCompactObject.{u} Y →
    (∀ i : ℤ, Subsingleton (P⟦i⟧ ⟶ Y)) → ∀ i : ℤ, Subsingleton (P⟦i⟧ ⟶ F.obj Y)
  hCounitIso : ∀ Y : derivedCategory' B, IsCompactObject.{u} Y →
    (∀ i : ℤ, Subsingleton (P⟦i⟧ ⟶ Y)) → IsIso (adjGF.counit.app Y)
  Y : derivedCategory' B
  hYcomp : IsCompactObject.{u} Y
  hYmem : ∀ i : ℤ, Subsingleton (P⟦i⟧ ⟶ Y)
  hYnotImg : ∀ W : derivedCategory' B, IsCompactObject.{u} W →
    (∀ i : ℤ, Subsingleton (P⟦i⟧ ⟶ W)) → IsEmpty (F.obj W ≅ Y)

section GeneralHelpers

variable {k : Type u} [Field k]

attribute [local instance] hasFiniteBiproducts_derivedCategory'

/-- A functor is fully faithful on maps into Y from compact objects precisely
when the unit at Y is invertible. Test on shifts of the regular module. -/
private lemma isIso_unit_of_serre_test {B : DifferentialGradedAlgebra.{u, u} k}
    (hProp : CompactHomFinite k B) (hSerre : HasCompactSerreEquiv k B)
    {G F : derivedCategory' B ⥤ derivedCategory' B} (adj : G ⊣ F)
    {D : derivedCategory' B ⥤ derivedCategory' B} (e : D ≅ rightSerreFunctor k B ⋙ G)
    {Q Y : derivedCategory' B} (hQ : IsCompactObject.{u} Q)
    (a : Y ≅ (rightSerreFunctor k B).obj Q)
    (h : ∀ W : derivedCategory' B, IsCompactObject.{u} W →
      Function.Bijective (D.map : (W ⟶ Q) → _)) :
    IsIso (adj.unit.app Y) := by
  let S := rightSerreFunctor k B
  have hDB := isCompactObject_dualBimodule_of_hasCompactSerreEquiv hSerre
  refine isIso_of_bijective_regularShift_hom _ fun n ↦ ?_
  let R := ((toDerivedCategory' B).obj (regularModule B))⟦n⟧
  have hR : IsCompactObject.{u} R := isCompactObject_shift (isCompactObject_q_regularModule B) n
  obtain ⟨W, hW, ⟨p⟩⟩ := hSerre.1 R hR
  let b : R ≅ S.obj W := iso_rightSerreFunctor_of_leftSerrePairing hProp hR hW p
  have hS := rightSerreFunctor_map_bijective_of_isCompactObject k B hProp hDB hW hQ
  let c := (G.mapIso b ≪≫ (e.app W).symm).symm.homCongr (e.app Q ≪≫ G.mapIso a.symm)
  apply (Function.Bijective.of_comp_iff _ ((b.symm.homCongr a.symm).bijective.comp hS)).mp
  convert! (adj.homEquiv R (G.obj Y)).bijective.comp (c.bijective.comp (h W hW)) using 1
  funext w
  have hnat : (e.app W).inv ≫ D.map w = G.map (S.map w) ≫ (e.app Q).inv :=
    (e.inv.naturality w).symm
  change (b.hom ≫ S.map w ≫ a.inv) ≫ adj.unit.app Y =
    (adj.homEquiv R (G.obj Y)) ((G.map b.hom ≫ (e.app W).inv) ≫
      D.map w ≫ (e.app Q).hom ≫ G.map a.inv)
  rw [Category.assoc (G.map b.hom), ← Category.assoc (e.app W).inv, hnat,
    Category.assoc (G.map (S.map w)), Iso.inv_hom_id_assoc, ← G.map_comp, ← G.map_comp,
    Adjunction.homEquiv_apply]
  exact adj.unit.naturality _

end GeneralHelpers

/-! ### Section 2: Main theorem `hasCounterexample_of_part4Output` -/

section MainTheorem

variable {k : Type u} [Field k]

attribute [local instance] hasFiniteBiproducts_derivedCategory'

/-- Naturality of `derivedTensorFunctor_biprodBimoduleIso` in the object variable `U`. -/
lemma derivedTensorFunctor_biprodBimoduleIso_naturality
    {A B : DifferentialGradedAlgebra.{u, u} k}
    (N₁ N₂ : DifferentialGraded.Bimodule A B)
    {U₁ U₂ : derivedCategory' A} (u : U₁ ⟶ U₂) :
    (derivedTensorFunctor (biprodBimodule N₁ N₂)).map u ≫
        (derivedTensorFunctor_biprodBimoduleIso N₁ N₂ U₂).hom =
      (derivedTensorFunctor_biprodBimoduleIso N₁ N₂ U₁).hom ≫
        biprod.map ((derivedTensorFunctor N₁).map u) ((derivedTensorFunctor N₂).map u) := by
  apply biprod.hom_ext
  · change ((derivedTensorFunctor (biprodBimodule N₁ N₂)).map u ≫
        biprod.lift ((derivedTensorNatTrans (biprodBimoduleFst N₁ N₂)).app U₂)
          ((derivedTensorNatTrans (biprodBimoduleSnd N₁ N₂)).app U₂)) ≫ biprod.fst =
      (biprod.lift ((derivedTensorNatTrans (biprodBimoduleFst N₁ N₂)).app U₁)
          ((derivedTensorNatTrans (biprodBimoduleSnd N₁ N₂)).app U₁) ≫
        biprod.map ((derivedTensorFunctor N₁).map u) ((derivedTensorFunctor N₂).map u)) ≫ biprod.fst
    simp only [Category.assoc, biprod.lift_fst, biprod.map_fst, biprod.lift_fst_assoc]
    exact (derivedTensorNatTrans (biprodBimoduleFst N₁ N₂)).naturality u
  · change ((derivedTensorFunctor (biprodBimodule N₁ N₂)).map u ≫
        biprod.lift ((derivedTensorNatTrans (biprodBimoduleFst N₁ N₂)).app U₂)
          ((derivedTensorNatTrans (biprodBimoduleSnd N₁ N₂)).app U₂)) ≫ biprod.snd =
      (biprod.lift ((derivedTensorNatTrans (biprodBimoduleFst N₁ N₂)).app U₁)
          ((derivedTensorNatTrans (biprodBimoduleSnd N₁ N₂)).app U₁) ≫
        biprod.map ((derivedTensorFunctor N₁).map u) ((derivedTensorFunctor N₂).map u)) ≫ biprod.snd
    simp only [Category.assoc, biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc]
    exact (derivedTensorNatTrans (biprodBimoduleSnd N₁ N₂)).naturality u

/-- Compactness of `RHom_B(B ⊕ X̃, S_B(B))` when `X̃` presents `S_B ⋙ G_new` and `G_new ⊣ F_new`
with `F_new` preserving compactness. -/
lemma isCompactObject_RHom_arrowBimod
    {B : DifferentialGradedAlgebra.{u, u} k}
    (hProp : CompactHomProper k B) (hSerre : HasCompactSerreEquiv k B)
    (G_new F_new : derivedCategory' B ⥤ derivedCategory' B)
    (adjGF_new : G_new ⊣ F_new)
    (hFnew_comp : ∀ U : derivedCategory' B, IsCompactObject.{u} U →
      IsCompactObject.{u} (F_new.obj U))
    (Xtilde : DifferentialGraded.Bimodule B B)
    (eXtilde : derivedTensorFunctor Xtilde ≅ rightSerreFunctor k B ⋙ G_new) :
    IsCompactObject.{u}
      ((derivedHomData B B (arrowBimod B Xtilde).rightModule
        (arrowBimod B Xtilde).leftAction).functor.obj
        ((rightSerreFunctor k B).obj ((toDerivedCategory' B).obj (regularModule B)))) := by
  let S_B := rightSerreFunctor k B
  let regB := (toDerivedCategory' B).obj (regularModule B)
  have hregB : IsCompactObject.{u} regB := isCompactObject_q_regularModule B
  have hDB : IsCompactObject.{u} ((toDerivedCategory' B).obj (dualBimodule k B).rightModule) :=
    isCompactObject_dualBimodule_of_hasCompactSerreEquiv hSerre
  let SB_reg := S_B.obj regB
  have hSB_reg : IsCompactObject.{u} SB_reg := isCompactObject_rightSerreFunctor_obj k B hDB hregB
  let FSB := F_new.obj SB_reg
  have hFSB : IsCompactObject.{u} FSB := hFnew_comp SB_reg hSB_reg
  obtain ⟨U_M, hUM, ⟨pUM⟩⟩ := hSerre.1 FSB hFSB
  let eUM : FSB ≅ S_B.obj U_M :=
    iso_rightSerreFunctor_of_leftSerrePairing hProp.1 hFSB hUM pUM
  let M := arrowBimod B Xtilde
  let RHomM := (derivedHomData B B M.rightModule M.leftAction).functor
  let adjM : derivedTensorFunctor M ⊣ RHomM := derivedTensorFunctor_adj_derivedHomFunctor M
  let eM (W : derivedCategory' B) : (derivedTensorFunctor M).obj W ≅ W ⊞ G_new.obj (S_B.obj W) :=
    derivedTensorFunctor_biprodBimoduleIso (regRightB B) Xtilde W ≪≫
      biprod.mapIso ((derivedTensorRegularRightIdIso B).app W) (eXtilde.app W)
  have heM_nat : ∀ {W₁ W₂ : derivedCategory' B} (u : W₁ ⟶ W₂),
      (derivedTensorFunctor M).map u ≫ (eM W₂).hom =
        (eM W₁).hom ≫ biprod.map u (G_new.map (S_B.map u)) := by
    intro W₁ W₂ u
    dsimp only [eM, Iso.trans_hom, biprod.mapIso_hom]
    rw [← Category.assoc, derivedTensorFunctor_biprodBimoduleIso_naturality, Category.assoc,
      Category.assoc]
    apply congrArg ((derivedTensorFunctor_biprodBimoduleIso (regRightB B) Xtilde W₁).hom ≫ ·)
    apply biprod.hom_ext
    · simp only [Category.assoc, biprod.mapIso_hom, biprod.map_fst, biprod.map_fst_assoc]
      congr 1
      exact (derivedTensorRegularRightIdIso B).hom.naturality u
    · simp only [Category.assoc, biprod.mapIso_hom, biprod.map_snd, biprod.map_snd_assoc]
      congr 1
      exact eXtilde.hom.naturality u
  have hSB_bij (W : derivedCategory' B) (hW : IsCompactObject.{u} W) :=
    rightSerreFunctor_map_bijective_of_isCompactObject k B hProp.1 hDB hW hUM
  let eHom (W : derivedCategory' B) (hW : IsCompactObject.{u} W) :
      (W ⟶ RHomM.obj SB_reg) ≃ (W ⟶ SB_reg ⊞ U_M) :=
    ((adjM.homEquiv W SB_reg).symm.trans <|
      (homIsoLeftEquiv (k := k) (eM W)).toEquiv.trans <|
        ({ toFun := fun g ↦ (biprod.inl ≫ g, biprod.inr ≫ g)
           invFun := fun p ↦ biprod.desc p.1 p.2
           left_inv := fun g ↦ by apply biprod.hom_ext' <;> simp
           right_inv := fun p ↦ by ext <;> simp } :
          (W ⊞ G_new.obj (S_B.obj W) ⟶ SB_reg) ≃
            (W ⟶ SB_reg) × (G_new.obj (S_B.obj W) ⟶ SB_reg)).trans <|
          (Equiv.prodCongr (Equiv.refl (W ⟶ SB_reg)) <|
            (adjGF_new.homEquiv (S_B.obj W) SB_reg).trans <|
              (homIsoRightEquiv (k := k) eUM).toEquiv.trans
                (Equiv.ofBijective _ (hSB_bij W hW)).symm).trans
            { toFun := fun p ↦ biprod.lift p.1 p.2
              invFun := fun g ↦ (g ≫ biprod.fst, g ≫ biprod.snd)
              left_inv := fun p ↦ by ext <;> simp
              right_inv := fun g ↦ by apply biprod.hom_ext <;> simp })
  have heHom_nat : ∀ {W₁ W₂ : derivedCategory' B} (h₁ : IsCompactObject.{u} W₁)
      (h₂ : IsCompactObject.{u} W₂) (u : W₁ ⟶ W₂) (f : W₂ ⟶ RHomM.obj SB_reg),
      eHom W₁ h₁ (u ≫ f) = u ≫ eHom W₂ h₂ f := by
    intro W₁ W₂ h₁ h₂ u f
    have hcomp_symm : (adjM.homEquiv W₁ SB_reg).symm (u ≫ f) =
        (derivedTensorFunctor M).map u ≫ (adjM.homEquiv W₂ SB_reg).symm f := by
      rw [Adjunction.homEquiv_symm_apply, Functor.map_comp, Category.assoc]; rfl
    have heM_inv_nat : (eM W₁).inv ≫ (derivedTensorFunctor M).map u =
        biprod.map u (G_new.map (S_B.map u)) ≫ (eM W₂).inv := by
      have h := congrArg (fun g ↦ (eM W₁).inv ≫ g ≫ (eM W₂).inv) (heM_nat u)
      simpa [Category.assoc] using h
    apply biprod.hom_ext
    · simp only [eHom, Equiv.trans_apply, Equiv.coe_fn_mk, Category.assoc, biprod.lift_fst]
      change biprod.inl ≫ ((eM W₁).inv ≫ (adjM.homEquiv W₁ SB_reg).symm (u ≫ f)) =
        u ≫ biprod.inl ≫ ((eM W₂).inv ≫ (adjM.homEquiv W₂ SB_reg).symm f)
      rw [hcomp_symm, ← Category.assoc (eM W₁).inv, heM_inv_nat, Category.assoc,
        ← Category.assoc biprod.inl, biprod.inl_map, Category.assoc]
    · simp only [eHom, Equiv.trans_apply, Equiv.coe_fn_mk, Category.assoc, biprod.lift_snd]
      change (Equiv.ofBijective S_B.map (hSB_bij W₁ h₁)).symm
          ((adjGF_new.homEquiv (S_B.obj W₁) SB_reg)
            (biprod.inr ≫ (eM W₁).inv ≫ (adjM.homEquiv W₁ SB_reg).symm (u ≫ f)) ≫ eUM.hom) =
        u ≫ (Equiv.ofBijective S_B.map (hSB_bij W₂ h₂)).symm
          ((adjGF_new.homEquiv (S_B.obj W₂) SB_reg)
            (biprod.inr ≫ (eM W₂).inv ≫ (adjM.homEquiv W₂ SB_reg).symm f) ≫ eUM.hom)
      apply (hSB_bij W₁ h₁).1
      change S_B.map ((Equiv.ofBijective S_B.map (hSB_bij W₁ h₁)).symm _) =
        S_B.map (u ≫ (Equiv.ofBijective S_B.map (hSB_bij W₂ h₂)).symm _)
      rw [Functor.map_comp]
      change (Equiv.ofBijective S_B.map (hSB_bij W₁ h₁))
          ((Equiv.ofBijective S_B.map (hSB_bij W₁ h₁)).symm _) =
        S_B.map u ≫ (Equiv.ofBijective S_B.map (hSB_bij W₂ h₂))
          ((Equiv.ofBijective S_B.map (hSB_bij W₂ h₂)).symm _)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [hcomp_symm, ← Category.assoc (eM W₁).inv, heM_inv_nat, Category.assoc,
        ← Category.assoc biprod.inr, biprod.inr_map, Category.assoc]
      rw [Adjunction.homEquiv_naturality_left, Category.assoc]
  let eObj : SB_reg ⊞ U_M ≅ RHomM.obj SB_reg :=
    iso_of_compact_hom_equiv (Triangular.isCompactObject_biprod hSB_reg hUM) eHom heHom_nat
  let KB : ObjectProperty (derivedCategory' B) := IsCompactObject.{u}
  have ⟨hcliso, _, _, _⟩ :=
    isClosedUnderIsomorphisms_isTriangulated_isSaturated_and_isIdempotentComplete_isCompactObject.{u}
      (D := derivedCategory' B)
  have : KB.IsClosedUnderIsomorphisms := hcliso
  exact KB.prop_of_iso eObj (Triangular.isCompactObject_biprod hSB_reg hUM)

/-- **Main Part 5 theorem (Arrow Gluing + Amplitude Reduction + Tilting Refutation):**
Every `Part4Output k` yields a finite-dimensional `k`-algebra refuting the Gorenstein Symmetry
Conjecture (`HasCounterexample k`). -/
theorem hasCounterexample_of_part4Output (P4 : Part4Output k) : HasCounterexample k := by
  let B := P4.B
  let regB := (toDerivedCategory' B).obj (regularModule B)
  have hregB : IsCompactObject.{u} regB := isCompactObject_q_regularModule B
  let G := derivedTensorFunctor P4.X_G
  let S_B := rightSerreFunctor k B
  have hDB : IsCompactObject.{u} ((toDerivedCategory' B).obj (dualBimodule k B).rightModule) :=
    isCompactObject_dualBimodule_of_hasCompactSerreEquiv P4.hSerre
  have hSBcomp : ∀ U : derivedCategory' B, IsCompactObject.{u} U →
      IsCompactObject.{u} (S_B.obj U) := fun _ hU ↦
    isCompactObject_rightSerreFunctor_obj k B hDB hU
  -- Step 1: Choose shift parameters `r` and `m` via `CompactHomProper`.
  obtain ⟨N₁, hN₁⟩ := P4.hProp.2 regB P4.P hregB P4.hPcomp
  let r : ℤ := (N₁ : ℤ)
  obtain ⟨N₂, hN₂⟩ := P4.hProp.2 (G.obj (S_B.obj regB)) regB
    (P4.hGcomp _ (hSBcomp _ hregB)) hregB
  obtain ⟨N₃, hN₃⟩ := P4.hProp.2 (G.obj (S_B.obj P4.P)) regB
    (P4.hGcomp _ (hSBcomp _ P4.hPcomp)) hregB
  let m : ℤ := -((max N₂ N₃ : ℕ) : ℤ) - r - 1
  -- Step 2: Shifted adjoint pair `G_new ⊣ F_new` and its properties on `K` and `ℛ`.
  let G_new : derivedCategory' B ⥤ derivedCategory' B :=
    G ⋙ CategoryTheory.shiftFunctor (derivedCategory' B) m
  let F_new : derivedCategory' B ⥤ derivedCategory' B :=
    CategoryTheory.shiftFunctor (derivedCategory' B) (-m) ⋙ P4.F
  let adjGF_new : G_new ⊣ F_new :=
    P4.adjGF.comp (shiftEquiv (derivedCategory' B) m).toAdjunction
  have hGnew_comp : ∀ U : derivedCategory' B, IsCompactObject.{u} U →
      IsCompactObject.{u} (G_new.obj U) := fun U hU ↦
    isCompactObject_shift (P4.hGcomp U hU) m
  have hFnew_comp : ∀ U : derivedCategory' B, IsCompactObject.{u} U →
      IsCompactObject.{u} (F_new.obj U) := fun U hU ↦
    P4.hFcomp (U⟦-m⟧) (isCompactObject_shift hU (-m))
  have hFnew_preserves_R : ∀ W : derivedCategory' B, IsCompactObject.{u} W →
      (∀ i : ℤ, Subsingleton (P4.P⟦i⟧ ⟶ W)) →
      ∀ i : ℤ, Subsingleton (P4.P⟦i⟧ ⟶ F_new.obj W) := fun W hW hWR ↦
    P4.hF_preserves_R (W⟦-m⟧) (isCompactObject_shift hW (-m)) (rightOrth_shift (-m) hWR)
  have hCounitIso_new : ∀ W : derivedCategory' B, IsCompactObject.{u} W →
      (∀ i : ℤ, Subsingleton (P4.P⟦i⟧ ⟶ W)) → IsIso (adjGF_new.counit.app W) := fun W hW hWR ↦ by
    have : IsIso (P4.adjGF.counit.app (W⟦-m⟧)) :=
      P4.hCounitIso (W⟦-m⟧) (isCompactObject_shift hW (-m)) (rightOrth_shift (-m) hWR)
    have h_eq : adjGF_new.counit.app W =
        (P4.adjGF.counit.app (W⟦-m⟧))⟦m⟧' ≫ (shiftEquiv (derivedCategory' B) m).counit.app W := by
      simp only [adjGF_new, Adjunction.comp_counit, NatTrans.comp_app, Functor.whiskerRight_app,
        Functor.whiskerLeft_app, Functor.associator_inv_app, Functor.associator_hom_app,
        Functor.rightUnitor_hom_app, CategoryTheory.Functor.map_id]
      erw [Category.id_comp, Category.id_comp]
      change P4.adjGF.counit.app (W⟦-m⟧)⟦m⟧' ≫
          (𝟙 (W⟦-m⟧))⟦m⟧' ≫ (shiftEquiv (derivedCategory' B) m).counit.app W = _
      rw [show (𝟙 (W⟦-m⟧))⟦m⟧' = 𝟙 ((W⟦-m⟧)⟦m⟧) from
        (CategoryTheory.shiftFunctor (derivedCategory' B) m).map_id (W⟦-m⟧)]
      erw [Category.id_comp]
    rw [h_eq]
    infer_instance
  have hGnew_preserves_K : ∀ X : derivedCategory' B, IsCompactObject.{u} X →
      thickObj k P4.P X → thickObj k P4.P (G_new.obj X) := fun X hX hXK ↦ by
    refine P4.hK_eq_leftOrth (G_new.obj X) (hGnew_comp X hX) fun Y' hY' hY'R j ↦ ?_
    have hFY'R : ∀ i : ℤ, Subsingleton (P4.P⟦i⟧ ⟶ F_new.obj (Y'⟦j⟧)) :=
      hFnew_preserves_R (Y'⟦j⟧) (isCompactObject_shift hY' j) (rightOrth_shift j hY'R)
    have : Subsingleton (X⟦(0 : ℤ)⟧ ⟶ F_new.obj (Y'⟦j⟧)) :=
      thickObj_rightOrth hFY'R X hXK 0
    have : Subsingleton (X ⟶ F_new.obj (Y'⟦j⟧)) :=
      (homIsoLeftEquiv (k := k) ((shiftFunctorZero (derivedCategory' B) ℤ).app X).symm).injective.subsingleton
    exact (adjGF_new.homEquiv X (Y'⟦j⟧)).injective.subsingleton
  -- Step 3: Build `X̃`, `M = B ⊕ X̃`, `T = triDGA B B M`, and transfer properness + Serre equiv.
  let X_G_shifted := shiftBimodule P4.X_G m
  let Xtilde := compTensor (propertyPResolution (dualBimodule k B)) X_G_shifted
  let M := arrowBimod B Xtilde
  let T := arrowDGA B Xtilde
  let eXtilde : derivedTensorFunctor Xtilde ≅ S_B ⋙ G_new :=
    (derivedTensorFunctorCompIso_over_field (dualBimodule k B) X_G_shifted).symm ≪≫
      Functor.isoWhiskerLeft S_B (derivedTensorFunctor_shiftBimoduleIso P4.X_G m)
  let KB : ObjectProperty (derivedCategory' B) := IsCompactObject.{u}
  have ⟨hclisoB, htriKB, _, _⟩ :=
    isClosedUnderIsomorphisms_isTriangulated_isSaturated_and_isIdempotentComplete_isCompactObject.{u}
      (D := derivedCategory' B)
  have : KB.IsClosedUnderIsomorphisms := hclisoB
  have : KB.IsTriangulated := htriKB
  have : KB.IsStableUnderRetracts :=
    ⟨fun {A' B'} e hB' ↦ isCompactObject_of_retract hB' e.i e.r e.retract⟩
  have hM : IsCompactObject.{u} ((toDerivedCategory' B).obj M.rightModule) := by
    let eMreg : (toDerivedCategory' B).obj M.rightModule ≅ regB ⊞ G_new.obj (S_B.obj regB) :=
      (derivedTensorRegularIso M).symm ≪≫
        derivedTensorFunctor_biprodBimoduleIso (regRightB B) Xtilde regB ≪≫
        biprod.mapIso ((derivedTensorRegularRightIdIso B).app regB) (eXtilde.app regB)
    exact KB.prop_of_iso eMreg.symm
      (Triangular.isCompactObject_biprod hregB (hGnew_comp _ (hSBcomp _ hregB)))
  have hPropT : CompactHomProper k T := compactHomProper_triDGA B B M P4.hProp P4.hProp hM
  have hFM : IsCompactObject.{u}
      ((derivedHomData B B M.rightModule M.leftAction).functor.obj (S_B.obj regB)) :=
    isCompactObject_RHom_arrowBimod P4.hProp P4.hSerre G_new F_new adjGF_new hFnew_comp
      Xtilde eXtilde
  have hSerreT : HasCompactSerreEquiv k T :=
    hasCompactSerreEquiv_triDGA B B M P4.hProp P4.hProp P4.hSerre P4.hSerre hM hFM
  -- Step 4: Define `u = L'(regB) ⊞ s(P)⟦r⟧`, check compactness and silting vanishing `hpos`.
  let L' := LFunctor B Xtilde
  let Z' := ZFunctor B Xtilde
  let iF := iFunctor B B M
  let tF := tFunctor B B M
  let sF := sFunctor B B M
  let r1 := r1Functor B B M
  let r2 := r2Functor B B M
  let e_r2Z : Z' ⋙ r2 ≅ S_B ⋙ G_new := r2CompZIso B Xtilde ≪≫ eXtilde
  let KT : ObjectProperty (derivedCategory' T) := IsCompactObject.{u}
  have ⟨hclisoT, htriKT, _, _⟩ :=
    isClosedUnderIsomorphisms_isTriangulated_isSaturated_and_isIdempotentComplete_isCompactObject.{u}
      (D := derivedCategory' T)
  have : KT.IsClosedUnderIsomorphisms := hclisoT
  have : KT.IsTriangulated := htriKT
  have : KT.IsStableUnderRetracts :=
    ⟨fun {A' B'} e hB' ↦ isCompactObject_of_retract hB' e.i e.r e.retract⟩
  have hL'_comp : ∀ X : derivedCategory' B, IsCompactObject.{u} X →
      IsCompactObject.{u} (L'.obj X) := fun X hX ↦ by
    obtain ⟨δ, htri⟩ := exists_triangle1 B Xtilde X
    have hr2Z : IsCompactObject.{u} (r2.obj (Z'.obj X)) :=
      KB.prop_of_iso (e_r2Z.app X).symm (hGnew_comp _ (hSBcomp _ hX))
    exact KT.ext_of_isTriangulatedClosed₃ _
      htri (isCompactObject_tFunctor B B M hr2Z) (isCompactObject_iFunctor B B M hX)
  have hZ'_comp : ∀ X : derivedCategory' B, IsCompactObject.{u} X →
      IsCompactObject.{u} (Z'.obj X) := fun X hX ↦ by
    obtain ⟨δ, htri⟩ := exists_triangle3 B Xtilde X
    exact KT.ext_of_isTriangulatedClosed₃ _
      htri (isCompactObject_tFunctor B B M hX) (isCompactObject_iFunctor B B M hX)
  let u : derivedCategory' T := L'.obj regB ⊞ (sF.obj P4.P)⟦r⟧
  have hu : IsCompactObject.{u} u :=
    Triangular.isCompactObject_biprod (hL'_comp regB hregB)
      (isCompactObject_shift (isCompactObject_sFunctor B B M hM P4.hPcomp) r)
  have hpos : ∀ i : ℤ, 0 < i → Subsingleton (u ⟶ u⟦i⟧) := fun i hi ↦ by
    obtain ⟨δreg, htri1reg⟩ := exists_triangle1 B Xtilde regB
    -- Block (1, 1): `Hom_T(L'(regB), L'(regB)⟦i⟧) = 0`.
    have h11 : Subsingleton (L'.obj regB ⟶ (L'.obj regB)⟦i⟧) := by
      refine subsingleton_of_forall_eq 0 fun f ↦ ?_
      have hφf : (phi1 B Xtilde).app regB ≫ f = 0 := by
        let e1 : (iF.obj regB ⟶ (L'.obj regB)⟦i⟧) ≃ (regB ⟶ regB⟦i⟧) :=
          ((iAdjR1 B B M).homEquiv regB ((L'.obj regB)⟦i⟧)).trans <|
            (homIsoRightEquiv (k := k)
              ((r1.commShiftIso i).app (L'.obj regB) ≪≫
                (CategoryTheory.shiftFunctor (derivedCategory' B) i).mapIso
                  ((r1CompLIso B Xtilde).app regB))).toEquiv
        have : Subsingleton (regB ⟶ regB⟦i⟧) := P4.hSiltingB i hi
        exact e1.injective.subsingleton.elim _ 0
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ htri1reg f hφf
      have hg0 : g = 0 := by
        let eAdd : (G.obj (S_B.obj regB)⟦m⟧)⟦(1 : ℤ)⟧ ≅ (G.obj (S_B.obj regB))⟦m + 1⟧ :=
          (shiftFunctorAdd' (derivedCategory' B) m 1 (m + 1) rfl).symm.app (G.obj (S_B.obj regB))
        let eT1 : (tF.obj (r2.obj (Z'.obj regB)))⟦(1 : ℤ)⟧ ≅
            tF.obj ((G.obj (S_B.obj regB))⟦m + 1⟧) :=
          ((tF.commShiftIso (1 : ℤ)).app _).symm ≪≫
            tF.mapIso ((CategoryTheory.shiftFunctor (derivedCategory' B) (1 : ℤ)).mapIso
              (e_r2Z.app regB) ≪≫ eAdd)
        let eL1 : r2.obj ((L'.obj regB)⟦i⟧) ≅ regB⟦i⟧ :=
          (r2.commShiftIso i).app (L'.obj regB) ≪≫
            (CategoryTheory.shiftFunctor (derivedCategory' B) i).mapIso
              ((r2CompLIso B Xtilde).app regB)
        let eTot : ((tF.obj (r2.obj (Z'.obj regB)))⟦(1 : ℤ)⟧ ⟶ (L'.obj regB)⟦i⟧) ≃
            (G.obj (S_B.obj regB) ⟶ regB⟦i - (m + 1)⟧) :=
          (homIsoLeftEquiv (k := k) eT1).toEquiv.trans <|
            ((tAdjR2 B B M).homEquiv _ _).trans <|
              (homIsoRightEquiv (k := k) eL1).toEquiv.trans
                (homShiftSubLinearEquiv (k := k) (G.obj (S_B.obj regB)) regB (m + 1) i).toEquiv
        have habs : (N₂ : ℤ) < |i - (m + 1)| := by
          have hpos' : (N₂ : ℤ) < i - (m + 1) := by
            dsimp only [m, r]; omega
          rw [abs_of_pos (by omega)]
          exact hpos'
        have : Subsingleton (G.obj (S_B.obj regB) ⟶ regB⟦i - (m + 1)⟧) := hN₂ (i - (m + 1)) habs
        exact eTot.injective.subsingleton.elim g 0
      rw [hg, hg0, comp_zero]
    -- Block (1, 2): `Hom_T(L'(regB), (s(P)⟦r⟧)⟦i⟧) = 0`.
    have h12 : Subsingleton (L'.obj regB ⟶ ((sF.obj P4.P)⟦r⟧)⟦i⟧) := by
      refine subsingleton_of_forall_eq 0 fun f ↦ ?_
      let eS : ((sF.obj P4.P)⟦r⟧)⟦i⟧ ≅ sF.obj (P4.P⟦r + i⟧) :=
        (shiftFunctorAdd' (derivedCategory' T) r i (r + i) rfl).symm.app (sF.obj P4.P) ≪≫
          ((sF.commShiftIso (r + i)).app P4.P).symm
      have hφf : (phi1 B Xtilde).app regB ≫ f = 0 := by
        let e1 : (iF.obj regB ⟶ ((sF.obj P4.P)⟦r⟧)⟦i⟧) ≃ (regB ⟶ P4.P⟦r + i⟧) :=
          (homIsoRightEquiv (k := k) eS).toEquiv.trans <|
            ((iAdjR1 B B M).homEquiv regB _).trans
              (homIsoRightEquiv (k := k) ((r1sDerivedCounitIso B B M).app (P4.P⟦r + i⟧))).toEquiv
        have habs : (N₁ : ℤ) < |r + i| := by
          rw [abs_of_pos (by dsimp only [r]; omega)]
          dsimp only [r]; omega
        have : Subsingleton (regB ⟶ P4.P⟦r + i⟧) := hN₁ (r + i) habs
        exact e1.injective.subsingleton.elim _ 0
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ htri1reg f hφf
      have hg0 : g = 0 := by
        let eT1 : (tF.obj (r2.obj (Z'.obj regB)))⟦(1 : ℤ)⟧ ≅
            tF.obj ((r2.obj (Z'.obj regB))⟦(1 : ℤ)⟧) :=
          ((tF.commShiftIso (1 : ℤ)).app _).symm
        let eTot : ((tF.obj (r2.obj (Z'.obj regB)))⟦(1 : ℤ)⟧ ⟶ ((sF.obj P4.P)⟦r⟧)⟦i⟧) ≃
            (tF.obj ((r2.obj (Z'.obj regB))⟦(1 : ℤ)⟧) ⟶ sF.obj (P4.P⟦r + i⟧)) :=
          (homIsoLeftEquiv (k := k) eT1).toEquiv.trans (homIsoRightEquiv (k := k) eS).toEquiv
        have : Subsingleton (tF.obj ((r2.obj (Z'.obj regB))⟦(1 : ℤ)⟧) ⟶ sF.obj (P4.P⟦r + i⟧)) :=
          subsingleton_t_s B B M _ _
        exact eTot.injective.subsingleton.elim g 0
      rw [hg, hg0, comp_zero]
    -- Block (2, 1): `Hom_T(s(P)⟦r⟧, L'(regB)⟦i⟧) = 0`.
    have h21 : Subsingleton ((sF.obj P4.P)⟦r⟧ ⟶ (L'.obj regB)⟦i⟧) := by
      let eDom : (sF.obj P4.P)⟦r⟧ ≅ sF.obj (P4.P⟦r⟧) := ((sF.commShiftIso r).app P4.P).symm
      let eCod : (L'.obj regB)⟦i⟧ ≅ L'.obj (regB⟦i⟧) := ((L'.commShiftIso i).app regB).symm
      have hvan : Subsingleton (((derivedTensorFunctor Xtilde).obj (P4.P⟦r⟧))⟦(1 : ℤ)⟧ ⟶ regB⟦i⟧) := by
        let eX : ((derivedTensorFunctor Xtilde).obj (P4.P⟦r⟧))⟦(1 : ℤ)⟧ ≅
            (G.obj (S_B.obj P4.P))⟦r + m + 1⟧ :=
          (CategoryTheory.shiftFunctor (derivedCategory' B) (1 : ℤ)).mapIso
            (eXtilde.app (P4.P⟦r⟧) ≪≫
              (CategoryTheory.shiftFunctor (derivedCategory' B) m).mapIso
                (G.mapIso ((S_B.commShiftIso r).app P4.P) ≪≫
                  (G.commShiftIso r).app (S_B.obj P4.P)) ≪≫
              (shiftFunctorAdd' (derivedCategory' B) r m (r + m) rfl).symm.app (G.obj (S_B.obj P4.P))) ≪≫
            (shiftFunctorAdd' (derivedCategory' B) (r + m) 1 (r + m + 1) rfl).symm.app
              (G.obj (S_B.obj P4.P))
        let eTot : (((derivedTensorFunctor Xtilde).obj (P4.P⟦r⟧))⟦(1 : ℤ)⟧ ⟶ regB⟦i⟧) ≃
            (G.obj (S_B.obj P4.P) ⟶ regB⟦i - (r + m + 1)⟧) :=
          (homIsoLeftEquiv (k := k) eX).toEquiv.trans
            (homShiftSubLinearEquiv (k := k) (G.obj (S_B.obj P4.P)) regB (r + m + 1) i).toEquiv
        have habs : (N₃ : ℤ) < |i - (r + m + 1)| := by
          have hpos' : (N₃ : ℤ) < i - (r + m + 1) := by
            dsimp only [m, r]; omega
          rw [abs_of_pos (by omega)]
          exact hpos'
        have : Subsingleton (G.obj (S_B.obj P4.P) ⟶ regB⟦i - (r + m + 1)⟧) :=
          hN₃ (i - (r + m + 1)) habs
        exact eTot.injective.subsingleton
      have : Subsingleton (sF.obj (P4.P⟦r⟧) ⟶ L'.obj (regB⟦i⟧)) :=
        subsingleton_sFunctor_LFunctor_of_subsingleton B Xtilde (P4.P⟦r⟧) (regB⟦i⟧) hvan
      exact ((homIsoLeftEquiv (k := k) eDom).toEquiv.trans
        (homIsoRightEquiv (k := k) eCod).toEquiv).injective.subsingleton
    -- Block (2, 2): `Hom_T(s(P)⟦r⟧, (s(P)⟦r⟧)⟦i⟧) = 0`.
    have h22 : Subsingleton ((sF.obj P4.P)⟦r⟧ ⟶ ((sF.obj P4.P)⟦r⟧)⟦i⟧) := by
      let eAdd : ((sF.obj P4.P)⟦r⟧)⟦i⟧ ≅ (sF.obj P4.P)⟦r + i⟧ :=
        (shiftFunctorAdd' (derivedCategory' T) r i (r + i) rfl).symm.app (sF.obj P4.P)
      let eSub : ((sF.obj P4.P)⟦r⟧ ⟶ ((sF.obj P4.P)⟦r⟧)⟦i⟧) ≃
          (sF.obj P4.P ⟶ sF.obj (P4.P⟦i⟧)) :=
        (homIsoRightEquiv (k := k) eAdd).toEquiv.trans <|
          (homShiftSubLinearEquiv (k := k) (sF.obj P4.P) (sF.obj P4.P) r (r + i)).toEquiv.trans <|
            (homIsoRightEquiv (k := k)
              (eqToIso (show (sF.obj P4.P)⟦r + i - r⟧ = (sF.obj P4.P)⟦i⟧ by rw [show r + i - r = i by omega]) ≪≫
                ((sF.commShiftIso i).app P4.P).symm)).toEquiv
      have : Subsingleton (P4.P ⟶ P4.P⟦i⟧) := P4.hPpresilt i hi
      exact (eSub.trans (sFunctor_fullyFaithful B B M).homEquiv.symm).injective.subsingleton
    exact subsingleton_biprod_shift h11 h12 h21 h22
  -- Step 5: Closure of `𝒰 = thickObj k u` under left Serre partners (`hΛ`).
  let 𝒰 : ObjectProperty (derivedCategory' T) := thickObj k u
  have hu_mem : 𝒰 u := ObjectProperty.le_triangEnvelope _ u ⟨()⟩
  have hLreg_mem : 𝒰 (L'.obj regB) :=
    𝒰.prop_of_retract ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩ hu_mem
  have hsP_mem : 𝒰 (sF.obj P4.P) := by
    have hsPr : 𝒰 ((sF.obj P4.P)⟦r⟧) :=
      𝒰.prop_of_retract ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩ hu_mem
    have hsP0 : 𝒰 (((sF.obj P4.P)⟦r⟧)⟦-r⟧) := ObjectProperty.le_shift 𝒰 (-r) _ hsPr
    exact 𝒰.prop_of_iso ((shiftEquiv (derivedCategory' T) r).unitIso.app (sF.obj P4.P)).symm hsP0
  have hL'_in_𝒰 : ∀ X : derivedCategory' B, IsCompactObject.{u} X → 𝒰 (L'.obj X) := by
    exact mem_of_map_regular L' 𝒰 hLreg_mem
  have hs_in_𝒰 : ∀ X : derivedCategory' B, thickObj k P4.P X → 𝒰 (sF.obj X) := by
    exact mem_of_map_generator sF 𝒰 hsP_mem
  have hP_comp_of_thick : ∀ X : derivedCategory' B, thickObj k P4.P X →
      IsCompactObject.{u} X := by
    exact fun _ hX ↦ isCompactObject_of_mem_thickObj k P4.hPcomp hX
  have ht_in_𝒰 : ∀ X : derivedCategory' B, thickObj k P4.P X → 𝒰 (tF.obj X) := by
    intro X hX
    obtain ⟨δ, hcan⟩ := exists_canonical_triangle B B M (L'.obj X)
    have ht_r2 : 𝒰 (tF.obj (r2.obj (L'.obj X))) :=
      𝒰.ext_of_isTriangulatedClosed₁ _ hcan (hL'_in_𝒰 X (hP_comp_of_thick X hX))
        (𝒰.prop_of_iso (sF.mapIso ((r1CompLIso B Xtilde).app X)).symm (hs_in_𝒰 X hX))
    exact 𝒰.prop_of_iso (tF.mapIso ((r2CompLIso B Xtilde).app X)) ht_r2
  let G_gen : ObjectProperty (derivedCategory' T) :=
    ObjectProperty.ofObj (fun b : Bool ↦ cond b (L'.obj regB) (sF.obj P4.P))
  have h𝒰_le_gen : 𝒰 ≤ G_gen.triangEnvelope := by
    refine (ObjectProperty.triangEnvelope_le_iff _).mpr ?_
    rintro _ ⟨⟨⟩⟩
    have hL_in : G_gen.triangEnvelope (L'.obj regB) :=
      ObjectProperty.le_triangEnvelope G_gen _ ⟨true⟩
    have hs_in : G_gen.triangEnvelope ((sF.obj P4.P)⟦r⟧) :=
      ObjectProperty.le_shift G_gen.triangEnvelope r _
        (ObjectProperty.le_triangEnvelope G_gen _ ⟨false⟩)
    exact G_gen.triangEnvelope.ext_of_isTriangulatedClosed₂ _
      (binaryBiproductTriangle_distinguished (L'.obj regB) ((sF.obj P4.P)⟦r⟧)) hL_in hs_in
  have h𝒰_comp : 𝒰 ≤ KT :=
    (ObjectProperty.triangEnvelope_le_iff _).mpr (by rintro _ ⟨⟨⟩⟩; exact hu)
  have hΛ : ∀ W : derivedCategory' T, 𝒰 W →
      ∃ ΛW : derivedCategory' T, 𝒰 ΛW ∧ Nonempty (LeftSerrePairing k W ΛW) := by
    refine thick_leftSerre_of_generators (k := k) hPropT.1 hSerreT 𝒰 h𝒰_comp G_gen h𝒰_le_gen ?_
    rintro _ ⟨b⟩
    cases b
    · -- Generator `sF.obj P4.P`.
      refine ⟨isCompactObject_sFunctor B B M hM P4.hPcomp, ?_⟩
      obtain ⟨ΛP, hΛP, ⟨pP⟩⟩ := P4.hSerre.1 P4.P P4.hPcomp
      have hiΛP_𝒰 : 𝒰 (iF.obj ΛP) := by
        obtain ⟨δ, htri1⟩ := exists_triangle1 B Xtilde ΛP
        let eP : P4.P ≅ S_B.obj ΛP :=
          iso_rightSerreFunctor_of_leftSerrePairing P4.hProp.1 P4.hPcomp hΛP pP
        have hr2ZΛP_K : thickObj k P4.P (r2.obj (Z'.obj ΛP)) :=
          (thickObj k P4.P).prop_of_iso (G_new.mapIso eP ≪≫ (e_r2Z.app ΛP).symm)
            (hGnew_preserves_K P4.P P4.hPcomp (ObjectProperty.le_triangEnvelope _ P4.P ⟨()⟩))
        exact 𝒰.ext_of_isTriangulatedClosed₂ _ htri1 (ht_in_𝒰 _ hr2ZΛP_K) (hL'_in_𝒰 ΛP hΛP)
      exact ⟨iF.obj ΛP, hiΛP_𝒰, ⟨leftSerrePairing_sFunctor B B M P4.hProp.1 hPropT.1 hM
        P4.hPcomp hΛP pP⟩⟩
    · -- Generator `L'.obj regB`.
      exact ⟨hL'_comp regB hregB,
        exists_leftSerre_L_regB P4.hProp P4.hSerre P4.P G_new F_new adjGF_new
          hGnew_comp hFnew_comp P4.hK_eq_leftOrth hCounitIso_new Xtilde eXtilde
          (hL'_comp regB hregB) hPropT 𝒰 hL'_in_𝒰 ht_in_𝒰⟩
  -- Step 6: Asymmetric witness `Z = Z'(ΛY)`.
  obtain ⟨ΛY, hΛY, ⟨pY⟩⟩ := P4.hSerre.1 P4.Y P4.hYcomp
  let eSY : P4.Y ≅ S_B.obj ΛY := iso_rightSerreFunctor_of_leftSerrePairing P4.hProp.1 P4.hYcomp hΛY pY
  let Z : derivedCategory' T := Z'.obj ΛY
  have hZcomp : IsCompactObject.{u} Z := hZ'_comp ΛY hΛY
  have hZleft : ∀ W : derivedCategory' T, 𝒰 W → Subsingleton (Z ⟶ W) := fun W hW ↦ by
    refine leftOrth_triangEnvelope Z G_gen ?_ W (h𝒰_le_gen W hW)
    rintro _ ⟨b⟩ j
    cases b
    · -- `Hom_T(Z'(ΛY), (s(P))⟦j⟧) = 0`.
      let eS : (sF.obj P4.P)⟦j⟧ ≅ sF.obj (P4.P⟦j⟧) := ((sF.commShiftIso j).app P4.P).symm
      let eHom : (Z'.obj ΛY ⟶ (sF.obj P4.P)⟦j⟧) ≃ Module.Dual k (P4.P⟦j⟧ ⟶ P4.Y) :=
        (homIsoRightEquiv (k := k) eS).toEquiv.trans <|
          ((r1AdjS B B M).homEquiv Z (P4.P⟦j⟧)).symm.trans <|
            (homIsoLeftEquiv (k := k) ((r1CompZIso B Xtilde).app ΛY)).toEquiv.trans
              (pY.equiv (P4.P⟦j⟧) (isCompactObject_shift P4.hPcomp j)).toEquiv
      have : Subsingleton (P4.P⟦j⟧ ⟶ P4.Y) := P4.hYmem j
      have : Subsingleton (Module.Dual k (P4.P⟦j⟧ ⟶ P4.Y)) :=
        ⟨fun φ₁ φ₂ ↦ LinearMap.ext fun x ↦ by
          rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
      exact eHom.injective.subsingleton
    · -- `Hom_T(Z'(ΛY), (L'(regB))⟦j⟧) = 0`.
      let eL : (L'.obj regB)⟦j⟧ ≅ L'.obj (regB⟦j⟧) := ((L'.commShiftIso j).app regB).symm
      have : Subsingleton (Z'.obj ΛY ⟶ L'.obj (regB⟦j⟧)) :=
        subsingleton_ZFunctor_LFunctor B Xtilde ΛY (regB⟦j⟧)
      exact (homIsoRightEquiv (k := k) eL).injective.subsingleton
  have hZnotRight : ¬ ∀ i : ℤ, Subsingleton (u⟦i⟧ ⟶ Z) := by
    intro hRight
    have hAll : ∀ W : derivedCategory' T, 𝒰 W → ∀ i : ℤ, Subsingleton (W⟦i⟧ ⟶ Z) :=
      fun W hW i ↦ thickObj_rightOrth hRight W hW i
    -- 6a. `G_new(Y) ∈ ℛ`, hence `W_img := (G_new Y)⟦-m⟧ ∈ ℛ`.
    have hGY_R : ∀ i : ℤ, Subsingleton (P4.P⟦i⟧ ⟶ G_new.obj P4.Y) := fun i ↦ by
      have htP_𝒰 : 𝒰 (tF.obj P4.P) :=
        ht_in_𝒰 P4.P (ObjectProperty.le_triangEnvelope _ P4.P ⟨()⟩)
      have : Subsingleton ((tF.obj P4.P)⟦i⟧ ⟶ Z) := hAll (tF.obj P4.P) htP_𝒰 i
      let eT : (tF.obj P4.P)⟦i⟧ ≅ tF.obj (P4.P⟦i⟧) := ((tF.commShiftIso i).app P4.P).symm
      let eR2Z : r2.obj Z ≅ G_new.obj P4.Y := e_r2Z.app ΛY ≪≫ G_new.mapIso eSY.symm
      let eHom : ((tF.obj P4.P)⟦i⟧ ⟶ Z) ≃ (P4.P⟦i⟧ ⟶ G_new.obj P4.Y) :=
        (homIsoLeftEquiv (k := k) eT).toEquiv.trans <|
          ((tAdjR2 B B M).homEquiv (P4.P⟦i⟧) Z).trans
            (homIsoRightEquiv (k := k) eR2Z).toEquiv
      exact eHom.symm.injective.subsingleton
    let W_img : derivedCategory' B := (G_new.obj P4.Y)⟦-m⟧
    have hW_img_comp : IsCompactObject.{u} W_img :=
      isCompactObject_shift (hGnew_comp P4.Y P4.hYcomp) (-m)
    have hW_img_R : ∀ i : ℤ, Subsingleton (P4.P⟦i⟧ ⟶ W_img) := rightOrth_shift (-m) hGY_R
    -- Orthogonality to L makes precomposition with the second inclusion invertible.
    -- Thus G_new is fully faithful on maps from compacts to Y.
    have hunit : IsIso (adjGF_new.unit.app P4.Y) := by
      refine isIso_unit_of_serre_test P4.hProp.1 P4.hSerre adjGF_new e_r2Z hΛY eSY fun X hX ↦ ?_
      obtain ⟨δX, htri1X⟩ := exists_triangle1 B Xtilde X
      have hL := hAll (L'.obj X) (hL'_in_𝒰 X hX)
      have hL0 : Subsingleton (L'.obj X ⟶ Z) :=
        (((shiftFunctorZero _ ℤ).app _).homCongr (Iso.refl _)).subsingleton_congr.mp (hL 0)
      have hbij := bijective_precomp_of_orthogonal htri1X Z hL0 (hL (-1))
      have h := bijective_into_Z_iff B Xtilde (Q := X) (𝟙 _) ΛY
      simp only [CategoryTheory.Functor.map_id, Category.id_comp] at h
      exact h.mp hbij
    exact (P4.hYnotImg W_img hW_img_comp hW_img_R).elim (asIso (adjGF_new.unit.app P4.Y)).symm
  exact hasCounterexample_of_silting_witness k hPropT hSerreT u hu hpos hΛ Z hZcomp hZleft hZnotRight

end MainTheorem

end GorensteinSymmetry.Part5
