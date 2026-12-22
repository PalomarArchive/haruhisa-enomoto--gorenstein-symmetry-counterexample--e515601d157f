module

public import GorensteinSymmetry.Part4.GraphConstruction
public import GorensteinSymmetry.Part4.VertexImage
public import GorensteinSymmetry.Part4.WindowSimples
public import GorensteinSymmetry.Part4.WindowPath
public import GorensteinSymmetry.Part5.ArrowGluing

/-! # From a corrected bimodule to the Part 4 output

Let `B` be the window of the final algebra `L`, with `π ⊣ j` and `g ⊣ f`. Suppose that a
`(B, B)`-bimodule `X` gives `G = - ⊗^L_B X` with

* `G` and its right adjoint `F` sending `B` to compact objects,
* a natural isomorphism `θ : π G ≅ g π`,
* `G (j f L)` in the image of `j`.

Then `F j ≅ j f`, the counit `G F → 1` is invertible on compact objects of `P^⊥`, and the data
form a `Part4Output`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

open Part23 Part1 Window

universe u

variable {k : Type u} [Field k]

instance kernOrth_isStableUnderRetracts (L : DifferentialGradedAlgebra.{u, u} k) :
    (kernOrth L).IsStableUnderRetracts where
  of_retract {Y Y'} r hY' X f hX := by
    rw [← Category.comp_id f, ← r.retract, ← Category.assoc]
    change ((f ≫ r.i) ≫ r.r) = 0
    rw [show f ≫ r.i = 0 from hY' (f ≫ r.i) hX, zero_comp]

section Unit

variable {T : FreeGradedQuiverDGA k}

/-- Objects right orthogonal to the kernel generators lie in the image of `j`. -/
theorem exists_jFun_iso_of_kernOrth (hT : ∀ g, -2 ≤ T.deg g) (Z : derivedCategory' (dga T.toDGA))
    (hZ : kernOrth T.toDGA Z) : ∃ W, Nonempty ((jFun T.toDGA).obj W ≅ Z) := by
  have hL := isConnective_freeQuiver T
  have := isIso_adjπ_counit hT
  have : (jFun T.toDGA).Full := ((adjπ T.toDGA).fullyFaithfulROfIsIsoCounit).full
  have : (jFun T.toDGA).Faithful := ((adjπ T.toDGA).fullyFaithfulROfIsIsoCounit).faithful
  exact mem_essImage_of_adjunction (hB := isConnective_dga hL)
    ⟨fun _ _ h ↦ kernOrth_smartTrunc (isConnective_dga hL) h,
      fun H hH hS ↦ essImage_jFun_heart hL H hH hS⟩
    (derivedTensorFunctor (colsB T.toDGA)) (adjπ T.toDGA) kernOrth_jFun Z hZ

/-- The unit of `π ⊣ j` is invertible on objects right orthogonal to the kernel. -/
theorem isIso_adjπ_unit_of_kernOrth (hT : ∀ g, -2 ≤ T.deg g) (Z : derivedCategory' (dga T.toDGA))
    (hZ : kernOrth T.toDGA Z) : IsIso ((adjπ T.toDGA).unit.app Z) := by
  have := isIso_adjπ_counit hT
  obtain ⟨W, ⟨e⟩⟩ := exists_jFun_iso_of_kernOrth hT Z hZ
  have hW : IsIso ((adjπ T.toDGA).unit.app ((jFun T.toDGA).obj W)) :=
    isIso_of_comp_hom_eq_id ((jFun T.toDGA).map ((adjπ T.toDGA).counit.app W))
      ((adjπ T.toDGA).right_triangle_components W)
  have heq : (adjπ T.toDGA).unit.app Z = e.inv ≫ (adjπ T.toDGA).unit.app ((jFun T.toDGA).obj W) ≫
      (jFun T.toDGA).map ((derivedTensorFunctor (colsB T.toDGA)).map e.hom) := by
    have hnat := (adjπ T.toDGA).unit.naturality e.hom
    dsimp at hnat
    rw [← hnat, Iso.inv_hom_id_assoc]
  rw [heq]
  infer_instance

end Unit

variable {D : RelationBlockData k}

/-- An object right orthogonal to the shifts of `P` and killed by `π` is zero. -/
lemma isZero_of_kernP_orth_of_π (Z : derivedCategory' (dga D.L.toDGA))
    (hZ : ∀ n : ℤ, Subsingleton ((kernP D.L.toDGA)⟦n⟧ ⟶ Z))
    (hπ : IsZero ((derivedTensorFunctor (colsB D.L.toDGA)).obj Z)) : IsZero Z := by
  have := isIso_adjπ_counit D.L_deg_ge
  obtain ⟨W, ⟨e⟩⟩ := exists_jFun_iso D.L_deg_ge Z hZ
  have hW : IsZero W :=
    (hπ.of_iso ((derivedTensorFunctor (colsB D.L.toDGA)).mapIso e)).of_iso
      (asIso ((adjπ D.L.toDGA).counit.app W)).symm
  exact ((jFun D.L.toDGA).map_isZero hW).of_iso e.symm

variable (D : RelationBlockData k)

/-- Shifts of `P` have no maps to the image of `j`. -/
lemma subsingleton_kernP_jFun (M : derivedCategory' D.L.toDGA) (i : ℤ) :
    Subsingleton ((kernP D.L.toDGA)⟦i⟧ ⟶ (jFun D.L.toDGA).obj M) := by
  refine subsingleton_of_forall_eq 0 fun φ ↦ ?_
  have hPi0 : IsZero ((derivedTensorFunctor (colsB D.L.toDGA)).obj ((kernP D.L.toDGA)⟦i⟧)) :=
    ((CategoryTheory.shiftFunctor (derivedCategory' D.L.toDGA) i).map_isZero
      (isZero_π_kernP (L := D.L.toDGA))).of_iso
      (((derivedTensorFunctor (colsB D.L.toDGA)).commShiftIso i).app (kernP D.L.toDGA))
  apply ((adjπ D.L.toDGA).homEquiv ((kernP D.L.toDGA)⟦i⟧) M).symm.injective
  exact hPi0.eq_of_src _ _

/-- **Part 4 output from a corrected bimodule.** -/
theorem nonempty_part4Output (X : Bimodule (Window.dga D.L.toDGA) (Window.dga D.L.toDGA))
    (hG : IsCompactObject.{u} ((derivedTensorFunctor X).obj
      ((toDerivedCategory' (Window.dga D.L.toDGA)).obj (regularModule _))))
    (hF : IsCompactObject.{u}
      ((derivedHomData (Window.dga D.L.toDGA) (Window.dga D.L.toDGA) X.rightModule
        X.leftAction).functor.obj ((toDerivedCategory' (Window.dga D.L.toDGA)).obj
          (regularModule _))))
    (θ : derivedTensorFunctor X ⋙ derivedTensorFunctor (colsB D.L.toDGA) ≅
      derivedTensorFunctor (colsB D.L.toDGA) ⋙ substG D)
    (hIm : kernOrth D.L.toDGA ((derivedTensorFunctor X).obj
      ((jf D).obj ((toDerivedCategory' D.L.toDGA).obj (regularModule _))))) :
    Nonempty (Part5.Part4Output k) := by
  let L := D.L.toDGA
  let B := Window.dga L
  let G : derivedCategory' B ⥤ derivedCategory' B := derivedTensorFunctor X
  let F : derivedCategory' B ⥤ derivedCategory' B :=
    (derivedHomData B B X.rightModule X.leftAction).functor
  let adjGF : G ⊣ F := derivedTensorFunctor_adj_derivedHomFunctor X
  let π : derivedCategory' B ⥤ derivedCategory' L := derivedTensorFunctor (colsB L)
  let j : derivedCategory' L ⥤ derivedCategory' B := jFun L
  have := isIso_adjπ_counit D.L_deg_ge
  let hffj : j.FullyFaithful := (adjπ L).fullyFaithfulROfIsIsoCounit
  have : j.Full := hffj.full
  have : j.Faithful := hffj.faithful
  have : IsIso (D.S_L.derivedAdj).counit :=
    (D.S_L.derivedAdj).counit_isIso_of_R_fully_faithful
  let θR : j ⋙ F ≅ substF D ⋙ j := mateIso (adjπ L) D.S_L.derivedAdj adjGF θ
  have hGcomp : ∀ U : derivedCategory' B, IsCompactObject.{u} U → IsCompactObject.{u} (G.obj U) :=
    preservesCompact_of_regular G hG
  have hFcomp : ∀ U : derivedCategory' B, IsCompactObject.{u} U → IsCompactObject.{u} (F.obj U) :=
    preservesCompact_of_regular F hF
  have hπcomp : ∀ U : derivedCategory' B, IsCompactObject.{u} U → IsCompactObject.{u} (π.obj U) :=
    preservesCompact_of_regular π (isCompactObject_π_regular L)
  -- Every `Y ∈ P^⊥` is in the image of `j`.
  have hY_eq_j : ∀ Y : derivedCategory' B, (∀ i : ℤ, Subsingleton ((kernP L)⟦i⟧ ⟶ Y)) →
      ∃ M : derivedCategory' L, Nonempty (j.obj M ≅ Y) :=
    fun Y hY ↦ exists_jFun_iso D.L_deg_ge Y hY
  -- `K = ⊥ℛ` on compact objects.
  have hK_eq_leftOrth : ∀ Z : derivedCategory' B, IsCompactObject.{u} Z →
      (∀ Y : derivedCategory' B, IsCompactObject.{u} Y →
        (∀ i : ℤ, Subsingleton ((kernP L)⟦i⟧ ⟶ Y)) → ∀ i : ℤ, Subsingleton (Z ⟶ Y⟦i⟧)) →
      Part5.thickObj k (kernP L) Z := by
    intro Z hZ hOrth
    have hπZ : IsZero (π.obj Z) := by
      by_contra hne
      obtain ⟨v, n, φ, hφ⟩ := exists_simple_hom D (π.obj Z) (hπcomp Z hZ) hne
      let eShift : j.obj ((simpleObj v D)⟦n⟧) ≅ (j.obj (simpleObj v D))⟦n⟧ :=
        (j.commShiftIso n).app (simpleObj v D)
      let ψ : Z ⟶ (j.obj (simpleObj v D))⟦n⟧ :=
        (adjπ L).homEquiv Z ((simpleObj v D)⟦n⟧) φ ≫ eShift.hom
      have hψ0 : ψ = 0 := (hOrth (j.obj (simpleObj v D)) (isCompactObject_jS D v)
        (subsingleton_kernP_jFun D _) n).elim _ _
      have h1 : (adjπ L).homEquiv Z ((simpleObj v D)⟦n⟧) φ = 0 := by
        rw [← cancel_mono eShift.hom, zero_comp]
        exact hψ0
      apply hφ
      apply ((adjπ L).homEquiv Z ((simpleObj v D)⟦n⟧)).injective
      rw [h1]
      change 0 = (adjπ L).homEquiv Z ((simpleObj v D)⟦n⟧) 0
      simp [Adjunction.homEquiv_unit]
    exact thickObj_of_isZero (adjπ L) isCompactObject_kernP isZero_π_kernP
      (isZero_of_kernP_orth_of_π (D := D)) hZ hπZ
  -- `F` preserves `ℛ`.
  have hF_preserves_R : ∀ Y : derivedCategory' B, IsCompactObject.{u} Y →
      (∀ i : ℤ, Subsingleton ((kernP L)⟦i⟧ ⟶ Y)) →
      ∀ i : ℤ, Subsingleton ((kernP L)⟦i⟧ ⟶ F.obj Y) := by
    intro Y _ hY i
    obtain ⟨M, ⟨eM⟩⟩ := hY_eq_j Y hY
    let eFY : F.obj Y ≅ j.obj ((substF D).obj M) := F.mapIso eM.symm ≪≫ θR.app M
    refine subsingleton_of_forall_eq 0 fun φ ↦ ?_
    have h0 : φ ≫ eFY.hom = 0 := (subsingleton_kernP_jFun D _ i).elim _ _
    rw [← cancel_mono eFY.hom, zero_comp]
    exact h0
  -- `G (j f M) ∈ P^⊥` for every compact `M`.
  have hImAll : ∀ M : derivedCategory' L, IsCompactObject.{u} M →
      kernOrth L (G.obj ((jf D).obj M)) := by
    have hle : Part5.thickObj k ((toDerivedCategory' L).obj (regularModule L)) ≤
        (kernOrth L).inverseImage (jf D ⋙ G) := by
      rw [ObjectProperty.triangEnvelope_le_iff, ObjectProperty.ofObj_le_iff]
      rintro ⟨⟩
      exact hIm
    intro M hM
    exact hle M (Part5.isCompactObject_le_thickObj_regular k L M hM)
  -- The counit is invertible at `j M` for compact `M`.
  have hCounit_j : ∀ M : derivedCategory' L, IsCompactObject.{u} M →
      IsIso (adjGF.counit.app (j.obj M)) := by
    intro M hM
    have hmate := counit_adjunct_eq_composite_counit (adjπ L) D.S_L.derivedAdj adjGF θ M
    have hunit : IsIso ((adjπ L).unit.app (G.obj (j.obj ((substF D).obj M)))) :=
      isIso_adjπ_unit_of_kernOrth D.L_deg_ge _ (hImAll M hM)
    have hiso : IsIso (G.map (θR.inv.app M) ≫ adjGF.counit.app (j.obj M)) := by
      rw [hmate, Adjunction.homEquiv_unit]
      infer_instance
    exact IsIso.of_isIso_comp_left (G.map (θR.inv.app M)) (adjGF.counit.app (j.obj M))
  have hCounitIso : ∀ Y : derivedCategory' B, IsCompactObject.{u} Y →
      (∀ i : ℤ, Subsingleton ((kernP L)⟦i⟧ ⟶ Y)) → IsIso (adjGF.counit.app Y) := by
    intro Y hY hYmem
    obtain ⟨M, ⟨eM⟩⟩ := hY_eq_j Y hYmem
    have eMπ : M ≅ π.obj Y := (asIso ((adjπ L).counit.app M)).symm ≪≫ π.mapIso eM
    have hMcomp : IsCompactObject.{u} M := isCompactObject_of_iso eMπ (hπcomp Y hY)
    have : IsIso (adjGF.counit.app (j.obj M)) := hCounit_j M hMcomp
    have hnat := adjGF.counit.naturality eM.hom
    have heq : adjGF.counit.app Y =
        G.map (F.map eM.inv) ≫ adjGF.counit.app (j.obj M) ≫ eM.hom := by
      have := congrArg (G.map (F.map eM.inv) ≫ ·) hnat
      dsimp at this
      rw [← Category.assoc, ← G.map_comp, ← F.map_comp, Iso.inv_hom_id, F.map_id, G.map_id,
        Category.id_comp] at this
      exact this
    rw [heq]
    infer_instance
  -- The omitted witness `j(S_p)`.
  have hYnotImg : ∀ M : derivedCategory' B, IsCompactObject.{u} M →
      (∀ i : ℤ, Subsingleton ((kernP L)⟦i⟧ ⟶ M)) →
      IsEmpty (F.obj M ≅ j.obj (simpleObj .p D)) := by
    intro M _ hM
    refine ⟨fun eFM ↦ ?_⟩
    obtain ⟨M₀, ⟨eM₀⟩⟩ := hY_eq_j M hM
    let e_j : j.obj ((substF D).obj M₀) ≅ j.obj (simpleObj .p D) :=
      (θR.app M₀).symm ≪≫ F.mapIso eM₀ ≪≫ eFM
    exact (isEmpty_substF_iso_simple .p D M₀).false (hffj.preimageIso e_j)
  exact ⟨{
    B := B
    hProp := FreeGradedQuiverPathData.window_proper D.L
    hSerre := FreeGradedQuiverPathData.window_serre D.L
    hSiltingB := FreeGradedQuiverPathData.window_silting D.L
    P := kernP L
    hPcomp := isCompactObject_kernP (L := L)
    hPpresilt := kernP_presilting (L := L)
    X_G := X
    F := F
    adjGF := adjGF
    hGcomp := hGcomp
    hFcomp := hFcomp
    hK_eq_leftOrth := hK_eq_leftOrth
    hF_preserves_R := hF_preserves_R
    hCounitIso := hCounitIso
    Y := j.obj (simpleObj .p D)
    hYcomp := isCompactObject_jS D .p
    hYmem := subsingleton_kernP_jFun D _
    hYnotImg := hYnotImg }⟩

end GorensteinSymmetry.Part4
