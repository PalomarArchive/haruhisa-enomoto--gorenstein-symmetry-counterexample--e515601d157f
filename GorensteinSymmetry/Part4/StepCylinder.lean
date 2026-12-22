module

public import GorensteinSymmetry.Part4.HomExact
public import GorensteinSymmetry.Part4.FieldResExt
public import GorensteinSymmetry.Part4.VertexTensor
public import StacksFrontier.Algebra.DifferentialGraded.Module.MappingConeAdmissible
public import StacksFrontier.Algebra.DifferentialGraded.Module.ShiftCancel
public import StacksFrontier.Algebra.DifferentialGraded.Module.ConeOfIdentity
public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomPrecompositionQuasiIso
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorBimoduleVariable

/-! # The triangle of a bimodule map under `Hom(-, N)`

For a homomorphism `ρ : T → Y` of dg `(A, B)`-bimodules we build an admissible short exact
sequence `T' → Ť → Y` whose second map restricts to `ρ` on a summand `T ⊆ Ť` with contractible
complement `C = cone(id_{Y[-1]})`. Since `Hom_B(C, N)` is acyclic, `Hom(Ť, N) → Hom(T, N)` is
invertible in the derived category, and the triangle of `Hom(-, N)` reads
`Hom(Y, N) → Hom(T, N) → Hom(T', N) → Hom(Y, N)[1]` with first map `Hom(ρ, N)`. No connecting
map is computed. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DifferentialGradedModule
  DifferentialGraded DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k]

open Part23

/-! ### Acyclicity of `Hom` out of a contractible module -/

/-- A dg module in which every homogeneous cocycle is a coboundary is acyclic. -/
theorem acyclic_of_exists_d_eq {C : DifferentialGradedAlgebra.{u, u} k}
    {N : DifferentialGradedModule.{u, u, u} C}
    (h : ∀ (m : ℤ) (x : N.M), x ∈ N.grading (m + 1) → N.d x = 0 → ∃ y ∈ N.grading m, N.d y = x) :
    N.toCochainComplex.Acyclic := by
  intro n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [HomologicalComplex.exactAt_iff' _ m (m + 1) (m + 1 + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  simp only [HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g,
    N.toCochainComplex_d m, N.toCochainComplex_d (m + 1)]
  intro x hx
  obtain ⟨y, hy, hdy⟩ := h m x.val x.property (congrArg Subtype.val hx)
  exact ⟨⟨y, hy⟩, Subtype.ext hdy⟩

variable {A B C : DifferentialGradedAlgebra.{u, u} k}

/-- `Hom_B(T, N)` is acyclic when `T` is contractible as a right module. -/
theorem acyclic_homMod_of_isZero (T : Bimodule A B) (N : Bimodule C B)
    (hT : IsZero ((toHomotopyCategory B).obj T.rightModule)) :
    (homMod T N).toCochainComplex.Acyclic := by
  refine acyclic_of_exists_d_eq fun m x hx hdx => ?_
  let H := homPres T N
  let g : H.module.grading (m + 1) := ⟨x, hx⟩
  obtain ⟨G, hG⟩ := H.exists_hom_shift (m + 1) g hdx
  have h0 : Homotopic G 0 :=
    (toHomotopyCategory_map_eq_zero_iff G).1 (hT.eq_of_src _ _)
  obtain ⟨z, hz, hdz⟩ := (H.exists_d_eq_iff_homotopic_zero (m + 1) g G hG).2 h0
  exact ⟨z, by simpa using hz, hdz⟩

/-- `Hom_B(T, N)` is zero in `D(Cᵒᵖ ⊗ A)` when `T` is contractible as a right module. -/
theorem isZero_homBimod_of_isZero (T : Bimodule A B) (N : Bimodule C B)
    (hT : IsZero ((toHomotopyCategory B).obj T.rightModule)) :
    IsZero ((toDerivedCategory' (tensorAlgebra C A)).obj
      ((tensorFunctor C A).obj (homBimod T N))) :=
  (isZero_q_obj_iff_acyclic _).2 (acyclic_homMod_of_isZero T N hT)

/-! ### The cylinder of a map of dg modules -/

section Cylinder

variable {D : DifferentialGradedAlgebra.{u, u} k}

/-- The contractible module `cone(id_{Y[-1]})`. -/
abbrev cylC (Y : DifferentialGradedModule.{u, u, u} D) : DifferentialGradedModule.{u, u, u} D :=
  coneModule (𝟙 (shift Y (-1)))

theorem _root_.GorensteinSymmetry.Part4.piProj_piIncl_ne {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : ι → DifferentialGradedModule.{u, u, u} D) {i j : ι} (h : i ≠ j) (y : (X i).M) :
    (piProj X j).toFun ((piIncl X i).toFun y) = 0 := by
  change (piIncl X i ≫ piProj X j).toFun y = 0
  rw [piIncl_piProj, dif_neg h]
  rfl

theorem _root_.GorensteinSymmetry.Part4.piProj_piIncl_same {ι : Type} [Fintype ι]
    [DecidableEq ι] (X : ι → DifferentialGradedModule.{u, u, u} D) (i : ι) (y : (X i).M) :
    (piProj X i).toFun ((piIncl X i).toFun y) = y := by
  change (piIncl X i ≫ piProj X i).toFun y = y
  rw [piIncl_piProj, dif_pos rfl]
  rfl

/-- The two summands of the cylinder. -/
abbrev cylFam (T Y : DifferentialGradedModule.{u, u, u} D) :
    Fin 2 → DifferentialGradedModule.{u, u, u} D := ![T, cylC Y]

/-- The cylinder `T ⊕ cone(id_{Y[-1]})`. -/
abbrev cyl (T Y : DifferentialGradedModule.{u, u, u} D) : DifferentialGradedModule.{u, u, u} D :=
  finitePiDGModule (cylFam T Y)

variable {T Y : DifferentialGradedModule.{u, u, u} D} (ρ : T ⟶ Y)

/-- The map `T ⊕ cone(id_{Y[-1]}) → Y`: `ρ` on `T` and the cone projection on the cone. -/
def cylP : cyl T Y ⟶ Y :=
  piProj (cylFam T Y) 0 ≫ ρ +
    piProj (cylFam T Y) 1 ≫ coneProjection (𝟙 (shift Y (-1))) ≫ (shiftShiftNegIso Y 1).hom

theorem cylP_apply (x : (cyl T Y).M) :
    (cylP ρ).toFun x = ρ.toFun ((piProj (cylFam T Y) 0).toFun x) +
      (shiftShiftNegIso Y 1).hom.toFun ((coneProjection (𝟙 (shift Y (-1)))).toFun
        ((piProj (cylFam T Y) 1).toFun x)) := rfl

/-- The inclusion of the cone summand. -/
abbrev cylJ : cylC Y ⟶ cyl T Y := piIncl (cylFam T Y) 1

/-- The graded section of `cylP ρ`. -/
def cylS : DifferentialGradedModule.GradedHom Y (cyl T Y) where
  toFun := (cylJ (T := T)).toFun ∘ₗ (mappingConeGradedInr (𝟙 (shift Y (-1)))).toFun ∘ₗ
    (shiftShiftNegIso Y 1).inv.toFun
  map_smul y a := by
    change (cylJ (T := T)).toFun ((mappingConeGradedInr (𝟙 (shift Y (-1)))).toFun
      ((shiftShiftNegIso Y 1).inv.toFun (MulOpposite.op a • y))) = MulOpposite.op a •
      (cylJ (T := T)).toFun ((mappingConeGradedInr (𝟙 (shift Y (-1)))).toFun
      ((shiftShiftNegIso Y 1).inv.toFun y))
    rw [(shiftShiftNegIso Y 1).inv.map_smul, (mappingConeGradedInr _).map_smul,
      (cylJ (T := T)).map_smul]
  map_grading n y hy := (cylJ (T := T)).map_grading n _
    ((mappingConeGradedInr _).map_grading n _ ((shiftShiftNegIso Y 1).inv.map_grading n y hy))

theorem cylS_apply (y : Y.M) : (cylS (T := T)).toFun y = (cylJ (T := T)).toFun
    ((mappingConeGradedInr (𝟙 (shift Y (-1)))).toFun ((shiftShiftNegIso Y 1).inv.toFun y)) := rfl

theorem cylP_cylS (y : Y.M) : (cylP ρ).toFun ((cylS (T := T)).toFun y) = y := by
  rw [cylP_apply, cylS_apply]
  have h0 : (piProj (cylFam T Y) 0).toFun ((cylJ (T := T)).toFun
      ((mappingConeGradedInr (𝟙 (shift Y (-1)))).toFun ((shiftShiftNegIso Y 1).inv.toFun y))) = 0 :=
    piProj_piIncl_ne _ (by decide) _
  have h1 : (piProj (cylFam T Y) 1).toFun ((cylJ (T := T)).toFun
      ((mappingConeGradedInr (𝟙 (shift Y (-1)))).toFun ((shiftShiftNegIso Y 1).inv.toFun y))) =
      (mappingConeGradedInr (𝟙 (shift Y (-1)))).toFun ((shiftShiftNegIso Y 1).inv.toFun y) :=
    piProj_piIncl_same _ _ _
  rw [h0, h1]
  show ρ.toFun (0 : T.M) + _ = y
  rw [map_zero, zero_add, mappingConeProjection_mappingConeGradedInr]
  exact LinearMap.congr_fun (congrArg Hom.toFun (shiftShiftNegIso Y 1).inv_hom_id) y

/-- The new term: the kernel of `cylP ρ`. -/
abbrev cylK : DifferentialGradedModule.{u, u, u} D := (cylP ρ).kernelObj

/-- The graded retraction of the kernel inclusion. -/
def cylR : DifferentialGradedModule.GradedHom (cyl T Y) (cylK ρ) where
  toFun := LinearMap.codRestrict ((cylP ρ).ker.restrictScalars k)
    (LinearMap.id - (cylS (T := T)).toFun ∘ₗ (cylP ρ).toFun) fun x => by
      change (cylP ρ).toFun (x - (cylS (T := T)).toFun ((cylP ρ).toFun x)) = 0
      rw [map_sub, cylP_cylS, sub_self]
  map_smul x a := Subtype.ext (by
    change MulOpposite.op a • x - (cylS (T := T)).toFun ((cylP ρ).toFun (MulOpposite.op a • x)) =
      MulOpposite.op a • (x - (cylS (T := T)).toFun ((cylP ρ).toFun x))
    rw [(cylP ρ).map_smul, (cylS (T := T)).map_smul, smul_sub])
  map_grading n x hx := by
    change x - (cylS (T := T)).toFun ((cylP ρ).toFun x) ∈ (cyl T Y).grading n
    exact Submodule.sub_mem _ hx ((cylS (T := T)).map_grading n _ ((cylP ρ).map_grading n x hx))

theorem cyl_isAdmissibleShortExact :
    IsAdmissibleShortExact (cylP ρ).kernelι (cylP ρ) where
  injective x y h := Subtype.ext h
  surjective y := ⟨(cylS (T := T)).toFun y, cylP_cylS ρ y⟩
  exact := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  admissibleMono := ⟨cylR ρ, fun (x : ↥(cylP ρ).ker) => Subtype.ext (by
    change (x : (cyl T Y).M) - (cylS (T := T)).toFun ((cylP ρ).toFun x) = x
    rw [show (cylP ρ).toFun x = 0 from x.property, map_zero, sub_zero])⟩
  admissibleEpi := ⟨cylS, cylP_cylS ρ⟩

/-- The summand inclusion `T → T ⊕ C`. -/
abbrev cylI : T ⟶ cyl T Y := piIncl (cylFam T Y) 0

/-- The projection `T ⊕ C → C`. -/
abbrev cylQ : cyl T Y ⟶ cylC Y := piProj (cylFam T Y) 1

theorem cylI_cylP : cylI ≫ cylP ρ = ρ := by
  refine Hom.ext (LinearMap.ext fun t => ?_)
  change (cylP ρ).toFun ((cylI (Y := Y)).toFun t) = ρ.toFun t
  rw [cylP_apply]
  have h0 : (piProj (cylFam T Y) 0).toFun ((cylI (Y := Y)).toFun t) = t :=
    piProj_piIncl_same _ _ _
  have h1 : (piProj (cylFam T Y) 1).toFun ((cylI (Y := Y)).toFun t) = 0 :=
    piProj_piIncl_ne _ (by decide) _
  rw [h0, h1]
  show _ + (shiftShiftNegIso Y 1).hom.toFun ((coneProjection _).toFun (0 : (cylC Y).M)) = _
  rw [map_zero, map_zero, add_zero]

theorem cyl_isAdmissibleShortExact₂ :
    IsAdmissibleShortExact (cylI (T := T) (Y := Y)) cylQ where
  injective x y h := by
    have hx := piProj_piIncl_same (cylFam T Y) 0 x
    have hy := piProj_piIncl_same (cylFam T Y) 0 y
    have h' : (piProj (cylFam T Y) 0).toFun ((cylI (Y := Y)).toFun x) =
        (piProj (cylFam T Y) 0).toFun ((cylI (Y := Y)).toFun y) := by rw [h]
    exact hx.symm.trans (h'.trans hy)
  surjective c := ⟨(cylJ (T := T)).toFun c, piProj_piIncl_same _ _ _⟩
  exact := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact piProj_piIncl_ne _ (by decide) _
    · intro hx
      refine ⟨(piProj (cylFam T Y) 0).toFun x, ?_⟩
      have hsum := LinearMap.congr_fun (congrArg Hom.toFun (sum_piProj_piIncl (cylFam T Y))) x
      rw [sum_toFun_apply, Fin.sum_univ_two] at hsum
      have hx' : (piProj (cylFam T Y) 1).toFun x = 0 := hx
      change (piProj (cylFam T Y) 0 ≫ piIncl (cylFam T Y) 0).toFun x +
        (piProj (cylFam T Y) 1 ≫ piIncl (cylFam T Y) 1).toFun x = x at hsum
      change (piIncl (cylFam T Y) 0).toFun ((piProj (cylFam T Y) 0).toFun x) +
        (piIncl (cylFam T Y) 1).toFun ((piProj (cylFam T Y) 1).toFun x) = x at hsum
      rw [hx', map_zero, add_zero] at hsum
      exact hsum
  admissibleMono := ⟨(piProj (cylFam T Y) 0).toGradedHom, piProj_piIncl_same (cylFam T Y) 0⟩
  admissibleEpi := ⟨(piIncl (cylFam T Y) 1).toGradedHom, piProj_piIncl_same (cylFam T Y) 1⟩

/-- The cone of an identity is zero in the homotopy category. -/
theorem isZero_cylC : IsZero ((toHomotopyCategory D).obj (cylC Y)) :=
  isZero_toHomotopyCategory_mappingCone_id _ _

end Cylinder

/-! ### Restriction keeps contractible modules contractible -/

theorem isZero_restrictScalars {D D' : DifferentialGradedAlgebra.{u, u} k} (φ : D.Hom D')
    {Z : DifferentialGradedModule.{u, u, u} D'} (h : IsZero ((toHomotopyCategory D').obj Z)) :
    IsZero ((toHomotopyCategory D).obj (restrictScalars φ Z)) := by
  rw [IsZero.iff_id_eq_zero] at h ⊢
  obtain ⟨H⟩ := (toHomotopyCategory_map_eq_zero_iff (𝟙 Z)).1
    ((CategoryTheory.Functor.map_id _ _).trans h)
  have e : (toHomotopyCategory D).map ((restrictScalarsFunctor φ).map (𝟙 Z)) =
      (toHomotopyCategory D).map ((restrictScalarsFunctor φ).map 0) :=
    CategoryTheory.Quotient.sound (homotopyRel D) ⟨Homotopy.restrictScalars φ H⟩
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at e
  refine e.trans ?_
  rw [show (restrictScalarsFunctor φ).map (0 : Z ⟶ Z) = 0 from Hom.ext rfl, Functor.map_zero]
  rfl

/-! ### `Hom(-, N)` on bimodules -/

section HomComp

variable {T₁ T₂ T₃ : Bimodule A B} (N : Bimodule C B)

theorem homHMap_comp (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃) :
    homHMap N (f ≫ g) = homHMap N g ≫ homHMap N f :=
  Bimodule.Hom.ext (DifferentialGradedModule.Hom.ext
    (gPrecompLinearMap_comp _ _ _ _ _ _ fun _ => rfl))

theorem homHMap_id (T : Bimodule A B) : homHMap N (𝟙 T) = 𝟙 _ :=
  Bimodule.Hom.ext (DifferentialGradedModule.Hom.ext (gPrecompLinearMap_id _ _ fun _ => rfl))

end HomComp

/-! ### The step triangle -/

section Step

variable (N : Bimodule C B)

/-- `Hom_B(X, N)` in `D(Cᵒᵖ ⊗ A)`, for a right `Aᵒᵖ ⊗ B`-module `X`. -/
abbrev hE (X : DifferentialGradedModule.{u, u, u} (tensorAlgebra A B)) :
    derivedCategory' (tensorAlgebra C A) :=
  (toDerivedCategory' (tensorAlgebra C A)).obj
    ((tensorFunctor C A).obj (homBimod (ofTensorModule A B X) N))

/-- `Hom_B(-, N)` on maps. -/
abbrev hEm {X X' : DifferentialGradedModule.{u, u, u} (tensorAlgebra A B)} (f : X ⟶ X') :
    hE N X' ⟶ hE N X :=
  (toDerivedCategory' (tensorAlgebra C A)).map
    ((tensorFunctor C A).map (homHMap N (ofTensorHom A B f)))

theorem hEm_comp {X X' X'' : DifferentialGradedModule.{u, u, u} (tensorAlgebra A B)}
    (f : X ⟶ X') (g : X' ⟶ X'') : hEm N (f ≫ g) = hEm N g ≫ hEm N f := by
  rw [hEm, ofTensorHom_comp, homHMap_comp, Functor.map_comp, Functor.map_comp]

theorem exists_distTriang_hEm {X Y Z : DifferentialGradedModule.{u, u, u} (tensorAlgebra A B)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : DifferentialGradedModule.IsAdmissibleShortExact f g) :
    ∃ w, Triangle.mk (hEm N g) (hEm N f) w ∈ distTriang _ :=
  exists_distTriang_homHMap N (ofTensorIsAdmissibleShortExact A B f g h)

variable {Z W : DifferentialGradedModule.{u, u, u} (tensorAlgebra A B)} (ρ : Z ⟶ W)

theorem isZero_hE_cylC : IsZero (hE N (cylC W)) :=
  isZero_homBimod_of_isZero _ N (isZero_restrictScalars _ isZero_cylC)

instance isIso_hEm_cylI : IsIso (hEm N (cylI (T := Z) (Y := W))) := by
  obtain ⟨w, hw⟩ := exists_distTriang_hEm N (cyl_isAdmissibleShortExact₂ (T := Z) (Y := W))
  exact (Triangle.isZero₁_iff_isIso₂ _ hw).1 (isZero_hE_cylC N)

/-- **The step triangle.** For `ρ : Z → W` with kernel module `K = cylK ρ`,
`Hom(W, N) → Hom(Z, N) → Hom(K, N) → Hom(W, N)[1]` is distinguished, its first map being
`Hom(ρ, N)`. -/
theorem exists_distTriang_step :
    ∃ w, Triangle.mk (hEm N ρ) (inv (hEm N (cylI (T := Z) (Y := W))) ≫ hEm N (cylP ρ).kernelι) w
      ∈ distTriang _ := by
  obtain ⟨w, hw⟩ := exists_distTriang_hEm N (cyl_isAdmissibleShortExact ρ)
  refine ⟨w, isomorphic_distinguished _ hw _ (Triangle.isoMk _ _ (Iso.refl _)
    (asIso (hEm N (cylI (T := Z) (Y := W)))).symm (Iso.refl _) ?_ ?_ ?_)⟩
  · have h := hEm_comp N (cylI (T := Z) (Y := W)) (cylP ρ)
    rw [cylI_cylP] at h
    change hEm N ρ ≫ inv (hEm N (cylI (T := Z) (Y := W))) = 𝟙 _ ≫ hEm N (cylP ρ)
    rw [Category.id_comp, h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · dsimp
    rw [Category.comp_id]
  · dsimp
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

end Step

end GorensteinSymmetry.Part4
