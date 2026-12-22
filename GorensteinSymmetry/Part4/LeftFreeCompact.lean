module

public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorPlainIso
public import GorensteinSymmetry.Part4.EnvelopeCompact
public import GorensteinSymmetry.Part4.LeftFree
public import GorensteinSymmetry.Part4.CellModules
public import GorensteinSymmetry.Part4.DirectedOpTensor
public import GorensteinSymmetry.Part4.FieldKProj
public import GorensteinSymmetry.DG.TensorComparison
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorRegularRight
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorBimoduleVariable
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorPureSpan

/-! # Compact objects over `Aᵒᵖ ⊗ B` for a finite directed `B`

Let `B` carry a directed structure. A K-projective right module `Z` over `Aᵒᵖ ⊗ B` whose
restriction `Z|_{Aᵒᵖ}` has compact image in `D(Aᵒᵖ)` is compact in `D(Aᵒᵖ ⊗ B)`
(`isCompactObject_of_kProj`). Indeed, for a `Bᵉ`-cell model `M → B` of the diagonal,
`Q Z ≅ Q(Z ⊗_B B) ≅ Q(Z ⊗_B M) ≅ Φ_Z (Q M)`, and `Φ_Z` preserves compact objects. -/

open CategoryTheory DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
open scoped TensorProduct

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k]

/-! ### Tensoring a bimodule map on the right -/

section CompRight

variable {A B C : DifferentialGradedAlgebra.{u, u} k} (N : Bimodule A B) {N₁ N₂ : Bimodule B C}

/-- `N ⊗_B g` on right modules. -/
def compTensorRightHom (g : N₁ ⟶ N₂) :
    (compTensor N N₁).rightModule ⟶ (compTensor N N₂).rightModule :=
  tensorHomOfBimoduleHom g N.rightModule

lemma compTensorRightHom_pure (g : N₁ ⟶ N₂) (x : N.rightModule.M) (y : N₁.rightModule.M) :
    (compTensorRightHom N g).toFun ((tensorPure N₁ N.rightModule).toLinearMap x y) =
      (tensorPure N₂ N.rightModule).toLinearMap x (g.rightHom.toFun y) :=
  tensorHomOfBimoduleHom_pure g N.rightModule x y

lemma compTensorRightHom_lat (g : N₁ ⟶ N₂) (a : A.A) :
    (compTensorRightHom N g).toFun ∘ₗ
        leftActionTotal A C (compTensor N N₁).rightModule (compTensor N N₁).leftAction.val a =
      leftActionTotal A C (compTensor N N₂).rightModule (compTensor N N₂).leftAction.val a ∘ₗ
        (compTensorRightHom N g).toFun := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ha, ha']
  | @homogeneous n a =>
    refine tensorObj_linearMap_ext N₁ N.rightModule _ _ fun x y ↦ ?_
    change (compTensorRightHom N g).toFun (leftActionTotal A C (compTensor N N₁).rightModule
        (compTensor N N₁).leftAction.val a ((tensorPure N₁ N.rightModule).toLinearMap x y)) =
      leftActionTotal A C (compTensor N N₂).rightModule (compTensor N N₂).leftAction.val a
        ((compTensorRightHom N g).toFun ((tensorPure N₁ N.rightModule).toLinearMap x y))
    rw [compTensor_leftActionTotal_tensorPure, compTensorRightHom_pure, compTensorRightHom_pure,
      compTensor_leftActionTotal_tensorPure]

/-- `N ⊗_B g : N ⊗_B N₁ → N ⊗_B N₂`, a map of `(A, C)`-bimodules. -/
def compTensorRight (g : N₁ ⟶ N₂) : compTensor N N₁ ⟶ compTensor N N₂ :=
  homOfLeftActionTotal A C (compTensorRightHom N g)
    (fun a y ↦ LinearMap.congr_fun (compTensorRightHom_lat N g a) y)

lemma compTensorRight_toFun (g : N₁ ⟶ N₂) :
    (compTensorRight N g).rightHom.toFun = (tensorHomOfBimoduleHom g N.rightModule).toFun := rfl

lemma compTensorRight_comp {N₃ : Bimodule B C} (g : N₁ ⟶ N₂) (g' : N₂ ⟶ N₃) :
    compTensorRight N g ≫ compTensorRight N g' = compTensorRight N (g ≫ g') :=
  Bimodule.Hom.ext (by
    change DifferentialGradedModule.Hom.comp _ _ = _
    exact (tensorHomOfBimoduleHom_comp g g' N.rightModule).symm)

lemma compTensorRight_id : compTensorRight N (𝟙 N₁) = 𝟙 _ :=
  Bimodule.Hom.ext (by
    change tensorHomOfBimoduleHom (𝟙 N₁) N.rightModule = _
    exact tensorHomOfBimoduleHom_id N₁ N.rightModule)

/-- `N ⊗_B e` for an isomorphism `e`. -/
def compTensorRightIso (e : N₁ ≅ N₂) : compTensor N N₁ ≅ compTensor N N₂ where
  hom := compTensorRight N e.hom
  inv := compTensorRight N e.inv
  hom_inv_id := by rw [compTensorRight_comp, e.hom_inv_id, compTensorRight_id]
  inv_hom_id := by rw [compTensorRight_comp, e.inv_hom_id, compTensorRight_id]

end CompRight

/-! ### The right unitor `N ⊗_B B ≅ N` -/

section Unitor

variable {A B : DifferentialGradedAlgebra.{u, u} k} (N : Bimodule A B)

/-- The right unitor `N ⊗_B B ≅ N` on right modules (Stacks 0BYX). -/
def unitorR : (compTensor N (regularRight (B.idHom))).rightModule ≅
    N.rightModule :=
  tensorRegularRightIso (B.idHom) N.rightModule ≪≫
    { hom := ⟨LinearMap.id, fun _ _ ↦ rfl, fun _ _ hx ↦ hx, rfl⟩
      inv := ⟨LinearMap.id, fun _ _ ↦ rfl, fun _ _ hx ↦ hx, rfl⟩ }

lemma unitorR_hom_pure (x : N.rightModule.M) (b : B.A) :
    (unitorR N).hom.toFun
        ((tensorPure (regularRight (B.idHom)) N.rightModule).toLinearMap
          x b) = MulOpposite.op b • x :=
  tensorRegularRightIso_hom_pure (B.idHom) N.rightModule x b

private lemma unitorR_lat_pure {n : ℤ} (a : A.grading n) (x : N.rightModule.M) (b : B.A) :
    (unitorR N).hom.toFun
        (leftActionTotal A B (compTensor N (regularRight B.idHom)).rightModule
          (compTensor N (regularRight B.idHom)).leftAction.val (a : A.A)
          ((tensorPure (regularRight B.idHom) N.rightModule).toLinearMap x b)) =
      leftActionTotal A B N.rightModule N.leftAction.val (a : A.A)
        ((unitorR N).hom.toFun ((tensorPure (regularRight B.idHom) N.rightModule).toLinearMap x b)) := by
  rw [compTensor_leftActionTotal_tensorPure N (regularRight B.idHom) a x b, unitorR_hom_pure,
    unitorR_hom_pure]
  induction b using DirectSum.Decomposition.inductionOn B.grading with
  | zero => simp
  | add c c' hc hc' => simp only [MulOpposite.op_add, add_smul, map_add, hc, hc']
  | @homogeneous q c =>
    exact (leftActionTotal_commutes A B N.rightModule N.leftAction.val N.leftAction.property
      a c x).symm

lemma unitorR_leftActionTotal (a : A.A) :
    (unitorR N).hom.toFun ∘ₗ
        leftActionTotal A B (compTensor N (regularRight (B.idHom))).rightModule
          (compTensor N (regularRight (B.idHom))).leftAction.val a =
      leftActionTotal A B N.rightModule N.leftAction.val a ∘ₗ (unitorR N).hom.toFun := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ha, ha']
  | @homogeneous n a =>
    exact tensorObj_linearMap_ext (regularRight B.idHom) N.rightModule _ _
      (unitorR_lat_pure N a)

/-- **`N ⊗_B B ≅ N`** as `(A, B)`-bimodules. -/
def compTensorRegularIso : compTensor N (regularRight (B.idHom)) ≅ N :=
  isoOfRightIso A B (unitorR N) (fun a y ↦ LinearMap.congr_fun (unitorR_leftActionTotal N a) y)

end Unitor

/-! ### The compactness criterion -/

variable {A B : DifferentialGradedAlgebra.{u, u} k}

open EnvTensor

/-- The diagonal `B` as a right module over `Bᵉ`. -/
abbrev diagMod (B : DifferentialGradedAlgebra.{u, u} k) :
    DifferentialGradedModule.{u, u, u} (tensorAlgebra B B) :=
  toTensorModule B B (regularRight (B.idHom))

/-- `Q(Z ⊗_B M) ≅ Q Z` for a quasi-isomorphism `M → B` of `Bᵉ`-modules and `Z` K-projective. -/
def tensorDiagIso (Z : DifferentialGradedModule.{u, u, u} (tensorAlgebra A B))
    (hZ : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj Z))
    {M : DifferentialGradedModule.{u, u, u} (tensorAlgebra B B)} (f : M ⟶ diagMod B)
    (hf : QuasiIso ((forgetToCochainComplex _).map f)) :
    (toDerivedCategory' _).obj (EnvCompare.T Z M) ≅ (toDerivedCategory' _).obj Z := by
  let Zb := ofTensorModule A B Z
  let g : ofTensorModule B B M ⟶ ofTensorModule B B (diagMod B) := ofTensorHom B B f
  have hZb : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj Zb.rightModule) :=
    kProj_restrict hZ
  have hg : QuasiIso ((forgetToCochainComplex B).map g.rightHom) := hf
  have hq : QuasiIso ((forgetToCochainComplex B).map (compTensorRight Zb g).rightHom) :=
    quasiIso_tensorHomOfBimoduleHom_of_leftOrthogonal g hg hZb
  let φ := (tensorFunctor A B).map (compTensorRight Zb g)
  have hφ : IsIso ((toDerivedCategory' (tensorAlgebra A B)).map φ) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ φ).2 hq
  exact @asIso _ _ _ _ ((toDerivedCategory' (tensorAlgebra A B)).map φ) hφ ≪≫
    (toDerivedCategory' _).mapIso ((tensorFunctor A B).mapIso
      (compTensorRightIso Zb (ofTensorModuleToTensorModuleIso B B _) ≪≫
        compTensorRegularIso Zb) ≪≫ toTensorModuleOfTensorModuleIso A B Z)

/-- **A K-projective module over `Aᵒᵖ ⊗ B`, `B` directed, is compact as soon as its restriction
to `Aᵒᵖ` is.** -/
theorem isCompactObject_of_kProj (DS : DirectedStructure B)
    (Z : DifferentialGradedModule.{u, u, u} (tensorAlgebra A B))
    (hZ : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj Z))
    (hc : IsCompactObject.{u} ((quasiIsomorphisms' _).Q.obj ((toHomotopyCategory _).obj (ZA Z)))) :
    IsCompactObject.{u} ((toDerivedCategory' _).obj Z) := by
  haveI : FiniteDimensional k (diagMod B).M := DS.findim
  obtain ⟨M, hM, ⟨e⟩⟩ := DS.envelope.cellObj_of_finiteDimensional (diagMod B)
  obtain ⟨f, hf⟩ := hM.exists_map_eq e.hom
  have hfq : QuasiIso ((forgetToCochainComplex _).map f) := by
    refine (isIso_q_map_toHomotopyCategory_map_iff _ f).1 ?_
    change IsIso ((toDerivedCategory' _).map f)
    rw [hf]
    infer_instance
  have h1 := isCompactObject_Φ Z (kProj_ZA hZ) hc _ hM.isCompactObject
  refine isCompactObject_of_iso ?_ h1
  exact (tensorDiagIso Z hZ f hfq).symm ≪≫
    (toDerivedCategory' _).mapIso (EnvCompare.iso Z M).symm ≪≫
    (derivedTensorObjIsoPlain (W Z) M hM.kProj).symm

/-- **A bimodule that is finite free on the left over `A` is compact over `Aᵒᵖ ⊗ B`**, for a
directed `B`. -/
theorem isCompactObject_of_leftFree (DS : DirectedStructure B) {N : Bimodule A B} {ι : Type}
    [Fintype ι] [DecidableEq ι] (h : LeftFreeData N ι) :
    IsCompactObject.{u} ((toDerivedCategory' _).obj (toTensorModule A B N)) := by
  obtain ⟨P, s, hs, hP⟩ := exists_quasiIso_leftOrthogonal_acyclic _ (toTensorModule A B N)
  have hsA : QuasiIso ((forgetToCochainComplex _).map
      ((restrictScalarsFunctor (DifferentialGradedAlgebra.tensorIncludeLeftHom (oppAlgebra A) B)).map s)) := hs
  have eA : (quasiIsomorphisms' _).Q.obj ((toHomotopyCategory _).obj (ZA P)) ≅
      (quasiIsomorphisms' _).Q.obj ((toHomotopyCategory _).obj (ZA (toTensorModule A B N))) :=
    @asIso _ _ _ _ _ ((isIso_q_map_toHomotopyCategory_map_iff _ _).2 hsA)
  have hc := isCompactObject_of_iso eA h.isCompactObject_ZA
  have e : (toDerivedCategory' _).obj P ≅ (toDerivedCategory' _).obj (toTensorModule A B N) :=
    @asIso _ _ _ _ _ ((isIso_q_map_toHomotopyCategory_map_iff _ s).2 hs)
  exact isCompactObject_of_iso e.symm (isCompactObject_of_kProj DS P hP hc)

end GorensteinSymmetry.Part4

end
