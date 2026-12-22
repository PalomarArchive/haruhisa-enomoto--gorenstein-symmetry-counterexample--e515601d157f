module

public import GorensteinSymmetry.Part23.ConnectiveReduction
public import GorensteinSymmetry.Part5.BimoduleComp
public import StacksFrontier.Algebra.DifferentialGraded.Module.Bijective

/-! # DG module constructions and shifted corners -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open GorensteinSymmetry.Part5
open scoped DirectSum TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part23

universe u

section DGModuleHelpers

variable {k : Type u} [Field k]

/-- Any morphism of right dg modules whose underlying function admits a two-sided inverse is an
isomorphism. The inverse must compute to `g` for the explicit matrix comparisons. -/
def dgModuleIsoOfBijective {B : DifferentialGradedAlgebra.{u, u} k}
    {X Y : DifferentialGradedModule.{u, u, u} B}
    (f : X ⟶ Y) (g : Y.M → X.M)
    (hleft : ∀ x, g (f.toFun x) = x) (hright : ∀ y, f.toFun (g y) = y) :
    X ≅ Y := by
  have hfinj : Function.Injective f.toFun := Function.LeftInverse.injective hleft
  let gLin : Y.M →ₗ[k] X.M :=
    { toFun := g
      map_add' := fun y₁ y₂ ↦ hfinj (by rw [map_add, hright, hright, hright])
      map_smul' := fun c y ↦ hfinj (by rw [map_smul, RingHom.id_apply, hright, hright]) }
  let gHom : Y ⟶ X :=
    { toFun := gLin
      map_smul := fun y b ↦ hfinj (by
        change f.toFun (g (MulOpposite.op b • y)) = f.toFun (MulOpposite.op b • g y)
        rw [hright, f.map_smul, hright])
      map_grading := fun _ y hy ↦ Hom.mem_grading_of_injective (f := f) hfinj (by
        change f.toFun (g y) ∈ _
        rw [hright]
        exact hy)
      map_d := LinearMap.ext fun y ↦ hfinj (by
        have hf := LinearMap.congr_fun f.map_d (g y)
        change f.toFun (X.d (g y)) = Y.d (f.toFun (g y)) at hf
        rw [hright] at hf
        change f.toFun (g (Y.d y)) = f.toFun (X.d (g y))
        rw [hright, hf]) }
  exact
    { hom := f
      inv := gHom
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hleft)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hright) }

/-- Invertibility of `derivedTensorFunctorCounit N` passes to retracts in `DifferentialGradedModule`. -/
lemma isIso_derivedTensorFunctorCounit_app_of_retract
    {A B : DifferentialGradedAlgebra.{u, u} k} (N : DifferentialGraded.Bimodule A B)
    {X Y : DifferentialGradedModule.{u, u, u} A}
    (i : X ⟶ Y) (r : Y ⟶ X) (hir : i ≫ r = 𝟙 X)
    (hY : IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj Y))) :
    IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj X)) := by
  let F := toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q ⋙ derivedTensorFunctor N
  let G := toHomotopyCategory A ⋙ tensorFunctorToDerivedCategory N
  let τ : F ⟶ G := Functor.whiskerLeft (toHomotopyCategory A) (derivedTensorFunctorCounit N)
  have hY' : IsIso (τ.app Y) := hY
  let invX : G.obj X ⟶ F.obj X := G.map i ≫ inv (τ.app Y) ≫ F.map r
  refine ⟨⟨invX, ?_, ?_⟩⟩
  · calc τ.app X ≫ invX
        = (τ.app X ≫ G.map i) ≫ inv (τ.app Y) ≫ F.map r := by simp [invX, Category.assoc]
      _ = (F.map i ≫ τ.app Y) ≫ inv (τ.app Y) ≫ F.map r := by rw [← τ.naturality i]
      _ = F.map i ≫ (τ.app Y ≫ inv (τ.app Y)) ≫ F.map r := by simp [Category.assoc]
      _ = F.map i ≫ F.map r := by rw [IsIso.hom_inv_id, Category.id_comp]
      _ = F.map (i ≫ r) := (F.map_comp i r).symm
      _ = 𝟙 (F.obj X) := by rw [hir, F.map_id]
  · calc invX ≫ τ.app X
        = G.map i ≫ inv (τ.app Y) ≫ (F.map r ≫ τ.app X) := by simp [invX, Category.assoc]
      _ = G.map i ≫ inv (τ.app Y) ≫ (τ.app Y ≫ G.map r) := by rw [τ.naturality r]
      _ = G.map i ≫ (inv (τ.app Y) ≫ τ.app Y) ≫ G.map r := by simp
      _ = G.map i ≫ G.map r := by rw [IsIso.inv_hom_id, Category.id_comp]
      _ = G.map (i ≫ r) := (G.map_comp i r).symm
      _ = 𝟙 (G.obj X) := by rw [hir, G.map_id]

/-- If `M.grading i = ⊥` (every element in degree `i` is zero), then `M.toCochainComplex.ExactAt i`. -/
lemma exactAt_of_grading_eq_zero {B : DifferentialGradedAlgebra.{u, u} k}
    (M : DifferentialGradedModule.{u, u, u} B) (i : ℤ)
    (h0 : ∀ x : M.M, x ∈ M.grading i → x = 0) :
    M.toCochainComplex.ExactAt i := by
  have hzero : IsZero (M.toCochainComplex.X i) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    exact ⟨fun x y ↦ Subtype.ext ((h0 x.1 x.2).trans (h0 y.1 y.2).symm)⟩
  exact ShortComplex.exact_of_isZero_X₂ _ hzero

/-- Build a `DifferentialGraded.Bimodule A B` from a right dg `B`-module `M` equipped with a
compatible left `A`-module structure. -/
def mkBimoduleOfLeftModule {A B : DifferentialGradedAlgebra.{u, u} k}
    (M : DifferentialGradedModule.{u, u, u} B)
    (hModA : Module A.A M.M)
    (hTower : @IsScalarTower k A.A M.M _ hModA.toSMul _)
    (hsmul_mem : ∀ (m n : ℤ) (a : A.A) (x : M.M),
      a ∈ A.grading m → x ∈ M.grading n → @SMul.smul A.A M.M hModA.toSMul a x ∈ M.grading (m + n))
    (hleibniz : ∀ (m n : ℤ) (a : A.A) (x : M.M),
      a ∈ A.grading m → x ∈ M.grading n →
        M.d (@SMul.smul A.A M.M hModA.toSMul a x) =
          @SMul.smul A.A M.M hModA.toSMul (A.d a) x +
            (m.negOnePow : ℤ) • @SMul.smul A.A M.M hModA.toSMul a (M.d x))
    (hcomm : ∀ (a : A.A) (x : M.M) (b : B.A),
      @SMul.smul A.A M.M hModA.toSMul a (MulOpposite.op b • x) =
        MulOpposite.op b • @SMul.smul A.A M.M hModA.toSMul a x) :
    DifferentialGraded.Bimodule A B :=
  letI : Module A.A M.M := hModA
  letI : IsScalarTower k A.A M.M := hTower
  let L : DifferentialGraded.LeftModule A :=
    { M := M.M
      addCommGroup := M.addCommGroup
      module := M.module
      amodule := hModA
      isScalarTower := hTower
      grading := M.grading
      decomposition := M.decomposition
      smul_mem := hsmul_mem
      d := M.d
      d_comp_d := M.d_comp_d
      d_mem := M.d_mem
      leibniz := hleibniz }
  { rightModule := M
    leftAction :=
      ⟨DifferentialGraded.LeftModule.leftAction A L M.toCochainComplex (Iso.refl _), fun n a ↦ by
        let gLin : M.M →ₗ[k] M.M :=
          { toFun := fun x ↦ a.1 • x
            map_add' := fun x y ↦ smul_add a.1 x y
            map_smul' := fun c x ↦ by
              change a.1 • (c • x) = c • (a.1 • x)
              rw [← algebraMap_smul A.A c x, ← mul_smul, ← Algebra.commutes, mul_smul,
                algebraMap_smul] }
        refine ⟨⟨gLin, fun p x hx ↦ ?_, fun b x ↦ hcomm a.1 x b⟩, fun p x ↦ rfl⟩
        have hmem := hsmul_mem n p a.1 x a.2 hx
        rwa [add_comm] at hmem⟩ }

/-- Left action of `mkBimoduleOfLeftModule` on a homogeneous element is literally `a • x`. -/
lemma mkBimoduleOfLeftModule_leftAct {A B : DifferentialGradedAlgebra.{u, u} k}
    (M : DifferentialGradedModule.{u, u, u} B)
    (hModA : Module A.A M.M)
    (hTower : @IsScalarTower k A.A M.M _ hModA.toSMul _)
    (hsmul_mem : ∀ (m n : ℤ) (a : A.A) (x : M.M),
      a ∈ A.grading m → x ∈ M.grading n → @SMul.smul A.A M.M hModA.toSMul a x ∈ M.grading (m + n))
    (hleibniz : ∀ (m n : ℤ) (a : A.A) (x : M.M),
      a ∈ A.grading m → x ∈ M.grading n →
        M.d (@SMul.smul A.A M.M hModA.toSMul a x) =
          @SMul.smul A.A M.M hModA.toSMul (A.d a) x +
            (m.negOnePow : ℤ) • @SMul.smul A.A M.M hModA.toSMul a (M.d x))
    (hcomm : ∀ (a : A.A) (x : M.M) (b : B.A),
      @SMul.smul A.A M.M hModA.toSMul a (MulOpposite.op b • x) =
        MulOpposite.op b • @SMul.smul A.A M.M hModA.toSMul a x)
    (n p : ℤ) (a : A.grading n) (x : M.grading p) :
    ((show M.grading (p + n) from
      ((mkBimoduleOfLeftModule M hModA hTower hsmul_mem hleibniz hcomm).leftAction.val.action n a).v
        p (p + n) (by omega) x) : M.M) = @SMul.smul A.A M.M hModA.toSMul a.1 x.1 := rfl

/-- The idempotent direct summand `{ x : M.M // e.toFun x = x }` of a right dg `B`-module `M`
associated to an idempotent DG endomorphism `e : M ⟶ M` (`e ≫ e = e`). -/
def idempotentSummandSubmodule {B : DifferentialGradedAlgebra.{u, u} k}
    (M : DifferentialGradedModule.{u, u, u} B) (e : M ⟶ M) : Submodule k M.M where
  carrier := { x | e.toFun x = x }
  add_mem' := fun {x y} hx hy ↦ by change e.toFun (x + y) = x + y; rw [map_add, hx, hy]
  zero_mem' := map_zero e.toFun
  smul_mem' := fun c {x} hx ↦ by change e.toFun (c • x) = c • x; rw [map_smul, hx]

/-- Right `B`-module instance on `idempotentSummandSubmodule M e`. -/
@[instance_reducible]
def idempotentSummandModule {B : DifferentialGradedAlgebra.{u, u} k}
    (M : DifferentialGradedModule.{u, u, u} B) (e : M ⟶ M) :
    Module B.Aᵐᵒᵖ (idempotentSummandSubmodule M e) where
  smul b x := ⟨b • x.1, by
    change e.toFun (b • x.1) = b • x.1
    rw [← MulOpposite.op_unop b, e.map_smul, x.2]⟩
  one_smul x := Subtype.ext (one_smul _ x.1)
  mul_smul b₁ b₂ x := Subtype.ext (mul_smul b₁ b₂ x.1)
  smul_zero b := Subtype.ext (smul_zero b)
  smul_add b x y := Subtype.ext (smul_add b x.1 y.1)
  add_smul b₁ b₂ x := Subtype.ext (add_smul b₁ b₂ x.1)
  zero_smul x := Subtype.ext (zero_smul _ x.1)

/-- Decomposition of the grading on `idempotentSummandSubmodule M e`. -/
@[instance_reducible]
def idempotentSummandDecomposition {B : DifferentialGradedAlgebra.{u, u} k}
    (M : DifferentialGradedModule.{u, u, u} B) (e : M ⟶ M) (he : e ≫ e = e) :
    DirectSum.Decomposition
      (fun n : ℤ ↦ (M.grading n).comap (idempotentSummandSubmodule M e).subtype) :=
  Grading.summand M.grading (idempotentSummandSubmodule M e) e.toFun
    (fun x ↦ LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun he) x)
    (fun _ hx ↦ hx) (fun n x hx ↦ e.map_grading n x hx)

/-- Right dg `B`-module structure on the fixed points of an idempotent DG endomorphism `e : M ⟶ M`. -/
def idempotentSummandDGModule {B : DifferentialGradedAlgebra.{u, u} k}
    (M : DifferentialGradedModule.{u, u, u} B) (e : M ⟶ M) (he : e ≫ e = e) :
    DifferentialGradedModule.{u, u, u} B where
  M := idempotentSummandSubmodule M e
  addCommGroup := inferInstance
  module := inferInstance
  rmodule := idempotentSummandModule M e
  isScalarTower := @IsScalarTower.mk k B.Aᵐᵒᵖ _ _ (idempotentSummandModule M e).toSMul _
    (fun c b x ↦ Subtype.ext (smul_assoc c b x.1))
  grading n := (M.grading n).comap (idempotentSummandSubmodule M e).subtype
  decomposition := idempotentSummandDecomposition M e he
  smul_mem n m x b hx hb := M.smul_mem n m x.1 b hx hb
  d :=
    { toFun := fun x ↦ ⟨M.d x.1, by
        change e.toFun (M.d x.1) = M.d x.1
        have hmd := LinearMap.congr_fun e.map_d x.1
        change e.toFun (M.d x.1) = M.d (e.toFun x.1) at hmd
        rw [hmd, x.2]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add M.d x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul M.d c x.1) }
  d_comp_d := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun M.d_comp_d x.1)
  d_mem n x hx := M.d_mem n x.1 hx
  leibniz n m x b hx hb := Subtype.ext (M.leibniz n m x.1 b hx hb)

/-- Inclusion of an idempotent summand into the ambient dg module. -/
def idempotentSummandIncl {B : DifferentialGradedAlgebra.{u, u} k}
    (M : DifferentialGradedModule.{u, u, u} B) (e : M ⟶ M) (he : e ≫ e = e) :
    idempotentSummandDGModule M e he ⟶ M where
  toFun := (idempotentSummandSubmodule M e).subtype
  map_smul _ _ := rfl
  map_grading _ _ hx := hx
  map_d := LinearMap.ext fun _ ↦ rfl

/-- Retraction of the ambient dg module onto its idempotent summand. -/
def idempotentSummandRetr {B : DifferentialGradedAlgebra.{u, u} k}
    (M : DifferentialGradedModule.{u, u, u} B) (e : M ⟶ M) (he : e ≫ e = e) :
    M ⟶ idempotentSummandDGModule M e he where
  toFun :=
    { toFun := fun x ↦ ⟨e.toFun x,
        LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun he) x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add e.toFun x y)
      map_smul' := fun c x ↦ Subtype.ext (map_smul e.toFun c x) }
  map_smul := fun x b ↦ Subtype.ext (e.map_smul x b)
  map_grading := fun n x hx ↦ e.map_grading n x hx
  map_d := LinearMap.ext fun x ↦ Subtype.ext (by
    exact LinearMap.congr_fun e.map_d x)

lemma idempotentSummand_incl_comp_retr {B : DifferentialGradedAlgebra.{u, u} k}
    (M : DifferentialGradedModule.{u, u, u} B) (e : M ⟶ M) (he : e ≫ e = e) :
    idempotentSummandIncl M e he ≫ idempotentSummandRetr M e he = 𝟙 _ :=
  DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ Subtype.ext x.2)

lemma isIso_derivedTensorFunctorCounit_idempotentSummand
    {A B : DifferentialGradedAlgebra.{u, u} k} (N : DifferentialGraded.Bimodule A B)
    (M : DifferentialGradedModule.{u, u, u} A) (e : M ⟶ M) (he : e ≫ e = e)
    (hM : IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj M))) :
    IsIso ((derivedTensorFunctorCounit N).app
      ((toHomotopyCategory A).obj (idempotentSummandDGModule M e he))) :=
  isIso_derivedTensorFunctorCounit_app_of_retract N
    (idempotentSummandIncl M e he) (idempotentSummandRetr M e he)
    (idempotentSummand_incl_comp_retr M e he) hM

/-- Evaluating a finite sum of `DirectSum` elements at an index distributes over the sum. -/
lemma directSum_finset_sum_apply_any {α β : Type*} [DecidableEq β] {M : β → Type*}
    [∀ b, AddCommMonoid (M b)] (s : Finset α) (f : α → ⨁ b, M b) (j : β) :
    (∑ a ∈ s, f a) j = ∑ a ∈ s, f a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, DirectSum.add_apply, ih, Finset.sum_insert ha]

/-- A finite product of right dg `B`-modules equipped with an arbitrary twisted differential `d`. -/
def twistedFinitePi {B : DifferentialGradedAlgebra.{u, u} k}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : ι → DifferentialGradedModule.{u, u, u} B)
    (d : (Π i, (X i).M) →ₗ[k] (Π i, (X i).M))
    (hd_comp : d ∘ₗ d = 0)
    (hd_mem : ∀ n x, (∀ i, x i ∈ (X i).grading n) → ∀ i, d x i ∈ (X i).grading (n + 1))
    (hd_leibniz : ∀ n m x b, (∀ i, x i ∈ (X i).grading n) → b ∈ B.grading m →
      d (MulOpposite.op b • x) =
        MulOpposite.op b • d x + (n.negOnePow : ℤ) • (MulOpposite.op (B.d b) • x)) :
    DifferentialGradedModule.{u, u, u} B := by
  let gr := Grading.pointwise (fun i ↦ (X i).grading)
  have hdecomp : DirectSum.Decomposition gr :=
    Grading.finitePi (fun i ↦ (X i).grading) (fun i ↦ (X i).decomposition)
  exact
    { M := Π i, (X i).M
      addCommGroup := inferInstance
      module := inferInstance
      rmodule := inferInstance
      isScalarTower := inferInstance
      grading := gr
      decomposition := hdecomp
      smul_mem := fun n m x b hx hb i ↦ (X i).smul_mem n m (x i) b (hx i) hb
      d := d
      d_comp_d := hd_comp
      d_mem := hd_mem
      leibniz := hd_leibniz }

/-- The untwisted finite product `Π i, X i` of right dg `B`-modules. -/
def finitePiDGModule {B : DifferentialGradedAlgebra.{u, u} k}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : ι → DifferentialGradedModule.{u, u, u} B) :
    DifferentialGradedModule.{u, u, u} B :=
  twistedFinitePi X
    { toFun := fun x i ↦ (X i).d (x i)
      map_add' := fun x y ↦ funext fun i ↦ map_add (X i).d (x i) (y i)
      map_smul' := fun c x ↦ funext fun i ↦ map_smul (X i).d c (x i) }
    (LinearMap.ext fun x ↦ funext fun i ↦ LinearMap.congr_fun (X i).d_comp_d (x i))
    (fun n x hx i ↦ (X i).d_mem n (x i) (hx i))
    (fun n m x b hx hb ↦ funext fun i ↦ (X i).leibniz n m (x i) b (hx i) hb)

/-- The finite product `finitePiDGModule X` is isomorphic to `directSumObj (fun i : ULift ι ↦ X i.down)`. -/
def finitePiIsoDirectSum {B : DifferentialGradedAlgebra.{u, u} k}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : ι → DifferentialGradedModule.{u, u, u} B) :
    finitePiDGModule X ≅ directSumObj (fun i : ULift.{u} ι ↦ X i.down) := by
  let fLin : (Π i, (X i).M) →ₗ[k] (⨁ j : ULift.{u} ι, (X j.down).M) :=
    { toFun := fun x ↦ ∑ i : ι, DirectSum.of (fun j : ULift.{u} ι ↦ (X j.down).M) ⟨i⟩ (x i)
      map_add' := fun x y ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact map_add (DirectSum.of (fun j : ULift.{u} ι ↦ (X j.down).M) ⟨i⟩) (x i) (y i)
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact map_smul (DirectSum.lof k (ULift.{u} ι) (fun j : ULift.{u} ι ↦ (X j.down).M) ⟨i⟩) c (x i) }
  have hf_eval : ∀ (x : Π i, (X i).M) (j : ι), fLin x ⟨j⟩ = x j := fun x j ↦ by
    change (∑ i : ι, DirectSum.of (fun l : ULift.{u} ι ↦ (X l.down).M) ⟨i⟩ (x i)) ⟨j⟩ = x j
    rw [directSum_finset_sum_apply_any]
    have h1 : ∀ i : ι,
        DirectSum.of (fun l : ULift.{u} ι ↦ (X l.down).M) ⟨i⟩ (x i) ⟨j⟩ =
          if i = j then x j else 0 := fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp [DirectSum.of_eq_same]
      · simp [DirectSum.of_eq_of_ne _ _ _ (by intro h; exact hij (congrArg ULift.down h).symm), hij]
    simp_rw [h1]
    simp
  let toDS (y : (directSumObj (fun i : ULift.{u} ι ↦ X i.down)).M) :
      ⨁ j : ULift.{u} ι, (X j.down).M := y
  let toPi (x : (finitePiDGModule X).M) : Π i : ι, (X i).M := x
  let fHom : finitePiDGModule X ⟶ directSumObj (fun i : ULift.{u} ι ↦ X i.down) :=
    { toFun := fLin
      map_smul := fun x b ↦ DFinsupp.ext fun ⟨j⟩ ↦ by
        change fLin (fun i ↦ MulOpposite.op b • toPi x i) ⟨j⟩ =
          MulOpposite.op b • (fLin (toPi x) ⟨j⟩)
        rw [hf_eval, hf_eval]
      map_grading := fun n x hx ↦ fun ⟨j⟩ ↦ by
        change fLin (toPi x) ⟨j⟩ ∈ (X j).grading n
        rw [hf_eval]
        exact hx j
      map_d := LinearMap.ext fun x ↦ DFinsupp.ext fun ⟨j⟩ ↦ by
        change fLin (fun i ↦ (X i).d (toPi x i)) ⟨j⟩ =
          directSumD (fun l : ULift.{u} ι ↦ X l.down) (fLin (toPi x)) ⟨j⟩
        rw [directSumD_apply, hf_eval, hf_eval] }
  refine dgModuleIsoOfBijective fHom (fun y i ↦ toDS y ⟨i⟩)
    (fun x ↦ funext fun j ↦ hf_eval (toPi x) j)
    (fun y ↦ DFinsupp.ext fun ⟨j⟩ ↦ hf_eval (fun i ↦ toDS y ⟨i⟩) j)

lemma isIso_derivedTensorFunctorCounit_finitePi
    {A B : DifferentialGradedAlgebra.{u, u} k} (N : DifferentialGraded.Bimodule A B)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : ι → DifferentialGradedModule.{u, u, u} A)
    (hX : ∀ i, IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj (X i)))) :
    IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj (finitePiDGModule X))) :=
  isIso_derivedTensorFunctorCounit_app_of_iso N (finitePiIsoDirectSum X).symm
    (isIso_derivedTensorFunctorCounit_app_directSumObj N _ (fun i ↦ hX i.down))

/-- **Triangular finite-product dévissage:** If `twistedFinitePi X d ...` is lower-triangular with
respect to a rank function `rk : ι → ℕ` (with diagonal differential `(X i).d`), and
`derivedTensorFunctorCounit N` is invertible at every `X i`, then it is invertible at the twisted
product. -/
theorem isIso_derivedTensorFunctorCounit_twistedFinitePi
    {A B : DifferentialGradedAlgebra.{u, u} k} (N : DifferentialGraded.Bimodule A B)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : ι → DifferentialGradedModule.{u, u, u} A)
    (d : (Π i, (X i).M) →ₗ[k] (Π i, (X i).M))
    (hd_comp : d ∘ₗ d = 0)
    (hd_mem : ∀ n x, (∀ i, x i ∈ (X i).grading n) → ∀ i, d x i ∈ (X i).grading (n + 1))
    (hd_leibniz : ∀ n m x a, (∀ i, x i ∈ (X i).grading n) → a ∈ A.grading m →
      d (MulOpposite.op a • x) =
        MulOpposite.op a • d x + (n.negOnePow : ℤ) • (MulOpposite.op (A.d a) • x))
    (rk : ι → ℕ)
    (htri_gt : ∀ (i j : ι) (y : (X i).M), rk i < rk j → d (Pi.single i y) j = 0)
    (htri_eq : ∀ (i j : ι) (y : (X i).M), rk i = rk j → i ≠ j → d (Pi.single i y) j = 0)
    (htri_diag : ∀ (i : ι) (y : (X i).M), d (Pi.single i y) i = (X i).d y)
    (hX : ∀ i, IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj (X i)))) :
    IsIso ((derivedTensorFunctorCounit N).app
      ((toHomotopyCategory A).obj (twistedFinitePi X d hd_comp hd_mem hd_leibniz))) := by
  let M := twistedFinitePi X d hd_comp hd_mem hd_leibniz
  have hpi_sum : ∀ (x : Π i, (X i).M), x = ∑ i : ι, Pi.single i (x i) := fun x ↦ by
    funext j; rw [Finset.sum_apply]; simp
  have hd_le : ∀ (r : ℕ) (x : Π i, (X i).M), (∀ i, r ≤ rk i → x i = 0) →
      ∀ j, r ≤ rk j → d x j = 0 := fun r x hx j hj ↦ by
    rw [hpi_sum x, map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hir : r ≤ rk i
    · rw [hx i hir, Pi.single_zero, map_zero]; rfl
    · exact htri_gt i j (x i) (by omega)
  let F : ℕ → DifferentialGradedModule.{u, u, u} A := fun r ↦
    let toPiM (x : M.M) : Π i, (X i).M := x
    let ofPiM (x : Π i, (X i).M) : M.M := x
    let p : M.M →ₗ[k] M.M :=
      { toFun := fun x ↦ ofPiM fun i ↦ if rk i < r then toPiM x i else 0
        map_add' := fun x y ↦ funext fun i ↦ by
          change (if rk i < r then toPiM x i + toPiM y i else (0 : (X i).M)) =
            (if rk i < r then toPiM x i else 0) + (if rk i < r then toPiM y i else 0)
          split_ifs <;> simp
        map_smul' := fun c x ↦ funext fun i ↦ by
          change (if rk i < r then c • toPiM x i else (0 : (X i).M)) =
            c • (if rk i < r then toPiM x i else 0)
          split_ifs <;> simp }
    let S : Submodule k M.M :=
      { carrier := { x | ∀ i, r ≤ rk i → toPiM x i = 0 }
        add_mem' := fun hx hy i hi ↦ by change toPiM _ i + toPiM _ i = 0; rw [hx i hi, hy i hi, add_zero]
        zero_mem' := fun _ _ ↦ rfl
        smul_mem' := fun c _ hx i hi ↦ by change c • toPiM _ i = 0; rw [hx i hi, smul_zero] }
    have hsm : ∀ (a : A.Aᵐᵒᵖ) (x : S), ∀ i, r ≤ rk i → toPiM (a • x.1) i = 0 := fun a x i hi ↦ by
      change a • toPiM x.1 i = 0; rw [x.2 i hi, smul_zero]
    let modA : Module A.Aᵐᵒᵖ S :=
      { smul := fun a x ↦ ⟨a • x.1, hsm a x⟩
        one_smul := fun x ↦ Subtype.ext (one_smul _ x.1)
        mul_smul := fun a₁ a₂ x ↦ Subtype.ext (mul_smul a₁ a₂ x.1)
        smul_zero := fun a ↦ Subtype.ext (smul_zero a)
        smul_add := fun a x y ↦ Subtype.ext (smul_add a x.1 y.1)
        add_smul := fun a₁ a₂ x ↦ Subtype.ext (add_smul a₁ a₂ x.1)
        zero_smul := fun x ↦ Subtype.ext (zero_smul _ x.1) }
    have htower : @IsScalarTower k A.Aᵐᵒᵖ S _ modA.toSMul _ :=
      ⟨fun c a x ↦ Subtype.ext (smul_assoc c a x.1)⟩
    have hmem_p : ∀ x, p x ∈ S := fun x i hi ↦ by
      change (if rk i < r then toPiM x i else 0) = 0; simp [show ¬ rk i < r by omega]
    have hp_eq : ∀ x : S, p x.1 = x.1 := fun x ↦ funext fun i ↦ by
      change (if rk i < r then toPiM x.1 i else 0) = toPiM x.1 i
      split_ifs with h
      · rfl
      · exact (x.2 i (by omega)).symm
    let gr : ℤ → Submodule k S := fun n ↦ (M.grading n).comap S.subtype
    have hp_gr : ∀ n x, x ∈ M.grading n → p x ∈ M.grading n := fun n x hx i ↦ by
      change (if rk i < r then toPiM x i else 0) ∈ (X i).grading n
      split_ifs
      · exact hx i
      · exact Submodule.zero_mem _
    have hdec : DirectSum.Decomposition gr :=
      Grading.summand M.grading S p hmem_p (fun x hx ↦ hp_eq ⟨x, hx⟩)
        (fun n x hx ↦ hp_gr n x hx)
    { M := S
      addCommGroup := inferInstance
      module := inferInstance
      rmodule := modA
      isScalarTower := htower
      grading := gr
      decomposition := hdec
      smul_mem := fun n m x a hx ha ↦ M.smul_mem n m x.1 a hx ha
      d :=
        { toFun := fun x ↦ ⟨ofPiM (d (toPiM x.1)), hd_le r (toPiM x.1) x.2⟩
          map_add' := fun x y ↦ Subtype.ext (map_add d (toPiM x.1) (toPiM y.1))
          map_smul' := fun c x ↦ Subtype.ext (map_smul d c (toPiM x.1)) }
      d_comp_d := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun hd_comp (toPiM x.1))
      d_mem := fun n x hx ↦ hd_mem n (toPiM x.1) hx
      leibniz := fun n m x a hx ha ↦ Subtype.ext (hd_leibniz n m (toPiM x.1) a hx ha) }
  have hF : ∀ r : ℕ, IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj (F r))) := by
    intro r
    induction r with
    | zero =>
      let e0 : F 0 ≅ finitePiDGModule (fun i : Empty ↦ Empty.elim i) :=
        dgModuleIsoOfBijective
          { toFun := 0
            map_smul := fun _ _ ↦ funext fun i ↦ Empty.elim i
            map_grading := fun _ _ _ i ↦ Empty.elim i
            map_d := LinearMap.ext fun _ ↦ funext fun i ↦ Empty.elim i }
          (fun _ ↦ 0)
          (fun x ↦ Subtype.ext (funext fun i ↦ (x.2 i (Nat.zero_le _)).symm))
          (fun _ ↦ funext fun i ↦ Empty.elim i)
      exact isIso_derivedTensorFunctorCounit_app_of_iso N e0.symm
        (isIso_derivedTensorFunctorCounit_finitePi N _ fun i ↦ Empty.elim i)
    | succ r ih =>
      let Q := finitePiDGModule (fun i : { i : ι // rk i = r } ↦ X i.1)
      let toQ (y : Q.M) : Π i : { i : ι // rk i = r }, (X i.1).M := y
      let toPiM (x : M.M) : Π i : ι, (X i).M := x
      let incl : F r ⟶ F (r + 1) :=
        { toFun :=
            { toFun := fun x ↦ ⟨x.1, fun i hi ↦ x.2 i (by omega)⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          map_smul := fun _ _ ↦ rfl
          map_grading := fun _ _ hx ↦ hx
          map_d := LinearMap.ext fun _ ↦ rfl }
      let proj : F (r + 1) ⟶ Q :=
        { toFun :=
            { toFun := fun x i ↦ toPiM x.1 i.1
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          map_smul := fun _ _ ↦ rfl
          map_grading := fun _ _ hx i ↦ hx i.1
          map_d := LinearMap.ext fun x ↦ funext fun j ↦ by
            change d (toPiM x.1) j.1 = (X j.1).d (toPiM x.1 j.1)
            rw [hpi_sum (toPiM x.1), map_sum, Finset.sum_apply]
            have hterm : ∀ i : ι, d (Pi.single i (toPiM x.1 i)) j.1 =
                if i = j.1 then (X j.1).d (toPiM x.1 j.1) else 0 := fun i ↦ by
              by_cases hij : i = j.1
              · subst hij; simp [htri_diag]
              · simp only [hij, ↓reduceIte]
                by_cases hlt : rk i < r
                · exact htri_gt i j.1 (toPiM x.1 i) (by omega)
                · by_cases heq : rk i = r
                  · exact htri_eq i j.1 (toPiM x.1 i) (by omega) hij
                  · have hxi : toPiM x.1 i = 0 := x.2 i (by omega)
                    rw [hxi, Pi.single_zero, map_zero]; rfl
            simp_rw [hterm]
            simp }
      let retr : GradedHom (F (r + 1)) (F r) :=
        { toFun :=
            { toFun := fun x ↦ ⟨fun i ↦ if rk i < r then toPiM x.1 i else 0, fun i hi ↦ by
                simp [show ¬ rk i < r by omega]⟩
              map_add' := fun x y ↦ Subtype.ext (funext fun i ↦ by
                change (if rk i < r then toPiM x.1 i + toPiM y.1 i else (0 : (X i).M)) =
                  (if rk i < r then toPiM x.1 i else 0) + (if rk i < r then toPiM y.1 i else 0)
                split_ifs <;> simp)
              map_smul' := fun c x ↦ Subtype.ext (funext fun i ↦ by
                change (if rk i < r then c • toPiM x.1 i else (0 : (X i).M)) =
                  c • (if rk i < r then toPiM x.1 i else 0)
                split_ifs <;> simp) }
          map_smul := fun x a ↦ Subtype.ext (funext fun i ↦ by
            change (if rk i < r then MulOpposite.op a • toPiM x.1 i else (0 : (X i).M)) =
              MulOpposite.op a • (if rk i < r then toPiM x.1 i else 0)
            split_ifs <;> simp)
          map_grading := fun n x hx i ↦ by
            change (if rk i < r then toPiM x.1 i else 0) ∈ (X i).grading n
            split_ifs
            · exact hx i
            · exact Submodule.zero_mem _ }
      let sec : GradedHom Q (F (r + 1)) :=
        { toFun :=
            { toFun := fun y ↦ ⟨fun i ↦ if h : rk i = r then toQ y ⟨i, h⟩ else 0, fun i hi ↦ by
                have hne : rk i ≠ r := by omega
                simp [hne]⟩
              map_add' := fun y₁ y₂ ↦ Subtype.ext (funext fun i ↦ by
                change (if h : rk i = r then toQ y₁ ⟨i, h⟩ + toQ y₂ ⟨i, h⟩ else (0 : (X i).M)) =
                  (if h : rk i = r then toQ y₁ ⟨i, h⟩ else (0 : (X i).M)) +
                  (if h : rk i = r then toQ y₂ ⟨i, h⟩ else (0 : (X i).M))
                split_ifs <;> simp)
              map_smul' := fun c y ↦ Subtype.ext (funext fun i ↦ by
                change (if h : rk i = r then c • toQ y ⟨i, h⟩ else (0 : (X i).M)) =
                  c • (if h : rk i = r then toQ y ⟨i, h⟩ else (0 : (X i).M))
                split_ifs <;> simp) }
          map_smul := fun y a ↦ Subtype.ext (funext fun i ↦ by
            change (if h : rk i = r then MulOpposite.op a • toQ y ⟨i, h⟩ else (0 : (X i).M)) =
              MulOpposite.op a • (if h : rk i = r then toQ y ⟨i, h⟩ else (0 : (X i).M))
            split_ifs <;> simp)
          map_grading := fun n y hy i ↦ by
            change (if h : rk i = r then toQ y ⟨i, h⟩ else 0) ∈ (X i).grading n
            split_ifs with h
            · exact hy ⟨i, h⟩
            · exact Submodule.zero_mem _ }
      have hadm : IsAdmissibleShortExact incl proj :=
        { injective := fun x₁ x₂ h ↦ Subtype.ext (congrArg (fun z : (F (r + 1)).M ↦ z.1) h)
          surjective := fun y ↦ ⟨sec.toFun y, funext fun j ↦ by
            change (if h : rk j.1 = r then toQ y ⟨j.1, h⟩ else 0) = toQ y j; simp [j.2]⟩
          exact := Submodule.ext fun x ↦
            ⟨fun ⟨y, hy⟩ ↦ by
              rw [← hy]; exact funext fun j ↦ y.2 j.1 (by omega),
             fun hx ↦ ⟨⟨x.1, fun i hi ↦ by
              by_cases heq : rk i = r
              · exact congrFun hx ⟨i, heq⟩
              · exact x.2 i (by omega)⟩, rfl⟩⟩
          admissibleMono := ⟨retr, fun x ↦ Subtype.ext (funext fun i ↦ by
            change (if rk i < r then toPiM x.1 i else 0) = toPiM x.1 i
            split_ifs with h
            · rfl
            · exact (x.2 i (by omega)).symm)⟩
          admissibleEpi := ⟨sec, fun y ↦ funext fun j ↦ by
            change (if h : rk j.1 = r then toQ y ⟨j.1, h⟩ else 0) = toQ y j
            simp [j.2]⟩ }
      exact isIso_derivedTensorFunctorCounit_app_middle_of_admissible N incl proj hadm ih
        (isIso_derivedTensorFunctorCounit_finitePi N _ fun i ↦ hX i.1)
  let R := Finset.univ.sup rk + 1
  let eTop : F R ≅ M :=
    dgModuleIsoOfBijective
      { toFun :=
          { toFun := fun x ↦ x.1
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        map_smul := fun _ _ ↦ rfl
        map_grading := fun _ _ hx ↦ hx
        map_d := LinearMap.ext fun _ ↦ rfl }
      (fun x ↦ ⟨x, fun i hi ↦ by
        have hle : rk i ≤ Finset.univ.sup rk := Finset.le_sup (Finset.mem_univ i)
        omega⟩)
      (fun x ↦ Subtype.ext rfl)
      (fun _ ↦ rfl)
  exact isIso_derivedTensorFunctorCounit_app_of_iso N eTop (hF R)

/-- Construct an isomorphism `(tensorCompFunctor N).obj M ≅ W` from a balanced bilinear map
`blm : BalancedBilinearMap M N W` and a `k`-linear inverse `invLin : W.M →ₗ[k] (M ⊗_A N).M`. -/
def dgModuleIsoFromBalanced {A B : DifferentialGradedAlgebra.{u, u} k}
    (N : DifferentialGraded.Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A)
    (W : DifferentialGradedModule.{u, u, u} B)
    (blm : BalancedBilinearMap M N W)
    (invLin : W.M →ₗ[k] ((tensorCompFunctor N).obj M).M)
    (hleft : ∀ (x : M.M) (y : N.rightModule.M),
      invLin (blm.toLinearMap x y) = ((tensorDGFunctor N).pure M).toLinearMap x y)
    (hright : ∀ w : W.M,
      ((tensorDGFunctor N).universal M W blm).choose.toFun (invLin w) = w) :
    (tensorCompFunctor N).obj M ≅ W := by
  let hom : (tensorCompFunctor N).obj M ⟶ W := ((tensorDGFunctor N).universal M W blm).choose
  have hhom_pure : ∀ (x : M.M) (y : N.rightModule.M),
      hom.toFun (((tensorDGFunctor N).pure M).toLinearMap x y) = blm.toLinearMap x y :=
    ((tensorDGFunctor N).universal M W blm).choose_spec.1
  let hom' : (tensorObj N M).M →ₗ[k] W.M := hom.toFun
  let inv' : W.M →ₗ[k] (tensorObj N M).M := invLin
  have hleft_all : ∀ z : ((tensorCompFunctor N).obj M).M, invLin (hom.toFun z) = z := by
    have heq : inv'.comp hom' = LinearMap.id :=
      tensorObj_linearMap_ext N M (inv'.comp hom') LinearMap.id fun x y ↦ by
        change invLin (hom.toFun (((tensorDGFunctor N).pure M).toLinearMap x y)) =
          ((tensorDGFunctor N).pure M).toLinearMap x y
        rw [hhom_pure x y, hleft x y]
    exact fun z ↦ LinearMap.congr_fun heq z
  exact dgModuleIsoOfBijective hom invLin hleft_all hright

lemma dgModuleIsoFromBalanced_hom_pure {A B : DifferentialGradedAlgebra.{u, u} k}
    (N : DifferentialGraded.Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A)
    (W : DifferentialGradedModule.{u, u, u} B)
    (blm : BalancedBilinearMap M N W)
    (invLin : W.M →ₗ[k] ((tensorCompFunctor N).obj M).M)
    (hleft : ∀ (x : M.M) (y : N.rightModule.M),
      invLin (blm.toLinearMap x y) = ((tensorDGFunctor N).pure M).toLinearMap x y)
    (hright : ∀ w : W.M,
      ((tensorDGFunctor N).universal M W blm).choose.toFun (invLin w) = w)
    (x : M.M) (y : N.rightModule.M) :
    (dgModuleIsoFromBalanced N M W blm invLin hleft hright).hom.toFun
        (((tensorDGFunctor N).pure M).toLinearMap x y) =
      blm.toLinearMap x y :=
  ((tensorDGFunctor N).universal M W blm).choose_spec.1 x y

/-- A dg module morphism admitting a degree-`0` chain section `s` and a degree-`-1` contracting
homotopy `h` with `d (h x) + h (d x) = x - s (f x)` is a quasi-isomorphism. -/
theorem quasiIso_of_chainHomotopyEquiv {B : DifferentialGradedAlgebra.{u, u} k}
    {M N : DifferentialGradedModule.{u, u, u} B} (f : M ⟶ N)
    (s : N.M →ₗ[k] M.M)
    (hs_gr : ∀ n y, y ∈ N.grading n → s y ∈ M.grading n)
    (hs_d : ∀ y, M.d (s y) = s (N.d y))
    (hfs : ∀ y, f.toFun (s y) = y)
    (h : M.M →ₗ[k] M.M)
    (hh_gr : ∀ n x, x ∈ M.grading n → h x ∈ M.grading (n - 1))
    (hh_eq : ∀ x, M.d (h x) + h (M.d x) = x - s (f.toFun x)) :
    QuasiIso ((forgetToCochainComplex B).map f) := by
  apply quasiIso_of_elementwise
  · intro n y hy hdy
    exact ⟨s y, hs_gr n y hy, by rw [hs_d, hdy, map_zero], 0, Submodule.zero_mem _,
      by rw [map_zero, hfs, sub_self]⟩
  · intro n x hx hdx w hw hdw
    refine ⟨h x + s w, add_mem (hh_gr n x hx) (hs_gr _ w hw), ?_⟩
    have he := hh_eq x
    rw [hdx, map_zero, add_zero] at he
    rw [map_add, he, hs_d, hdw, sub_add_cancel]

end DGModuleHelpers

/-! ## Shifted corners of the base change bimodule -/

section CornerBimodules

variable {k : Type u} [Field k]

/-- A degree-`0` cycle idempotent in a differential graded `k`-algebra. -/
structure DGIdem (A : DifferentialGradedAlgebra.{u, u} k) where
  val : A.A
  idem : val * val = val
  mem_zero : val ∈ A.grading 0
  d_eq_zero : A.d val = 0

/-- Push forward a degree-`0` cycle idempotent along a DGA homomorphism. -/
def DGIdem.map {A B : DifferentialGradedAlgebra.{u, u} k} (φ : A.Hom B) (p : DGIdem A) :
    DGIdem B where
  val := φ.toAlgebraHom p.val
  idem := by rw [← map_mul, p.idem]
  mem_zero := φ.map_grading 0 p.val p.mem_zero
  d_eq_zero := by rw [← φ.map_d p.val, p.d_eq_zero, map_zero]

/-- Vertex idempotent `e v` as a `DGIdem` of `T.toDGA`. -/
def FreeGradedQuiverDGA.vertexIdem (T : FreeGradedQuiverDGA k) (v : T.V) : DGIdem T.toDGA where
  val := PathAlg.e (k := k) v
  idem := by
    have h := PathAlg.e_mul_e (k := k) v v
    simp only [↓reduceIte] at h
    exact h
  mem_zero := PathAlg.e_mem_grading_zero (k := k) v
  d_eq_zero := PathAlg.gradedLeibnizExtend_e T.dGen v

/-- The degreewise sign twist `a ↦ (-1)^{deg a * c + d} • a` on a differential graded `k`-algebra. -/
def dgaSignTwist (A : DifferentialGradedAlgebra.{u, u} k) (c d : ℤ) : A.A →ₗ[k] A.A :=
  (DirectSum.toModule k ℤ A.A fun n ↦
    ((n * c + d).negOnePow : ℤ) • (A.grading n).subtype).comp
    (DirectSum.decomposeLinearEquiv A.grading).toLinearMap

lemma dgaSignTwist_of_mem {A : DifferentialGradedAlgebra.{u, u} k} (c d n : ℤ) {a : A.A}
    (ha : a ∈ A.grading n) :
    dgaSignTwist A c d a = ((n * c + d).negOnePow : ℤ) • a := by
  change (DirectSum.toModule k ℤ A.A fun r ↦
    ((r * c + d).negOnePow : ℤ) • (A.grading r).subtype) (DirectSum.decompose A.grading a) = _
  rw [DirectSum.decompose_of_mem A.grading ha]
  change (DirectSum.toModule k ℤ A.A _) (DirectSum.lof k ℤ (fun r ↦ A.grading r) n ⟨a, ha⟩) = _
  rw [DirectSum.toModule_lof]
  rfl

lemma dgaSignTwist_comp_dgaSignTwist (A : DifferentialGradedAlgebra.{u, u} k) (c₁ d₁ c₂ d₂ : ℤ)
    (a : A.A) :
    dgaSignTwist A c₁ d₁ (dgaSignTwist A c₂ d₂ a) = dgaSignTwist A (c₁ + c₂) (d₁ + d₂) a := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add a₁ a₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | @homogeneous n a =>
    rw [dgaSignTwist_of_mem c₂ d₂ n a.2, map_zsmul, dgaSignTwist_of_mem c₁ d₁ n a.2,
      dgaSignTwist_of_mem (c₁ + c₂) (d₁ + d₂) n a.2, smul_smul]
    congr 1
    rw [← Units.val_mul, ← Int.negOnePow_add]
    have hmul : (n * c₂ + d₂) + (n * c₁ + d₁) = n * (c₁ + c₂) + (d₁ + d₂) := by ring
    rw [hmul]

lemma dgaSignTwist_mem {A : DifferentialGradedAlgebra.{u, u} k} (c d n : ℤ) {a : A.A}
    (ha : a ∈ A.grading n) : dgaSignTwist A c d a ∈ A.grading n := by
  rw [dgaSignTwist_of_mem c d n ha, ← Int.cast_smul_eq_zsmul k]
  exact Submodule.smul_mem _ _ ha

/-- Pure tensor `a ᵍ⊗ₜ b` typed directly in `(baseChangeModule B_L B_R).M`. -/
def bcTmul {B_L B_R : DifferentialGradedAlgebra.{u, u} k} (a : B_L.A) (b : B_R.A) :
    (DifferentialGraded.baseChangeModule B_L B_R).M :=
  (a ᵍ⊗ₜ[k] b : B_L.grading ᵍ⊗[k] B_R.grading)

lemma bcTmul_zero_left {B_L B_R : DifferentialGradedAlgebra.{u, u} k} (b : B_R.A) :
    bcTmul (B_L := B_L) (B_R := B_R) 0 b = 0 := by
  change ((0 : B_L.A) ᵍ⊗ₜ[k] b : B_L.grading ᵍ⊗[k] B_R.grading) = 0
  simp [GradedTensorProduct.tmul]

lemma bcTmul_zero_right {B_L B_R : DifferentialGradedAlgebra.{u, u} k} (a : B_L.A) :
    bcTmul (B_L := B_L) (B_R := B_R) a 0 = 0 := by
  change (a ᵍ⊗ₜ[k] (0 : B_R.A) : B_L.grading ᵍ⊗[k] B_R.grading) = 0
  simp [GradedTensorProduct.tmul]

lemma bcTmul_add_left {B_L B_R : DifferentialGradedAlgebra.{u, u} k} (a₁ a₂ : B_L.A) (b : B_R.A) :
    bcTmul (B_L := B_L) (B_R := B_R) (a₁ + a₂) b = bcTmul a₁ b + bcTmul a₂ b := by
  change (GradedTensorProduct.of k B_L.grading B_R.grading) ((a₁ + a₂) ⊗ₜ[k] b) =
    (GradedTensorProduct.of k B_L.grading B_R.grading) (a₁ ⊗ₜ[k] b) +
      (GradedTensorProduct.of k B_L.grading B_R.grading) (a₂ ⊗ₜ[k] b)
  rw [TensorProduct.add_tmul, map_add]

lemma bcTmul_add_right {B_L B_R : DifferentialGradedAlgebra.{u, u} k} (a : B_L.A) (b₁ b₂ : B_R.A) :
    bcTmul (B_L := B_L) (B_R := B_R) a (b₁ + b₂) = bcTmul a b₁ + bcTmul a b₂ := by
  change (GradedTensorProduct.of k B_L.grading B_R.grading) (a ⊗ₜ[k] (b₁ + b₂)) =
    (GradedTensorProduct.of k B_L.grading B_R.grading) (a ⊗ₜ[k] b₁) +
      (GradedTensorProduct.of k B_L.grading B_R.grading) (a ⊗ₜ[k] b₂)
  rw [TensorProduct.tmul_add, map_add]

lemma bcTmul_smul_left {B_L B_R : DifferentialGradedAlgebra.{u, u} k} (c : k) (a : B_L.A) (b : B_R.A) :
    bcTmul (B_L := B_L) (B_R := B_R) (c • a) b = c • bcTmul a b := by
  change (GradedTensorProduct.of k B_L.grading B_R.grading) ((c • a) ⊗ₜ[k] b) =
    c • (GradedTensorProduct.of k B_L.grading B_R.grading) (a ⊗ₜ[k] b)
  rw [← TensorProduct.smul_tmul', map_smul]

lemma bcTmul_smul_right_k {B_L B_R : DifferentialGradedAlgebra.{u, u} k} (c : k) (a : B_L.A) (b : B_R.A) :
    bcTmul (B_L := B_L) (B_R := B_R) a (c • b) = c • bcTmul a b := by
  change (GradedTensorProduct.of k B_L.grading B_R.grading) (a ⊗ₜ[k] (c • b)) =
    c • (GradedTensorProduct.of k B_L.grading B_R.grading) (a ⊗ₜ[k] b)
  rw [TensorProduct.tmul_smul, map_smul]

lemma bcTmul_zsmul_left {B_L B_R : DifferentialGradedAlgebra.{u, u} k} (c : ℤ) (a : B_L.A) (b : B_R.A) :
    bcTmul (B_L := B_L) (B_R := B_R) (c • a) b = c • bcTmul a b := by
  rw [← Int.cast_smul_eq_zsmul k c a, ← Int.cast_smul_eq_zsmul k c (bcTmul a b)]
  exact bcTmul_smul_left (c : k) a b

lemma bcTmul_zsmul_right {B_L B_R : DifferentialGradedAlgebra.{u, u} k} (c : ℤ) (a : B_L.A) (b : B_R.A) :
    bcTmul (B_L := B_L) (B_R := B_R) a (c • b) = c • bcTmul a b := by
  rw [← Int.cast_smul_eq_zsmul k c b, ← Int.cast_smul_eq_zsmul k c (bcTmul a b)]
  exact bcTmul_smul_right_k (c : k) a b

lemma bcTmul_smul_right {B_L B_R : DifferentialGradedAlgebra.{u, u} k} (a : B_L.A) (b₁ b₂ : B_R.A) :
    MulOpposite.op b₂ • bcTmul (B_L := B_L) (B_R := B_R) a b₁ = bcTmul a (b₁ * b₂) :=
  baseChange_smul_tmul B_L B_R a b₁ b₂

lemma bcTmul_d {B_L B_R : DifferentialGradedAlgebra.{u, u} k} {r : ℤ} (a : B_L.grading r) (b : B_R.A) :
    (DifferentialGraded.baseChangeModule B_L B_R).d (bcTmul a.1 b) =
      bcTmul (B_L.d a.1) b + (r.negOnePow : ℤ) • bcTmul a.1 (B_R.d b) :=
  baseChange_d_tmul B_L B_R a b

lemma bcTmul_mem_grading {B_L B_R : DifferentialGradedAlgebra.{u, u} k} {r s n : ℤ}
    {a : B_L.A} {b : B_R.A} (ha : a ∈ B_L.grading r) (hb : b ∈ B_R.grading s) (h : r + s = n) :
    bcTmul a b ∈ (DifferentialGraded.baseChangeModule B_L B_R).grading n := by
  change (a ᵍ⊗ₜ[k] b : B_L.grading ᵍ⊗[k] B_R.grading) ∈ Submodule.span k _
  exact Submodule.subset_span ⟨r, s, a, b, ha, hb, h, rfl⟩

@[elab_as_elim]
lemma baseChange_induction {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {motive : (DifferentialGraded.baseChangeModule B_L B_R).M → Prop}
    (tmul : ∀ a b, motive (bcTmul a b))
    (add : ∀ z w, motive z → motive w → motive (z + w))
    (z : (DifferentialGraded.baseChangeModule B_L B_R).M) : motive z :=
  DifferentialGraded.gradedTensor_induction (X := B_L) (Y := B_R) (motive := motive) tmul add z

/-- `k`-linear lift of `f ⊗ g` on `(baseChangeModule B_L B_R).M`. -/
def gradedTensorMap {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (f : B_L.A →ₗ[k] B_L.A) (g : B_R.A →ₗ[k] B_R.A) :
    (DifferentialGraded.baseChangeModule B_L B_R).M →ₗ[k]
      (DifferentialGraded.baseChangeModule B_L B_R).M :=
  let raw : (B_L.grading ᵍ⊗[k] B_R.grading) →ₗ[k] (B_L.grading ᵍ⊗[k] B_R.grading) :=
    ((GradedTensorProduct.of k B_L.grading B_R.grading).toLinearMap.comp
      (TensorProduct.map f g)).comp
      (GradedTensorProduct.of k B_L.grading B_R.grading).symm.toLinearMap
  { toFun := fun z ↦ raw z
    map_add' := fun z w ↦ map_add raw z w
    map_smul' := fun c z ↦ map_smul raw c z }

lemma gradedTensorMap_tmul {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (f : B_L.A →ₗ[k] B_L.A) (g : B_R.A →ₗ[k] B_R.A) (a : B_L.A) (b : B_R.A) :
    gradedTensorMap f g (bcTmul a b) = bcTmul (f a) (g b) := by
  change (GradedTensorProduct.of k B_L.grading B_R.grading)
    (TensorProduct.map f g ((GradedTensorProduct.of k B_L.grading B_R.grading).symm
      ((GradedTensorProduct.of k B_L.grading B_R.grading) (a ⊗ₜ[k] b)))) = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.map_tmul]
  rfl

lemma gradedTensorMap_comp {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (f₁ f₂ : B_L.A →ₗ[k] B_L.A) (g₁ g₂ : B_R.A →ₗ[k] B_R.A)
    (z : (DifferentialGraded.baseChangeModule B_L B_R).M) :
    gradedTensorMap f₁ g₁ (gradedTensorMap f₂ g₂ z) =
      gradedTensorMap (f₁.comp f₂) (g₁.comp g₂) z := by
  refine baseChange_induction (fun a b ↦ by simp [gradedTensorMap_tmul])
    (fun z w hz hw ↦ by simp [map_add, hz, hw]) z

lemma gradedTensorMap_mem_grading {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (f : B_L.A →ₗ[k] B_L.A) (g : B_R.A →ₗ[k] B_R.A) (df dg : ℤ)
    (hf : ∀ p a, a ∈ B_L.grading p → f a ∈ B_L.grading (p + df))
    (hg : ∀ q b, b ∈ B_R.grading q → g b ∈ B_R.grading (q + dg))
    (n : ℤ) (z : (DifferentialGraded.baseChangeModule B_L B_R).M)
    (hz : z ∈ (DifferentialGraded.baseChangeModule B_L B_R).grading n) :
    gradedTensorMap f g z ∈ (DifferentialGraded.baseChangeModule B_L B_R).grading (n + df + dg) := by
  have hsub : (DifferentialGraded.baseChangeModule B_L B_R).grading n ≤
      ((DifferentialGraded.baseChangeModule B_L B_R).grading (n + df + dg)).comap
        (gradedTensorMap f g) := by
    refine Submodule.span_le.mpr ?_
    rintro y ⟨p, q, a, b, ha, hb, hpq, rfl⟩
    change gradedTensorMap f g (bcTmul a b) ∈
      (DifferentialGraded.baseChangeModule B_L B_R).grading (n + df + dg)
    rw [gradedTensorMap_tmul]
    exact bcTmul_mem_grading (hf p a ha) (hg q b hb) (by omega)
  exact hsub hz

/-- Left multiplication on `baseChangeModule B_L B_R` by `a : B_L.A`. -/
def baseChangeLeftMul {B_L B_R : DifferentialGradedAlgebra.{u, u} k} (a : B_L.A) :
    (DifferentialGraded.baseChangeModule B_L B_R).M →ₗ[k]
      (DifferentialGraded.baseChangeModule B_L B_R).M :=
  gradedTensorMap (LinearMap.mulLeft k a) LinearMap.id

@[simp] lemma baseChangeLeftMul_tmul {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (a₁ a₂ : B_L.A) (b : B_R.A) :
    baseChangeLeftMul (B_L := B_L) (B_R := B_R) a₁ (bcTmul a₂ b) = bcTmul (a₁ * a₂) b :=
  gradedTensorMap_tmul _ _ a₂ b

/-- The idempotent DG endomorphism `a ᵍ⊗ₜ b ↦ (a * p) ᵍ⊗ₜ (q * b)` of `baseChangeModule B_L B_R`. -/
def cornerIdem {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (p : DGIdem B_L) (q : DGIdem B_R) :
    DifferentialGraded.baseChangeModule B_L B_R ⟶ DifferentialGraded.baseChangeModule B_L B_R where
  toFun := gradedTensorMap (LinearMap.mulRight k p.val) (LinearMap.mulLeft k q.val)
  map_smul := fun z b' ↦
    baseChange_induction
      (fun a b ↦ by
        rw [bcTmul_smul_right, gradedTensorMap_tmul, gradedTensorMap_tmul, bcTmul_smul_right]
        simp [mul_assoc])
      (fun z w hz hw ↦ by rw [smul_add, map_add, hz, hw, map_add, smul_add]) z
  map_grading := fun n z hz ↦ by
    have h := gradedTensorMap_mem_grading (LinearMap.mulRight k p.val) (LinearMap.mulLeft k q.val) 0 0
      (fun r a ha ↦ by simpa using SetLike.mul_mem_graded ha p.mem_zero)
      (fun r b hb ↦ by simpa using SetLike.mul_mem_graded q.mem_zero hb) n z hz
    simpa using h
  map_d := LinearMap.ext fun z ↦ by
    change gradedTensorMap (LinearMap.mulRight k p.val) (LinearMap.mulLeft k q.val)
        ((DifferentialGraded.baseChangeModule B_L B_R).d z) =
      (DifferentialGraded.baseChangeModule B_L B_R).d
        (gradedTensorMap (LinearMap.mulRight k p.val) (LinearMap.mulLeft k q.val) z)
    refine baseChange_induction
      (fun a b ↦ by
        induction a using DirectSum.Decomposition.inductionOn B_L.grading with
        | zero => rw [bcTmul_zero_left, map_zero, map_zero, map_zero]
        | add a₁ a₂ h₁ h₂ => rw [bcTmul_add_left, map_add, map_add, map_add, map_add, h₁, h₂]
        | @homogeneous r a =>
          rw [bcTmul_d a b, gradedTensorMap_tmul]
          have hap : a.1 * p.val ∈ B_L.grading r := by
            simpa using SetLike.mul_mem_graded a.2 p.mem_zero
          have hdap : B_L.d (a.1 * p.val) = B_L.d a.1 * p.val := by
            have := B_L.leibniz r 0 a.1 p.val a.2 p.mem_zero
            rw [p.d_eq_zero, mul_zero, smul_zero, add_zero] at this
            exact this
          have hdqb : B_R.d (q.val * b) = q.val * B_R.d b := by
            induction b using DirectSum.Decomposition.inductionOn B_R.grading with
            | zero => simp
            | add b₁ b₂ hb₁ hb₂ => rw [mul_add, map_add, map_add, mul_add, hb₁, hb₂]
            | @homogeneous s b =>
              have := B_R.leibniz 0 s q.val b.1 q.mem_zero b.2
              rw [q.d_eq_zero, zero_mul, zero_add] at this
              simpa using this
          rw [map_add, map_zsmul, gradedTensorMap_tmul, gradedTensorMap_tmul,
            LinearMap.mulRight_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
            LinearMap.mulLeft_apply, bcTmul_d ⟨a.1 * p.val, hap⟩ (q.val * b)]
          simp [hdap, hdqb])
      (fun z w hz hw ↦ by rw [map_add, map_add, map_add, map_add, hz, hw]) z

lemma cornerIdem_idem {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (p : DGIdem B_L) (q : DGIdem B_R) :
    cornerIdem p q ≫ cornerIdem p q = cornerIdem p q := by
  apply DifferentialGradedModule.Hom.ext
  apply LinearMap.ext
  intro z
  change gradedTensorMap _ _ (gradedTensorMap _ _ z) = gradedTensorMap _ _ z
  rw [gradedTensorMap_comp]
  have hf : (LinearMap.mulRight k p.val).comp (LinearMap.mulRight k p.val) =
      LinearMap.mulRight k p.val := by
    ext a; change (a * p.val) * p.val = a * p.val; rw [mul_assoc, p.idem]
  have hg : (LinearMap.mulLeft k q.val).comp (LinearMap.mulLeft k q.val) =
      LinearMap.mulLeft k q.val := by
    ext b; change q.val * (q.val * b) = q.val * b; rw [← mul_assoc, q.idem]
  rw [hf, hg]

/-- The unshifted corner right dg `B_R`-module `(B_L · p) ᵍ⊗[k] (q · B_R)`. -/
def cornerMod {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (p : DGIdem B_L) (q : DGIdem B_R) : DifferentialGradedModule.{u, u, u} B_R :=
  idempotentSummandDGModule (DifferentialGraded.baseChangeModule B_L B_R)
    (cornerIdem p q) (cornerIdem_idem p q)

lemma isIso_derivedTensorFunctorCounit_cornerMod
    {B_L B_R C : DifferentialGradedAlgebra.{u, u} k}
    (p : DGIdem B_L) (q : DGIdem B_R) (N : DifferentialGraded.Bimodule B_R C) :
    IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory B_R).obj (cornerMod p q))) :=
  isIso_derivedTensorFunctorCounit_idempotentSummand N _ _ _
    (isIso_derivedTensorFunctorCounit_baseChangeModule B_L B_R C N)

/-- Pure tensor `(a * p) ᵍ⊗ₜ (q * b)` inside `cornerMod p q`. -/
def cornerTmul {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (p : DGIdem B_L) (q : DGIdem B_R) (a : B_L.A) (b : B_R.A) : (cornerMod p q).M :=
  ⟨bcTmul (a * p.val) (q.val * b), by
    change gradedTensorMap (LinearMap.mulRight k p.val) (LinearMap.mulLeft k q.val)
      (bcTmul (a * p.val) (q.val * b)) = _
    rw [gradedTensorMap_tmul, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
      mul_assoc, p.idem, ← mul_assoc, q.idem]⟩

lemma cornerTmul_mem_grading {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (p : DGIdem B_L) (q : DGIdem B_R) {r s : ℤ} {a : B_L.A} {b : B_R.A}
    (ha : a ∈ B_L.grading r) (hb : b ∈ B_R.grading s) :
    cornerTmul p q a b ∈ (cornerMod p q).grading (r + s) :=
  bcTmul_mem_grading (by simpa using SetLike.mul_mem_graded ha p.mem_zero)
    (by simpa using SetLike.mul_mem_graded q.mem_zero hb) rfl

/-- The twisted differential `a ⊗ b ↦ da ⊗ b + (-1)^{deg a + m} a ⊗ db` on `baseChangeModule B_L B_R`. -/
def baseChangeShiftedD (B_L B_R : DifferentialGradedAlgebra.{u, u} k) (m : ℤ) :
    (DifferentialGraded.baseChangeModule B_L B_R).M →ₗ[k]
      (DifferentialGraded.baseChangeModule B_L B_R).M :=
  gradedTensorMap B_L.d LinearMap.id + gradedTensorMap (dgaSignTwist B_L 1 m) B_R.d

lemma baseChangeShiftedD_tmul {B_L B_R : DifferentialGradedAlgebra.{u, u} k} (m : ℤ)
    {r : ℤ} (a : B_L.grading r) (b : B_R.A) :
    baseChangeShiftedD B_L B_R m (bcTmul a.1 b) =
      bcTmul (B_L.d a.1) b + ((r + m).negOnePow : ℤ) • bcTmul a.1 (B_R.d b) := by
  change gradedTensorMap B_L.d LinearMap.id (bcTmul a.1 b) +
      gradedTensorMap (dgaSignTwist B_L 1 m) B_R.d (bcTmul a.1 b) = _
  rw [gradedTensorMap_tmul, gradedTensorMap_tmul, LinearMap.id_apply,
    dgaSignTwist_of_mem 1 m r a.2, bcTmul_zsmul_left]
  have hmul : r * 1 + m = r + m := by ring
  rw [hmul]

lemma baseChangeShiftedD_idem {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (p : DGIdem B_L) (q : DGIdem B_R) (m : ℤ) (z : (cornerMod p q).M) :
    (cornerIdem p q).toFun (baseChangeShiftedD B_L B_R m z.1) = baseChangeShiftedD B_L B_R m z.1 := by
  have hcomm : ∀ w, (cornerIdem p q).toFun (baseChangeShiftedD B_L B_R m w) =
      baseChangeShiftedD B_L B_R m ((cornerIdem p q).toFun w) := fun w ↦
    baseChange_induction
      (fun a b ↦ by
        induction a using DirectSum.Decomposition.inductionOn B_L.grading with
        | zero => rw [bcTmul_zero_left, map_zero, map_zero, map_zero]
        | add a₁ a₂ h₁ h₂ => rw [bcTmul_add_left, map_add, map_add, map_add, map_add, h₁, h₂]
        | @homogeneous r a =>
          have hap : a.1 * p.val ∈ B_L.grading r := by
            simpa using SetLike.mul_mem_graded a.2 p.mem_zero
          have hdap : B_L.d (a.1 * p.val) = B_L.d a.1 * p.val := by
            have := B_L.leibniz r 0 a.1 p.val a.2 p.mem_zero
            rw [p.d_eq_zero, mul_zero, smul_zero, add_zero] at this
            exact this
          have hdqb : B_R.d (q.val * b) = q.val * B_R.d b := by
            induction b using DirectSum.Decomposition.inductionOn B_R.grading with
            | zero => simp
            | add b₁ b₂ hb₁ hb₂ => rw [mul_add, map_add, map_add, mul_add, hb₁, hb₂]
            | @homogeneous s b =>
              have := B_R.leibniz 0 s q.val b.1 q.mem_zero b.2
              rw [q.d_eq_zero, zero_mul, zero_add] at this
              simpa using this
          rw [baseChangeShiftedD_tmul m a b]
          change gradedTensorMap _ _ _ = baseChangeShiftedD B_L B_R m (gradedTensorMap _ _ _)
          rw [map_add, map_zsmul, gradedTensorMap_tmul, gradedTensorMap_tmul,
            gradedTensorMap_tmul, LinearMap.mulRight_apply, LinearMap.mulRight_apply,
            LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
            baseChangeShiftedD_tmul m ⟨a.1 * p.val, hap⟩ (q.val * b), hdap, hdqb])
      (fun w₁ w₂ h₁ h₂ ↦ by rw [map_add, map_add, map_add, map_add, h₁, h₂]) w
  rw [hcomm z.1, z.2]

lemma baseChangeShiftedD_sq {B_L B_R : DifferentialGradedAlgebra.{u, u} k} (m : ℤ)
    (w : (DifferentialGraded.baseChangeModule B_L B_R).M) :
    baseChangeShiftedD B_L B_R m (baseChangeShiftedD B_L B_R m w) = 0 :=
  baseChange_induction
    (fun a b ↦ by
      induction a using DirectSum.Decomposition.inductionOn B_L.grading with
      | zero => rw [bcTmul_zero_left, map_zero, map_zero]
      | add a₁ a₂ h₁ h₂ => rw [bcTmul_add_left, map_add, map_add, h₁, h₂, add_zero]
      | @homogeneous r a =>
        rw [baseChangeShiftedD_tmul m a b, map_add, map_zsmul,
          baseChangeShiftedD_tmul m ⟨B_L.d a.1, B_L.d_mem r a.1 a.2⟩ b,
          baseChangeShiftedD_tmul m a (B_R.d b)]
        have hdL : B_L.d (B_L.d a.1) = 0 := LinearMap.congr_fun B_L.d_comp_d a.1
        have hdR : B_R.d (B_R.d b) = 0 := LinearMap.congr_fun B_R.d_comp_d b
        rw [hdL, hdR, bcTmul_zero_left, bcTmul_zero_right, zero_add, smul_zero, add_zero]
        have hsign : ((r + 1 + m).negOnePow : ℤ) + ((r + m).negOnePow : ℤ) = 0 := by
          have h1 : r + 1 + m = (r + m) + 1 := by ring
          rw [h1, Int.negOnePow_succ, Units.val_neg]; omega
        rw [← add_smul, hsign, zero_smul])
    (fun w₁ w₂ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂, add_zero]) w

lemma baseChangeShiftedD_mem {B_L B_R : DifferentialGradedAlgebra.{u, u} k} (m n : ℤ)
    (w : (DifferentialGraded.baseChangeModule B_L B_R).M)
    (hw : w ∈ (DifferentialGraded.baseChangeModule B_L B_R).grading n) :
    baseChangeShiftedD B_L B_R m w ∈ (DifferentialGraded.baseChangeModule B_L B_R).grading (n + 1) := by
  change gradedTensorMap B_L.d LinearMap.id w +
      gradedTensorMap (dgaSignTwist B_L 1 m) B_R.d w ∈ _
  refine Submodule.add_mem _ ?_ ?_
  · have h := gradedTensorMap_mem_grading B_L.d LinearMap.id 1 0
      (fun r a ha ↦ B_L.d_mem r a ha) (fun s b hb ↦ by simpa using hb) n w hw
    simpa using h
  · have h := gradedTensorMap_mem_grading (dgaSignTwist B_L 1 m) B_R.d 0 1
      (fun r a ha ↦ by simpa using dgaSignTwist_mem 1 m r ha)
      (fun s b hb ↦ B_R.d_mem s b hb) n w hw
    simpa using h

lemma baseChangeShiftedD_leibniz {B_L B_R : DifferentialGradedAlgebra.{u, u} k} (m n s : ℤ)
    (w : (DifferentialGraded.baseChangeModule B_L B_R).M) (b' : B_R.A)
    (hw : w ∈ (DifferentialGraded.baseChangeModule B_L B_R).grading (n - m)) (hb' : b' ∈ B_R.grading s) :
    baseChangeShiftedD B_L B_R m (MulOpposite.op b' • w) =
      MulOpposite.op b' • baseChangeShiftedD B_L B_R m w +
        (n.negOnePow : ℤ) • (MulOpposite.op (B_R.d b') • w) := by
  have hsub : (DifferentialGraded.baseChangeModule B_L B_R).grading (n - m) ≤
      { carrier := { w | baseChangeShiftedD B_L B_R m (MulOpposite.op b' • w) =
          MulOpposite.op b' • baseChangeShiftedD B_L B_R m w +
            (n.negOnePow : ℤ) • (MulOpposite.op (B_R.d b') • w) }
        add_mem' := fun {w₁ w₂} h₁ h₂ ↦ by
          show baseChangeShiftedD B_L B_R m (MulOpposite.op b' • (w₁ + w₂)) = _
          rw [smul_add, map_add, h₁, h₂, map_add, smul_add, smul_add, smul_add]; abel
        zero_mem' := by simp
        smul_mem' := fun c {w} hw ↦ by
          show baseChangeShiftedD B_L B_R m (MulOpposite.op b' • (c • w)) = _
          rw [smul_comm (MulOpposite.op b') c, map_smul, hw, smul_add, map_smul,
            smul_comm c (MulOpposite.op b'), smul_comm c (n.negOnePow : ℤ),
            smul_comm c (MulOpposite.op (B_R.d b'))] } := by
    refine Submodule.span_le.mpr ?_
    rintro y ⟨r, t, a, b, ha, hb, hrt, rfl⟩
    show baseChangeShiftedD B_L B_R m (MulOpposite.op b' • bcTmul a b) =
      MulOpposite.op b' • baseChangeShiftedD B_L B_R m (bcTmul a b) +
        (n.negOnePow : ℤ) • (MulOpposite.op (B_R.d b') • bcTmul a b)
    rw [bcTmul_smul_right, baseChangeShiftedD_tmul m ⟨a, ha⟩ (b * b'),
      baseChangeShiftedD_tmul m ⟨a, ha⟩ b, B_R.leibniz t s b b' hb hb',
      bcTmul_add_right, bcTmul_zsmul_right, smul_add, smul_smul, smul_add,
      smul_comm (MulOpposite.op b') ((r + m).negOnePow : ℤ),
      bcTmul_smul_right, bcTmul_smul_right, bcTmul_smul_right]
    have hsign : ((r + m).negOnePow : ℤ) * (t.negOnePow : ℤ) = (n.negOnePow : ℤ) := by
      have hrt' : r + m + t = n := by omega
      rw [← Units.val_mul, ← Int.negOnePow_add, hrt']
    rw [hsign]
    abel
  exact hsub hw

/-- Decomposition of `(cornerMod p q).grading (· - m)`. -/
@[instance_reducible]
def shiftedCornerDecomposition {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (p : DGIdem B_L) (q : DGIdem B_R) (m : ℤ) :
    DirectSum.Decomposition (fun n : ℤ ↦ (cornerMod p q).grading (n - m)) := by
  let e : ℤ ≃ ℤ := Equiv.subRight m
  have h : DirectSum.IsInternal ((cornerMod p q).grading ∘ e) := by
    have h0 := DirectSum.Decomposition.isInternal (cornerMod p q).grading
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h0 ⊢
    exact ⟨h0.1.comp e.injective, by rw [← h0.2]; exact e.iSup_comp (g := (cornerMod p q).grading)⟩
  exact (show DirectSum.IsInternal (fun n : ℤ ↦ (cornerMod p q).grading (n - m)) from h).chooseDecomposition

/-- The shifted corner right dg `B_R`-module `(B_L · p) ᵍ⊗[k] (q · B_R)` with `1 ⊗ 1` in degree `m`,
untwisted left `B_L`-action, untwisted right `B_R`-action, and differential
`d(a ⊗ b) = (da) ⊗ b + (-1)^{deg a + m} a ⊗ (db)`. -/
def shiftedCornerMod {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (p : DGIdem B_L) (q : DGIdem B_R) (m : ℤ) : DifferentialGradedModule.{u, u, u} B_R where
  M := (cornerMod p q).M
  addCommGroup := (cornerMod p q).addCommGroup
  module := (cornerMod p q).module
  rmodule := (cornerMod p q).rmodule
  isScalarTower := (cornerMod p q).isScalarTower
  grading n := (cornerMod p q).grading (n - m)
  decomposition := shiftedCornerDecomposition p q m
  smul_mem n s x b hx hb := by
    have := (cornerMod p q).smul_mem (n - m) s x b hx hb
    have hrel : (n - m) + s = (n + s) - m := by omega
    rwa [hrel] at this
  d :=
    { toFun := fun x ↦ ⟨baseChangeShiftedD B_L B_R m x.1, baseChangeShiftedD_idem p q m x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (baseChangeShiftedD B_L B_R m) x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (baseChangeShiftedD B_L B_R m) c x.1) }
  d_comp_d := LinearMap.ext fun x ↦ Subtype.ext (baseChangeShiftedD_sq m x.1)
  d_mem n x hx := by
    have := baseChangeShiftedD_mem m (n - m) x.1 hx
    have hrel : (n - m) + 1 = (n + 1) - m := by omega
    rwa [hrel] at this
  leibniz n s x b' hx hb' := Subtype.ext (baseChangeShiftedD_leibniz m n s x.1 b' hx hb')

/-- The shifted corner module `shiftedCornerMod p q m` is isomorphic as a right dg `B_R`-module to
`shift (cornerMod p q) (-m)` via the involution `a ᵍ⊗ₜ b ↦ (-1)^{deg a * m} (a ᵍ⊗ₜ b)`. -/
def shiftedCornerIso {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (p : DGIdem B_L) (q : DGIdem B_R) (m : ℤ) :
    shiftedCornerMod p q m ≅ DifferentialGradedModule.shift (cornerMod p q) (-m) := by
  let ψ : (DifferentialGraded.baseChangeModule B_L B_R).M →ₗ[k]
      (DifferentialGraded.baseChangeModule B_L B_R).M :=
    gradedTensorMap (dgaSignTwist B_L m 0) LinearMap.id
  have hψ_idem : ∀ z : (cornerMod p q).M, (cornerIdem p q).toFun (ψ z.1) = ψ z.1 := fun z ↦ by
    have hcomm : ∀ w, (cornerIdem p q).toFun (ψ w) = ψ ((cornerIdem p q).toFun w) := fun w ↦
      baseChange_induction
        (fun a b ↦ by
          change gradedTensorMap _ _ (gradedTensorMap _ _ _) = gradedTensorMap _ _ (gradedTensorMap _ _ _)
          rw [gradedTensorMap_tmul, gradedTensorMap_tmul, gradedTensorMap_tmul, gradedTensorMap_tmul]
          congr 1
          induction a using DirectSum.Decomposition.inductionOn B_L.grading with
          | zero => simp
          | add a₁ a₂ h₁ h₂ => simp [map_add, h₁, h₂]
          | @homogeneous r a =>
            have hap : a.1 * p.val ∈ B_L.grading r := by
              simpa using SetLike.mul_mem_graded a.2 p.mem_zero
            simp [dgaSignTwist_of_mem m 0 r a.2, dgaSignTwist_of_mem m 0 r hap, mul_assoc])
        (fun w₁ w₂ h₁ h₂ ↦ by rw [map_add, map_add, map_add, map_add, h₁, h₂]) w
    rw [hcomm z.1, z.2]
  have hψ_invol : ∀ w, ψ (ψ w) = w := fun w ↦
    baseChange_induction
      (fun a b ↦ by
        rw [gradedTensorMap_tmul, gradedTensorMap_tmul, LinearMap.id_apply, LinearMap.id_apply,
          dgaSignTwist_comp_dgaSignTwist]
        induction a using DirectSum.Decomposition.inductionOn B_L.grading with
        | zero => simp [bcTmul_zero_left]
        | add a₁ a₂ h₁ h₂ => rw [map_add, bcTmul_add_left, bcTmul_add_left, h₁, h₂]
        | @homogeneous r a =>
          rw [dgaSignTwist_of_mem (m + m) (0 + 0) r a.2]
          have hev : ((r * (m + m) + (0 + 0)).negOnePow : ℤ) = 1 := by
            have h2 : r * (m + m) + (0 + 0) = (r * m) + (r * m) := by ring
            rw [h2, Int.negOnePow_add, Int.units_mul_self]; rfl
          rw [hev, one_smul])
      (fun w₁ w₂ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂]) w
  let fHom : shiftedCornerMod p q m ⟶ DifferentialGradedModule.shift (cornerMod p q) (-m) :=
    { toFun :=
        { toFun := fun z ↦ ⟨ψ z.1, hψ_idem z⟩
          map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add ψ z₁.1 z₂.1)
          map_smul' := fun c z ↦ Subtype.ext (map_smul ψ c z.1) }
      map_smul := fun z b' ↦ Subtype.ext (by
        change ψ (MulOpposite.op b' • z.1) = MulOpposite.op b' • ψ z.1
        refine baseChange_induction
          (fun a b ↦ by
            rw [bcTmul_smul_right, gradedTensorMap_tmul, gradedTensorMap_tmul,
              bcTmul_smul_right]; rfl)
          (fun w₁ w₂ h₁ h₂ ↦ by rw [smul_add, map_add, h₁, h₂, map_add, smul_add]) z.1)
      map_grading := fun n z hz ↦ by
        have h := gradedTensorMap_mem_grading (dgaSignTwist B_L m 0) LinearMap.id 0 0
          (fun r a ha ↦ by simpa using dgaSignTwist_mem m 0 r ha)
          (fun s b hb ↦ by simpa using hb) (n - m) z.1 hz
        have hrel : (n - m) + 0 + 0 = n + -m := by omega
        rwa [hrel] at h
      map_d := LinearMap.ext fun z ↦ Subtype.ext (by
        change ψ (baseChangeShiftedD B_L B_R m z.1) =
          ((-m).negOnePow : ℤ) • (DifferentialGraded.baseChangeModule B_L B_R).d (ψ z.1)
        refine baseChange_induction
          (fun a b ↦ by
            induction a using DirectSum.Decomposition.inductionOn B_L.grading with
            | zero => rw [bcTmul_zero_left, map_zero, map_zero, map_zero, smul_zero]
            | add a₁ a₂ h₁ h₂ =>
              rw [bcTmul_add_left, map_add, map_add, map_add, map_add, smul_add, h₁, h₂]
            | @homogeneous r a =>
              rw [baseChangeShiftedD_tmul m a b, map_add, map_zsmul,
                gradedTensorMap_tmul, gradedTensorMap_tmul, gradedTensorMap_tmul,
                LinearMap.id_apply, LinearMap.id_apply,
                dgaSignTwist_of_mem m 0 (r + 1) (B_L.d_mem r a.1 a.2),
                dgaSignTwist_of_mem m 0 r a.2,
                bcTmul_zsmul_left, bcTmul_zsmul_left, bcTmul_zsmul_left,
                map_zsmul, bcTmul_d a b, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
                smul_smul]
              congr 1
              · congr 1
                rw [← Units.val_mul, Int.negOnePow_neg, ← Int.negOnePow_add]
                have hpar : (r + 1) * m + 0 = m + (r * m + 0) := by ring
                rw [hpar]
              · congr 1
                rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, Int.negOnePow_neg,
                  ← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add]
                have hpar : r + m + (r * m + 0) = m + (r * m + 0) + r := by ring
                rw [hpar])
          (fun w₁ w₂ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂, map_add, map_add, smul_add]) z.1) }
  exact dgModuleIsoOfBijective fHom (fun z ↦ ⟨ψ z.1, hψ_idem z⟩)
    (fun z ↦ Subtype.ext (hψ_invol z.1)) (fun z ↦ Subtype.ext (hψ_invol z.1))

lemma isIso_derivedTensorFunctorCounit_shiftedCornerMod
    {B_L B_R C : DifferentialGradedAlgebra.{u, u} k}
    (p : DGIdem B_L) (q : DGIdem B_R) (m : ℤ) (N : DifferentialGraded.Bimodule B_R C) :
    IsIso ((derivedTensorFunctorCounit N).app
      ((toHomotopyCategory B_R).obj (shiftedCornerMod p q m))) :=
  isIso_derivedTensorFunctorCounit_app_of_iso N (shiftedCornerIso p q m).symm
    (isIso_derivedTensorFunctorCounit_app_shiftObj N (cornerMod p q) (-m)
      (isIso_derivedTensorFunctorCounit_cornerMod p q N))

lemma baseChangeLeftMul_idem {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (p : DGIdem B_L) (q : DGIdem B_R) (a : B_L.A) (z : (cornerMod p q).M) :
    (cornerIdem p q).toFun (baseChangeLeftMul a z.1) = baseChangeLeftMul a z.1 := by
  have hcomm : ∀ w, (cornerIdem p q).toFun (baseChangeLeftMul a w) =
      baseChangeLeftMul a ((cornerIdem p q).toFun w) := fun w ↦
    baseChange_induction
      (fun a₂ b ↦ by
        change gradedTensorMap _ _ (baseChangeLeftMul a (bcTmul a₂ b)) =
          baseChangeLeftMul a (gradedTensorMap _ _ (bcTmul a₂ b))
        rw [baseChangeLeftMul_tmul, gradedTensorMap_tmul, gradedTensorMap_tmul,
          baseChangeLeftMul_tmul]
        simp [mul_assoc])
      (fun w₁ w₂ h₁ h₂ ↦ by rw [map_add, map_add, map_add, map_add, h₁, h₂]) w
  rw [hcomm z.1, z.2]

/-- Left `B_L`-module instance on `(cornerMod p q).M`. -/
@[instance_reducible]
def cornerLeftModule {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (p : DGIdem B_L) (q : DGIdem B_R) : Module B_L.A (cornerMod p q).M where
  smul a z := ⟨baseChangeLeftMul a z.1, baseChangeLeftMul_idem p q a z⟩
  one_smul z := Subtype.ext (by
    change baseChangeLeftMul (1 : B_L.A) z.1 = z.1
    exact baseChange_induction (fun a b ↦ by simp)
      (fun w₁ w₂ h₁ h₂ ↦ by rw [map_add, h₁, h₂]) z.1)
  mul_smul a₁ a₂ z := Subtype.ext (by
    change baseChangeLeftMul (a₁ * a₂) z.1 = baseChangeLeftMul a₁ (baseChangeLeftMul a₂ z.1)
    exact baseChange_induction (fun a b ↦ by simp [mul_assoc])
      (fun w₁ w₂ h₁ h₂ ↦ by rw [map_add, map_add, map_add, h₁, h₂]) z.1)
  smul_zero a := Subtype.ext (map_zero (baseChangeLeftMul a))
  smul_add a z₁ z₂ := Subtype.ext (map_add (baseChangeLeftMul a) z₁.1 z₂.1)
  add_smul a₁ a₂ z := Subtype.ext (by
    change baseChangeLeftMul (a₁ + a₂) z.1 = baseChangeLeftMul a₁ z.1 + baseChangeLeftMul a₂ z.1
    exact baseChange_induction (fun a b ↦ by simp [add_mul, bcTmul_add_left])
      (fun w₁ w₂ h₁ h₂ ↦ by rw [map_add, map_add, map_add, h₁, h₂]; abel) z.1)
  zero_smul z := Subtype.ext (by
    change baseChangeLeftMul (0 : B_L.A) z.1 = 0
    exact baseChange_induction (fun a b ↦ by simp [bcTmul_zero_left])
      (fun w₁ w₂ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero]) z.1)

lemma cornerLeftModule_isScalarTower {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (p : DGIdem B_L) (q : DGIdem B_R) :
    @IsScalarTower k B_L.A (cornerMod p q).M _ (cornerLeftModule p q).toSMul _ :=
  @IsScalarTower.mk k B_L.A (cornerMod p q).M _ (cornerLeftModule p q).toSMul _
    (fun c a z ↦ Subtype.ext (by
      change baseChangeLeftMul (c • a) z.1 = c • baseChangeLeftMul a z.1
      exact baseChange_induction (fun a₂ b ↦ by simp [bcTmul_smul_left])
        (fun w₁ w₂ h₁ h₂ ↦ by rw [map_add, map_add, smul_add, h₁, h₂]) z.1))

/-- Untwisted left `B_L`-module structure on `shiftedCornerMod p q m`. -/
def shiftedCornerLeftMod {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (p : DGIdem B_L) (q : DGIdem B_R) (m : ℤ) : DifferentialGraded.LeftModule B_L where
  M := (cornerMod p q).M
  addCommGroup := (cornerMod p q).addCommGroup
  module := (cornerMod p q).module
  amodule := cornerLeftModule p q
  isScalarTower := cornerLeftModule_isScalarTower p q
  grading := (shiftedCornerMod p q m).grading
  decomposition := (shiftedCornerMod p q m).decomposition
  smul_mem r n a z ha hz := by
    have h := gradedTensorMap_mem_grading (LinearMap.mulLeft k a) LinearMap.id r 0
      (fun s a₂ ha₂ ↦ by simpa [add_comm] using SetLike.mul_mem_graded ha ha₂)
      (fun t b hb ↦ by simpa using hb) (n - m) z.1 hz
    have hrel : (n - m) + r + 0 = (r + n) - m := by omega
    rwa [hrel] at h
  d := (shiftedCornerMod p q m).d
  d_comp_d := (shiftedCornerMod p q m).d_comp_d
  d_mem := (shiftedCornerMod p q m).d_mem
  leibniz r n a z ha _ := Subtype.ext (by
    change baseChangeShiftedD B_L B_R m (baseChangeLeftMul a z.1) =
      baseChangeLeftMul (B_L.d a) z.1 + (r.negOnePow : ℤ) • baseChangeLeftMul a
        (baseChangeShiftedD B_L B_R m z.1)
    refine baseChange_induction
      (fun a₂ b ↦ by
        induction a₂ using DirectSum.Decomposition.inductionOn B_L.grading with
        | zero => rw [bcTmul_zero_left, map_zero, map_zero, map_zero, map_zero, smul_zero, add_zero]
        | add x₁ x₂ h₁ h₂ =>
          rw [bcTmul_add_left, map_add, map_add, map_add, map_add, map_add, smul_add, h₁, h₂]; abel
        | @homogeneous s x =>
          have hax : a * x.1 ∈ B_L.grading (r + s) := SetLike.mul_mem_graded ha x.2
          rw [baseChangeLeftMul_tmul, baseChangeShiftedD_tmul m ⟨a * x.1, hax⟩ b,
            baseChangeShiftedD_tmul m x b, map_add, map_zsmul,
            baseChangeLeftMul_tmul, baseChangeLeftMul_tmul, baseChangeLeftMul_tmul,
            B_L.leibniz r s a x.1 ha x.2, bcTmul_add_left, bcTmul_zsmul_left,
            smul_add, smul_smul, add_assoc]
          congr 2
          rw [← Units.val_mul, ← Int.negOnePow_add]
          have hrel : r + s + m = r + (s + m) := by ring
          rw [hrel])
      (fun w₁ w₂ h₁ h₂ ↦ by
        rw [map_add, map_add, map_add, map_add, map_add, smul_add, h₁, h₂]; abel) z.1)

/-- Swap `k`-linear map from `B_L ᵍ⊗ A₀` to `A₀ ᵍ⊗ B_L^{opp}` twisting `B_L` by `(-1)^{deg a * m}`. -/
def oppSwapLin (B_L : DifferentialGradedAlgebra.{u, u} k) (A₀ : Type u) [Ring A₀] [Algebra k A₀]
    (m : ℤ) :
    (DifferentialGraded.baseChangeModule B_L (DifferentialGradedAlgebra.degreeZero k A₀)).M →ₗ[k]
      (DifferentialGraded.baseChangeModule (DifferentialGradedAlgebra.degreeZero k A₀)
        (oppAlgebra B_L)).M :=
  let opE := (DifferentialGradedAlgebra.opposite k B_L).equiv
  let raw : (B_L.grading ᵍ⊗[k] (DifferentialGradedAlgebra.degreeZero k A₀).grading) →ₗ[k]
      ((DifferentialGradedAlgebra.degreeZero k A₀).grading ᵍ⊗[k] (oppAlgebra B_L).grading) :=
    ((GradedTensorProduct.of k (DifferentialGradedAlgebra.degreeZero k A₀).grading
        (oppAlgebra B_L).grading).toLinearMap.comp
      ((TensorProduct.comm k (oppAlgebra B_L).A A₀).toLinearMap.comp
        (TensorProduct.map (opE.symm.toLinearMap.comp (dgaSignTwist B_L m 0)) LinearMap.id))).comp
      (GradedTensorProduct.of k B_L.grading
        (DifferentialGradedAlgebra.degreeZero k A₀).grading).symm.toLinearMap
  { toFun := fun z ↦ raw z
    map_add' := fun z w ↦ map_add raw z w
    map_smul' := fun c z ↦ map_smul raw c z }

lemma oppSwapLin_tmul (B_L : DifferentialGradedAlgebra.{u, u} k) (A₀ : Type u) [Ring A₀]
    [Algebra k A₀] (m : ℤ) (a : B_L.A) (b : A₀) :
    oppSwapLin B_L A₀ m (bcTmul (B_R := DifferentialGradedAlgebra.degreeZero k A₀) a b) =
      bcTmul (B_L := DifferentialGradedAlgebra.degreeZero k A₀) (B_R := oppAlgebra B_L) b
        ((DifferentialGradedAlgebra.opposite k B_L).equiv.symm (dgaSignTwist B_L m 0 a)) := by
  change (GradedTensorProduct.of k (DifferentialGradedAlgebra.degreeZero k A₀).grading
      (oppAlgebra B_L).grading)
    ((TensorProduct.comm k (oppAlgebra B_L).A A₀)
      (TensorProduct.map ((DifferentialGradedAlgebra.opposite k B_L).equiv.symm.toLinearMap.comp
          (dgaSignTwist B_L m 0)) LinearMap.id
        ((GradedTensorProduct.of k B_L.grading (DifferentialGradedAlgebra.degreeZero k A₀).grading).symm
          ((GradedTensorProduct.of k B_L.grading (DifferentialGradedAlgebra.degreeZero k A₀).grading)
            (a ⊗ₜ[k] b))))) = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.map_tmul]
  rfl

/-- Inverse swap `k`-linear map from `A₀ ᵍ⊗ B_L^{opp}` to `B_L ᵍ⊗ A₀` projecting onto `(p, q)`. -/
def oppUnswapLin {B_L : DifferentialGradedAlgebra.{u, u} k} {A₀ : Type u} [Ring A₀] [Algebra k A₀]
    (p : DGIdem B_L) (q : DGIdem (DifferentialGradedAlgebra.degreeZero k A₀)) (m : ℤ) :
    (DifferentialGraded.baseChangeModule (DifferentialGradedAlgebra.degreeZero k A₀)
        (oppAlgebra B_L)).M →ₗ[k]
      (DifferentialGraded.baseChangeModule B_L (DifferentialGradedAlgebra.degreeZero k A₀)).M :=
  let opE := (DifferentialGradedAlgebra.opposite k B_L).equiv
  let raw : ((DifferentialGradedAlgebra.degreeZero k A₀).grading ᵍ⊗[k] (oppAlgebra B_L).grading) →ₗ[k]
      (B_L.grading ᵍ⊗[k] (DifferentialGradedAlgebra.degreeZero k A₀).grading) :=
    ((GradedTensorProduct.of k B_L.grading
        (DifferentialGradedAlgebra.degreeZero k A₀).grading).toLinearMap.comp
      ((TensorProduct.comm k A₀ B_L.A).toLinearMap.comp
        (TensorProduct.map (LinearMap.mulLeft k q.val)
          ((LinearMap.mulRight k p.val).comp ((dgaSignTwist B_L m 0).comp opE.toLinearMap))))).comp
      (GradedTensorProduct.of k (DifferentialGradedAlgebra.degreeZero k A₀).grading
        (oppAlgebra B_L).grading).symm.toLinearMap
  { toFun := fun z ↦ raw z
    map_add' := fun z w ↦ map_add raw z w
    map_smul' := fun c z ↦ map_smul raw c z }

lemma oppUnswapLin_tmul {B_L : DifferentialGradedAlgebra.{u, u} k} {A₀ : Type u} [Ring A₀]
    [Algebra k A₀] (p : DGIdem B_L) (q : DGIdem (DifferentialGradedAlgebra.degreeZero k A₀))
    (m : ℤ) (b : A₀) (a' : (oppAlgebra B_L).A) :
    oppUnswapLin p q m
        (bcTmul (B_L := DifferentialGradedAlgebra.degreeZero k A₀) (B_R := oppAlgebra B_L) b a') =
      bcTmul (B_R := DifferentialGradedAlgebra.degreeZero k A₀)
        (dgaSignTwist B_L m 0 ((DifferentialGradedAlgebra.opposite k B_L).equiv a') * p.val)
        (q.val * b) := by
  change (GradedTensorProduct.of k B_L.grading (DifferentialGradedAlgebra.degreeZero k A₀).grading)
    ((TensorProduct.comm k A₀ B_L.A)
      (TensorProduct.map (LinearMap.mulLeft k q.val)
        ((LinearMap.mulRight k p.val).comp ((dgaSignTwist B_L m 0).comp
          (DifferentialGradedAlgebra.opposite k B_L).equiv.toLinearMap))
        ((GradedTensorProduct.of k (DifferentialGradedAlgebra.degreeZero k A₀).grading
            (oppAlgebra B_L).grading).symm
          ((GradedTensorProduct.of k (DifferentialGradedAlgebra.degreeZero k A₀).grading
            (oppAlgebra B_L).grading) (b ⊗ₜ[k] a'))))) = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.map_tmul]
  rfl

/-- Inclusion of `(shiftedCornerLeftMod p q m)^{op}` into `shift (baseChangeModule A₀ B_L^{opp}) (-m)`. -/
def shiftedCornerOppIncl {B_L : DifferentialGradedAlgebra.{u, u} k} {A₀ : Type u} [Ring A₀]
    [Algebra k A₀] (p : DGIdem B_L) (q : DGIdem (DifferentialGradedAlgebra.degreeZero k A₀))
    (m : ℤ) :
    (DifferentialGraded.leftRightEquivalence k B_L).equivalence.functor.obj
        (shiftedCornerLeftMod p q m) ⟶
      DifferentialGradedModule.shift
        (DifferentialGraded.baseChangeModule (DifferentialGradedAlgebra.degreeZero k A₀)
          (oppAlgebra B_L)) (-m) := by
  let L := shiftedCornerLeftMod p q m
  let X := (DifferentialGraded.leftRightEquivalence k B_L).equivalence.functor.obj L
  let Y := DifferentialGradedModule.shift
    (DifferentialGraded.baseChangeModule (DifferentialGradedAlgebra.degreeZero k A₀) (oppAlgebra B_L)) (-m)
  let eU := (DifferentialGraded.leftRightEquivalence k B_L).underlying L
  let opE := (DifferentialGradedAlgebra.opposite k B_L).equiv
  let swapLin := oppSwapLin B_L A₀ m
  refine
    { toFun :=
        { toFun := fun x ↦ swapLin (eU x).1
          map_add' := fun x₁ x₂ ↦ by rw [map_add]; exact map_add swapLin _ _
          map_smul' := fun c x ↦ by rw [map_smul]; exact map_smul swapLin c _ }
      map_smul := fun x a' ↦ ?_
      map_grading := fun n x hx ↦ ?_
      map_d := LinearMap.ext fun x ↦ ?_ }
  · induction a' using DirectSum.Decomposition.inductionOn (oppAlgebra B_L).grading with
    | zero => simp [map_zero]
    | add a₁ a₂ h₁ h₂ =>
      rw [MulOpposite.op_add, add_smul, map_add, h₁, h₂, add_smul]
    | @homogeneous r a' =>
      induction x using DirectSum.Decomposition.inductionOn X.grading with
      | zero => simp [map_zero]
      | add x₁ x₂ h₁ h₂ =>
        rw [smul_add, map_add, h₁, h₂, map_add, smul_add]
      | @homogeneous n x =>
        have hact := (DifferentialGraded.leftRightEquivalence k B_L).action L r n a'.1 x.1 a'.2 x.2
        change swapLin (eU (MulOpposite.op a'.1 • x.1)).1 =
          MulOpposite.op a'.1 • swapLin (eU x.1).1
        rw [hact]
        have hmemL : (eU x.1).1 ∈ (DifferentialGraded.baseChangeModule B_L
            (DifferentialGradedAlgebra.degreeZero k A₀)).grading (n - m) :=
          ((DifferentialGraded.leftRightEquivalence k B_L).grading L n x.1).mp x.2
        have haL : opE a'.1 ∈ B_L.grading r :=
          ((DifferentialGradedAlgebra.opposite k B_L).mem_grading_iff r a'.1).mp a'.2
        have hsub : (DifferentialGraded.baseChangeModule B_L
              (DifferentialGradedAlgebra.degreeZero k A₀)).grading (n - m) ≤
            { carrier := { w | swapLin (((r * n).negOnePow : ℤ) • baseChangeLeftMul (opE a'.1) w) =
                MulOpposite.op a'.1 • swapLin w }
              add_mem' := fun {w₁ w₂} h₁ h₂ ↦ by
                show swapLin (((r * n).negOnePow : ℤ) • baseChangeLeftMul (opE a'.1) (w₁ + w₂)) = _
                rw [map_add, smul_add, map_add, h₁, h₂, map_add, smul_add]
              zero_mem' := by simp
              smul_mem' := fun c {w} hw ↦ by
                show swapLin (((r * n).negOnePow : ℤ) • baseChangeLeftMul (opE a'.1) (c • w)) = _
                rw [map_zsmul, map_smul, map_smul, smul_comm ((r * n).negOnePow : ℤ) c,
                  ← map_zsmul, hw, map_smul, smul_comm] } := by
          refine Submodule.span_le.mpr ?_
          rintro y ⟨s, t, a, b, ha, hb, hst, rfl⟩
          by_cases ht : t = 0
          · subst ht
            have hs : s = n - m := by omega
            show swapLin (((r * n).negOnePow : ℤ) • baseChangeLeftMul (opE a'.1) (bcTmul a b)) =
              MulOpposite.op a'.1 • swapLin (bcTmul a b)
            rw [baseChangeLeftMul_tmul, map_zsmul, oppSwapLin_tmul,
              oppSwapLin_tmul, bcTmul_smul_right]
            have hax : opE a'.1 * a ∈ B_L.grading (r + s) := SetLike.mul_mem_graded haL ha
            rw [dgaSignTwist_of_mem m 0 (r + s) hax, dgaSignTwist_of_mem m 0 s ha,
              map_zsmul, map_zsmul]
            have hop_mul : opE.symm a * a'.1 =
                ((s * r).negOnePow : ℤ) • opE.symm (opE a'.1 * a) := by
              have h1 := (DifferentialGradedAlgebra.opposite k B_L).map_mul_of_mem s r
                (opE.symm a) a'.1
                (((DifferentialGradedAlgebra.opposite k B_L).mem_grading_iff s (opE.symm a)).mpr
                  (by rw [LinearEquiv.apply_symm_apply]; exact ha)) a'.2
              apply opE.injective
              rw [h1, map_zsmul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
              rfl
            rw [smul_mul_assoc, hop_mul, bcTmul_zsmul_right, bcTmul_zsmul_right,
              bcTmul_zsmul_right, smul_smul, smul_smul]
            congr 1
            rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
            have hpar : r * n + ((r + s) * m + 0) = (s * m + 0 + s * r) + 2 * (r * m) := by
              subst hs; ring
            rw [hpar, Int.negOnePow_add]
            have hev : (2 * (r * m)).negOnePow = 1 := Int.negOnePow_even _ ⟨r * m, by ring⟩
            rw [hev, mul_one]
          · have hb0 : b = 0 := by simpa [degreeZero, degreeZeroGrading, ht] using hb
            subst hb0
            show swapLin (((r * n).negOnePow : ℤ) • baseChangeLeftMul (opE a'.1) (bcTmul a 0)) =
              MulOpposite.op a'.1 • swapLin (bcTmul a 0)
            rw [bcTmul_zero_right, map_zero, smul_zero, map_zero, smul_zero]
        change swapLin (((r * n).negOnePow : ℤ) • baseChangeLeftMul (opE a'.1) (eU x.1).1) = _
        exact hsub hmemL
  · have hmemL : (eU x).1 ∈ (DifferentialGraded.baseChangeModule B_L
        (DifferentialGradedAlgebra.degreeZero k A₀)).grading (n - m) :=
      ((DifferentialGraded.leftRightEquivalence k B_L).grading L n x).mp hx
    have hsub : (DifferentialGraded.baseChangeModule B_L
          (DifferentialGradedAlgebra.degreeZero k A₀)).grading (n - m) ≤
        (Y.grading n).comap swapLin := by
      refine Submodule.span_le.mpr ?_
      rintro y ⟨r, t, a, b, ha, hb, hrt, rfl⟩
      change swapLin (bcTmul a b) ∈ Y.grading n
      rw [oppSwapLin_tmul]
      refine bcTmul_mem_grading (r := t) (s := r) hb ?_ (by omega)
      exact ((DifferentialGradedAlgebra.opposite k B_L).mem_grading_iff r _).mpr
        (by rw [LinearEquiv.apply_symm_apply]; exact dgaSignTwist_mem m 0 r ha)
    exact hsub hmemL
  · change swapLin (eU (X.d x)).1 = Y.d (swapLin (eU x).1)
    rw [(DifferentialGraded.leftRightEquivalence k B_L).differential L x]
    change swapLin (baseChangeShiftedD B_L (DifferentialGradedAlgebra.degreeZero k A₀) m (eU x).1) =
      ((-m).negOnePow : ℤ) • (DifferentialGraded.baseChangeModule
        (DifferentialGradedAlgebra.degreeZero k A₀) (oppAlgebra B_L)).d (swapLin (eU x).1)
    refine baseChange_induction
      (fun a b ↦ by
        induction a using DirectSum.Decomposition.inductionOn B_L.grading with
        | zero => rw [bcTmul_zero_left, map_zero, map_zero, map_zero, smul_zero]
        | add a₁ a₂ h₁ h₂ =>
          rw [bcTmul_add_left, map_add, map_add, map_add, map_add, smul_add, h₁, h₂]
        | @homogeneous r a =>
          rw [baseChangeShiftedD_tmul m a b,
            show (DifferentialGradedAlgebra.degreeZero k A₀).d b = 0 from rfl,
            bcTmul_zero_right, smul_zero, add_zero, oppSwapLin_tmul, oppSwapLin_tmul,
            dgaSignTwist_of_mem m 0 (r + 1) (B_L.d_mem r a.1 a.2),
            dgaSignTwist_of_mem m 0 r a.2]
          have hb0 : b ∈ (DifferentialGradedAlgebra.degreeZero k A₀).grading 0 := by
            simp [degreeZero, degreeZeroGrading]
          rw [bcTmul_d ⟨b, hb0⟩ _,
            show (DifferentialGradedAlgebra.degreeZero k A₀).d b = 0 from rfl,
            bcTmul_zero_left, zero_add]
          have hdop : (oppAlgebra B_L).d (opE.symm a.1) = opE.symm (B_L.d a.1) := by
            apply opE.injective
            rw [(DifferentialGradedAlgebra.opposite k B_L).map_d, LinearEquiv.apply_symm_apply,
              LinearEquiv.apply_symm_apply]
          rw [map_zsmul, map_zsmul, map_zsmul, hdop, bcTmul_zsmul_right, bcTmul_zsmul_right,
            Int.negOnePow_zero, Units.val_one, one_smul, smul_smul]
          congr 1
          rw [← Units.val_mul, Int.negOnePow_neg, ← Int.negOnePow_add]
          have hpar : (r + 1) * m + 0 = m + (r * m + 0) := by ring
          rw [hpar])
      (fun w₁ w₂ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂, map_add, map_add, smul_add]) (eU x).1

/-- Retraction of `shift (baseChangeModule A₀ B_L^{opp}) (-m)` onto `(shiftedCornerLeftMod p q m)^{op}`. -/
def shiftedCornerOppRetr {B_L : DifferentialGradedAlgebra.{u, u} k} {A₀ : Type u} [Ring A₀]
    [Algebra k A₀] (p : DGIdem B_L) (q : DGIdem (DifferentialGradedAlgebra.degreeZero k A₀))
    (m : ℤ) :
    DifferentialGradedModule.shift
        (DifferentialGraded.baseChangeModule (DifferentialGradedAlgebra.degreeZero k A₀)
          (oppAlgebra B_L)) (-m) ⟶
      (DifferentialGraded.leftRightEquivalence k B_L).equivalence.functor.obj
        (shiftedCornerLeftMod p q m) := by
  let L := shiftedCornerLeftMod p q m
  let X := (DifferentialGraded.leftRightEquivalence k B_L).equivalence.functor.obj L
  let Y := DifferentialGradedModule.shift
    (DifferentialGraded.baseChangeModule (DifferentialGradedAlgebra.degreeZero k A₀) (oppAlgebra B_L)) (-m)
  let eU := (DifferentialGraded.leftRightEquivalence k B_L).underlying L
  let opE := (DifferentialGradedAlgebra.opposite k B_L).equiv
  let unswapLin := oppUnswapLin p q m
  have hunswap_idem : ∀ w, unswapLin w ∈ idempotentSummandSubmodule
      (DifferentialGraded.baseChangeModule B_L (DifferentialGradedAlgebra.degreeZero k A₀))
      (cornerIdem p q) := fun w ↦
    baseChange_induction
      (fun b a' ↦ by
        change (cornerIdem p q).toFun (unswapLin (bcTmul b a')) = unswapLin (bcTmul b a')
        rw [oppUnswapLin_tmul]
        change gradedTensorMap _ _ _ = _
        rw [gradedTensorMap_tmul, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
          mul_assoc, p.idem, ← mul_assoc, q.idem])
      (fun w₁ w₂ h₁ h₂ ↦ by
        change (cornerIdem p q).toFun (unswapLin (w₁ + w₂)) = unswapLin (w₁ + w₂)
        rw [map_add, map_add, h₁, h₂]) w
  let mkL (w : Y.M) : L.M := ⟨unswapLin w, hunswap_idem w⟩
  let retrLin : Y.M →ₗ[k] X.M :=
    { toFun := fun w ↦ eU.symm (mkL w)
      map_add' := fun w₁ w₂ ↦ eU.injective (by
        rw [LinearEquiv.apply_symm_apply, map_add, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply]
        exact Subtype.ext (map_add unswapLin w₁ w₂))
      map_smul' := fun c w ↦ eU.injective (by
        rw [RingHom.id_apply, LinearEquiv.apply_symm_apply, map_smul,
          LinearEquiv.apply_symm_apply]
        exact Subtype.ext (map_smul unswapLin c w)) }
  have hretr_gr : ∀ n y, y ∈ Y.grading n → retrLin y ∈ X.grading n := fun n y hy ↦ by
    rw [(DifferentialGraded.leftRightEquivalence k B_L).grading L n]
    change unswapLin y ∈ (DifferentialGraded.baseChangeModule B_L
        (DifferentialGradedAlgebra.degreeZero k A₀)).grading (n - m)
    have hsub : (DifferentialGraded.baseChangeModule (DifferentialGradedAlgebra.degreeZero k A₀)
          (oppAlgebra B_L)).grading (n + -m) ≤
        ((DifferentialGraded.baseChangeModule B_L
          (DifferentialGradedAlgebra.degreeZero k A₀)).grading (n - m)).comap unswapLin := by
      refine Submodule.span_le.mpr ?_
      rintro w ⟨t, s, b, a₁, hb, ha₁, hts, rfl⟩
      change unswapLin (bcTmul b a₁) ∈ (DifferentialGraded.baseChangeModule B_L
          (DifferentialGradedAlgebra.degreeZero k A₀)).grading (n - m)
      rw [oppUnswapLin_tmul]
      have ha₁B : opE a₁ ∈ B_L.grading s :=
        ((DifferentialGradedAlgebra.opposite k B_L).mem_grading_iff s a₁).mp ha₁
      refine bcTmul_mem_grading (r := s) (s := t)
        (by simpa using SetLike.mul_mem_graded (dgaSignTwist_mem m 0 s ha₁B) p.mem_zero)
        (by simpa using SetLike.mul_mem_graded q.mem_zero hb) (by omega)
    exact hsub hy
  refine
    { toFun := retrLin
      map_smul := fun y a' ↦ ?_
      map_grading := hretr_gr
      map_d := LinearMap.ext fun y ↦ ?_ }
  · apply eU.injective
    induction a' using DirectSum.Decomposition.inductionOn (oppAlgebra B_L).grading with
    | zero => simp [map_zero]
    | add a₁ a₂ h₁ h₂ =>
      rw [MulOpposite.op_add, add_smul, map_add, map_add, h₁, h₂, add_smul, map_add]
    | @homogeneous r a' =>
      induction y using DirectSum.Decomposition.inductionOn Y.grading with
      | zero => simp [map_zero]
      | add y₁ y₂ h₁ h₂ =>
        rw [smul_add, map_add, map_add, h₁, h₂, map_add, smul_add, map_add]
      | @homogeneous n y =>
        have hact := (DifferentialGraded.leftRightEquivalence k B_L).action L r n a'.1
          (retrLin y.1) a'.2 (hretr_gr n y.1 y.2)
        rw [hact]
        apply Subtype.ext
        change unswapLin (MulOpposite.op a'.1 • y.1) =
          ((r * n).negOnePow : ℤ) • baseChangeLeftMul (opE a'.1) (unswapLin y.1)
        have haL : opE a'.1 ∈ B_L.grading r :=
          ((DifferentialGradedAlgebra.opposite k B_L).mem_grading_iff r a'.1).mp a'.2
        have hsub : (DifferentialGraded.baseChangeModule (DifferentialGradedAlgebra.degreeZero k A₀)
              (oppAlgebra B_L)).grading (n + -m) ≤
            { carrier := { w | unswapLin (MulOpposite.op a'.1 • w) =
                ((r * n).negOnePow : ℤ) • baseChangeLeftMul (opE a'.1) (unswapLin w) }
              add_mem' := fun {w₁ w₂} h₁ h₂ ↦ by
                show unswapLin (MulOpposite.op a'.1 • (w₁ + w₂)) = _
                rw [smul_add, map_add, h₁, h₂, map_add, map_add, smul_add]
              zero_mem' := by simp
              smul_mem' := fun c {w} hw ↦ by
                show unswapLin (MulOpposite.op a'.1 • (c • w)) = _
                rw [smul_comm, map_smul, hw, map_smul, map_smul, smul_comm] } := by
          refine Submodule.span_le.mpr ?_
          rintro w ⟨t, s, b, a₁, hb, ha₁, hts, rfl⟩
          by_cases ht : t = 0
          · subst ht
            have hs : s = n - m := by omega
            show unswapLin (MulOpposite.op a'.1 • bcTmul b a₁) =
              ((r * n).negOnePow : ℤ) • baseChangeLeftMul (opE a'.1) (unswapLin (bcTmul b a₁))
            rw [bcTmul_smul_right, oppUnswapLin_tmul, oppUnswapLin_tmul, baseChangeLeftMul_tmul]
            have ha₁B : opE a₁ ∈ B_L.grading s :=
              ((DifferentialGradedAlgebra.opposite k B_L).mem_grading_iff s a₁).mp ha₁
            have hop_mul : opE (a₁ * a'.1) = ((s * r).negOnePow : ℤ) • (opE a'.1 * opE a₁) := by
              rw [← Units.smul_def]
              exact (DifferentialGradedAlgebra.opposite k B_L).map_mul_of_mem s r a₁ a'.1 ha₁ a'.2
            have hax : opE a'.1 * opE a₁ ∈ B_L.grading (r + s) := SetLike.mul_mem_graded haL ha₁B
            rw [hop_mul, map_zsmul, dgaSignTwist_of_mem m 0 (r + s) hax,
              dgaSignTwist_of_mem m 0 s ha₁B, smul_mul_assoc, smul_mul_assoc,
              smul_mul_assoc, mul_smul_comm, mul_assoc,
              bcTmul_zsmul_left, bcTmul_zsmul_left, bcTmul_zsmul_left, smul_smul, smul_smul]
            congr 1
            rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
            have hpar : s * r + ((r + s) * m + 0) = r * n + (s * m + 0) := by subst hs; ring
            rw [hpar]
          · have hb0 : b = 0 := by simpa [degreeZero, degreeZeroGrading, ht] using hb
            subst hb0
            show unswapLin (MulOpposite.op a'.1 • bcTmul 0 a₁) =
              ((r * n).negOnePow : ℤ) • baseChangeLeftMul (opE a'.1) (unswapLin (bcTmul 0 a₁))
            rw [bcTmul_zero_left, smul_zero, map_zero, map_zero, smul_zero]
        exact hsub y.2
  · apply eU.injective
    dsimp only [LinearMap.comp_apply]
    rw [(DifferentialGraded.leftRightEquivalence k B_L).differential L (retrLin y)]
    change (⟨unswapLin (Y.d y), _⟩ : (cornerMod p q).M) = L.d ⟨unswapLin y, _⟩
    apply Subtype.ext
    change unswapLin (((-m).negOnePow : ℤ) • (DifferentialGraded.baseChangeModule
        (DifferentialGradedAlgebra.degreeZero k A₀) (oppAlgebra B_L)).d y) =
      baseChangeShiftedD B_L (DifferentialGradedAlgebra.degreeZero k A₀) m (unswapLin y)
    refine baseChange_induction
      (fun b a₁ ↦ by
        induction a₁ using DirectSum.Decomposition.inductionOn (oppAlgebra B_L).grading with
        | zero => rw [bcTmul_zero_right, map_zero, smul_zero, map_zero, map_zero]
        | add x₁ x₂ h₁ h₂ =>
          rw [bcTmul_add_right, map_add, smul_add, map_add, h₁, h₂, map_add, map_add]
        | @homogeneous s x =>
          have hb0 : b ∈ (DifferentialGradedAlgebra.degreeZero k A₀).grading 0 := by
            simp [degreeZero, degreeZeroGrading]
          rw [map_zsmul, bcTmul_d ⟨b, hb0⟩ x.1,
            show (DifferentialGradedAlgebra.degreeZero k A₀).d b = 0 from rfl,
            bcTmul_zero_left, zero_add, Int.negOnePow_zero, Units.val_one, one_smul,
            oppUnswapLin_tmul, oppUnswapLin_tmul]
          have hxB : opE x.1 ∈ B_L.grading s :=
            ((DifferentialGradedAlgebra.opposite k B_L).mem_grading_iff s x.1).mp x.2
          have hxp : dgaSignTwist B_L m 0 (opE x.1) * p.val ∈ B_L.grading s := by
            simpa using SetLike.mul_mem_graded (dgaSignTwist_mem m 0 s hxB) p.mem_zero
          rw [baseChangeShiftedD_tmul m ⟨dgaSignTwist B_L m 0 (opE x.1) * p.val, hxp⟩ (q.val * b),
            show (DifferentialGradedAlgebra.degreeZero k A₀).d (q.val * b) = 0 from rfl,
            bcTmul_zero_right, smul_zero, add_zero]
          have hdxB : opE ((oppAlgebra B_L).d x.1) = B_L.d (opE x.1) :=
            (DifferentialGradedAlgebra.opposite k B_L).map_d x.1
          have hdp : B_L.d (opE x.1 * p.val) = B_L.d (opE x.1) * p.val := by
            have := B_L.leibniz s 0 (opE x.1) p.val hxB p.mem_zero
            rw [p.d_eq_zero, mul_zero, smul_zero, add_zero] at this
            exact this
          dsimp only
          rw [hdxB, dgaSignTwist_of_mem m 0 (s + 1) (B_L.d_mem s _ hxB),
            dgaSignTwist_of_mem m 0 s hxB, smul_mul_assoc, smul_mul_assoc, map_zsmul, hdp,
            bcTmul_zsmul_left, bcTmul_zsmul_left, smul_smul]
          congr 1
          rw [← Units.val_mul, Int.negOnePow_neg, ← Int.negOnePow_add]
          have hpar : m + ((s + 1) * m + 0) = (s * m + 0) + 2 * m := by ring
          rw [hpar, Int.negOnePow_add]
          have hev : (2 * m).negOnePow = 1 := Int.negOnePow_even _ ⟨m, by ring⟩
          rw [hev, mul_one])
      (fun w₁ w₂ h₁ h₂ ↦ by rw [map_add, smul_add, map_add, h₁, h₂, map_add, map_add]) y

/-- When `B_R = degreeZero k A₀`, the right `(oppAlgebra B_L)`-module corresponding to
`shiftedCornerLeftMod p q m` is a retract of `shift (baseChangeModule (degreeZero k A₀) (oppAlgebra B_L)) (-m)`,
so `derivedTensorFunctorCounit N` is invertible on it. -/
lemma isIso_derivedTensorFunctorCounit_shiftedCornerMod_opp
    {B_L C : DifferentialGradedAlgebra.{u, u} k} {A₀ : Type u} [Ring A₀] [Algebra k A₀]
    (p : DGIdem B_L) (q : DGIdem (DifferentialGradedAlgebra.degreeZero k A₀)) (m : ℤ)
    (N : DifferentialGraded.Bimodule (oppAlgebra B_L) C) :
    IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory (oppAlgebra B_L)).obj
      ((DifferentialGraded.leftRightEquivalence k B_L).equivalence.functor.obj
        (shiftedCornerLeftMod p q m)))) := by
  let L := shiftedCornerLeftMod p q m
  let eU := (DifferentialGraded.leftRightEquivalence k B_L).underlying L
  have hir : shiftedCornerOppIncl p q m ≫ shiftedCornerOppRetr p q m = 𝟙 _ := by
    apply DifferentialGradedModule.Hom.ext
    apply LinearMap.ext
    intro x
    apply eU.injective
    change (⟨oppUnswapLin p q m (oppSwapLin B_L A₀ m (eU x).1), _⟩ : (cornerMod p q).M) = eU x
    apply Subtype.ext
    have hcomp : ∀ w, oppUnswapLin p q m (oppSwapLin B_L A₀ m w) = (cornerIdem p q).toFun w := fun w ↦
      baseChange_induction
        (fun a b ↦ by
          rw [oppSwapLin_tmul, oppUnswapLin_tmul, LinearEquiv.apply_symm_apply,
            dgaSignTwist_comp_dgaSignTwist]
          change _ = gradedTensorMap _ _ _
          rw [gradedTensorMap_tmul, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
          congr 1
          induction a using DirectSum.Decomposition.inductionOn B_L.grading with
          | zero => simp
          | add a₁ a₂ h₁ h₂ => rw [map_add, add_mul, h₁, h₂, add_mul]
          | @homogeneous r a =>
            rw [dgaSignTwist_of_mem (m + m) (0 + 0) r a.2]
            have hev : ((r * (m + m) + (0 + 0)).negOnePow : ℤ) = 1 := by
              have h2 : r * (m + m) + (0 + 0) = (r * m) + (r * m) := by ring
              rw [h2, Int.negOnePow_add, Int.units_mul_self]; rfl
            rw [hev, one_smul])
        (fun w₁ w₂ h₁ h₂ ↦ by rw [map_add, map_add, map_add, h₁, h₂]) w
    exact (hcomp (eU x).1).trans (eU x).2
  exact isIso_derivedTensorFunctorCounit_app_of_retract N
    (shiftedCornerOppIncl p q m) (shiftedCornerOppRetr p q m) hir
    (isIso_derivedTensorFunctorCounit_app_shiftObj N _ (-m)
      (isIso_derivedTensorFunctorCounit_baseChangeModule _ _ _ N))

end CornerBimodules

end GorensteinSymmetry.Part23
