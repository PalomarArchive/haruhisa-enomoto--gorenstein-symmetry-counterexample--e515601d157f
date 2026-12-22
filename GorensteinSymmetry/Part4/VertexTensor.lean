module

public import GorensteinSymmetry.Part4.CellModules
public import GorensteinSymmetry.Part23.DiagonalResolution
public import StacksFrontier.Algebra.DifferentialGraded.Module.CohomologyActionTensor
public import StacksFrontier.Algebra.DifferentialGraded.Module.CompactFiniteProjective

/-! # Derived tensor products of vertex projectives

For a closed degree-zero idempotent `e` of `C` and a dg `(C, D)`-bimodule `N`, the derived
tensor product `e C ⊗^L_C N` is `e N`. We record this through any strict splitting of the
left action of `e` on `N`. We also identify a finite product of dg modules with the
biproduct of its factors in the derived category. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

open Part23 DirectedStructure

universe u

variable {k : Type u} [Field k]

/-- Two splittings of the same idempotent have isomorphic images. -/
def isoOfSplit {𝒞 : Type*} [Category 𝒞] {X Y Y' : 𝒞} (i : Y ⟶ X) (r : X ⟶ Y) (i' : Y' ⟶ X)
    (r' : X ⟶ Y') (h : i ≫ r = 𝟙 Y) (h' : i' ≫ r' = 𝟙 Y') (hp : r ≫ i = r' ≫ i') : Y ≅ Y' where
  hom := i ≫ r'
  inv := i' ≫ r
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc r', ← hp, Category.assoc, reassoc_of% h, h]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc r, hp, Category.assoc, reassoc_of% h', h']

lemma leftActionTotal_mkBimoduleOfLeftModule {A B : DifferentialGradedAlgebra.{u, u} k}
    (M : DifferentialGradedModule.{u, u, u} B) (hModA : Module A.A M.M) (hTower hsmul_mem hleibniz
      hcomm) (a : A.A)
    (y : (mkBimoduleOfLeftModule M hModA hTower hsmul_mem hleibniz hcomm).rightModule.M) :
    leftActionTotal A B (mkBimoduleOfLeftModule M hModA hTower hsmul_mem hleibniz hcomm).rightModule
        (mkBimoduleOfLeftModule M hModA hTower hsmul_mem hleibniz hcomm).leftAction.val a y =
      @SMul.smul A.A M.M hModA.toSMul a y := by
  let _ := hModA
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero =>
    rw [map_zero, LinearMap.zero_apply]
    exact (zero_smul A.A (show M.M from y)).symm
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, ha, hb]
    exact (add_smul a b (show M.M from y)).symm
  | @homogeneous n a =>
    induction y using DirectSum.Decomposition.inductionOn M.grading with
    | zero => exact (LinearMap.map_zero _).trans (smul_zero (a : A.A) (A := M.M)).symm
    | add y z hy hz =>
      exact (LinearMap.map_add _ _ _).trans ((congrArg₂ (· + ·) hy hz).trans
        (smul_add (a : A.A) (show M.M from y) (show M.M from z)).symm)
    | @homogeneous p y =>
      rw [leftActionTotal_apply A B _ _ n a]
      exact (totalizeCochain_apply_of_eq B
        (mkBimoduleOfLeftModule M hModA hTower hsmul_mem hleibniz hcomm).rightModule n p (p + n) rfl
        _ y)

namespace Idems

variable {C D : DifferentialGradedAlgebra.{u, u} k} (E : Idems C) (N : Bimodule C D)

/-- The unit isomorphism `C ⊗_C N ≅ N`, typed through the ordinary tensor functor. -/
def tensorRegIso : (tensorCompFunctor N).obj (regularModule C) ≅ N.rightModule :=
  (tensorRegularIso N).val

lemma tensorRegIso_hom_apply (a : C.A) (y : N.rightModule.M) :
    (tensorRegIso N).hom.toFun (((tensorDGFunctor N).pure (regularModule C)).toLinearMap a y) =
      leftActionTotal C D N.rightModule N.leftAction.val a y :=
  (tensorRegularIso N).property a y

lemma tensorRegIso_inv_apply (y : N.rightModule.M) :
    (tensorRegIso N).inv.toFun y =
      ((tensorDGFunctor N).pure (regularModule C)).toLinearMap 1 y := by
  have h := tensorRegIso_hom_apply N 1 y
  rw [leftActionTotal_one, LinearMap.id_apply] at h
  conv_lhs => rw [← h]
  change ((tensorRegIso N).hom ≫ (tensorRegIso N).inv).toFun _ = _
  rw [Iso.hom_inv_id]
  rfl

/-- The left action of `e_x` on a bimodule, as a dg map. -/
def act (x : E.ι) : N.rightModule ⟶ N.rightModule :=
  (tensorRegIso N).inv ≫ (tensorCompFunctor N).map (E.leftMul x) ≫ (tensorRegIso N).hom

lemma act_apply (x : E.ι) (y : N.rightModule.M) :
    (E.act N x).toFun y = leftActionTotal C D N.rightModule N.leftAction.val (E.e x) y := by
  change (tensorRegIso N).hom.toFun (((tensorCompFunctor N).map (E.leftMul x)).toFun
    ((tensorRegIso N).inv.toFun y)) = _
  rw [tensorRegIso_inv_apply, tensorCompFunctor_map_pure', tensorRegIso_hom_apply]
  change leftActionTotal _ _ _ _ (E.e x * 1) y = _
  rw [mul_one]

lemma fixRetr_kernelι (x : E.ι) :
    fixRetr (E.leftMul_idem x) ≫ (𝟙 _ - E.leftMul x).kernelι = E.leftMul x := rfl

variable {E N}

/-- `e_x C ⊗_C N` is the image of any splitting of the action of `e_x` on `N`. -/
def tensorProjIso (x : E.ι) {M : DifferentialGradedModule.{u, u, u} D} (i : M ⟶ N.rightModule)
    (r : N.rightModule ⟶ M) (hir : i ≫ r = 𝟙 M) (hri : r ≫ i = E.act N x) :
    (tensorCompFunctor N).obj (E.proj x) ≅ M :=
  isoOfSplit ((tensorCompFunctor N).map (𝟙 _ - E.leftMul x).kernelι ≫ (tensorRegIso N).hom)
    ((tensorRegIso N).inv ≫ (tensorCompFunctor N).map (fixRetr (E.leftMul_idem x))) i r
    (by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Functor.map_comp, fix_retract, CategoryTheory.Functor.map_id])
    hir
    (by
      rw [hri, act, Category.assoc, ← Functor.map_comp_assoc, fixRetr_kernelι])

/-- **The derived tensor product of a vertex projective.** -/
def derivedTensorProjIso (x : E.ι) {M : DifferentialGradedModule.{u, u, u} D}
    (i : M ⟶ N.rightModule) (r : N.rightModule ⟶ M) (hir : i ≫ r = 𝟙 M)
    (hri : r ≫ i = E.act N x) :
    (derivedTensorFunctor N).obj ((toDerivedCategory' C).obj (E.proj x)) ≅
      (toDerivedCategory' D).obj M :=
  derivedTensorIsoOfLeftOrthogonal N (E.proj x) (IsCell.kProj_proj (E := E) x)
    (tensorProjIso x i r hir hri)

end Idems

/-! ### Maps out of a vertex projective -/

/-- The Leibniz rule for an arbitrary scalar acting on a homogeneous element. -/
lemma d_op_smul_of_mem {C : DifferentialGradedAlgebra.{u, u} k}
    (X : DifferentialGradedModule.{u, u, u} C) {n : ℤ} {y : X.M} (hy : y ∈ X.grading n)
    (b : C.A) :
    X.d (MulOpposite.op b • y) =
      MulOpposite.op b • X.d y + (n.negOnePow : ℤ) • (MulOpposite.op (C.d b) • y) := by
  induction b using DirectSum.Decomposition.inductionOn C.grading with
  | zero => simp
  | add b c hb hc =>
    simp only [MulOpposite.op_add, add_smul, map_add, hb, hc, smul_add]
    abel
  | @homogeneous m b => exact X.leibniz n m y b.1 hy b.2

namespace Idems

variable {C : DifferentialGradedAlgebra.{u, u} k} (E : Idems C)
  {X : DifferentialGradedModule.{u, u, u} C}

/-- The map `e_x C ⟶ X`, `p ↦ ξ p`, of a degree-zero cycle `ξ`. -/
def projHom (x : E.ι) (ξ : X.M) (hξ : ξ ∈ X.grading 0) (hd : X.d ξ = 0) : E.proj x ⟶ X where
  toFun :=
    { toFun := fun p ↦ MulOpposite.op p.1 • ξ
      map_add' := fun p q ↦ by
        change MulOpposite.op (p.1 + q.1) • ξ = _
        rw [MulOpposite.op_add, add_smul]
      map_smul' := fun c p ↦ by
        change MulOpposite.op (c • p.1) • ξ = c • (MulOpposite.op p.1 • ξ)
        rw [MulOpposite.op_smul, smul_assoc] }
  map_smul p a := by
    change MulOpposite.op (p.1 * a) • ξ = MulOpposite.op a • MulOpposite.op p.1 • ξ
    rw [MulOpposite.op_mul, mul_smul]
  map_grading n p hp := by
    have := X.smul_mem 0 n ξ p.1 hξ hp
    rwa [zero_add] at this
  map_d := by
    ext p
    change MulOpposite.op (C.d p.1) • ξ = X.d (MulOpposite.op p.1 • ξ)
    rw [d_op_smul_of_mem X hξ, hd, smul_zero, zero_add, Int.negOnePow_zero]
    simp

lemma projHom_apply (x : E.ι) (ξ : X.M) (hξ hd) (p : (E.proj x).M) :
    (E.projHom x ξ hξ hd).toFun p = MulOpposite.op p.1 • ξ := rfl

end Idems

/-! ### Finite products of dg modules -/

section FinitePi

variable {B : DifferentialGradedAlgebra.{u, u} k} {ι : Type} [Fintype ι] [DecidableEq ι]
  (X : ι → DifferentialGradedModule.{u, u, u} B)

/-- The inclusion of a factor of a finite product. -/
def piIncl (i : ι) : X i ⟶ finitePiDGModule X where
  toFun := LinearMap.single k (fun j ↦ (X j).M) i
  map_smul y b := by
    change (Pi.single i (MulOpposite.op b • y) : Π j, (X j).M) =
      fun j ↦ MulOpposite.op b • (Pi.single i y : Π j, (X j).M) j
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  map_grading n y hy j := by
    change (Pi.single i y : Π j, (X j).M) j ∈ (X j).grading n
    by_cases h : j = i
    · subst h; simpa using hy
    · rw [Pi.single_eq_of_ne h]; exact Submodule.zero_mem _
  map_d := by
    refine LinearMap.ext fun (y : (X i).M) ↦ ?_
    change (Pi.single i ((X i).d y) : Π j, (X j).M) =
      fun j ↦ (X j).d ((Pi.single i y : Π j, (X j).M) j)
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]

/-- The projection of a finite product to a factor. -/
def piProj (i : ι) : finitePiDGModule X ⟶ X i where
  toFun :=
    { toFun := fun y ↦ (y : Π j, (X j).M) i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_smul _ _ := rfl
  map_grading _ _ hy := hy i
  map_d := rfl

lemma piIncl_piProj (i j : ι) :
    piIncl X i ≫ piProj X j = if h : i = j then eqToHom (by rw [h]) else 0 := by
  split_ifs with h
  · subst h
    rw [eqToHom_refl]
    refine Hom.ext (LinearMap.ext fun y ↦ ?_)
    change (piProj X i).toFun ((piIncl X i).toFun y) = y
    change (Pi.single i y : Π j, (X j).M) i = y
    simp
  · refine Hom.ext (LinearMap.ext fun y ↦ ?_)
    change (piProj X j).toFun ((piIncl X i).toFun y) = 0
    change (Pi.single i y : Π j, (X j).M) j = 0
    simp [Ne.symm h]

lemma sum_piProj_piIncl : ∑ i, piProj X i ≫ piIncl X i = 𝟙 _ := by
  refine Hom.ext (LinearMap.ext fun (y : (finitePiDGModule X).M) ↦ ?_)
  rw [sum_toFun_apply]
  change (∑ i, (Pi.single i ((show Π j, (X j).M from y) i) : Π j, (X j).M)) =
    (show Π j, (X j).M from y)
  exact Finset.univ_sum_single _

/-- **A finite product is the biproduct of its factors in the derived category.** -/
def toDerivedFinitePiIso :
    (⨁ fun i ↦ (toDerivedCategory' B).obj (X i)) ≅
      (toDerivedCategory' B).obj (finitePiDGModule X) :=
  (biproduct.uniqueUpToIso _
    (isBilimitOfTotal
      { pt := (toDerivedCategory' B).obj (finitePiDGModule X)
        π := fun i ↦ (toDerivedCategory' B).map (piProj X i)
        ι := fun i ↦ (toDerivedCategory' B).map (piIncl X i)
        ι_π := fun i j ↦ by
          rw [← Functor.map_comp, piIncl_piProj]
          split_ifs with h
          · subst h; simp
          · simp }
      (by
        simp only [← Functor.map_comp]
        rw [← Functor.map_sum, sum_piProj_piIncl, CategoryTheory.Functor.map_id]))).symm

end FinitePi

end GorensteinSymmetry.Part4
