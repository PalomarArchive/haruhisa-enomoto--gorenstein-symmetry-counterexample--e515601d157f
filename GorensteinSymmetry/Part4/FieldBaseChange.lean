module

public import GorensteinSymmetry.Part4.FieldKProj
public import GorensteinSymmetry.Part4.FieldTensor
public import GorensteinSymmetry.Part4.ExteriorTensor
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorPureSpan
public import StacksFrontier.Algebra.DifferentialGraded.Module.Bijective
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorAlgebraComparison

/-! # Two strict tensor identities over a field

* `AbsCompare.iso`: `(V ⊗_k M) ⊗_B U ≅ V ⊗_k (M ⊗_B U)` for a dg `A`-module `V`, a dg
  `B`-module `M` and a dg `(B, C)`-bimodule `U`. The inverse is built from the dg functor
  `- ⊗_B U` applied to the homogeneous maps `m ↦ v ⊗ m`.
* `ExtCompare.iso`: `M ⊗_Y (X ⊗ Y) ≅ X ⊠ M` for a dg `Y`-module `M`, as dg `X ⊗ Y`-modules. -/

open CategoryTheory DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
open scoped TensorProduct

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k]

namespace AbsCompare

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower
  DifferentialGradedModule.absModDecomposition

variable {A B C : DifferentialGradedAlgebra.{u, u} k} (V : DifferentialGradedModule.{u, u, u} A)
  (U : Bimodule B C) (M : DifferentialGradedModule.{u, u, u} B)

/-- `(v ⊗ m, u) ↦ v ⊗ (m ⊗ u)`. -/
def fwdBil : (absoluteTensorModule V M).M →ₗ[k] U.rightModule.M →ₗ[k]
    (absoluteTensorModule V (tensorObj U M)).M :=
  (LinearMap.lTensorHom (M := V.M) ∘ₗ (tensorPure U M).toLinearMap.flip).flip

lemma fwdBil_tmul (v : V.M) (m : M.M) (y : U.rightModule.M) :
    fwdBil V U M (v ⊗ₜ[k] m : V.M ⊗[k] M.M) y =
      (v ⊗ₜ[k] (tensorPure U M).toLinearMap m y : V.M ⊗[k] (tensorObj U M).M) := rfl

lemma fwdBil_mem {p q : ℤ} {x : (absoluteTensorModule V M).M}
    (hx : x ∈ (absoluteTensorModule V M).grading p) {y : U.rightModule.M}
    (hy : y ∈ U.rightModule.grading q) :
    fwdBil V U M x y ∈ (absoluteTensorModule V (tensorObj U M)).grading (p + q) := by
  change x ∈ absModGrading V M p at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, r, v, m, hv, hm, rfl, rfl⟩ := hx
    rw [fwdBil_tmul]
    have h := absModTmul_mem V (tensorObj U M) s (r + q) v _ hv
      ((tensorPure U M).map_grading r q ⟨m, hm⟩ ⟨y, hy⟩)
    rwa [← add_assoc] at h
  | zero => rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  | add x x' _ _ hx hx' => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hx hx'
  | smul r x _ hx => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r hx

lemma fwdBil_d {p : ℤ} {x : (absoluteTensorModule V M).M}
    (hx : x ∈ (absoluteTensorModule V M).grading p) (y : U.rightModule.M) :
    absModDifferential V (tensorObj U M) (fwdBil V U M x y) =
      fwdBil V U M (absModDifferential V M x) y +
        (p.negOnePow : ℤ) • fwdBil V U M x (U.rightModule.d y) := by
  change x ∈ absModGrading V M p at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, r, v, m, hv, hm, rfl, rfl⟩ := hx
    rw [fwdBil_tmul, absModDifferential_tmul V (tensorObj U M) s ⟨v, hv⟩,
      absModDifferential_tmul V M s ⟨v, hv⟩]
    change _ = fwdBil V U M (V.d v ⊗ₜ m + ((s.negOnePow : ℤ) • (v ⊗ₜ M.d m))) y + _
    rw [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, fwdBil_tmul, fwdBil_tmul,
      fwdBil_tmul, (tensorPure U M).map_d r ⟨m, hm⟩ y]
    simp only [TensorProduct.tmul_add, ExtTensor.tmul_zsmul, smul_add, smul_smul,
      ← Units.val_mul, ← Int.negOnePow_add]
    abel
  | zero => simp
  | add x x' _ _ hx hx' =>
    simp only [map_add, LinearMap.add_apply, hx, hx', smul_add]
    abel
  | smul r x _ hx =>
    simp only [map_smul, LinearMap.smul_apply, hx, smul_add]
    rw [smul_comm r]

/-- `fwdBil` as a balanced bilinear map. -/
def fwdBal : BalancedBilinearMap (absoluteTensorModule V M) U
    (absoluteTensorModule V (tensorObj U M)) where
  toLinearMap := fwdBil V U M
  map_grading p q x y := fwdBil_mem V U M x.2 y.2
  map_d p x y := fwdBil_d V U M x.2 y
  balance p q n x y a := by
    obtain ⟨x, hx⟩ := x
    change x ∈ absModGrading V M p at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, r, v, m, hv, hm, rfl, rfl⟩ := hx
      change fwdBil V U M (MulOpposite.op (a : B.A) • (v ⊗ₜ[k] m : V.M ⊗[k] M.M)) _ = _
      rw [absMod_smul_tmul, fwdBil_tmul, fwdBil_tmul]
      congr 1
      exact (tensorPure U M).balance r q n ⟨m, hm⟩ y a
    | zero => simp
    | add x x' _ _ hx hx' =>
      change fwdBil V U M (MulOpposite.op (a : B.A) • (x + x')) _ = fwdBil V U M (x + x') _
      change fwdBil V U M (MulOpposite.op (a : B.A) • x) _ = fwdBil V U M x _ at hx
      change fwdBil V U M (MulOpposite.op (a : B.A) • x') _ = fwdBil V U M x' _ at hx'
      rw [smul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hx']
    | smul r x _ hx =>
      change fwdBil V U M (MulOpposite.op (a : B.A) • (r • x)) _ = fwdBil V U M (r • x) _
      change fwdBil V U M (MulOpposite.op (a : B.A) • x) _ = fwdBil V U M x _ at hx
      rw [smul_comm (MulOpposite.op (a : B.A)) r x, LinearMap.map_smul, LinearMap.map_smul,
        LinearMap.smul_apply, LinearMap.smul_apply, hx]
  map_right x y c := by
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' =>
      rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hx']
      exact (smul_add (MulOpposite.op c) _ _).symm
    | tmul v m =>
      rw [fwdBil_tmul, fwdBil_tmul, (tensorPure U M).map_right, absMod_smul_tmul]

/-- The comparison `(V ⊗ M) ⊗_B U ⟶ V ⊗ (M ⊗_B U)`. -/
def fwd : DifferentialGradedModule.Hom (tensorObj U (absoluteTensorModule V M))
    (absoluteTensorModule V (tensorObj U M)) :=
  ((tensorDGFunctor U).universal _ _ (fwdBal V U M)).exists.choose

lemma fwd_pure (x : (absoluteTensorModule V M).M) (y : U.rightModule.M) :
    (fwd V U M).toFun ((tensorPure U (absoluteTensorModule V M)).toLinearMap x y) =
      fwdBil V U M x y :=
  ((tensorDGFunctor U).universal _ _ (fwdBal V U M)).exists.choose_spec x y

/-- `m ↦ v ⊗ m`, a homogeneous map of degree `p`. -/
def iota (p : ℤ) : V.grading p →ₗ[k] HomogeneousMap B M (absoluteTensorModule V M) p where
  toFun v := ⟨TensorProduct.mk k V.M M.M v, by
    rw [mem_homogeneousMapSubmodule]
    refine ⟨fun i x hx ↦ ?_, fun b x ↦ (absMod_smul_tmul V M v x b).symm⟩
    rw [add_comm]
    exact absModTmul_mem V M p i v x v.2 hx⟩
  map_add' v v' := by ext x; exact TensorProduct.add_tmul _ _ _
  map_smul' r v := by ext x; exact TensorProduct.smul_tmul' _ _ _

/-- `v ⊗ w ↦ (v ⊗ -) ⊗_B U` applied to `w`. -/
def invBil : V.M →ₗ[k] (tensorObj U M).M →ₗ[k] (tensorObj U (absoluteTensorModule V M)).M :=
  DirectSum.toModule k ℤ _ (fun p ↦
    { toFun v := ((tensorDGFunctor U).functor.map (show (dgCategory B).Hom M
          (absoluteTensorModule V M) p from iota V M p v)).val
      map_add' v v' := by
        rw [map_add]
        exact congrArg Subtype.val ((tensorDGFunctor U).functor.map_add _ _)
      map_smul' r v := by
        rw [map_smul]
        exact congrArg Subtype.val ((tensorDGFunctor U).functor.map_smul _ _) }) ∘ₗ
    (DirectSum.decomposeLinearEquiv V.grading).toLinearMap

lemma invBil_pure {p : ℤ} {v : V.M} (hv : v ∈ V.grading p) (m : M.M) (y : U.rightModule.M) :
    invBil V U M v ((tensorPure U M).toLinearMap m y) =
      (tensorPure U (absoluteTensorModule V M)).toLinearMap (v ⊗ₜ[k] m : V.M ⊗[k] M.M) y := by
  rw [invBil, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hv,
    ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
  exact (tensorDGFunctor U).map_pure _ m y

lemma inv_fwd : (TensorProduct.lift (invBil V U M)) ∘ₗ (fwd V U M).toFun = LinearMap.id := by
  refine tensorObj_linearMap_ext U _ _ _ fun x y ↦ ?_
  rw [LinearMap.comp_apply, fwd_pure, LinearMap.id_apply]
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' =>
    rw [map_add, LinearMap.add_apply, map_add, hx, hx', map_add, LinearMap.add_apply]
  | tmul v m =>
    rw [fwdBil_tmul, TensorProduct.lift.tmul]
    induction v using DirectSum.Decomposition.inductionOn V.grading with
    | zero => simp
    | add v v' hv hv' =>
      rw [map_add, LinearMap.add_apply, hv, hv', TensorProduct.add_tmul, map_add,
        LinearMap.add_apply]
    | @homogeneous p v => exact invBil_pure V U M v.2 m y

lemma fwd_inv : (fwd V U M).toFun ∘ₗ (TensorProduct.lift (invBil V U M)) = LinearMap.id := by
  refine TensorProduct.ext' fun v w ↦ ?_
  rw [LinearMap.comp_apply, TensorProduct.lift.tmul, LinearMap.id_apply]
  induction v using DirectSum.Decomposition.inductionOn V.grading with
  | zero => simp
  | add v v' hv hv' =>
    rw [map_add, LinearMap.add_apply, map_add, hv, hv', TensorProduct.add_tmul]
  | @homogeneous p v =>
    have h : (fwd V U M).toFun ∘ₗ invBil V U M (v : V.M) = TensorProduct.mk k V.M _ (v : V.M) :=
      tensorObj_linearMap_ext U M _ _ fun m y ↦ by
        rw [LinearMap.comp_apply, invBil_pure V U M v.2, fwd_pure, fwdBil_tmul]
        rfl
    exact LinearMap.congr_fun h w

/-- **`(V ⊗ M) ⊗_B U ≅ V ⊗ (M ⊗_B U)`.** -/
def iso : tensorObj U (absoluteTensorModule V M) ≅ absoluteTensorModule V (tensorObj U M) :=
  Hom.isoOfBijective (fwd V U M)
    ⟨Function.LeftInverse.injective (g := TensorProduct.lift (invBil V U M))
      fun x ↦ LinearMap.congr_fun (inv_fwd V U M) x,
     Function.RightInverse.surjective (g := TensorProduct.lift (invBil V U M))
      fun x ↦ LinearMap.congr_fun (fwd_inv V U M) x⟩

end AbsCompare
namespace ExtCompare

open DifferentialGradedAlgebra


variable {X Y : DifferentialGradedAlgebra.{u, u} k} (M : DifferentialGradedModule.{u, u, u} Y)

/-- `X ⊠ M`. -/
abbrev T : DifferentialGradedModule.{u, u, u} (tensorProduct X Y) :=
  ExtTensor.extTensor (regularModule X) M

instance tModule : Module (tensorProduct X Y).Aᵐᵒᵖ (T (X := X) M).M := (T (X := X) M).rmodule

instance tTower : IsScalarTower k (tensorProduct X Y).Aᵐᵒᵖ (T (X := X) M).M :=
  (T (X := X) M).isScalarTower

lemma one_mem : (1 : X.A) ∈ (regularModule X).grading 0 := SetLike.GradedOne.one_mem

/-- `1 ⊗ m`. -/
def tm (m : M.M) : (T (X := X) M).M := (1 : X.A) ⊗ₜ[k] m

/-- `(m, t) ↦ (1 ⊗ m) t`. -/
def thetaBil : M.M →ₗ[k] (regular (tensorInclRight X Y)).rightModule.M →ₗ[k] (T (X := X) M).M :=
  LinearMap.mk₂ k (fun m t ↦ MulOpposite.op (α := (tensorProduct X Y).A) t • tm M m)
    (fun m m' t ↦ by rw [tm, tm, tm, TensorProduct.tmul_add, smul_add])
    (fun r m t ↦ by rw [tm, tm, TensorProduct.tmul_smul]; exact ExtTensor.smul_comm' _ _ _)
    (fun m t t' ↦ add_smul (MulOpposite.op (α := (tensorProduct X Y).A) t)
      (MulOpposite.op (α := (tensorProduct X Y).A) t') (tm M m))
    (fun r m t ↦ smul_assoc r (MulOpposite.op (α := (tensorProduct X Y).A) t) (tm M m))

lemma thetaBil_apply (m : M.M) (t : (regular (tensorInclRight X Y)).rightModule.M) :
    thetaBil M m t = MulOpposite.op (α := (tensorProduct X Y).A) t • tm M m := rfl

/-- `op t • -` on `X ⊠ M` with `t` a pure tensor. -/
lemma smul_tm {i : ℤ} {a : X.A} (ha : a ∈ X.grading i) (c : Y.A) {r : ℤ} {m : M.M}
    (hm : m ∈ M.grading r) :
    MulOpposite.op (α := (tensorProduct X Y).A) (a ᵍ⊗ₜ[k] c : X.grading ᵍ⊗[k] Y.grading) •
        tm (X := X) M m = ((i * r).negOnePow : ℤ) • ((a ⊗ₜ[k] (MulOpposite.op c • m) : X.A ⊗[k] M.M) :
          (T (X := X) M).M) := by
  have h := ExtTensor.smul_tmul_tmul (M := regularModule X) (N := M) ha c (1 : X.A) hm
  rw [show MulOpposite.op a • (1 : (regularModule X).M) = a from
    (MulOpposite.smul_eq_mul_unop _ _).trans (one_mul a)] at h
  exact h

lemma tm_mem {r : ℤ} {m : M.M} (hm : m ∈ M.grading r) : tm (X := X) M m ∈ (T (X := X) M).grading r := by
  have h := absModTmul_mem (regularModule X) M 0 r (1 : X.A) m one_mem hm
  rwa [zero_add] at h

lemma d_tm (m : M.M) : (T (X := X) M).d (tm (X := X) M m) = tm (X := X) M (M.d m) := by
  have h := absModDifferential_tmul (regularModule X) M 0 ⟨1, one_mem⟩ m
  change absModDifferential (regularModule X) M ((1 : X.A) ⊗ₜ[k] m) = (1 : X.A) ⊗ₜ[k] M.d m
  rw [h]
  change X.d 1 ⊗ₜ[k] m + _ = _
  rw [DifferentialGradedAlgebra.d_one_eq_zero, TensorProduct.zero_tmul, zero_add,
    Int.negOnePow_zero, Units.val_one, one_smul]

lemma incl_smul_tm {n : ℤ} (a : Y.grading n) {r : ℤ} {m : M.M} (hm : m ∈ M.grading r) :
    MulOpposite.op (α := (tensorProduct X Y).A) ((tensorInclRight X Y).toAlgebraHom a) • tm (X := X) M m =
      tm (X := X) M (MulOpposite.op (a : Y.A) • m) := by
  rw [tensorInclRight_toAlgebraHom, GradedTensorProduct.includeRight_apply]
  rw [smul_tm (X := X) M one_mem _ hm, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
  rfl

lemma d_smul_tm (t : (tensorProduct X Y).A) {p : ℤ} {m : M.M} (hm : m ∈ M.grading p) :
    (T (X := X) M).d (MulOpposite.op t • tm (X := X) M m) =
      MulOpposite.op t • tm (X := X) M (M.d m) +
        (p.negOnePow : ℤ) • (MulOpposite.op ((tensorProduct X Y).d t) • tm (X := X) M m) := by
  induction t using DirectSum.Decomposition.inductionOn (tensorProduct X Y).grading with
  | zero => simp
  | add y y' hy hy' =>
    rw [MulOpposite.op_add, add_smul, map_add, hy, hy', map_add, MulOpposite.op_add, add_smul,
      add_smul, smul_add]
    abel
  | @homogeneous q y =>
    rw [(T (X := X) M).leibniz p q _ (y : (tensorProduct X Y).A) (tm_mem M hm) y.2, d_tm]

/-- `thetaBil` as a balanced bilinear map. -/
def thetaBal : BalancedBilinearMap M (regular (tensorInclRight X Y)) (T (X := X) M) where
  toLinearMap := thetaBil M
  map_grading p q x y := by
    exact (T (X := X) M).smul_mem p q _ y.1 (tm_mem M x.2) y.2
  map_d p x y := d_smul_tm M y x.2
  balance p q n x y a := by
    refine Eq.trans ?_ (congrArg (thetaBil M (x : M.M))
      (regularBimoduleStructure_action (tensorInclRight X Y) n q a y).symm)
    rw [thetaBil_apply]
    change _ = MulOpposite.op (α := (tensorProduct X Y).A)
      ((tensorInclRight X Y).toAlgebraHom (a : Y.A) * @id (tensorProduct X Y).A y.1) •
        tm (X := X) M x
    rw [MulOpposite.op_mul, mul_smul, incl_smul_tm M a x.2]
    rfl
  map_right x y b := by
    rw [thetaBil_apply, thetaBil_apply]
    exact mul_smul _ _ _

/-- `M ⊗_Y (X ⊗ Y)`. -/
abbrev E : DifferentialGradedModule.{u, u, u} (tensorProduct X Y) :=
  tensorObj (regular (tensorInclRight X Y)) M

/-- The comparison `M ⊗_Y (X ⊗ Y) ⟶ X ⊠ M`. -/
def theta : DifferentialGradedModule.Hom (E (X := X) M) (T (X := X) M) :=
  ((tensorDGFunctor (regular (tensorInclRight X Y))).universal _ _ (thetaBal M)).exists.choose

lemma theta_pure (x : M.M) (y : (regular (tensorInclRight X Y)).rightModule.M) :
    (theta M).toFun ((tensorPure (regular (tensorInclRight X Y)) M).toLinearMap x y) =
      thetaBil M x y :=
  ((tensorDGFunctor (regular (tensorInclRight X Y))).universal _ _ (thetaBal M)).exists.choose_spec
    x y

lemma theta_pure' (x : M.M) (y : (tensorProduct X Y).A) :
    (theta (X := X) M).toFun ((tensorPure (regular (tensorInclRight X Y)) M).toLinearMap x y) =
      MulOpposite.op y • tm (X := X) M x :=
  theta_pure M x y

/-- `l ↦ (m ↦ (-1)^{|l||m|} (m ⊗ 1)(l ⊗ 1))`. -/
def epsBil : X.A →ₗ[k] M.M →ₗ[k] (E (X := X) M).M :=
  DirectSum.toModule k ℤ _ (fun p ↦
    (LinearMap.llcomp k M.M (E (X := X) M).M (E (X := X) M).M).flip
        ((tensorPure (regular (tensorInclRight X Y)) M).toLinearMap.flip
          (1 : (tensorProduct X Y).A) ∘ₗ ExtTensor.sign M p) ∘ₗ
      ExtTensor.rmul (E (X := X) M) ∘ₗ (tensorInclLeft X Y).toAlgebraHom.toLinearMap ∘ₗ
        (X.grading p).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv X.grading).toLinearMap

lemma epsBil_apply {p : ℤ} {l : X.A} (hl : l ∈ X.grading p) (m : M.M) :
    epsBil M l m = MulOpposite.op ((tensorInclLeft X Y).toAlgebraHom l) •
      (tensorPure (regular (tensorInclRight X Y)) M).toLinearMap (ExtTensor.sign M p m)
        (1 : (tensorProduct X Y).A) := by
  rw [epsBil, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hl,
    ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
  rfl

lemma inclLeft_eq (l : X.A) : (tensorInclLeft X Y).toAlgebraHom l =
    (l ᵍ⊗ₜ[k] (1 : Y.A) : X.grading ᵍ⊗[k] Y.grading) := rfl

lemma sq_sign {V : Type u} [AddCommGroup V] (n : ℤ) (z : V) :
    (n.negOnePow : ℤ) • ((n.negOnePow : ℤ) • z) = z := by
  rw [ExtTensor.negOnePow_smul_smul, ← two_mul, Int.negOnePow_two_mul, Units.val_one, one_smul]

lemma theta_eps : (theta (X := X) M).toFun ∘ₗ TensorProduct.lift (epsBil (X := X) M) = LinearMap.id := by
  refine TensorProduct.ext' fun l m ↦ ?_
  rw [LinearMap.comp_apply, TensorProduct.lift.tmul, LinearMap.id_apply]
  induction l using DirectSum.Decomposition.inductionOn X.grading with
  | zero => simp
  | add l l' hl hl' => rw [map_add, LinearMap.add_apply, map_add, hl, hl', TensorProduct.add_tmul]
  | @homogeneous p l =>
    induction m using DirectSum.Decomposition.inductionOn M.grading with
    | zero => simp
    | add m m' hm hm' => rw [map_add, map_add, hm, hm', TensorProduct.tmul_add]
    | @homogeneous r m =>
      rw [epsBil_apply M l.2, (theta (X := X) M).map_smul, theta_pure',
        ExtTensor.sign_apply_of_mem p r m.2, MulOpposite.op_one, one_smul]
      have h1 : tm (X := X) M (((p * r).negOnePow : ℤ) • (m : M.M)) =
          ((p * r).negOnePow : ℤ) • tm (X := X) M m := ExtTensor.tmul_zsmul _ _ _
      rw [h1, ExtTensor.smul_zsmul, inclLeft_eq, smul_tm M l.2 1 m.2, MulOpposite.op_one,
        one_smul, sq_sign]

/-- The pure tensors of `M ⊗_Y (X ⊗ Y)`. -/
abbrev pureE : M.M →ₗ[k] (tensorProduct X Y).A →ₗ[k] (E (X := X) M).M :=
  (tensorPure (regular (tensorInclRight X Y)) M).toLinearMap

lemma one_mem_tensor : (1 : (tensorProduct X Y).A) ∈ (tensorProduct X Y).grading 0 :=
  SetLike.GradedOne.one_mem

lemma pure_smul_one {r j : ℤ} {x : M.M} (hx : x ∈ M.grading r) {c : Y.A}
    (hc : c ∈ Y.grading j) :
    pureE M (MulOpposite.op c • x) (1 : (tensorProduct X Y).A) =
      pureE M x ((1 : X.A) ᵍ⊗ₜ[k] c : X.grading ᵍ⊗[k] Y.grading) := by
  have h := (tensorPure (regular (tensorInclRight X Y)) M).balance r 0 j ⟨x, hx⟩
    ⟨(1 : (tensorProduct X Y).A), one_mem_tensor⟩ ⟨c, hc⟩
  refine h.trans (congrArg _ ?_)
  refine (regularBimoduleStructure_action (tensorInclRight X Y) j 0 ⟨c, hc⟩ _).trans ?_
  change (tensorInclRight X Y).toAlgebraHom c * 1 = _
  rw [mul_one]
  rfl

lemma smul_pure_one_tmul (x : M.M) {i j : ℤ} {a : X.A} (ha : a ∈ X.grading i) {c : Y.A}
    (hc : c ∈ Y.grading j) :
    MulOpposite.op (α := (tensorProduct X Y).A) (a ᵍ⊗ₜ[k] (1 : Y.A) : X.grading ᵍ⊗[k] Y.grading) •
        pureE M x ((1 : X.A) ᵍ⊗ₜ[k] c : X.grading ᵍ⊗[k] Y.grading) =
      ((j * i).negOnePow : ℤ) • pureE M x (a ᵍ⊗ₜ[k] c : X.grading ᵍ⊗[k] Y.grading) := by
  refine ((tensorPure (regular (tensorInclRight X Y)) M).map_right x _ _).symm.trans ?_
  have h := GradedTensorProduct.tmul_coe_mul_coe_tmul X.grading Y.grading (1 : X.A)
    (⟨c, hc⟩ : Y.grading j) (⟨a, ha⟩ : X.grading i) (1 : Y.A)
  rw [one_mul, mul_one, ← Int.negOnePow_def, Units.smul_def] at h
  rw [← map_zsmul]
  congr 1

lemma eps_theta_tmul {r i j : ℤ} {x : M.M} (hx : x ∈ M.grading r) {a : X.A}
    (ha : a ∈ X.grading i) {c : Y.A} (hc : c ∈ Y.grading j) :
    TensorProduct.lift (epsBil (X := X) M) (MulOpposite.op (α := (tensorProduct X Y).A)
        (a ᵍ⊗ₜ[k] c : X.grading ᵍ⊗[k] Y.grading) • tm (X := X) M x) =
      pureE M x (a ᵍ⊗ₜ[k] c : X.grading ᵍ⊗[k] Y.grading) := by
  rw [smul_tm M ha c hx, map_zsmul, TensorProduct.lift.tmul, epsBil_apply M ha,
    ExtTensor.sign_apply_of_mem i (r + j) (M.smul_mem r j x c hx hc)]
  change ((i * r).negOnePow : ℤ) • MulOpposite.op (α := (tensorProduct X Y).A)
      (a ᵍ⊗ₜ[k] (1 : Y.A) : X.grading ᵍ⊗[k] Y.grading) •
      pureE M (((i * (r + j)).negOnePow : ℤ) • (MulOpposite.op c • x))
        (1 : (tensorProduct X Y).A) = _
  rw [map_zsmul, LinearMap.smul_apply, pure_smul_one M hx hc,
    smul_comm (MulOpposite.op _) ((i * (r + j)).negOnePow : ℤ), smul_pure_one_tmul M x ha hc,
    ExtTensor.negOnePow_smul_smul, ExtTensor.negOnePow_smul_smul,
    show i * r + i * (r + j) + j * i = 2 * (i * r + i * j) by ring, Int.negOnePow_two_mul,
    Units.val_one, one_smul]

lemma eps_theta : TensorProduct.lift (epsBil (X := X) M) ∘ₗ (theta (X := X) M).toFun =
    LinearMap.id := by
  refine tensorObj_linearMap_ext _ M _ _ fun x y ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero => simp
  | add x x' hx hx' =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, hx, hx']
  | @homogeneous r x =>
    refine tensorProduct_induction (P := fun y : (tensorProduct X Y).A ↦
      TensorProduct.lift (epsBil (X := X) M) ((theta (X := X) M).toFun (pureE M x y)) =
        pureE M x y) ?_ ?_ ?_ y
    · simp
    · intro y y' hy hy'
      rw [map_add, map_add, map_add, hy, hy']
    · intro i j a c ha hc
      refine (congrArg _ (theta_pure' M x _)).trans ?_
      exact eps_theta_tmul M x.2 ha hc

/-- **`M ⊗_Y (X ⊗ Y) ≅ X ⊠ M`.** -/
def iso : E (X := X) M ≅ T (X := X) M :=
  Hom.isoOfBijective (theta (X := X) M)
    ⟨Function.LeftInverse.injective (g := TensorProduct.lift (epsBil (X := X) M))
      fun x ↦ LinearMap.congr_fun (eps_theta M) x,
     Function.RightInverse.surjective (g := TensorProduct.lift (epsBil (X := X) M))
      fun x ↦ LinearMap.congr_fun (theta_eps M) x⟩

end ExtCompare

end GorensteinSymmetry.Part4

end
