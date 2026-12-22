module

public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorPlainIso
public import GorensteinSymmetry.Part4.FieldBaseChange
public import GorensteinSymmetry.Part4.GraphConstruction

/-! # Extension along the left inclusion is `- ⊠ Y`

For a dg `X`-module `M`, `M ⊗_X (X ⊗ Y) ≅ M ⊠ Y` as dg `X ⊗ Y`-modules (`ExtCompareL.iso`), by
`m ⊗ t ↦ (m ⊗ 1) t`, with inverse `m ⊗ c ↦ m ⊗ (1 ⊗ c)`. No signs occur. Hence `Q (M ⊠ Y)` is
compact when `M` is K-projective with `Q M` compact (`isCompactObject_q_extTensor_regular`). -/

open CategoryTheory DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
open scoped TensorProduct

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k]

namespace ExtCompareL

open DifferentialGradedAlgebra

variable {X Y : DifferentialGradedAlgebra.{u, u} k} (M : DifferentialGradedModule.{u, u, u} X)

/-- `M ⊠ Y`. -/
abbrev T : DifferentialGradedModule.{u, u, u} (tensorProduct X Y) :=
  ExtTensor.extTensor M (regularModule Y)

instance tModule : Module (tensorProduct X Y).Aᵐᵒᵖ (T (Y := Y) M).M := (T (Y := Y) M).rmodule

instance tTower : IsScalarTower k (tensorProduct X Y).Aᵐᵒᵖ (T (Y := Y) M).M :=
  (T (Y := Y) M).isScalarTower

lemma one_mem : (1 : Y.A) ∈ (regularModule Y).grading 0 := SetLike.GradedOne.one_mem

lemma one_memX : (1 : X.A) ∈ X.grading 0 := SetLike.GradedOne.one_mem

/-- `m ⊗ 1`. -/
def tm (m : M.M) : (T (Y := Y) M).M := m ⊗ₜ[k] (1 : Y.A)

/-- `(m, t) ↦ (m ⊗ 1) t`. -/
def thetaBil : M.M →ₗ[k] (regular (tensorInclLeft X Y)).rightModule.M →ₗ[k] (T (Y := Y) M).M :=
  LinearMap.mk₂ k (fun m t ↦ MulOpposite.op (α := (tensorProduct X Y).A) t • tm M m)
    (fun m m' t ↦ by rw [tm, tm, tm, TensorProduct.add_tmul, smul_add])
    (fun r m t ↦ by rw [tm, tm, ← TensorProduct.smul_tmul']; exact ExtTensor.smul_comm' _ _ _)
    (fun m t t' ↦ add_smul (MulOpposite.op (α := (tensorProduct X Y).A) t)
      (MulOpposite.op (α := (tensorProduct X Y).A) t') (tm M m))
    (fun r m t ↦ smul_assoc r (MulOpposite.op (α := (tensorProduct X Y).A) t) (tm M m))

lemma thetaBil_apply (m : M.M) (t : (regular (tensorInclLeft X Y)).rightModule.M) :
    thetaBil M m t = MulOpposite.op (α := (tensorProduct X Y).A) t • tm M m := rfl

/-- `op (a ⊗ c) • (m ⊗ 1) = (m a) ⊗ c`. -/
lemma smul_tm {i : ℤ} {a : X.A} (ha : a ∈ X.grading i) (c : Y.A) (m : M.M) :
    MulOpposite.op (α := (tensorProduct X Y).A) (a ᵍ⊗ₜ[k] c : X.grading ᵍ⊗[k] Y.grading) •
        tm (Y := Y) M m = (((MulOpposite.op a • m) ⊗ₜ[k] c : M.M ⊗[k] Y.A) : (T (Y := Y) M).M) := by
  have h := ExtTensor.smul_tmul_tmul (M := M) (N := regularModule Y) ha c m (one_mem (Y := Y))
  rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul] at h
  refine h.trans ?_
  change ((MulOpposite.op a • m) ⊗ₜ[k] ((1 : Y.A) * c) : M.M ⊗[k] Y.A) = _
  rw [one_mul]

lemma tm_mem {r : ℤ} {m : M.M} (hm : m ∈ M.grading r) :
    tm (Y := Y) M m ∈ (T (Y := Y) M).grading r := by
  have h := absModTmul_mem M (regularModule Y) r 0 m (1 : Y.A) hm one_mem
  rwa [add_zero] at h

lemma d_tm {r : ℤ} {m : M.M} (hm : m ∈ M.grading r) :
    (T (Y := Y) M).d (tm (Y := Y) M m) = tm (Y := Y) M (M.d m) := by
  have h := absModDifferential_tmul M (regularModule Y) r ⟨m, hm⟩ (1 : Y.A)
  change absModDifferential M (regularModule Y) (m ⊗ₜ[k] (1 : Y.A)) = M.d m ⊗ₜ[k] (1 : Y.A)
  rw [h]
  change _ + _ • (m ⊗ₜ[k] Y.d 1) = _
  rw [DifferentialGradedAlgebra.d_one_eq_zero, TensorProduct.tmul_zero, smul_zero, add_zero]

lemma incl_smul_tm {n : ℤ} (a : X.grading n) (m : M.M) :
    MulOpposite.op (α := (tensorProduct X Y).A) ((tensorInclLeft X Y).toAlgebraHom a) •
        tm (Y := Y) M m = tm (Y := Y) M (MulOpposite.op (a : X.A) • m) := by
  rw [tensorInclLeft_toAlgebraHom, GradedTensorProduct.includeLeft_apply]
  exact smul_tm M a.2 1 m

lemma d_smul_tm (t : (tensorProduct X Y).A) {p : ℤ} {m : M.M} (hm : m ∈ M.grading p) :
    (T (Y := Y) M).d (MulOpposite.op t • tm (Y := Y) M m) =
      MulOpposite.op t • tm (Y := Y) M (M.d m) +
        (p.negOnePow : ℤ) • (MulOpposite.op ((tensorProduct X Y).d t) • tm (Y := Y) M m) := by
  induction t using DirectSum.Decomposition.inductionOn (tensorProduct X Y).grading with
  | zero => simp
  | add y y' hy hy' =>
    rw [MulOpposite.op_add, add_smul, map_add, hy, hy', map_add, MulOpposite.op_add, add_smul,
      add_smul, smul_add]
    abel
  | @homogeneous q y =>
    rw [(T (Y := Y) M).leibniz p q _ (y : (tensorProduct X Y).A) (tm_mem M hm) y.2, d_tm M hm]

/-- `thetaBil` as a balanced bilinear map. -/
def thetaBal : BalancedBilinearMap M (regular (tensorInclLeft X Y)) (T (Y := Y) M) where
  toLinearMap := thetaBil M
  map_grading p q x y := (T (Y := Y) M).smul_mem p q _ y.1 (tm_mem M x.2) y.2
  map_d p x y := d_smul_tm M y x.2
  balance p q n x y a := by
    refine Eq.trans ?_ (congrArg (thetaBil M (x : M.M))
      (regularBimoduleStructure_action (tensorInclLeft X Y) n q a y).symm)
    rw [thetaBil_apply]
    change _ = MulOpposite.op (α := (tensorProduct X Y).A)
      ((tensorInclLeft X Y).toAlgebraHom (a : X.A) * @id (tensorProduct X Y).A y.1) •
        tm (Y := Y) M x
    rw [MulOpposite.op_mul, mul_smul, incl_smul_tm M a]
    rfl
  map_right x y b := by
    rw [thetaBil_apply, thetaBil_apply]
    exact mul_smul _ _ _

/-- `M ⊗_X (X ⊗ Y)`. -/
abbrev E : DifferentialGradedModule.{u, u, u} (tensorProduct X Y) :=
  tensorObj (regular (tensorInclLeft X Y)) M

/-- The comparison `M ⊗_X (X ⊗ Y) ⟶ M ⊠ Y`. -/
def theta : DifferentialGradedModule.Hom (E (Y := Y) M) (T (Y := Y) M) :=
  ((tensorDGFunctor (regular (tensorInclLeft X Y))).universal _ _ (thetaBal M)).exists.choose

/-- The pure tensors of `M ⊗_X (X ⊗ Y)`. -/
abbrev pureE : M.M →ₗ[k] (tensorProduct X Y).A →ₗ[k] (E (Y := Y) M).M :=
  (tensorPure (regular (tensorInclLeft X Y)) M).toLinearMap

lemma theta_pure (x : M.M) (y : (tensorProduct X Y).A) :
    (theta (Y := Y) M).toFun (pureE M x y) =
      MulOpposite.op y • tm (Y := Y) M x :=
  ((tensorDGFunctor (regular (tensorInclLeft X Y))).universal _ _ (thetaBal M)).exists.choose_spec
    x y

/-- `m ⊗ c ↦ m ⊗ (1 ⊗ c)`. -/
def epsBil : M.M →ₗ[k] Y.A →ₗ[k] (E (Y := Y) M).M :=
  (pureE (Y := Y) M).compl₂ (tensorInclRight X Y).toAlgebraHom.toLinearMap

lemma epsBil_apply (m : M.M) (c : Y.A) :
    epsBil M m c = pureE M m ((1 : X.A) ᵍ⊗ₜ[k] c : X.grading ᵍ⊗[k] Y.grading) := rfl

lemma theta_eps :
    (theta (Y := Y) M).toFun ∘ₗ TensorProduct.lift (epsBil (Y := Y) M) = LinearMap.id := by
  refine TensorProduct.ext' fun m c ↦ ?_
  rw [LinearMap.comp_apply, TensorProduct.lift.tmul, LinearMap.id_apply, epsBil_apply,
    theta_pure, smul_tm M one_memX c m, MulOpposite.op_one, one_smul]

lemma eps_theta_tmul {r i j : ℤ} {x : M.M} (hx : x ∈ M.grading r) {a : X.A}
    (ha : a ∈ X.grading i) {c : Y.A} (hc : c ∈ Y.grading j) :
    TensorProduct.lift (epsBil (Y := Y) M) ((theta (Y := Y) M).toFun
        (pureE M x (a ᵍ⊗ₜ[k] c : X.grading ᵍ⊗[k] Y.grading))) =
      pureE M x (a ᵍ⊗ₜ[k] c : X.grading ᵍ⊗[k] Y.grading) := by
  rw [theta_pure, smul_tm M ha c x]
  change epsBil M (MulOpposite.op a • x) c = _
  rw [epsBil_apply]
  have hc' : ((1 : X.A) ᵍ⊗ₜ[k] c : X.grading ᵍ⊗[k] Y.grading) ∈ (tensorProduct X Y).grading j := by
    have h := tmul_mem_grading X Y 0 j 1 c one_memX hc
    rwa [zero_add] at h
  have h := (tensorPure (regular (tensorInclLeft X Y)) M).balance r j i ⟨x, hx⟩
    ⟨_, hc'⟩ ⟨a, ha⟩
  refine h.trans (congrArg _ ?_)
  refine (regularBimoduleStructure_action (tensorInclLeft X Y) i j ⟨a, ha⟩ _).trans ?_
  change (a ᵍ⊗ₜ[k] (1 : Y.A) : X.grading ᵍ⊗[k] Y.grading) *
    ((1 : X.A) ᵍ⊗ₜ[k] c : X.grading ᵍ⊗[k] Y.grading) = _
  exact GradedTensorProduct.tmul_one_mul_one_tmul X.grading Y.grading a c

lemma eps_theta :
    TensorProduct.lift (epsBil (Y := Y) M) ∘ₗ (theta (Y := Y) M).toFun = LinearMap.id := by
  refine tensorObj_linearMap_ext _ M _ _ fun x y ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero => simp
  | add x x' hx hx' => rw [map_add, LinearMap.add_apply, map_add, map_add, hx, hx']
  | @homogeneous r x =>
    refine tensorProduct_induction (P := fun y : (tensorProduct X Y).A ↦
      TensorProduct.lift (epsBil (Y := Y) M) ((theta (Y := Y) M).toFun (pureE M x y)) =
        pureE M x y) ?_ ?_ ?_ y
    · simp
    · intro y y' hy hy'
      rw [map_add, map_add, map_add, hy, hy']
    · intro i j a c ha hc
      exact eps_theta_tmul M x.2 ha hc

/-- **`M ⊗_X (X ⊗ Y) ≅ M ⊠ Y`.** -/
def iso : E (Y := Y) M ≅ T (Y := Y) M :=
  Hom.isoOfBijective (theta (Y := Y) M)
    ⟨Function.LeftInverse.injective (g := TensorProduct.lift (epsBil (Y := Y) M))
      fun x ↦ LinearMap.congr_fun (eps_theta M) x,
     Function.RightInverse.surjective (g := TensorProduct.lift (epsBil (Y := Y) M))
      fun x ↦ LinearMap.congr_fun (theta_eps M) x⟩

end ExtCompareL

/-- **`Q (M ⊠ Y)` is compact when `M` is K-projective with `Q M` compact.** -/
theorem isCompactObject_q_extTensor_regular {X Y : DifferentialGradedAlgebra.{u, u} k}
    (M : DifferentialGradedModule.{u, u, u} X)
    (hM : (acyclic' X).leftOrthogonal ((toHomotopyCategory X).obj M))
    (hc : IsCompactObject.{u} ((quasiIsomorphisms' X).Q.obj ((toHomotopyCategory X).obj M))) :
    IsCompactObject.{u} ((quasiIsomorphisms' (DifferentialGradedAlgebra.tensorProduct X Y)).Q.obj
      ((toHomotopyCategory _).obj (ExtTensor.extTensor M (regularModule Y)))) :=
  isCompactObject_of_iso
    (((quasiIsomorphisms' _).Q.mapIso ((toHomotopyCategory _).mapIso
      (ExtCompareL.iso (Y := Y) M))).symm ≪≫
      (derivedTensorObjIsoPlain (regular (DifferentialGradedAlgebra.tensorInclLeft X Y)) M hM).symm)
    (isCompactObject_derivedExtension (DifferentialGradedAlgebra.tensorInclLeft X Y) hc)

end GorensteinSymmetry.Part4

end
