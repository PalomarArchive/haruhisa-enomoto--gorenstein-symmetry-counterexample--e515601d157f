module

public import GorensteinSymmetry.Part5.SerrePairing
public import StacksFrontier.Algebra.DifferentialGraded.Endomorphism.BimoduleTotalization
public import StacksFrontier.Algebra.DifferentialGraded.Endomorphism.LeftModule
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestriction
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorHomAdjunction
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorLinear
public import StacksFrontier.Algebra.DifferentialGraded.Module.CanonicalDeltaFunctorStacksSign
public import StacksFrontier.Algebra.DifferentialGraded.Module.BaseChangeRestriction
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryDevissage
public import StacksFrontier.CategoryTheory.Triangulated.CompactObjects.ThickSubcategory

/-! # Upper-triangular differential graded algebras `[[A, M], [0, B]]`

Given differential graded `k`-algebras `A, B` and a differential graded `(A, B)`-bimodule `M`,
this file constructs the upper-triangular differential graded algebra
`triDGA A B M = [[A, M], [0, B]]` together with its recollement / gluing package on derived
categories of right dg modules. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open DifferentialGraded
open scoped DirectSum

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part5.Triangular

universe u

variable {k : Type u} [Field k]
variable (A B : DifferentialGradedAlgebra.{u, u} k) (M : DifferentialGraded.Bimodule A B)

/-! ### Left action totalization helpers -/

section LeftAct

variable {A B M}

/-- The totalized left `A`-action on `M`. -/
def leftAct (a : A.A) (m : M.rightModule.M) : M.rightModule.M :=
  leftActionTotal A B M.rightModule M.leftAction.val a m

@[simp] lemma leftAct_zero_left (m : M.rightModule.M) : leftAct (M := M) 0 m = 0 := by
  simp [leftAct]

@[simp] lemma leftAct_zero_right (a : A.A) : leftAct (M := M) a 0 = 0 := by
  simp [leftAct]

lemma leftAct_add_left (a₁ a₂ : A.A) (m : M.rightModule.M) :
    leftAct (M := M) (a₁ + a₂) m = leftAct (M := M) a₁ m + leftAct (M := M) a₂ m := by
  simp [leftAct]

lemma leftAct_add_right (a : A.A) (m₁ m₂ : M.rightModule.M) :
    leftAct (M := M) a (m₁ + m₂) = leftAct (M := M) a m₁ + leftAct (M := M) a m₂ := by
  simp [leftAct]

lemma leftAct_smul_left (c : k) (a : A.A) (m : M.rightModule.M) :
    leftAct (M := M) (c • a) m = c • leftAct (M := M) a m := by
  simp [leftAct]

lemma leftAct_smul_right (c : k) (a : A.A) (m : M.rightModule.M) :
    leftAct (M := M) a (c • m) = c • leftAct (M := M) a m := by
  simp [leftAct]

@[simp] lemma leftAct_one (m : M.rightModule.M) : leftAct (M := M) 1 m = m := by
  simp [leftAct, leftActionTotal_one]

lemma leftAct_mul (a₁ a₂ : A.A) (m : M.rightModule.M) :
    leftAct (M := M) (a₁ * a₂) m = leftAct (M := M) a₁ (leftAct (M := M) a₂ m) := by
  have h := (leftActionAlgHom A B M.rightModule M.leftAction.val).map_mul a₁ a₂
  exact congrArg (fun f : Module.End k M.rightModule.M ↦ f m) h

lemma leftAct_commutes_right (a : A.A) (b : B.A) (m : M.rightModule.M) :
    leftAct (M := M) a (MulOpposite.op b • m) = MulOpposite.op b • leftAct (M := M) a m := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add a₁ a₂ h₁ h₂ => simp [leftAct_add_left, h₁, h₂, smul_add]
  | @homogeneous n a =>
    induction b using DirectSum.Decomposition.inductionOn B.grading with
    | zero => simp
    | add b₁ b₂ h₁ h₂ =>
      simp only [MulOpposite.op_add, add_smul, leftAct_add_right, h₁, h₂]
    | @homogeneous q b =>
      exact leftActionTotal_commutes A B M.rightModule M.leftAction.val M.leftAction.property a b m

lemma leftAct_mem {n p : ℤ} {a : A.A} {m : M.rightModule.M}
    (ha : a ∈ A.grading n) (hm : m ∈ M.rightModule.grading p) :
    leftAct (M := M) a m ∈ M.rightModule.grading (n + p) := by
  have h := leftActionTotal_apply_mem A B M.rightModule M.leftAction.val ⟨a, ha⟩ ⟨m, hm⟩
  rwa [add_comm] at h

lemma leftAct_leibniz {n : ℤ} {a : A.A} (ha : a ∈ A.grading n) (m : M.rightModule.M) :
    M.rightModule.d (leftAct (M := M) a m) =
      leftAct (M := M) (A.d a) m + (n.negOnePow : ℤ) • leftAct (M := M) a (M.rightModule.d m) :=
  leftActionTotal_leibniz A B M.rightModule M.leftAction.val ⟨a, ha⟩ m

end LeftAct

/-! ### The upper-triangular carrier and DGA `[[A, M], [0, B]]` -/

/-- The carrier of the upper-triangular differential graded algebra `[[A, M], [0, B]]`. -/
@[ext]
structure TriCarrier where
  a : A.A
  m : M.rightModule.M
  b : B.A

namespace TriCarrier

variable {A B M}

instance : Zero (TriCarrier A B M) := ⟨⟨0, 0, 0⟩⟩
instance : One (TriCarrier A B M) := ⟨⟨1, 0, 1⟩⟩
instance : Add (TriCarrier A B M) := ⟨fun x y ↦ ⟨x.a + y.a, x.m + y.m, x.b + y.b⟩⟩
instance : Neg (TriCarrier A B M) := ⟨fun x ↦ ⟨-x.a, -x.m, -x.b⟩⟩
instance : Sub (TriCarrier A B M) := ⟨fun x y ↦ ⟨x.a - y.a, x.m - y.m, x.b - y.b⟩⟩
instance : SMul ℕ (TriCarrier A B M) := ⟨fun n x ↦ ⟨n • x.a, n • x.m, n • x.b⟩⟩
instance : SMul ℤ (TriCarrier A B M) := ⟨fun n x ↦ ⟨n • x.a, n • x.m, n • x.b⟩⟩
instance : SMul k (TriCarrier A B M) := ⟨fun c x ↦ ⟨c • x.a, c • x.m, c • x.b⟩⟩
instance : Mul (TriCarrier A B M) :=
  ⟨fun x y ↦ ⟨x.a * y.a, leftAct (M := M) x.a y.m + MulOpposite.op y.b • x.m, x.b * y.b⟩⟩

@[simp] lemma zero_a : (0 : TriCarrier A B M).a = 0 := rfl
@[simp] lemma zero_m : (0 : TriCarrier A B M).m = 0 := rfl
@[simp] lemma zero_b : (0 : TriCarrier A B M).b = 0 := rfl
@[simp] lemma one_a : (1 : TriCarrier A B M).a = 1 := rfl
@[simp] lemma one_m : (1 : TriCarrier A B M).m = 0 := rfl
@[simp] lemma one_b : (1 : TriCarrier A B M).b = 1 := rfl
@[simp] lemma add_a (x y : TriCarrier A B M) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_m (x y : TriCarrier A B M) : (x + y).m = x.m + y.m := rfl
@[simp] lemma add_b (x y : TriCarrier A B M) : (x + y).b = x.b + y.b := rfl
@[simp] lemma neg_a (x : TriCarrier A B M) : (-x).a = -x.a := rfl
@[simp] lemma neg_m (x : TriCarrier A B M) : (-x).m = -x.m := rfl
@[simp] lemma neg_b (x : TriCarrier A B M) : (-x).b = -x.b := rfl
@[simp] lemma sub_a (x y : TriCarrier A B M) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_m (x y : TriCarrier A B M) : (x - y).m = x.m - y.m := rfl
@[simp] lemma sub_b (x y : TriCarrier A B M) : (x - y).b = x.b - y.b := rfl
@[simp] lemma smul_a (c : k) (x : TriCarrier A B M) : (c • x).a = c • x.a := rfl
@[simp] lemma smul_m (c : k) (x : TriCarrier A B M) : (c • x).m = c • x.m := rfl
@[simp] lemma smul_b (c : k) (x : TriCarrier A B M) : (c • x).b = c • x.b := rfl
@[simp] lemma nsmul_a (n : ℕ) (x : TriCarrier A B M) : (n • x).a = n • x.a := rfl
@[simp] lemma nsmul_m (n : ℕ) (x : TriCarrier A B M) : (n • x).m = n • x.m := rfl
@[simp] lemma nsmul_b (n : ℕ) (x : TriCarrier A B M) : (n • x).b = n • x.b := rfl
@[simp] lemma zsmul_a (n : ℤ) (x : TriCarrier A B M) : (n • x).a = n • x.a := rfl
@[simp] lemma zsmul_m (n : ℤ) (x : TriCarrier A B M) : (n • x).m = n • x.m := rfl
@[simp] lemma zsmul_b (n : ℤ) (x : TriCarrier A B M) : (n • x).b = n • x.b := rfl
@[simp] lemma mul_a (x y : TriCarrier A B M) : (x * y).a = x.a * y.a := rfl
@[simp] lemma mul_m (x y : TriCarrier A B M) :
    (x * y).m = leftAct (M := M) x.a y.m + MulOpposite.op y.b • x.m := rfl
@[simp] lemma mul_b (x y : TriCarrier A B M) : (x * y).b = x.b * y.b := rfl

instance : Ring (TriCarrier A B M) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  nsmul := (· • ·)
  nsmul_zero _ := by ext <;> simp
  nsmul_succ _ _ := by ext <;> simp [add_smul]
  zsmul := (· • ·)
  zsmul_zero' _ := by ext <;> simp
  zsmul_succ' _ _ := by ext <;> simp [add_smul]
  zsmul_neg' n x := by
    ext
    · exact SubNegMonoid.zsmul_neg' n x.a
    · exact SubNegMonoid.zsmul_neg' n x.m
    · exact SubNegMonoid.zsmul_neg' n x.b
  left_distrib x y z := by
    ext
    · exact mul_add x.a y.a z.a
    · simp only [mul_m, add_m, add_b, leftAct_add_right, MulOpposite.op_add, add_smul]
      abel
    · exact mul_add x.b y.b z.b
  right_distrib x y z := by
    ext
    · exact add_mul x.a y.a z.a
    · simp only [mul_m, add_a, add_m, leftAct_add_left, smul_add]
      abel
    · exact add_mul x.b y.b z.b
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_assoc x y z := by
    ext
    · exact mul_assoc x.a y.a z.a
    · simp only [mul_m, mul_a, mul_b, leftAct_add_right, leftAct_mul, leftAct_commutes_right,
        smul_add, MulOpposite.op_mul, mul_smul]
      abel
    · exact mul_assoc x.b y.b z.b
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp

instance : Algebra k (TriCarrier A B M) where
  algebraMap :=
    { toFun := fun c ↦ ⟨algebraMap k A.A c, 0, algebraMap k B.A c⟩
      map_one' := by ext <;> simp
      map_mul' := fun _ _ ↦ by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun _ _ ↦ by ext <;> simp }
  commutes' c x := by
    ext
    · exact Algebra.commutes c x.a
    · simp only [mul_m, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, smul_zero, add_zero,
        leftAct_zero_right, zero_add]
      have h1 : leftAct (M := M) (algebraMap k A.A c) x.m = c • x.m := by
        rw [Algebra.algebraMap_eq_smul_one, leftAct_smul_left, leftAct_one]
      have h2 : MulOpposite.op (algebraMap k B.A c) • x.m = c • x.m := by
        rw [Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul, smul_assoc, MulOpposite.op_one,
          one_smul]
      exact h1.trans h2.symm
    · exact Algebra.commutes c x.b
  smul_def' c x := by
    ext
    · exact Algebra.smul_def c x.a
    · simp only [smul_m, mul_m, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, smul_zero, add_zero]
      rw [Algebra.algebraMap_eq_smul_one, leftAct_smul_left, leftAct_one]
    · exact Algebra.smul_def c x.b

/-- The degree-`n` homogeneous component of `TriCarrier A B M`. -/
def grading (A B : DifferentialGradedAlgebra.{u, u} k) (M : DifferentialGraded.Bimodule A B)
    (n : ℤ) : Submodule k (TriCarrier A B M) where
  carrier := {x | x.a ∈ A.grading n ∧ x.m ∈ M.rightModule.grading n ∧ x.b ∈ B.grading n}
  add_mem' hx hy :=
    ⟨(A.grading n).add_mem hx.1 hy.1,
     (M.rightModule.grading n).add_mem hx.2.1 hy.2.1,
     (B.grading n).add_mem hx.2.2 hy.2.2⟩
  zero_mem' := ⟨(A.grading n).zero_mem, (M.rightModule.grading n).zero_mem, (B.grading n).zero_mem⟩
  smul_mem' c _ hx :=
    ⟨(A.grading n).smul_mem c hx.1,
     (M.rightModule.grading n).smul_mem c hx.2.1,
     (B.grading n).smul_mem c hx.2.2⟩

/-- Componentwise decomposition into `⨁ n, grading A B M n`. -/
def decompose (x : TriCarrier A B M) : ⨁ n : ℤ, grading A B M n :=
  DirectSum.toAddMonoid (fun n ↦
      (DirectSum.of (fun n : ℤ ↦ grading A B M n) n).comp
        { toFun := fun a ↦ ⟨⟨a.1, 0, 0⟩, a.2, (M.rightModule.grading n).zero_mem, (B.grading n).zero_mem⟩
          map_zero' := Subtype.ext (by ext <;> rfl)
          map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp) })
      (DirectSum.decompose A.grading x.a) +
  DirectSum.toAddMonoid (fun n ↦
      (DirectSum.of (fun n : ℤ ↦ grading A B M n) n).comp
        { toFun := fun m ↦ ⟨⟨0, m.1, 0⟩, (A.grading n).zero_mem, m.2, (B.grading n).zero_mem⟩
          map_zero' := Subtype.ext (by ext <;> rfl)
          map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp) })
      (DirectSum.decompose M.rightModule.grading x.m) +
  DirectSum.toAddMonoid (fun n ↦
      (DirectSum.of (fun n : ℤ ↦ grading A B M n) n).comp
        { toFun := fun b ↦ ⟨⟨0, 0, b.1⟩, (A.grading n).zero_mem, (M.rightModule.grading n).zero_mem, b.2⟩
          map_zero' := Subtype.ext (by ext <;> rfl)
          map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp) })
      (DirectSum.decompose B.grading x.b)

lemma coe_decompose (x : TriCarrier A B M) :
    DirectSum.coeAddMonoidHom (grading A B M) (decompose x) = x := by
  have hA : ∀ d : ⨁ n : ℤ, A.grading n,
      DirectSum.coeAddMonoidHom (grading A B M)
        (DirectSum.toAddMonoid (fun n ↦
          (DirectSum.of (fun n : ℤ ↦ grading A B M n) n).comp
            { toFun := fun a ↦ ⟨⟨a.1, 0, 0⟩, a.2, (M.rightModule.grading n).zero_mem, (B.grading n).zero_mem⟩
              map_zero' := Subtype.ext (by ext <;> rfl)
              map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp) }) d) =
      ⟨DirectSum.coeAddMonoidHom A.grading d, 0, 0⟩ := by
    intro d
    induction d using DirectSum.induction_on with
    | zero => simp; rfl
    | of n a => simp
    | add d₁ d₂ h₁ h₂ => simp [map_add, h₁, h₂]; ext <;> simp
  have hM : ∀ d : ⨁ n : ℤ, M.rightModule.grading n,
      DirectSum.coeAddMonoidHom (grading A B M)
        (DirectSum.toAddMonoid (fun n ↦
          (DirectSum.of (fun n : ℤ ↦ grading A B M n) n).comp
            { toFun := fun m ↦ ⟨⟨0, m.1, 0⟩, (A.grading n).zero_mem, m.2, (B.grading n).zero_mem⟩
              map_zero' := Subtype.ext (by ext <;> rfl)
              map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp) }) d) =
      ⟨0, DirectSum.coeAddMonoidHom M.rightModule.grading d, 0⟩ := by
    intro d
    induction d using DirectSum.induction_on with
    | zero => simp; rfl
    | of n m => simp
    | add d₁ d₂ h₁ h₂ => simp [map_add, h₁, h₂]; ext <;> simp
  have hB : ∀ d : ⨁ n : ℤ, B.grading n,
      DirectSum.coeAddMonoidHom (grading A B M)
        (DirectSum.toAddMonoid (fun n ↦
          (DirectSum.of (fun n : ℤ ↦ grading A B M n) n).comp
            { toFun := fun b ↦ ⟨⟨0, 0, b.1⟩, (A.grading n).zero_mem, (M.rightModule.grading n).zero_mem, b.2⟩
              map_zero' := Subtype.ext (by ext <;> rfl)
              map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp) }) d) =
      ⟨0, 0, DirectSum.coeAddMonoidHom B.grading d⟩ := by
    intro d
    induction d using DirectSum.induction_on with
    | zero => simp; rfl
    | of n b => simp
    | add d₁ d₂ h₁ h₂ => simp [map_add, h₁, h₂]; ext <;> simp
  simp only [decompose, map_add, hA, hM, hB]
  ext
  · simp only [add_a, add_zero]
    exact DirectSum.Decomposition.left_inv (ℳ := A.grading) x.a
  · simp only [add_m, zero_add, add_zero]
    exact DirectSum.Decomposition.left_inv (ℳ := M.rightModule.grading) x.m
  · simp only [add_b, zero_add]
    exact DirectSum.Decomposition.left_inv (ℳ := B.grading) x.b

lemma decompose_of (n : ℤ) (x : grading A B M n) :
    decompose (x : TriCarrier A B M) = DirectSum.of (fun n : ℤ ↦ grading A B M n) n x := by
  have hxA : DirectSum.decompose A.grading x.1.a = DirectSum.of (fun n : ℤ ↦ A.grading n) n ⟨x.1.a, x.2.1⟩ :=
    DirectSum.decompose_of_mem A.grading x.2.1
  have hxM : DirectSum.decompose M.rightModule.grading x.1.m =
      DirectSum.of (fun n : ℤ ↦ M.rightModule.grading n) n ⟨x.1.m, x.2.2.1⟩ :=
    DirectSum.decompose_of_mem M.rightModule.grading x.2.2.1
  have hxB : DirectSum.decompose B.grading x.1.b = DirectSum.of (fun n : ℤ ↦ B.grading n) n ⟨x.1.b, x.2.2.2⟩ :=
    DirectSum.decompose_of_mem B.grading x.2.2.2
  simp only [decompose, hxA, hxM, hxB, DirectSum.toAddMonoid_of, AddMonoidHom.coe_comp,
    Function.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [← map_add, ← map_add]
  congr 1
  apply Subtype.ext
  ext <;> simp

lemma decompose_add (x y : TriCarrier A B M) : decompose (x + y) = decompose x + decompose y := by
  simp only [decompose, add_a, add_m, add_b, DirectSum.decompose_add, map_add]
  abel

instance : GradedAlgebra (grading A B M) where
  one_mem := ⟨SetLike.one_mem_graded A.grading, (M.rightModule.grading 0).zero_mem,
    SetLike.one_mem_graded B.grading⟩
  mul_mem i j x y hx hy :=
    ⟨SetLike.mul_mem_graded hx.1 hy.1,
     (M.rightModule.grading (i + j)).add_mem (leftAct_mem hx.1 hy.2.1)
       (M.rightModule.smul_mem i j x.m y.b hx.2.1 hy.2.2),
     SetLike.mul_mem_graded hx.2.2 hy.2.2⟩
  decompose' := decompose
  left_inv := coe_decompose
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero =>
      simp only [map_zero]
      have h0 := decompose_of (A := A) (B := B) (M := M) 0 0
      simpa using h0
    | of n x => simpa using decompose_of n x
    | add d₁ d₂ h₁ h₂ => simp only [map_add, decompose_add, h₁, h₂]

/-- The componentwise differential on `TriCarrier A B M`. -/
def diff (A B : DifferentialGradedAlgebra.{u, u} k) (M : DifferentialGraded.Bimodule A B) :
    TriCarrier A B M →ₗ[k] TriCarrier A B M where
  toFun x := ⟨A.d x.a, M.rightModule.d x.m, B.d x.b⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

end TriCarrier

/-- The upper-triangular differential graded algebra `[[A, M], [0, B]]`. -/
def triDGA : DifferentialGradedAlgebra.{u, u} k where
  A := TriCarrier A B M
  grading := TriCarrier.grading A B M
  d := TriCarrier.diff A B M
  d_comp_d := LinearMap.ext fun x ↦ by
    ext
    · exact LinearMap.congr_fun A.d_comp_d x.a
    · exact LinearMap.congr_fun M.rightModule.d_comp_d x.m
    · exact LinearMap.congr_fun B.d_comp_d x.b
  d_mem n x hx :=
    ⟨A.d_mem n x.a hx.1, M.rightModule.d_mem n x.m hx.2.1, B.d_mem n x.b hx.2.2⟩
  leibniz n m x y hx hy := by
    ext
    · exact A.leibniz n m x.a y.a hx.1 hy.1
    · change M.rightModule.d (leftAct (M := M) x.a y.m + MulOpposite.op y.b • x.m) =
        (leftAct (M := M) (A.d x.a) y.m + MulOpposite.op y.b • M.rightModule.d x.m) +
        (n.negOnePow : ℤ) • (leftAct (M := M) x.a (M.rightModule.d y.m) +
          MulOpposite.op (B.d y.b) • x.m)
      rw [map_add, leftAct_leibniz hx.1 y.m, M.rightModule.leibniz n m x.m y.b hx.2.1 hy.2.2,
        smul_add]
      abel
    · exact B.leibniz n m x.b y.b hx.2.2 hy.2.2

/-- First corner idempotent `e₁ = [[1, 0], [0, 0]]`. -/
def e1 : (triDGA A B M).A := (⟨1, 0, 0⟩ : TriCarrier A B M)

/-- Second corner idempotent `e₂ = [[0, 0], [0, 1]]`. -/
def e2 : (triDGA A B M).A := (⟨0, 0, 1⟩ : TriCarrier A B M)

/-- Extensionality on `(triDGA A B M).A`. -/
lemma tri_ext {x y : (triDGA A B M).A} (ha : x.a = y.a) (hm : x.m = y.m) (hb : x.b = y.b) :
    x = y :=
  TriCarrier.ext ha hm hb

@[simp] lemma tri_zero_a : (0 : (triDGA A B M).A).a = 0 := rfl
@[simp] lemma tri_zero_m : (0 : (triDGA A B M).A).m = 0 := rfl
@[simp] lemma tri_zero_b : (0 : (triDGA A B M).A).b = 0 := rfl
@[simp] lemma tri_one_a : (1 : (triDGA A B M).A).a = 1 := rfl
@[simp] lemma tri_one_m : (1 : (triDGA A B M).A).m = 0 := rfl
@[simp] lemma tri_one_b : (1 : (triDGA A B M).A).b = 1 := rfl
@[simp] lemma tri_add_a (x y : (triDGA A B M).A) : (x + y).a = x.a + y.a := rfl
@[simp] lemma tri_add_m (x y : (triDGA A B M).A) : (x + y).m = x.m + y.m := rfl
@[simp] lemma tri_add_b (x y : (triDGA A B M).A) : (x + y).b = x.b + y.b := rfl
@[simp] lemma tri_smul_a (c : k) (x : (triDGA A B M).A) : (c • x).a = c • x.a := rfl
@[simp] lemma tri_smul_m (c : k) (x : (triDGA A B M).A) : (c • x).m = c • x.m := rfl
@[simp] lemma tri_smul_b (c : k) (x : (triDGA A B M).A) : (c • x).b = c • x.b := rfl
@[simp] lemma tri_mul_a (x y : (triDGA A B M).A) : (x * y).a = x.a * y.a := rfl
@[simp] lemma tri_mul_m (x y : (triDGA A B M).A) :
    (x * y).m = leftAct (M := M) x.a y.m + MulOpposite.op y.b • x.m := rfl
@[simp] lemma tri_mul_b (x y : (triDGA A B M).A) : (x * y).b = x.b * y.b := rfl
@[simp] lemma e1_a : (e1 A B M).a = 1 := rfl
@[simp] lemma e1_m : (e1 A B M).m = 0 := rfl
@[simp] lemma e1_b : (e1 A B M).b = 0 := rfl
@[simp] lemma e2_a : (e2 A B M).a = 0 := rfl
@[simp] lemma e2_m : (e2 A B M).m = 0 := rfl
@[simp] lemma e2_b : (e2 A B M).b = 1 := rfl

lemma e1_mem : e1 A B M ∈ (triDGA A B M).grading 0 :=
  ⟨SetLike.one_mem_graded A.grading, (M.rightModule.grading 0).zero_mem, (B.grading 0).zero_mem⟩

lemma e2_mem : e2 A B M ∈ (triDGA A B M).grading 0 :=
  ⟨(A.grading 0).zero_mem, (M.rightModule.grading 0).zero_mem, SetLike.one_mem_graded B.grading⟩

@[simp] lemma d_e1 : (triDGA A B M).d (e1 A B M) = 0 :=
  tri_ext A B M A.d_one (map_zero _) (map_zero _)

@[simp] lemma d_e2 : (triDGA A B M).d (e2 A B M) = 0 :=
  tri_ext A B M (map_zero _) (map_zero _) B.d_one

@[simp] lemma e1_mul_e1 : e1 A B M * e1 A B M = e1 A B M := by apply tri_ext <;> simp
@[simp] lemma e2_mul_e2 : e2 A B M * e2 A B M = e2 A B M := by apply tri_ext <;> simp
@[simp] lemma e1_mul_e2 : e1 A B M * e2 A B M = 0 := by apply tri_ext <;> simp
@[simp] lemma e2_mul_e1 : e2 A B M * e1 A B M = 0 := by apply tri_ext <;> simp
@[simp] lemma e1_add_e2 : e1 A B M + e2 A B M = 1 := by apply tri_ext <;> simp

/-- Projection homomorphism `projA : [[A, M], [0, B]] → A`. -/
def projA : (triDGA A B M).Hom A where
  toAlgebraHom :=
    { toFun := fun x ↦ x.a
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  map_grading _ _ hx := hx.1
  map_d _ := rfl

/-- Projection homomorphism `projB : [[A, M], [0, B]] → B`. -/
def projB : (triDGA A B M).Hom B where
  toAlgebraHom :=
    { toFun := fun x ↦ x.b
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  map_grading _ _ hx := hx.2.2
  map_d _ := rfl

/-- Inclusion of `A` into the `(1, 1)` corner (non-unital, `a ↦ ⟨a, 0, 0⟩`). -/
def inlA (a : A.A) : (triDGA A B M).A := (⟨a, 0, 0⟩ : TriCarrier A B M)

/-- Inclusion of `B` into the `(2, 2)` corner (non-unital, `b ↦ ⟨0, 0, b⟩`). -/
def inrB (b : B.A) : (triDGA A B M).A := (⟨0, 0, b⟩ : TriCarrier A B M)

@[simp] lemma inlA_a (a : A.A) : (inlA A B M a).a = a := rfl
@[simp] lemma inlA_m (a : A.A) : (inlA A B M a).m = 0 := rfl
@[simp] lemma inlA_b (a : A.A) : (inlA A B M a).b = 0 := rfl
@[simp] lemma inrB_a (b : B.A) : (inrB A B M b).a = 0 := rfl
@[simp] lemma inrB_m (b : B.A) : (inrB A B M b).m = 0 := rfl
@[simp] lemma inrB_b (b : B.A) : (inrB A B M b).b = b := rfl

lemma inlA_mem {n : ℤ} {a : A.A} (ha : a ∈ A.grading n) :
    inlA A B M a ∈ (triDGA A B M).grading n :=
  ⟨ha, (M.rightModule.grading n).zero_mem, (B.grading n).zero_mem⟩

lemma inrB_mem {n : ℤ} {b : B.A} (hb : b ∈ B.grading n) :
    inrB A B M b ∈ (triDGA A B M).grading n :=
  ⟨(A.grading n).zero_mem, (M.rightModule.grading n).zero_mem, hb⟩

/-! ### Exact idempotent corner functors `res1Mod : Mod_T ⥤ Mod_A` and `res2Mod : Mod_T ⥤ Mod_B` -/

section CornerFunctors

variable {A B M}

/-- The first corner submodule `W e₁` of a right dg `T`-module `W`. -/
def corner1Sub (W : DifferentialGradedModule (triDGA A B M)) : Submodule k W.M where
  carrier := {w | MulOpposite.op (e1 A B M) • w = w}
  add_mem' hw₁ hw₂ := by
    change MulOpposite.op (e1 A B M) • (_ + _) = _ + _
    rw [smul_add, hw₁, hw₂]
  zero_mem' := smul_zero _
  smul_mem' c _ hw := by
    change MulOpposite.op (e1 A B M) • (c • _) = c • _
    rw [smul_comm, hw]

/-- The second corner submodule `W e₂` of a right dg `T`-module `W`. -/
def corner2Sub (W : DifferentialGradedModule (triDGA A B M)) : Submodule k W.M where
  carrier := {w | MulOpposite.op (e2 A B M) • w = w}
  add_mem' hw₁ hw₂ := by
    change MulOpposite.op (e2 A B M) • (_ + _) = _ + _
    rw [smul_add, hw₁, hw₂]
  zero_mem' := smul_zero _
  smul_mem' c _ hw := by
    change MulOpposite.op (e2 A B M) • (c • _) = c • _
    rw [smul_comm, hw]

lemma e1_smul_mem_corner1 (W : DifferentialGradedModule (triDGA A B M)) (w : W.M) :
    MulOpposite.op (e1 A B M) • w ∈ corner1Sub W := by
  change MulOpposite.op (e1 A B M) • (MulOpposite.op (e1 A B M) • w) = _
  rw [← mul_smul, ← MulOpposite.op_mul, e1_mul_e1]

lemma e2_smul_mem_corner2 (W : DifferentialGradedModule (triDGA A B M)) (w : W.M) :
    MulOpposite.op (e2 A B M) • w ∈ corner2Sub W := by
  change MulOpposite.op (e2 A B M) • (MulOpposite.op (e2 A B M) • w) = _
  rw [← mul_smul, ← MulOpposite.op_mul, e2_mul_e2]

lemma d_smul_e1 (W : DifferentialGradedModule (triDGA A B M)) (w : W.M) :
    W.d (MulOpposite.op (e1 A B M) • w) = MulOpposite.op (e1 A B M) • W.d w := by
  induction w using DirectSum.Decomposition.inductionOn W.grading with
  | zero => simp
  | add w₁ w₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
  | @homogeneous n w =>
    rw [W.leibniz n 0 w.1 (e1 A B M) w.2 (e1_mem A B M), d_e1]
    simp

lemma d_smul_e2 (W : DifferentialGradedModule (triDGA A B M)) (w : W.M) :
    W.d (MulOpposite.op (e2 A B M) • w) = MulOpposite.op (e2 A B M) • W.d w := by
  induction w using DirectSum.Decomposition.inductionOn W.grading with
  | zero => simp
  | add w₁ w₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
  | @homogeneous n w =>
    rw [W.leibniz n 0 w.1 (e2 A B M) w.2 (e2_mem A B M), d_e2]
    simp

@[instance_reducible]
def res1RMod (W : DifferentialGradedModule (triDGA A B M)) : Module A.Aᵐᵒᵖ (corner1Sub W) where
  smul a w := ⟨MulOpposite.op (inlA A B M a.unop) • w.1, by
    change MulOpposite.op (e1 A B M) • (MulOpposite.op (inlA A B M a.unop) • w.1) = _
    rw [← mul_smul, ← MulOpposite.op_mul]
    have hm : inlA A B M a.unop * e1 A B M = inlA A B M a.unop := by apply tri_ext <;> simp
    rw [hm]⟩
  one_smul w := Subtype.ext w.2
  mul_smul a₁ a₂ w := Subtype.ext <| by
    change MulOpposite.op (inlA A B M (a₂.unop * a₁.unop)) • w.1 =
      MulOpposite.op (inlA A B M a₁.unop) • (MulOpposite.op (inlA A B M a₂.unop) • w.1)
    rw [← mul_smul, ← MulOpposite.op_mul]
    have hm : inlA A B M a₂.unop * inlA A B M a₁.unop = inlA A B M (a₂.unop * a₁.unop) := by
      apply tri_ext <;> simp
    rw [hm]
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul a₁ a₂ w := Subtype.ext <| by
    have ha : inlA A B M (a₁.unop + a₂.unop) = inlA A B M a₁.unop + inlA A B M a₂.unop := by
      apply tri_ext <;> simp
    change MulOpposite.op (inlA A B M (a₁.unop + a₂.unop)) • w.1 =
      MulOpposite.op (inlA A B M a₁.unop) • w.1 + MulOpposite.op (inlA A B M a₂.unop) • w.1
    rw [ha, MulOpposite.op_add, add_smul]
  zero_smul w := Subtype.ext <| by
    have h0 : inlA A B M 0 = 0 := by apply tri_ext <;> simp
    change MulOpposite.op (inlA A B M 0) • w.1 = 0
    rw [h0, MulOpposite.op_zero, zero_smul]

def res1Grading (W : DifferentialGradedModule (triDGA A B M)) (n : ℤ) :
    Submodule k (corner1Sub W) where
  carrier := {w | w.1 ∈ W.grading n}
  add_mem' h₁ h₂ := (W.grading n).add_mem h₁ h₂
  zero_mem' := (W.grading n).zero_mem
  smul_mem' c _ h := (W.grading n).smul_mem c h

@[instance_reducible]
def res1Decomp (W : DifferentialGradedModule (triDGA A B M)) :
    DirectSum.Decomposition (res1Grading W) where
  decompose' w :=
    DirectSum.toAddMonoid (fun n ↦
      (DirectSum.of (fun n : ℤ ↦ res1Grading W n) n).comp
        { toFun := fun x ↦ ⟨⟨MulOpposite.op (e1 A B M) • x.1, e1_smul_mem_corner1 W x.1⟩,
            by
              change MulOpposite.op (e1 A B M) • x.1 ∈ W.grading n
              simpa only [add_zero] using W.smul_mem n 0 x.1 (e1 A B M) x.2 (e1_mem A B M)⟩
          map_zero' := Subtype.ext (Subtype.ext (by simp))
          map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (by simp [smul_add])) })
      (DirectSum.decompose W.grading w.1)
  left_inv w := by
    have hsum : ∀ d : ⨁ n : ℤ, W.grading n,
        (DirectSum.coeAddMonoidHom (res1Grading W)
          (DirectSum.toAddMonoid (fun n ↦
            (DirectSum.of (fun n : ℤ ↦ res1Grading W n) n).comp
              { toFun := fun x ↦ ⟨⟨MulOpposite.op (e1 A B M) • x.1, e1_smul_mem_corner1 W x.1⟩,
                  by
                    change MulOpposite.op (e1 A B M) • x.1 ∈ W.grading n
                    simpa only [add_zero] using W.smul_mem n 0 x.1 (e1 A B M) x.2 (e1_mem A B M)⟩
                map_zero' := Subtype.ext (Subtype.ext (by simp))
                map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (by simp [smul_add])) }) d) :
          corner1Sub W).1 =
        MulOpposite.op (e1 A B M) • DirectSum.coeAddMonoidHom W.grading d := by
      intro d
      induction d using DirectSum.induction_on with
      | zero => simp
      | of n x => simp
      | add d₁ d₂ h₁ h₂ => simp only [map_add, Submodule.coe_add, h₁, h₂, smul_add]
    apply Subtype.ext
    rw [hsum]
    have hinv : DirectSum.coeAddMonoidHom W.grading (DirectSum.decompose W.grading w.1) = w.1 :=
      DirectSum.Decomposition.left_inv w.1
    rw [hinv]
    exact w.2
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero => simp
    | of n x =>
      have hx : DirectSum.decompose W.grading x.1.1 =
          DirectSum.of (fun n : ℤ ↦ W.grading n) n ⟨x.1.1, x.2⟩ :=
        DirectSum.decompose_of_mem W.grading x.2
      simp only [DirectSum.coeAddMonoidHom_of, hx, DirectSum.toAddMonoid_of,
        AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      congr 1
      exact Subtype.ext (Subtype.ext x.1.2)
    | add d₁ d₂ h₁ h₂ =>
      simp only [map_add, Submodule.coe_add, DirectSum.decompose_add, h₁, h₂]

def res1Diff (W : DifferentialGradedModule (triDGA A B M)) : corner1Sub W →ₗ[k] corner1Sub W where
  toFun w := ⟨W.d w.1, by
    change MulOpposite.op (e1 A B M) • W.d w.1 = W.d w.1
    rw [← d_smul_e1, w.2]⟩
  map_add' _ _ := Subtype.ext (map_add W.d _ _)
  map_smul' c _ := Subtype.ext (map_smul W.d c _)

attribute [local instance] res1RMod

/-- The right dg `A`-module `W e₁` attached to a right dg `T`-module `W`. -/
def res1Obj (W : DifferentialGradedModule (triDGA A B M)) : DifferentialGradedModule A where
  M := corner1Sub W
  rmodule := res1RMod W
  isScalarTower := ⟨fun c a w ↦ Subtype.ext <| by
    change MulOpposite.op (inlA A B M (c • a.unop)) • w.1 =
      c • (MulOpposite.op (inlA A B M a.unop) • w.1)
    have hc : inlA A B M (c • a.unop) = c • inlA A B M a.unop := by apply tri_ext <;> simp
    rw [hc, MulOpposite.op_smul, smul_assoc]⟩
  grading := res1Grading W
  decomposition := res1Decomp W
  smul_mem n m w a hw ha := W.smul_mem n m w.1 (inlA A B M a) hw (inlA_mem A B M ha)
  d := res1Diff W
  d_comp_d := LinearMap.ext fun w ↦ Subtype.ext (LinearMap.congr_fun W.d_comp_d w.1)
  d_mem n w hw := W.d_mem n w.1 hw
  leibniz n m w a hw ha := Subtype.ext <| by
    have hd : (triDGA A B M).d (inlA A B M a) = inlA A B M (A.d a) :=
      tri_ext A B M rfl (map_zero _) (map_zero _)
    have h := W.leibniz n m w.1 (inlA A B M a) hw (inlA_mem A B M ha)
    rw [hd] at h
    exact h

@[instance_reducible]
def res2RMod (W : DifferentialGradedModule (triDGA A B M)) : Module B.Aᵐᵒᵖ (corner2Sub W) where
  smul b w := ⟨MulOpposite.op (inrB A B M b.unop) • w.1, by
    change MulOpposite.op (e2 A B M) • (MulOpposite.op (inrB A B M b.unop) • w.1) = _
    rw [← mul_smul, ← MulOpposite.op_mul]
    have hm : inrB A B M b.unop * e2 A B M = inrB A B M b.unop := by apply tri_ext <;> simp
    rw [hm]⟩
  one_smul w := Subtype.ext w.2
  mul_smul b₁ b₂ w := Subtype.ext <| by
    change MulOpposite.op (inrB A B M (b₂.unop * b₁.unop)) • w.1 =
      MulOpposite.op (inrB A B M b₁.unop) • (MulOpposite.op (inrB A B M b₂.unop) • w.1)
    rw [← mul_smul, ← MulOpposite.op_mul]
    have hm : inrB A B M b₂.unop * inrB A B M b₁.unop = inrB A B M (b₂.unop * b₁.unop) := by
      apply tri_ext <;> simp
    rw [hm]
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul b₁ b₂ w := Subtype.ext <| by
    have hb : inrB A B M (b₁.unop + b₂.unop) = inrB A B M b₁.unop + inrB A B M b₂.unop := by
      apply tri_ext <;> simp
    change MulOpposite.op (inrB A B M (b₁.unop + b₂.unop)) • w.1 =
      MulOpposite.op (inrB A B M b₁.unop) • w.1 + MulOpposite.op (inrB A B M b₂.unop) • w.1
    rw [hb, MulOpposite.op_add, add_smul]
  zero_smul w := Subtype.ext <| by
    have h0 : inrB A B M 0 = 0 := by apply tri_ext <;> simp
    change MulOpposite.op (inrB A B M 0) • w.1 = 0
    rw [h0, MulOpposite.op_zero, zero_smul]

def res2Grading (W : DifferentialGradedModule (triDGA A B M)) (n : ℤ) :
    Submodule k (corner2Sub W) where
  carrier := {w | w.1 ∈ W.grading n}
  add_mem' h₁ h₂ := (W.grading n).add_mem h₁ h₂
  zero_mem' := (W.grading n).zero_mem
  smul_mem' c _ h := (W.grading n).smul_mem c h

@[instance_reducible]
def res2Decomp (W : DifferentialGradedModule (triDGA A B M)) :
    DirectSum.Decomposition (res2Grading W) where
  decompose' w :=
    DirectSum.toAddMonoid (fun n ↦
      (DirectSum.of (fun n : ℤ ↦ res2Grading W n) n).comp
        { toFun := fun x ↦ ⟨⟨MulOpposite.op (e2 A B M) • x.1, e2_smul_mem_corner2 W x.1⟩,
            by
              change MulOpposite.op (e2 A B M) • x.1 ∈ W.grading n
              simpa only [add_zero] using W.smul_mem n 0 x.1 (e2 A B M) x.2 (e2_mem A B M)⟩
          map_zero' := Subtype.ext (Subtype.ext (by simp))
          map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (by simp [smul_add])) })
      (DirectSum.decompose W.grading w.1)
  left_inv w := by
    have hsum : ∀ d : ⨁ n : ℤ, W.grading n,
        (DirectSum.coeAddMonoidHom (res2Grading W)
          (DirectSum.toAddMonoid (fun n ↦
            (DirectSum.of (fun n : ℤ ↦ res2Grading W n) n).comp
              { toFun := fun x ↦ ⟨⟨MulOpposite.op (e2 A B M) • x.1, e2_smul_mem_corner2 W x.1⟩,
                  by
                    change MulOpposite.op (e2 A B M) • x.1 ∈ W.grading n
                    simpa only [add_zero] using W.smul_mem n 0 x.1 (e2 A B M) x.2 (e2_mem A B M)⟩
                map_zero' := Subtype.ext (Subtype.ext (by simp))
                map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (by simp [smul_add])) }) d) :
          corner2Sub W).1 =
        MulOpposite.op (e2 A B M) • DirectSum.coeAddMonoidHom W.grading d := by
      intro d
      induction d using DirectSum.induction_on with
      | zero => simp
      | of n x => simp
      | add d₁ d₂ h₁ h₂ => simp only [map_add, Submodule.coe_add, h₁, h₂, smul_add]
    apply Subtype.ext
    rw [hsum]
    have hinv : DirectSum.coeAddMonoidHom W.grading (DirectSum.decompose W.grading w.1) = w.1 :=
      DirectSum.Decomposition.left_inv w.1
    rw [hinv]
    exact w.2
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero => simp
    | of n x =>
      have hx : DirectSum.decompose W.grading x.1.1 =
          DirectSum.of (fun n : ℤ ↦ W.grading n) n ⟨x.1.1, x.2⟩ :=
        DirectSum.decompose_of_mem W.grading x.2
      simp only [DirectSum.coeAddMonoidHom_of, hx, DirectSum.toAddMonoid_of,
        AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      congr 1
      exact Subtype.ext (Subtype.ext x.1.2)
    | add d₁ d₂ h₁ h₂ =>
      simp only [map_add, Submodule.coe_add, DirectSum.decompose_add, h₁, h₂]

def res2Diff (W : DifferentialGradedModule (triDGA A B M)) : corner2Sub W →ₗ[k] corner2Sub W where
  toFun w := ⟨W.d w.1, by
    change MulOpposite.op (e2 A B M) • W.d w.1 = W.d w.1
    rw [← d_smul_e2, w.2]⟩
  map_add' _ _ := Subtype.ext (map_add W.d _ _)
  map_smul' c _ := Subtype.ext (map_smul W.d c _)

attribute [local instance] res2RMod

/-- The right dg `B`-module `W e₂` attached to a right dg `T`-module `W`. -/
def res2Obj (W : DifferentialGradedModule (triDGA A B M)) : DifferentialGradedModule B where
  M := corner2Sub W
  rmodule := res2RMod W
  isScalarTower := ⟨fun c b w ↦ Subtype.ext <| by
    change MulOpposite.op (inrB A B M (c • b.unop)) • w.1 =
      c • (MulOpposite.op (inrB A B M b.unop) • w.1)
    have hc : inrB A B M (c • b.unop) = c • inrB A B M b.unop := by apply tri_ext <;> simp
    rw [hc, MulOpposite.op_smul, smul_assoc]⟩
  grading := res2Grading W
  decomposition := res2Decomp W
  smul_mem n m w b hw hb := W.smul_mem n m w.1 (inrB A B M b) hw (inrB_mem A B M hb)
  d := res2Diff W
  d_comp_d := LinearMap.ext fun w ↦ Subtype.ext (LinearMap.congr_fun W.d_comp_d w.1)
  d_mem n w hw := W.d_mem n w.1 hw
  leibniz n m w b hw hb := Subtype.ext <| by
    have hd : (triDGA A B M).d (inrB A B M b) = inrB A B M (B.d b) :=
      tri_ext A B M (map_zero _) (map_zero _) rfl
    have h := W.leibniz n m w.1 (inrB A B M b) hw (inrB_mem A B M hb)
    rw [hd] at h
    exact h

/-- Functoriality of `res1Obj` on morphisms. -/
def res1Map {W₁ W₂ : DifferentialGradedModule (triDGA A B M)} (f : W₁ ⟶ W₂) :
    res1Obj W₁ ⟶ res1Obj W₂ where
  toFun :=
    { toFun := fun w ↦ ⟨f.toFun w.1, by
        change MulOpposite.op (e1 A B M) • f.toFun w.1 = f.toFun w.1
        rw [← f.map_smul, w.2]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add f.toFun _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul f.toFun c _) }
  map_smul w a := Subtype.ext (f.map_smul w.1 (inlA A B M a))
  map_grading n w hw := f.map_grading n w.1 hw
  map_d := LinearMap.ext fun w ↦ Subtype.ext (LinearMap.congr_fun f.map_d w.1)

/-- Functoriality of `res2Obj` on morphisms. -/
def res2Map {W₁ W₂ : DifferentialGradedModule (triDGA A B M)} (f : W₁ ⟶ W₂) :
    res2Obj W₁ ⟶ res2Obj W₂ where
  toFun :=
    { toFun := fun w ↦ ⟨f.toFun w.1, by
        change MulOpposite.op (e2 A B M) • f.toFun w.1 = f.toFun w.1
        rw [← f.map_smul, w.2]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add f.toFun _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul f.toFun c _) }
  map_smul w b := Subtype.ext (f.map_smul w.1 (inrB A B M b))
  map_grading n w hw := f.map_grading n w.1 hw
  map_d := LinearMap.ext fun w ↦ Subtype.ext (LinearMap.congr_fun f.map_d w.1)

/-- Exact first corner functor `Mod_T ⥤ Mod_A`. -/
def res1Mod (A B : DifferentialGradedAlgebra.{u, u} k) (M : DifferentialGraded.Bimodule A B) :
    DifferentialGradedModule (triDGA A B M) ⥤ DifferentialGradedModule A where
  obj := res1Obj
  map := res1Map
  map_id _ := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl)
  map_comp _ _ := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl)

/-- Exact second corner functor `Mod_T ⥤ Mod_B`. -/
def res2Mod (A B : DifferentialGradedAlgebra.{u, u} k) (M : DifferentialGraded.Bimodule A B) :
    DifferentialGradedModule (triDGA A B M) ⥤ DifferentialGradedModule B where
  obj := res2Obj
  map := res2Map
  map_id _ := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl)
  map_comp _ _ := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl)

/-- `res1Mod` preserves homotopies. -/
def res1Homotopy {W₁ W₂ : DifferentialGradedModule (triDGA A B M)} {f g : W₁ ⟶ W₂}
    (h : Homotopy f g) : Homotopy (res1Map f) (res1Map g) where
  toLinearMap :=
    { toFun := fun w ↦ ⟨h.toLinearMap w.1, by
        change MulOpposite.op (e1 A B M) • h.toLinearMap w.1 = h.toLinearMap w.1
        rw [← h.toLinearMap.map_smul (MulOpposite.op (e1 A B M)) w.1, w.2]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add h.toLinearMap _ _)
      map_smul' := fun a w ↦ Subtype.ext <| by
        change h.toLinearMap (MulOpposite.op (inlA A B M (MulOpposite.unop a)) • w.1) =
          MulOpposite.op (inlA A B M (MulOpposite.unop a)) • h.toLinearMap w.1
        exact h.toLinearMap.map_smul (MulOpposite.op (inlA A B M (MulOpposite.unop a))) w.1 }
  map_grading n w hw := h.map_grading n w.1 hw
  homotopy_eq w := Subtype.ext (h.homotopy_eq w.1)

/-- `res2Mod` preserves homotopies. -/
def res2Homotopy {W₁ W₂ : DifferentialGradedModule (triDGA A B M)} {f g : W₁ ⟶ W₂}
    (h : Homotopy f g) : Homotopy (res2Map f) (res2Map g) where
  toLinearMap :=
    { toFun := fun w ↦ ⟨h.toLinearMap w.1, by
        change MulOpposite.op (e2 A B M) • h.toLinearMap w.1 = h.toLinearMap w.1
        rw [← h.toLinearMap.map_smul (MulOpposite.op (e2 A B M)) w.1, w.2]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add h.toLinearMap _ _)
      map_smul' := fun b w ↦ Subtype.ext <| by
        change h.toLinearMap (MulOpposite.op (inrB A B M (MulOpposite.unop b)) • w.1) =
          MulOpposite.op (inrB A B M (MulOpposite.unop b)) • h.toLinearMap w.1
        exact h.toLinearMap.map_smul (MulOpposite.op (inrB A B M (MulOpposite.unop b))) w.1 }
  map_grading n w hw := h.map_grading n w.1 hw
  homotopy_eq w := Subtype.ext (h.homotopy_eq w.1)

end CornerFunctors

/-! ### Module-level adjunctions `res1Mod ⊣ restrictScalars projA` and `restrictScalars projB ⊣ res2Mod` -/

section ModAdjunctions

/-- Unit `W ⟶ s(W e₁)` sending `w ↦ w · e₁`. -/
def r1sUnit (W : DifferentialGradedModule (triDGA A B M)) :
    W ⟶ restrictScalars (projA A B M) (res1Obj W) where
  toFun :=
    { toFun := fun w ↦ ⟨MulOpposite.op (e1 A B M) • w, e1_smul_mem_corner1 W w⟩
      map_add' := fun _ _ ↦ Subtype.ext (smul_add _ _ _)
      map_smul' := fun c _ ↦ Subtype.ext (smul_comm _ c _) }
  map_smul w t := Subtype.ext <| by
    change MulOpposite.op (e1 A B M) • (MulOpposite.op t • w) =
      MulOpposite.op (inlA A B M t.a) • (MulOpposite.op (e1 A B M) • w)
    rw [← mul_smul, ← mul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul]
    have ht : t * e1 A B M = e1 A B M * inlA A B M t.a := by apply tri_ext <;> simp
    rw [ht]
  map_grading n w hw := show MulOpposite.op (e1 A B M) • w ∈ W.grading n from by
    simpa only [add_zero] using W.smul_mem n 0 w (e1 A B M) hw (e1_mem A B M)
  map_d := LinearMap.ext fun w ↦ Subtype.ext (d_smul_e1 W w).symm

/-- Counit isomorphism `s(U) e₁ ≅ U`. -/
def r1sCounitIso (U : DifferentialGradedModule A) :
    res1Obj (restrictScalars (projA A B M) U) ≅ U :=
  Hom.isoOfBijective
    { toFun :=
        { toFun := fun u ↦ u.1
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ hu ↦ hu
      map_d := rfl }
    ⟨fun _ _ h ↦ Subtype.ext h,
     fun u ↦ ⟨⟨u, by change MulOpposite.op (1 : A.A) • u = u; rw [MulOpposite.op_one, one_smul]⟩, rfl⟩⟩

/-- Inclusion `t(W e₂) ⟶ W` (counit of `t ⊣ r₂`). -/
def tr2Counit (W : DifferentialGradedModule (triDGA A B M)) :
    restrictScalars (projB A B M) (res2Obj W) ⟶ W where
  toFun :=
    { toFun := fun w ↦ w.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_smul w t := by
    change MulOpposite.op (inrB A B M t.b) • w.1 = MulOpposite.op t • w.1
    conv_rhs => rw [← w.2, ← mul_smul, ← MulOpposite.op_mul]
    have ht : e2 A B M * t = inrB A B M t.b := by apply tri_ext <;> simp
    rw [ht]
  map_grading _ _ hw := hw
  map_d := rfl

/-- Unit isomorphism `V ≅ t(V) e₂`. -/
def tr2UnitIso (V : DifferentialGradedModule B) :
    V ≅ res2Obj (restrictScalars (projB A B M) V) :=
  Hom.isoOfBijective
    { toFun :=
        { toFun := fun v ↦ ⟨v, by change MulOpposite.op (1 : B.A) • v = v; rw [MulOpposite.op_one, one_smul]⟩
          map_add' := fun _ _ ↦ Subtype.ext rfl
          map_smul' := fun _ _ ↦ Subtype.ext rfl }
      map_smul := fun _ _ ↦ Subtype.ext rfl
      map_grading := fun _ _ hv ↦ hv
      map_d := rfl }
    ⟨fun _ _ h ↦ congrArg Subtype.val h, fun v ↦ ⟨v.1, Subtype.ext rfl⟩⟩

/-- Module-level adjunction `res1Mod ⊣ restrictScalarsFunctor (projA)`. -/
def res1AdjRestrictA : res1Mod A B M ⊣ restrictScalarsFunctor (projA A B M) :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := r1sUnit A B M
          naturality := fun _ _ f ↦ DifferentialGradedModule.Hom.ext <| LinearMap.ext fun w ↦
            Subtype.ext (f.map_smul w (e1 A B M)).symm }
      counit :=
        { app := fun U ↦ (r1sCounitIso A B M U).hom
          naturality := fun _ _ _ ↦ DifferentialGradedModule.Hom.ext <| LinearMap.ext fun _ ↦ rfl }
      left_triangle := by
        ext W
        apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro w
        exact Subtype.ext w.2
      right_triangle := by
        ext U
        apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro u
        let u' : U.M := u
        change MulOpposite.op (1 : A.A) • u' = u'
        rw [MulOpposite.op_one, one_smul] }

/-- Module-level adjunction `restrictScalarsFunctor (projB) ⊣ res2Mod`. -/
def restrictBAdjRes2 : restrictScalarsFunctor (projB A B M) ⊣ res2Mod A B M :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun V ↦ (tr2UnitIso A B M V).hom
          naturality := fun _ _ _ ↦ DifferentialGradedModule.Hom.ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl }
      counit :=
        { app := tr2Counit A B M
          naturality := fun _ _ _ ↦ DifferentialGradedModule.Hom.ext <| LinearMap.ext fun _ ↦ rfl }
      left_triangle := by
        ext V
        apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro v
        rfl
      right_triangle := by
        ext W
        apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro w
        exact Subtype.ext rfl }

/-- For every right dg `T`-module `W`, `0 → t(W e₂) → W → s(W e₁) → 0` is a short exact sequence
in `DifferentialGradedModule T`. -/
def cornerShortComplex (W : DifferentialGradedModule (triDGA A B M)) :
    ShortComplex (DifferentialGradedModule (triDGA A B M)) :=
  ShortComplex.mk (tr2Counit A B M W) (r1sUnit A B M W) <| by
    apply DifferentialGradedModule.Hom.ext
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change MulOpposite.op (e1 A B M) • w.1 = 0
    rw [← w.2, ← mul_smul, ← MulOpposite.op_mul, e2_mul_e1, MulOpposite.op_zero, zero_smul]

lemma cornerShortComplex_shortExact (W : DifferentialGradedModule (triDGA A B M)) :
    (cornerShortComplex A B M W).ShortExact := by
  let S := cornerShortComplex A B M W
  have hkernel : IsLimit (KernelFork.ofι S.f S.zero) :=
    KernelFork.IsLimit.ofι _ _
      (fun {Z} h hh ↦
        { toFun :=
            { toFun := fun z ↦ ⟨h.toFun z, by
                have h1 : MulOpposite.op (e1 A B M) • h.toFun z = 0 :=
                  congrArg Subtype.val (LinearMap.congr_fun
                    (congrArg DifferentialGradedModule.Hom.toFun hh) z)
                have hsum : MulOpposite.op (e1 A B M) • h.toFun z +
                    MulOpposite.op (e2 A B M) • h.toFun z = h.toFun z := by
                  rw [← add_smul, ← MulOpposite.op_add, e1_add_e2, MulOpposite.op_one, one_smul]
                change MulOpposite.op (e2 A B M) • h.toFun z = h.toFun z
                simpa [h1] using hsum⟩
              map_add' := fun _ _ ↦ Subtype.ext (map_add h.toFun _ _)
              map_smul' := fun c _ ↦ Subtype.ext (map_smul h.toFun c _) }
          map_smul := fun z t ↦ Subtype.ext <| by
            have h1 : MulOpposite.op (e1 A B M) • h.toFun z = 0 :=
              congrArg Subtype.val (LinearMap.congr_fun
                (congrArg DifferentialGradedModule.Hom.toFun hh) z)
            have h2 : MulOpposite.op (e2 A B M) • h.toFun z = h.toFun z := by
              have hsum : MulOpposite.op (e1 A B M) • h.toFun z +
                  MulOpposite.op (e2 A B M) • h.toFun z = h.toFun z := by
                rw [← add_smul, ← MulOpposite.op_add, e1_add_e2, MulOpposite.op_one, one_smul]
              simpa [h1] using hsum
            change h.toFun (MulOpposite.op t • z) = MulOpposite.op (inrB A B M t.b) • h.toFun z
            rw [h.map_smul]
            conv_lhs => rw [← h2, ← mul_smul, ← MulOpposite.op_mul]
            have ht : e2 A B M * t = inrB A B M t.b := by apply tri_ext <;> simp
            rw [ht]
          map_grading := fun n z hz ↦ h.map_grading n z hz
          map_d := LinearMap.ext fun z ↦ Subtype.ext (LinearMap.congr_fun h.map_d z) })
      (fun _ _ ↦ DifferentialGradedModule.Hom.ext <| LinearMap.ext fun _ ↦ rfl)
      (fun _ _ _ hm ↦ DifferentialGradedModule.Hom.ext <| LinearMap.ext fun z ↦
        Subtype.ext (LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun hm) z))
  have hmono : Mono S.f := mono_of_isLimit_fork hkernel
  have hepi : Epi S.g := by
    refine ⟨fun {Z} f₁ f₂ hf ↦ DifferentialGradedModule.Hom.ext <| LinearMap.ext fun w ↦ ?_⟩
    have h1 := LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun hf) w.1
    change f₁.toFun ⟨MulOpposite.op (e1 A B M) • w.1, _⟩ =
      f₂.toFun ⟨MulOpposite.op (e1 A B M) • w.1, _⟩ at h1
    have hw : (⟨MulOpposite.op (e1 A B M) • w.1, e1_smul_mem_corner1 W w.1⟩ : corner1Sub W) = w :=
      Subtype.ext w.2
    simpa [hw] using h1
  exact ShortComplex.ShortExact.mk (ShortComplex.exact_of_f_is_kernel S hkernel)

end ModAdjunctions

end GorensteinSymmetry.Part5.Triangular
