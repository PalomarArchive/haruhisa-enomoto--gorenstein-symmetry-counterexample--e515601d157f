module

public import StacksFrontier.Algebra.DifferentialGraded.Module.AbsoluteTensorModule
public import StacksFrontier.Algebra.DifferentialGraded.TensorProduct

/-! # Exterior tensor products of dg modules

For a right dg `A`-module `M` and a right dg `C`-module `N`, the tensor product `M ⊗_k N` is a
right dg module over `A ⊗ C`, with `(m ⊗ n) (a ⊗ c) = (-1)^{|a| |n|} (m a) ⊗ (n c)`. -/

@[expose] public noncomputable section

open scoped TensorProduct

namespace GorensteinSymmetry.Part4

universe u

open DifferentialGradedModule

namespace ExtTensor

variable {k : Type u} [Field k]

/-- Combining two signs. -/
lemma negOnePow_smul_smul {V : Type u} [AddCommGroup V] (a b : ℤ) (x : V) :
    ((a.negOnePow : ℤ) • ((b.negOnePow : ℤ) • x)) = ((a + b).negOnePow : ℤ) • x := by
  rw [smul_smul, Int.negOnePow_add, Units.val_mul]

lemma zsmul_tmul {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (n : ℤ) (m : M) (b : N) : (n • m) ⊗ₜ[k] b = n • (m ⊗ₜ[k] b) :=
  map_zsmul ((TensorProduct.mk k M N).flip b) n m

lemma tmul_zsmul {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (n : ℤ) (m : M) (b : N) : m ⊗ₜ[k] (n • b) = n • (m ⊗ₜ[k] b) :=
  map_zsmul (TensorProduct.mk k M N m) n b

lemma natAbs_pow (n : ℤ) : ((-1 : ℤ) ^ n.natAbs) = (n.negOnePow : ℤ) := by
  rw [← Int.negOnePow_abs, ← Int.natCast_natAbs, Int.coe_negOnePow_natCast]

/-- Close `a.negOnePow = b.negOnePow` when `a` and `b` have the same parity. -/
macro "negpow" : tactic =>
  `(tactic| (rw [Int.negOnePow_eq_iff]; ring_nf; simp [Int.even_add, Int.even_mul, Int.even_sub]))

section Sign

variable {C : DifferentialGradedAlgebra.{u, u} k} (N : DifferentialGradedModule.{u, u, u} C)

/-- Multiplication by `(-1)^{d q}` in degree `q`. -/
def sign (d : ℤ) : N.M →ₗ[k] N.M :=
  (DirectSum.toModule k ℤ N.M fun q ↦ ((d * q).negOnePow : ℤ) • (N.grading q).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv N.grading).toLinearMap

variable {N}

lemma sign_apply_of_mem (d q : ℤ) {x : N.M} (hx : x ∈ N.grading q) :
    sign N d x = ((d * q).negOnePow : ℤ) • x := by
  rw [sign, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hx,
    ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
  rfl

/-- Linear maps out of a graded module agree when they agree on homogeneous elements. -/
lemma linearMap_ext {V : Type u} [AddCommGroup V] [Module k V] {f g : N.M →ₗ[k] V}
    (h : ∀ q x, x ∈ N.grading q → f x = g x) : f = g := by
  ext x
  induction x using DirectSum.Decomposition.inductionOn N.grading with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | @homogeneous q x => exact h q x x.2

lemma sign_zero : sign N 0 = LinearMap.id :=
  linearMap_ext fun q x hx ↦ by simp [sign_apply_of_mem 0 q hx]

lemma sign_add (d e : ℤ) : sign N (d + e) = sign N d ∘ₗ sign N e :=
  linearMap_ext fun q x hx ↦ by
    rw [LinearMap.comp_apply, sign_apply_of_mem e q hx, map_zsmul, sign_apply_of_mem d q hx,
      sign_apply_of_mem _ q hx, negOnePow_smul_smul, add_mul, add_comm (e * q)]

lemma sign_smul (d j : ℤ) {c : C.A} (hc : c ∈ C.grading j) (x : N.M) :
    sign N d (MulOpposite.op c • x) =
      ((d * j).negOnePow : ℤ) • (MulOpposite.op c • sign N d x) := by
  induction x using DirectSum.Decomposition.inductionOn N.grading with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add, smul_add]
  | @homogeneous q x =>
    rw [sign_apply_of_mem d (q + j) (N.smul_mem q j _ c x.2 hc), sign_apply_of_mem d q x.2,
      smul_comm (MulOpposite.op c), negOnePow_smul_smul, mul_add, add_comm]

end Sign

section Action

variable {A C : DifferentialGradedAlgebra.{u, u} k}
  (M : DifferentialGradedModule.{u, u, u} A) (N : DifferentialGradedModule.{u, u, u} C)

/-- Right multiplication on a dg module, as a linear map depending linearly on the scalar. -/
def rmul : A.A →ₗ[k] Module.End k M.M where
  toFun a :=
    { toFun x := MulOpposite.op a • x
      map_add' := smul_add _
      map_smul' r x := smul_comm _ r x }
  map_add' a b := by ext x; simp [add_smul]
  map_smul' r a := by
    ext x
    change MulOpposite.op (r • a) • x = r • (MulOpposite.op a • x)
    rw [MulOpposite.op_smul, smul_assoc]

lemma rmul_apply (a : A.A) (x : M.M) : rmul M a x = MulOpposite.op a • x := rfl

lemma rmul_mul (a b : A.A) : rmul M (a * b) = rmul M b ∘ₗ rmul M a := by
  ext x
  simp [rmul_apply, mul_smul]

lemma rmul_one : rmul M 1 = LinearMap.id := by
  ext x
  simp [rmul_apply]

/-- The action of a homogeneous element of degree `d` of `A` on `M ⊗ N`. -/
def actAh (d : ℤ) : A.grading d →ₗ[k] Module.End k (M.M ⊗[k] N.M) where
  toFun a := TensorProduct.map (rmul M a) (sign N d)
  map_add' a b := by rw [Submodule.coe_add, map_add, TensorProduct.map_add_left]
  map_smul' r a := by rw [Submodule.coe_smul, map_smul, TensorProduct.map_smul_left]; rfl

/-- The action of `A` on `M ⊗ N`, with the Koszul sign. -/
def actA : A.A →ₗ[k] Module.End k (M.M ⊗[k] N.M) :=
  DirectSum.toModule k ℤ _ (actAh M N) ∘ₗ (DirectSum.decomposeLinearEquiv A.grading).toLinearMap

variable {M N}

lemma actA_of_mem {d : ℤ} {a : A.A} (ha : a ∈ A.grading d) :
    actA M N a = TensorProduct.map (rmul M a) (sign N d) := by
  rw [actA, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ ha,
    ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
  rfl

lemma actA_tmul {d q : ℤ} {a : A.A} (ha : a ∈ A.grading d) (m : M.M) {n : N.M}
    (hn : n ∈ N.grading q) :
    actA M N a (m ⊗ₜ n) = ((d * q).negOnePow : ℤ) • ((MulOpposite.op a • m) ⊗ₜ n) := by
  rw [actA_of_mem ha, TensorProduct.map_tmul, rmul_apply, sign_apply_of_mem d q hn,
    TensorProduct.tmul_smul]

lemma actA_mul (a b : A.A) : actA M N (a * b) = actA M N b ∘ₗ actA M N a := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add a a' ha ha' => rw [add_mul, map_add, ha, ha', map_add, LinearMap.comp_add]
  | @homogeneous i a =>
    induction b using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp
    | add b b' hb hb' => rw [mul_add, map_add, hb, hb', map_add, LinearMap.add_comp]
    | @homogeneous j b =>
      rw [actA_of_mem (SetLike.GradedMul.mul_mem a.2 b.2), actA_of_mem a.2, actA_of_mem b.2,
        ← TensorProduct.map_comp, rmul_mul, add_comm, sign_add]

lemma actA_one : actA M N 1 = LinearMap.id := by
  rw [actA_of_mem SetLike.GradedOne.one_mem, rmul_one, sign_zero, TensorProduct.map_id]

variable (M N)

/-- The action of `C` on `M ⊗ N`, on the second factor. -/
def actC : C.A →ₗ[k] Module.End k (M.M ⊗[k] N.M) :=
  (LinearMap.lTensorHom (M := M.M)) ∘ₗ rmul N

variable {M N}

lemma actC_apply (c : C.A) : actC M N c = (rmul N c).lTensor M.M := rfl

lemma actC_mul (c c' : C.A) : actC M N (c * c') = actC M N c' ∘ₗ actC M N c := by
  rw [actC_apply, actC_apply, actC_apply, rmul_mul, LinearMap.lTensor_comp]

lemma actC_one : actC M N 1 = LinearMap.id := by
  rw [actC_apply, rmul_one, LinearMap.lTensor_id]

lemma actC_actA {i j : ℤ} {a : A.A} (ha : a ∈ A.grading i) {c : C.A} (hc : c ∈ C.grading j) :
    actC M N c ∘ₗ actA M N a = ((i * j).negOnePow : ℤ) • (actA M N a ∘ₗ actC M N c) := by
  rw [actA_of_mem ha, actC_apply]
  apply TensorProduct.ext'
  intro m n
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
    LinearMap.smul_apply, rmul_apply, sign_smul i j hc, TensorProduct.tmul_smul,
    negOnePow_smul_smul, ← two_mul, Int.negOnePow_two_mul, Units.val_one, one_smul]

variable (M N)

/-- `A` acting on `M ⊗ N`, as an algebra map into the opposite of the endomorphisms. -/
def fA : A.A →ₐ[k] (Module.End k (M.M ⊗[k] N.M))ᵐᵒᵖ :=
  AlgHom.ofLinearMap ((MulOpposite.opLinearEquiv k).toLinearMap ∘ₗ actA M N)
    (by simp [actA_one]; rfl)
    (fun a b ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, MulOpposite.coe_opLinearEquiv,
        actA_mul, ← MulOpposite.op_mul]
      rfl)

/-- `C` acting on `M ⊗ N`, as an algebra map into the opposite of the endomorphisms. -/
def fC : C.A →ₐ[k] (Module.End k (M.M ⊗[k] N.M))ᵐᵒᵖ :=
  AlgHom.ofLinearMap ((MulOpposite.opLinearEquiv k).toLinearMap ∘ₗ actC M N)
    (by simp [actC_one]; rfl)
    (fun a b ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, MulOpposite.coe_opLinearEquiv,
        actC_mul, ← MulOpposite.op_mul]
      rfl)

lemma fA_anticomm ⦃i j : ℤ⦄ (a : A.grading i) (c : C.grading j) :
    fA M N a * fC M N c = (-1 : ℤˣ) ^ (j * i) • (fC M N c * fA M N a) := by
  apply MulOpposite.unop_injective
  change actC M N c ∘ₗ actA M N a = _
  rw [actC_actA a.2 c.2, ← Int.negOnePow_def, mul_comm i j]
  rfl

/-- `A ⊗ C` acting on `M ⊗ N`. -/
def fT : (DifferentialGradedAlgebra.tensorProduct A C).A →ₐ[k]
    (Module.End k (M.M ⊗[k] N.M))ᵐᵒᵖ :=
  GradedTensorProduct.lift A.grading C.grading (fA M N) (fC M N) (fA_anticomm M N)

/-- The right action of `A ⊗ C` on `M ⊗ N` as a ring homomorphism. -/
def actT : (DifferentialGradedAlgebra.tensorProduct A C).Aᵐᵒᵖ →+* Module.End k (M.M ⊗[k] N.M) :=
  (RingEquiv.opOp (Module.End k (M.M ⊗[k] N.M))).symm.toRingHom.comp (fT M N).toRingHom.op

end Action

section Module

variable {A C : DifferentialGradedAlgebra.{u, u} k}
  (M : DifferentialGradedModule.{u, u, u} A) (N : DifferentialGradedModule.{u, u, u} C)


/-- The right `A ⊗ C`-module structure on `M ⊗ N`. -/
@[instance_reducible]
def rmod : Module (DifferentialGradedAlgebra.tensorProduct A C).Aᵐᵒᵖ (M.M ⊗[k] N.M) := Module.compHom _ (actT M N)

attribute [local instance] rmod

variable {M N}

lemma smul_def (t : (DifferentialGradedAlgebra.tensorProduct A C).A) (x : M.M ⊗[k] N.M) :
    MulOpposite.op t • x = MulOpposite.unop (fT M N t) x := rfl

lemma smul_tmul_tmul {i q : ℤ} {a : A.A} (ha : a ∈ A.grading i) (c : C.A) (m : M.M) {n : N.M}
    (hn : n ∈ N.grading q) :
    MulOpposite.op (show (DifferentialGradedAlgebra.tensorProduct A C).A from
          (a ᵍ⊗ₜ[k] c : A.grading ᵍ⊗[k] C.grading)) •
        (m ⊗ₜ[k] n) =
      ((i * q).negOnePow : ℤ) • ((MulOpposite.op a • m) ⊗ₜ[k] (MulOpposite.op c • n)) := by
  rw [smul_def, fT, GradedTensorProduct.lift_tmul]
  change actC M N c (actA M N a (m ⊗ₜ n)) = _
  rw [actA_tmul ha m hn, map_zsmul, actC_apply, LinearMap.lTensor_tmul, rmul_apply]

lemma smul_comm' (t : (DifferentialGradedAlgebra.tensorProduct A C).A) (r : k) (x : M.M ⊗[k] N.M) :
    MulOpposite.op t • (r • x) = r • (MulOpposite.op t • x) := by
  rw [smul_def, smul_def, map_smul]

variable (M N) in
lemma isScalarTower : IsScalarTower k (DifferentialGradedAlgebra.tensorProduct A C).Aᵐᵒᵖ (M.M ⊗[k] N.M) := ⟨fun r t x ↦ by
  change MulOpposite.unop (fT M N (MulOpposite.unop (r • t))) x =
    r • MulOpposite.unop (fT M N t.unop) x
  rw [MulOpposite.unop_smul, map_smul]
  rfl⟩

attribute [local instance] isScalarTower

lemma smul_mem (n m : ℤ) (x : M.M ⊗[k] N.M) (t : (DifferentialGradedAlgebra.tensorProduct A C).A) (hx : x ∈ absModGrading M N n)
    (ht : t ∈ (DifferentialGradedAlgebra.tensorProduct A C).grading m) : MulOpposite.op t • x ∈ absModGrading M N (n + m) := by
  change t ∈ DifferentialGradedAlgebra.tensorProductGrading A C m at ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p, q, a, c, ha, hc, rfl, rfl⟩ := ht
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, s, m', n', hm', hn', rfl, rfl⟩ := hx
      rw [smul_tmul_tmul ha c m' hn']
      refine zsmul_mem ?_ _
      have := absModTmul_mem M N (r + p) (s + q) _ _ (M.smul_mem r p m' a hm' ha)
        (N.smul_mem s q n' c hn' hc)
      convert this using 2
      ring
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul r x _ hx => rw [smul_comm']; exact Submodule.smul_mem _ r hx
  | zero => simp
  | add t t' _ _ ht ht' => rw [MulOpposite.op_add, add_smul]; exact add_mem ht ht'
  | smul r t _ ht =>
    rw [MulOpposite.op_smul, smul_assoc]
    exact Submodule.smul_mem _ r ht

lemma negOnePow_of_not_even {n : ℤ} (h : ¬ Even n) : n.negOnePow = -1 :=
  Int.negOnePow_odd n (Int.not_even_iff_odd.mp h)

lemma zsmul_smul (z : ℤ) (t : (DifferentialGradedAlgebra.tensorProduct A C).A)
    (x : M.M ⊗[k] N.M) : MulOpposite.op (z • t) • x = z • (MulOpposite.op t • x) := by
  rw [smul_def, smul_def, map_zsmul]
  rfl

lemma smul_zsmul (z : ℤ) (t : (DifferentialGradedAlgebra.tensorProduct A C).A)
    (x : M.M ⊗[k] N.M) : MulOpposite.op t • (z • x) = z • (MulOpposite.op t • x) := by
  rw [smul_def, smul_def, map_zsmul]

lemma rsmul_smul (r : k) (t : (DifferentialGradedAlgebra.tensorProduct A C).A)
    (x : M.M ⊗[k] N.M) : MulOpposite.op (r • t) • x = r • (MulOpposite.op t • x) := by
  rw [smul_def, smul_def, map_smul]
  rfl

lemma leibniz (n m : ℤ) (x : M.M ⊗[k] N.M) (t : (DifferentialGradedAlgebra.tensorProduct A C).A)
    (hx : x ∈ absModGrading M N n) (ht : t ∈ (DifferentialGradedAlgebra.tensorProduct A C).grading m) :
    absModDifferential M N (MulOpposite.op t • x) =
      MulOpposite.op t • absModDifferential M N x +
        (n.negOnePow : ℤ) • (MulOpposite.op ((DifferentialGradedAlgebra.tensorProduct A C).d t) • x) := by
  change t ∈ DifferentialGradedAlgebra.tensorProductGrading A C m at ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p, q, a, c, ha, hc, rfl, rfl⟩ := ht
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, s, m', n', hm', hn', rfl, rfl⟩ := hx
      have hma := M.smul_mem r p m' a hm' ha
      have d1 : absModDifferential M N ((MulOpposite.op a • m') ⊗ₜ (MulOpposite.op c • n')) =
          M.d (MulOpposite.op a • m') ⊗ₜ (MulOpposite.op c • n') +
            ((r + p).negOnePow : ℤ) • ((MulOpposite.op a • m') ⊗ₜ N.d (MulOpposite.op c • n')) :=
        absModDifferential_tmul M N (r + p) ⟨_, hma⟩ _
      have d2 : absModDifferential M N (m' ⊗ₜ n') =
          M.d m' ⊗ₜ n' + (r.negOnePow : ℤ) • (m' ⊗ₜ N.d n') :=
        absModDifferential_tmul M N r ⟨_, hm'⟩ _
      have d3 : (DifferentialGradedAlgebra.tensorProduct A C).d
            (show (DifferentialGradedAlgebra.tensorProduct A C).A from
              (a ᵍ⊗ₜ[k] c : A.grading ᵍ⊗[k] C.grading)) =
          (show (DifferentialGradedAlgebra.tensorProduct A C).A from
              (A.d a ᵍ⊗ₜ[k] c : A.grading ᵍ⊗[k] C.grading)) +
            (p.negOnePow : ℤ) • (show (DifferentialGradedAlgebra.tensorProduct A C).A from
              (a ᵍ⊗ₜ[k] C.d c : A.grading ᵍ⊗[k] C.grading)) :=
        DifferentialGradedAlgebra.tensorProductDifferential_tmul A C p ⟨a, ha⟩ c
      rw [smul_tmul_tmul ha c m' hn', map_zsmul, d1, d2, M.leibniz r p m' a hm' ha,
        N.leibniz s q n' c hn' hc, d3]
      simp only [MulOpposite.op_add, add_smul, zsmul_smul, smul_add, smul_zsmul]
      rw [smul_tmul_tmul ha c _ hn', smul_tmul_tmul ha c _ (N.d_mem s n' hn'),
        smul_tmul_tmul (A.d_mem p a ha) c _ hn', smul_tmul_tmul ha _ _ hn']
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul', smul_add, smul_smul, mul_add, add_mul, one_mul, mul_one,
        Int.negOnePow_add, Units.val_mul]
      by_cases hp : Even p <;> by_cases hr : Even r <;> by_cases hs : Even s <;>
        simp [Int.negOnePow_even, negOnePow_of_not_even, parity_simps, hp, hr, hs] <;> abel
    | zero => simp
    | add x y _ _ hx hy => simp only [smul_add, map_add, hx, hy]; abel
    | smul r x _ hx =>
      rw [smul_comm', map_smul, hx, map_smul, smul_add, smul_comm', smul_comm' _ r,
        smul_comm (n.negOnePow : ℤ) r]
  | zero => simp
  | add t t' _ _ ht ht' =>
    simp only [MulOpposite.op_add, add_smul, map_add, ht, ht', smul_add]
    abel
  | smul r t _ ht =>
    rw [rsmul_smul, LinearMap.map_smul, ht, LinearMap.map_smul, rsmul_smul, rsmul_smul, smul_add,
      smul_comm (n.negOnePow : ℤ) r]

variable (M N) in
/-- **The exterior tensor product** `M ⊠ N` over `A ⊗ C`. -/
@[reducible]
def extTensor : DifferentialGradedModule.{u, u, u} (DifferentialGradedAlgebra.tensorProduct A C) :=
  letI := absModDecomposition M N
  { M := M.M ⊗[k] N.M
    grading := absModGrading M N
    smul_mem := smul_mem
    d := absModDifferential M N
    d_comp_d := absModDifferential_sq M N
    d_mem := absModDifferential_mem M N
    leibniz := leibniz }

end Module

end ExtTensor

end GorensteinSymmetry.Part4
