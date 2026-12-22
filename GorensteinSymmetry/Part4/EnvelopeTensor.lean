module

public import GorensteinSymmetry.Part4.ExteriorTensor
public import GorensteinSymmetry.Part23.DiagonalResolution

/-! # Tensoring bimodules on the left, as a module over the enveloping algebra

Let `Z` be a dg `(A, B)`-bimodule, written as a right dg module over `Aᵒᵖ ⊗ B`. The functor
`X ↦ Z ⊗_B X` on dg `(B, B)`-bimodules is tensoring over `Bᵉ = Bᵒᵖ ⊗ B` with the
`(Bᵉ, Aᵒᵖ ⊗ B)`-bimodule `W Z = Z ⊗_k B`: its right action is the exterior one, and `Bᵉ` acts on
the left by `(x ⊗ y) (z ⊗ b) = (-1)^{(|x| + |y|) |z|} (z x) ⊗ (y b)`. -/

@[expose] public noncomputable section

open scoped TensorProduct
open DifferentialGradedModule DifferentialGraded.Bimodule

namespace GorensteinSymmetry.Part4

universe u

namespace EnvTensor

variable {k : Type u} [Field k] {A B : DifferentialGradedAlgebra.{u, u} k}
  (Z : DifferentialGradedModule.{u, u, u} (tensorAlgebra A B))

/-- `Z` as a right `Aᵒᵖ`-module. -/
abbrev ZA : DifferentialGradedModule.{u, u, u} (oppAlgebra A) :=
  tensorRestrictLeft (oppAlgebra A) B Z

/-- `Z` as a right `B`-module. -/
abbrev ZB : DifferentialGradedModule.{u, u, u} B := tensorRestrictRight (oppAlgebra A) B Z

/-- The right module `Z ⊗_k B` over `Aᵒᵖ ⊗ B`. -/
abbrev wr : DifferentialGradedModule.{u, u, u} (tensorAlgebra A B) :=
  ExtTensor.extTensor (ZA Z) (regularModule B)

variable (B) in
/-- The identification of `Bᵒᵖ` with `B` as graded modules. -/
abbrev ε : (oppAlgebra B).A ≃ₗ[k] B.A := (DifferentialGradedAlgebra.opposite k B).equiv

lemma ε_mul_of_mem {i j : ℤ} {x x' : (oppAlgebra B).A} (hx : x ∈ (oppAlgebra B).grading i)
    (hx' : x' ∈ (oppAlgebra B).grading j) :
    ε B (x * x') = ((i * j).negOnePow : ℤ) • (ε B x' * ε B x) := by
  rw [(DifferentialGradedAlgebra.opposite k B).map_mul_of_mem i j x x' hx hx', Units.smul_def]

lemma ε_mem {i : ℤ} {x : (oppAlgebra B).A} (hx : x ∈ (oppAlgebra B).grading i) :
    ε B x ∈ B.grading i :=
  ((DifferentialGradedAlgebra.opposite k B).mem_grading_iff i x).1 hx

/-! ### The left action of `Bᵒᵖ` -/

/-- The left action of a homogeneous element of `Bᵒᵖ` of degree `i`. -/
def act₁h (i : ℤ) : (oppAlgebra B).grading i →ₗ[k] Module.End k (Z.M ⊗[k] B.A) where
  toFun x := TensorProduct.map (ExtTensor.rmul (ZB Z) (ε B x) ∘ₗ ExtTensor.sign (ZB Z) i)
    LinearMap.id
  map_add' x y := by
    rw [Submodule.coe_add, map_add, map_add, LinearMap.add_comp, TensorProduct.map_add_left]
  map_smul' r x := by
    rw [Submodule.coe_smul, map_smul, map_smul, LinearMap.smul_comp, TensorProduct.map_smul_left]
    rfl

/-- The left action of `Bᵒᵖ` on `Z ⊗ B`. -/
def act₁ : (oppAlgebra B).A →ₗ[k] Module.End k (Z.M ⊗[k] B.A) :=
  DirectSum.toModule k ℤ _ (act₁h Z) ∘ₗ
    (DirectSum.decomposeLinearEquiv (oppAlgebra B).grading).toLinearMap

/-- The left action of a homogeneous element of `B` of degree `j`. -/
def act₂h (j : ℤ) : B.grading j →ₗ[k] Module.End k (Z.M ⊗[k] B.A) where
  toFun y := TensorProduct.map (ExtTensor.sign (ZB Z) j) (LinearMap.mul k B.A (y : B.A))
  map_add' x y := by
    rw [Submodule.coe_add, map_add, TensorProduct.map_add_right]
  map_smul' r x := by
    rw [Submodule.coe_smul, map_smul, TensorProduct.map_smul_right]
    rfl

/-- The left action of `B` on `Z ⊗ B`. -/
def act₂ : B.A →ₗ[k] Module.End k (Z.M ⊗[k] B.A) :=
  DirectSum.toModule k ℤ _ (act₂h Z) ∘ₗ (DirectSum.decomposeLinearEquiv B.grading).toLinearMap

variable {Z}

lemma act₁_of_mem {i : ℤ} {x : (oppAlgebra B).A} (hx : x ∈ (oppAlgebra B).grading i) :
    act₁ Z x = TensorProduct.map (ExtTensor.rmul (ZB Z) (ε B x) ∘ₗ ExtTensor.sign (ZB Z) i)
      LinearMap.id := by
  rw [act₁, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hx,
    ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
  rfl

lemma act₂_of_mem {j : ℤ} {y : B.A} (hy : y ∈ B.grading j) :
    act₂ Z y = TensorProduct.map (ExtTensor.sign (ZB Z) j) (LinearMap.mul k B.A y) := by
  rw [act₂, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hy,
    ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
  rfl

lemma act₁_tmul {i r : ℤ} {x : (oppAlgebra B).A} (hx : x ∈ (oppAlgebra B).grading i) {z : Z.M}
    (hz : z ∈ Z.grading r) (b : B.A) :
    act₁ Z x (z ⊗ₜ b) =
      ((i * r).negOnePow : ℤ) • ((ExtTensor.rmul (ZB Z) (ε B x) z) ⊗ₜ b) := by
  rw [act₁_of_mem hx, TensorProduct.map_tmul, LinearMap.comp_apply,
    ExtTensor.sign_apply_of_mem (N := ZB Z) i r hz, map_zsmul, LinearMap.id_apply,
    TensorProduct.smul_tmul']

lemma act₂_tmul {j r : ℤ} {y : B.A} (hy : y ∈ B.grading j) {z : Z.M}
    (hz : z ∈ Z.grading r) (b : B.A) :
    act₂ Z y (z ⊗ₜ b) = ((j * r).negOnePow : ℤ) • (z ⊗ₜ (y * b)) := by
  rw [act₂_of_mem hy, TensorProduct.map_tmul, ExtTensor.sign_apply_of_mem (N := ZB Z) j r hz,
    LinearMap.mul_apply', TensorProduct.smul_tmul']

/-- Two endomorphisms of `Z ⊗ B` agree if they agree on `z ⊗ b` with `z` homogeneous. -/
lemma end_ext {f g : Module.End k (Z.M ⊗[k] B.A)}
    (h : ∀ r (z : Z.M), z ∈ Z.grading r → ∀ b, f (z ⊗ₜ b) = g (z ⊗ₜ b)) : f = g := by
  apply TensorProduct.ext'
  intro z b
  induction z using DirectSum.Decomposition.inductionOn Z.grading with
  | zero => simp
  | add z z' hz hz' => rw [TensorProduct.add_tmul, map_add, map_add, hz, hz']
  | @homogeneous r z => exact h r z z.2 b

lemma rmul_mem {r i : ℤ} {b : B.A} (hb : b ∈ B.grading i) {z : Z.M} (hz : z ∈ Z.grading r) :
    ExtTensor.rmul (ZB Z) b z ∈ Z.grading (r + i) :=
  (ZB Z).smul_mem r i z b hz hb

lemma act₁_mul (x x' : (oppAlgebra B).A) : act₁ Z (x * x') = act₁ Z x ∘ₗ act₁ Z x' := by
  induction x using DirectSum.Decomposition.inductionOn (oppAlgebra B).grading with
  | zero => simp
  | add a a' ha ha' => rw [add_mul, map_add, ha, ha', map_add, LinearMap.add_comp]
  | @homogeneous i x =>
    induction x' using DirectSum.Decomposition.inductionOn (oppAlgebra B).grading with
    | zero => simp
    | add b b' hb hb' => rw [mul_add, map_add, hb, hb', map_add, LinearMap.comp_add]
    | @homogeneous j x' =>
      refine end_ext fun r z hz b ↦ ?_
      rw [LinearMap.comp_apply, act₁_tmul x'.2 hz, map_zsmul,
        act₁_tmul x.2 (rmul_mem (ε_mem x'.2) hz), act₁_tmul (SetLike.GradedMul.mul_mem x.2 x'.2) hz,
        ε_mul_of_mem x.2 x'.2, map_zsmul, ExtTensor.rmul_mul, LinearMap.smul_apply,
        LinearMap.comp_apply]
      simp only [ExtTensor.zsmul_tmul, ExtTensor.negOnePow_smul_smul]
      congr 2
      negpow

lemma act₁_one : act₁ Z 1 = LinearMap.id := by
  refine end_ext fun r z hz b ↦ ?_
  rw [act₁_tmul SetLike.GradedOne.one_mem hz, (DifferentialGradedAlgebra.opposite k B).map_one,
    ExtTensor.rmul_one]
  simp

lemma act₂_mul (y y' : B.A) : act₂ Z (y * y') = act₂ Z y ∘ₗ act₂ Z y' := by
  induction y using DirectSum.Decomposition.inductionOn B.grading with
  | zero => simp
  | add a a' ha ha' => rw [add_mul, map_add, ha, ha', map_add, LinearMap.add_comp]
  | @homogeneous i y =>
    induction y' using DirectSum.Decomposition.inductionOn B.grading with
    | zero => simp
    | add b b' hb hb' => rw [mul_add, map_add, hb, hb', map_add, LinearMap.comp_add]
    | @homogeneous j y' =>
      refine end_ext fun r z hz b ↦ ?_
      rw [LinearMap.comp_apply, act₂_tmul y'.2 hz, map_zsmul, act₂_tmul y.2 hz,
        act₂_tmul (SetLike.GradedMul.mul_mem y.2 y'.2) hz, ExtTensor.negOnePow_smul_smul, mul_assoc,
        add_mul, add_comm (i * r)]

lemma act₂_one : act₂ Z 1 = LinearMap.id := by
  refine end_ext fun r z hz b ↦ ?_
  rw [act₂_tmul SetLike.GradedOne.one_mem hz]
  simp

lemma act₁_act₂ {i j : ℤ} {x : (oppAlgebra B).A} (hx : x ∈ (oppAlgebra B).grading i) {y : B.A}
    (hy : y ∈ B.grading j) :
    act₁ Z x ∘ₗ act₂ Z y = ((j * i).negOnePow : ℤ) • (act₂ Z y ∘ₗ act₁ Z x) := by
  refine end_ext fun r z hz b ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, act₂_tmul hy hz, map_zsmul,
    act₁_tmul hx hz, act₁_tmul hx hz, map_zsmul,
    act₂_tmul hy (rmul_mem (ε_mem hx) hz), ExtTensor.negOnePow_smul_smul,
    ExtTensor.negOnePow_smul_smul, ExtTensor.negOnePow_smul_smul]
  congr 2
  negpow

variable (Z)

/-- `Bᵒᵖ` acting on `Z ⊗ B` on the left. -/
def f₁ : (oppAlgebra B).A →ₐ[k] Module.End k (Z.M ⊗[k] B.A) :=
  AlgHom.ofLinearMap (act₁ Z) act₁_one act₁_mul

/-- `B` acting on `Z ⊗ B` on the left. -/
def f₂ : B.A →ₐ[k] Module.End k (Z.M ⊗[k] B.A) :=
  AlgHom.ofLinearMap (act₂ Z) act₂_one act₂_mul

lemma f₁_anticomm ⦃i j : ℤ⦄ (x : (oppAlgebra B).grading i) (y : B.grading j) :
    f₁ Z x * f₂ Z y = (-1 : ℤˣ) ^ (j * i) • (f₂ Z y * f₁ Z x) := by
  change act₁ Z x ∘ₗ act₂ Z y = _
  rw [act₁_act₂ x.2 y.2, ← Int.negOnePow_def]
  rfl

/-- `Bᵉ = Bᵒᵖ ⊗ B` acting on `Z ⊗ B` on the left. -/
def lift : (tensorAlgebra B B).A →ₐ[k] Module.End k (Z.M ⊗[k] B.A) :=
  GradedTensorProduct.lift (oppAlgebra B).grading B.grading (f₁ Z) (f₂ Z) (f₁_anticomm Z)

/-- The left `Bᵉ`-module structure on `Z ⊗ B`. -/
@[instance_reducible]
def lmod : Module (tensorAlgebra B B).A (Z.M ⊗[k] B.A) :=
  Module.compHom _ (lift Z).toRingHom

attribute [local instance] lmod

variable {Z}

variable (B) in
/-- Pure tensors in `Bᵉ`. -/
def tm (x : (oppAlgebra B).A) (y : B.A) : (tensorAlgebra B B).A :=
  (x ᵍ⊗ₜ[k] y : (oppAlgebra B).grading ᵍ⊗[k] B.grading)

lemma lsmul_def (t : (tensorAlgebra B B).A) (w : Z.M ⊗[k] B.A) : t • w = lift Z t w := rfl

lemma lift_tmul (x : (oppAlgebra B).A) (y : B.A) :
    lift Z (tm B x y) = act₁ Z x ∘ₗ act₂ Z y :=
  GradedTensorProduct.lift_tmul (oppAlgebra B).grading B.grading (f₁ Z) (f₂ Z) (f₁_anticomm Z) x y

lemma lsmul_tmul_tmul {p q r : ℤ} {x : (oppAlgebra B).A} (hx : x ∈ (oppAlgebra B).grading p)
    {y : B.A} (hy : y ∈ B.grading q) {z : Z.M} (hz : z ∈ Z.grading r) (b : B.A) :
    tm B x y • (z ⊗ₜ[k] b) =
      (((p + q) * r).negOnePow : ℤ) • ((ExtTensor.rmul (ZB Z) (ε B x) z) ⊗ₜ (y * b)) := by
  rw [lsmul_def, lift_tmul, LinearMap.comp_apply, act₂_tmul hy hz, map_zsmul, act₁_tmul hx hz,
    ExtTensor.negOnePow_smul_smul, add_mul, add_comm]

lemma lsmul_smul (c : k) (t : (tensorAlgebra B B).A) (w : Z.M ⊗[k] B.A) :
    (c • t) • w = c • (t • w) := by
  rw [lsmul_def, lsmul_def, map_smul]
  rfl

lemma smul_lsmul (c : k) (t : (tensorAlgebra B B).A) (w : Z.M ⊗[k] B.A) :
    t • (c • w) = c • (t • w) := by
  rw [lsmul_def, lsmul_def, map_smul]

lemma zsmul_lsmul (c : ℤ) (t : (tensorAlgebra B B).A) (w : Z.M ⊗[k] B.A) :
    (c • t) • w = c • (t • w) := by
  rw [lsmul_def, lsmul_def, map_zsmul]
  rfl

lemma lsmul_zsmul (c : ℤ) (t : (tensorAlgebra B B).A) (w : Z.M ⊗[k] B.A) :
    t • (c • w) = c • (t • w) := by
  rw [lsmul_def, lsmul_def, map_zsmul]

variable (Z) in
lemma isScalarTower : IsScalarTower k (tensorAlgebra B B).A (Z.M ⊗[k] B.A) :=
  ⟨fun c t w ↦ lsmul_smul c t w⟩

lemma lsmul_mem (m n : ℤ) (t : (tensorAlgebra B B).A) (w : Z.M ⊗[k] B.A)
    (ht : t ∈ (tensorAlgebra B B).grading m) (hw : w ∈ (wr Z).grading n) :
    t • w ∈ (wr Z).grading (m + n) := by
  change t ∈ DifferentialGradedAlgebra.tensorProductGrading _ _ m at ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p, q, x, y, hx, hy, rfl, rfl⟩ := ht
    change tm B x y • w ∈ (wr Z).grading (p + q + n)
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨r, s, z, b, hz, hb, rfl, rfl⟩ := hw
      rw [lsmul_tmul_tmul hx hy hz]
      refine zsmul_mem ?_ _
      have := absModTmul_mem (ZA Z) (regularModule B) (r + p) (q + s) _ _
        (rmul_mem (ε_mem hx) hz) (SetLike.GradedMul.mul_mem hy hb)
      rw [show p + q + (r + s) = r + p + (q + s) by ring]
      exact this
    | zero => rw [smul_zero]; exact zero_mem _
    | add w w' _ _ hw hw' => rw [smul_add]; exact add_mem hw hw'
    | smul c w _ hw => rw [smul_lsmul]; exact Submodule.smul_mem _ c hw
  | zero => rw [zero_smul]; exact zero_mem _
  | add t t' _ _ ht ht' => rw [add_smul]; exact add_mem ht ht'
  | smul c t _ ht => rw [lsmul_smul]; exact Submodule.smul_mem _ c ht

variable (Z) in
/-- The differential of `Z ⊗ B`. -/
abbrev dW : Z.M ⊗[k] B.A →ₗ[k] Z.M ⊗[k] B.A := absModDifferential (ZA Z) (regularModule B)

lemma lleibniz (m n : ℤ) (t : (tensorAlgebra B B).A) (w : Z.M ⊗[k] B.A)
    (ht : t ∈ (tensorAlgebra B B).grading m) (hw : w ∈ (wr Z).grading n) :
    dW Z (t • w) = ((tensorAlgebra B B).d t) • w + (m.negOnePow : ℤ) • (t • dW Z w) := by
  change t ∈ DifferentialGradedAlgebra.tensorProductGrading _ _ m at ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p, q, x, y, hx, hy, rfl, rfl⟩ := ht
    change dW Z (tm B x y • w) = (tensorAlgebra B B).d (tm B x y) • w +
      ((p + q).negOnePow : ℤ) • (tm B x y • dW Z w)
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨r, s, z, b, hz, hb, rfl, rfl⟩ := hw
      have hzx := rmul_mem (ε_mem hx) hz
      have d1 : dW Z (ExtTensor.rmul (ZB Z) (ε B x) z ⊗ₜ[k] (y * b)) =
          Z.d (ExtTensor.rmul (ZB Z) (ε B x) z) ⊗ₜ (y * b) +
            ((r + p).negOnePow : ℤ) • (ExtTensor.rmul (ZB Z) (ε B x) z ⊗ₜ B.d (y * b)) :=
        absModDifferential_tmul (ZA Z) (regularModule B) (r + p) ⟨_, hzx⟩ _
      have d2 : dW Z (z ⊗ₜ[k] b) = Z.d z ⊗ₜ b + (r.negOnePow : ℤ) • (z ⊗ₜ B.d b) :=
        absModDifferential_tmul (ZA Z) (regularModule B) r ⟨_, hz⟩ _
      have d3 : (tensorAlgebra B B).d (tm B x y) =
          tm B ((oppAlgebra B).d x) y + (p.negOnePow : ℤ) • tm B x (B.d y) :=
        DifferentialGradedAlgebra.tensorProductDifferential_tmul _ _ p ⟨x, hx⟩ y
      have d4 : Z.d (ExtTensor.rmul (ZB Z) (ε B x) z) =
          ExtTensor.rmul (ZB Z) (ε B x) (Z.d z) +
            (r.negOnePow : ℤ) • ExtTensor.rmul (ZB Z) (B.d (ε B x)) z :=
        (ZB Z).leibniz r p z (ε B x) hz (ε_mem hx)
      have hdx : ε B ((oppAlgebra B).d x) = B.d (ε B x) :=
        (DifferentialGradedAlgebra.opposite k B).map_d x
      rw [lsmul_tmul_tmul hx hy hz, map_zsmul, d1, d2, d3, d4, B.leibniz q s y b hy hb,
        add_smul, zsmul_lsmul]
      simp only [smul_add, lsmul_zsmul]
      rw [lsmul_tmul_tmul ((oppAlgebra B).d_mem p x hx) hy hz, hdx,
        lsmul_tmul_tmul hx (B.d_mem q y hy) hz, lsmul_tmul_tmul hx hy (Z.d_mem r z hz),
        lsmul_tmul_tmul hx hy hz]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ExtTensor.zsmul_tmul,
        ExtTensor.tmul_zsmul, mul_assoc, smul_add, smul_smul, mul_add, add_mul, one_mul, mul_one,
        Int.negOnePow_add, Units.val_mul]
      by_cases hp : Even p <;> by_cases hq : Even q <;> by_cases hr : Even r <;>
        simp [Int.negOnePow_even, ExtTensor.negOnePow_of_not_even, parity_simps, hp, hq, hr] <;>
        abel
    | zero => simp
    | add w w' _ _ hw hw' => simp only [smul_add, map_add, hw, hw']; abel
    | smul c w _ hw =>
      rw [smul_lsmul, map_smul, hw, map_smul, smul_add, smul_lsmul, smul_lsmul,
        smul_comm (_ : ℤ) c]
  | zero => simp
  | add t t' _ _ ht ht' =>
    simp only [add_smul, map_add, ht, ht', smul_add]
    abel
  | smul c t _ ht =>
    rw [lsmul_smul, map_smul, ht, map_smul, lsmul_smul, lsmul_smul, smul_add, smul_comm (_ : ℤ) c]

/-! ### The left action commutes with the right action -/

local notation "actA'" => ExtTensor.actA (ZA Z) (regularModule B)
local notation "actC'" => ExtTensor.actC (ZA Z) (regularModule B)

/-- Two endomorphisms of `Z ⊗ B` agree if they agree on `z ⊗ b` with `z`, `b` homogeneous. -/
lemma end_ext₂ {f g : Module.End k (Z.M ⊗[k] B.A)}
    (h : ∀ r s (z : Z.M), z ∈ Z.grading r → ∀ b, b ∈ B.grading s → f (z ⊗ₜ b) = g (z ⊗ₜ b)) :
    f = g := by
  refine end_ext fun r z hz b ↦ ?_
  induction b using DirectSum.Decomposition.inductionOn B.grading with
  | zero => simp
  | add b b' hb hb' => rw [TensorProduct.tmul_add, map_add, map_add, hb, hb']
  | @homogeneous s b => exact h r s z hz b b.2

lemma rmul_smulA {i j : ℤ} {x : (oppAlgebra B).A} (hx : x ∈ (oppAlgebra B).grading i)
    {a : (oppAlgebra A).A} (ha : a ∈ (oppAlgebra A).grading j) (z : Z.M) :
    ExtTensor.rmul (ZB Z) (ε B x) (ExtTensor.rmul (ZA Z) a z) =
      ((i * j).negOnePow : ℤ) • ExtTensor.rmul (ZA Z) a (ExtTensor.rmul (ZB Z) (ε B x) z) := by
  let _ : Module ((oppAlgebra A).grading ᵍ⊗[k] B.grading)ᵐᵒᵖ Z.M := Z.rmodule
  have _ : IsScalarTower k ((oppAlgebra A).grading ᵍ⊗[k] B.grading)ᵐᵒᵖ Z.M := Z.isScalarTower
  have h := DifferentialGradedAlgebra.op_includeLeft_smul_op_includeRight_smul (oppAlgebra A) B
    (X := Z.M) ⟨a, ha⟩ ⟨ε B x, ε_mem hx⟩ z
  rw [ExtTensor.rmul_apply, ExtTensor.rmul_apply, ExtTensor.rmul_apply, ExtTensor.rmul_apply]
  change (MulOpposite.op (GradedTensorProduct.includeRight (oppAlgebra A).grading B.grading
      (ε B x))) • (MulOpposite.op (GradedTensorProduct.includeLeft (oppAlgebra A).grading
        B.grading a) • z) = ((i * j).negOnePow : ℤ) •
      ((MulOpposite.op (GradedTensorProduct.includeLeft (oppAlgebra A).grading
        B.grading a)) • (MulOpposite.op (GradedTensorProduct.includeRight (oppAlgebra A).grading
          B.grading (ε B x)) • z))
  simp only at h
  rw [h, Units.smul_def, ExtTensor.negOnePow_smul_smul, mul_comm j i, ← two_mul,
    Int.negOnePow_two_mul, Units.val_one, one_smul]

lemma act₁_actA {i j : ℤ} {x : (oppAlgebra B).A} (hx : x ∈ (oppAlgebra B).grading i)
    {a : (oppAlgebra A).A} (ha : a ∈ (oppAlgebra A).grading j) :
    act₁ Z x ∘ₗ actA' a = actA' a ∘ₗ act₁ Z x := by
  refine end_ext₂ fun r s z hz b hb ↦ ?_
  have hza : ExtTensor.rmul (ZA Z) a z ∈ Z.grading (r + j) := (ZA Z).smul_mem r j z a hz ha
  have hxz := rmul_mem (ε_mem hx) hz
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    ExtTensor.actA_tmul (M := ZA Z) (N := regularModule B) ha z hb, map_zsmul]
  change ((j * s).negOnePow : ℤ) • act₁ Z x (ExtTensor.rmul (ZA Z) a z ⊗ₜ b) = _
  rw [act₁_tmul hx hza, act₁_tmul hx hz, map_zsmul,
    ExtTensor.actA_tmul (M := ZA Z) (N := regularModule B) ha _ hb]
  rw [rmul_smulA hx ha, ExtTensor.zsmul_tmul,
    ExtTensor.negOnePow_smul_smul, ExtTensor.negOnePow_smul_smul, ExtTensor.negOnePow_smul_smul]
  congr 2
  negpow

lemma act₁_actC (x : (oppAlgebra B).A) (c : B.A) :
    act₁ Z x ∘ₗ actC' c = actC' c ∘ₗ act₁ Z x := by
  refine end_ext fun r z hz b ↦ ?_
  induction x using DirectSum.Decomposition.inductionOn (oppAlgebra B).grading with
  | zero => simp
  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, LinearMap.add_apply] at hx hx' ⊢
    rw [hx, hx']
  | @homogeneous i x =>
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ExtTensor.actC_apply, LinearMap.lTensor_tmul,
      act₁_tmul x.2 hz, act₁_tmul x.2 hz, map_zsmul, LinearMap.lTensor_tmul]

lemma act₂_actA {q j : ℤ} {y : B.A} (hy : y ∈ B.grading q)
    {a : (oppAlgebra A).A} (ha : a ∈ (oppAlgebra A).grading j) :
    act₂ Z y ∘ₗ actA' a = actA' a ∘ₗ act₂ Z y := by
  refine end_ext₂ fun r s z hz b hb ↦ ?_
  have hza : ExtTensor.rmul (ZA Z) a z ∈ Z.grading (r + j) := (ZA Z).smul_mem r j z a hz ha
  have hyb : y * b ∈ (regularModule B).grading (q + s) := SetLike.GradedMul.mul_mem hy hb
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    ExtTensor.actA_tmul (M := ZA Z) (N := regularModule B) ha z hb, map_zsmul]
  change ((j * s).negOnePow : ℤ) • act₂ Z y (ExtTensor.rmul (ZA Z) a z ⊗ₜ b) = _
  rw [act₂_tmul hy hza, act₂_tmul hy hz, map_zsmul,
    ExtTensor.actA_tmul (M := ZA Z) (N := regularModule B) ha _ hyb,
    ExtTensor.negOnePow_smul_smul, ExtTensor.negOnePow_smul_smul]
  congr 2
  negpow

lemma act₂_actC (y : B.A) (c : B.A) :
    act₂ Z y ∘ₗ actC' c = actC' c ∘ₗ act₂ Z y := by
  refine end_ext fun r z hz b ↦ ?_
  induction y using DirectSum.Decomposition.inductionOn B.grading with
  | zero => simp
  | add y y' hy hy' =>
    simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, LinearMap.add_apply] at hy hy' ⊢
    rw [hy, hy']
  | @homogeneous q y =>
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ExtTensor.actC_apply, LinearMap.lTensor_tmul,
      act₂_tmul y.2 hz, act₂_tmul y.2 hz, map_zsmul,
      LinearMap.lTensor_tmul, ExtTensor.rmul_apply, ExtTensor.rmul_apply]
    change _ • (z ⊗ₜ[k] ((y : B.A) * (b * c))) = _ • (z ⊗ₜ[k] ((y : B.A) * b * c))
    rw [mul_assoc]

/-- Both sides of a commutation relation are additive in each variable. -/
lemma comm_of_homogeneous {X Y : Type u} [AddCommGroup X] [Module k X] [AddCommGroup Y]
    [Module k Y] (𝒳 : ℤ → Submodule k X) [DirectSum.Decomposition 𝒳]
    (𝒴 : ℤ → Submodule k Y) [DirectSum.Decomposition 𝒴]
    (F : X →ₗ[k] Module.End k (Z.M ⊗[k] B.A)) (G : Y →ₗ[k] Module.End k (Z.M ⊗[k] B.A))
    (h : ∀ i j (x : X) (y : Y), x ∈ 𝒳 i → y ∈ 𝒴 j → F x ∘ₗ G y = G y ∘ₗ F x) (x : X) (y : Y) :
    F x ∘ₗ G y = G y ∘ₗ F x := by
  induction x using DirectSum.Decomposition.inductionOn 𝒳 with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hx']
  | @homogeneous i x =>
    induction y using DirectSum.Decomposition.inductionOn 𝒴 with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, hy, hy']
    | @homogeneous j y => exact h i j x y x.2 y.2

lemma tensor_induction {C D : DifferentialGradedAlgebra.{u, u} k}
    {P : (DifferentialGradedAlgebra.tensorProduct C D).A → Prop}
    (htm : ∀ x y, P (show (DifferentialGradedAlgebra.tensorProduct C D).A from
      (x ᵍ⊗ₜ[k] y : C.grading ᵍ⊗[k] D.grading)))
    (hadd : ∀ s t, P s → P t → P (s + t)) (t : (DifferentialGradedAlgebra.tensorProduct C D).A) :
    P t := by
  have key : ∀ u : C.A ⊗[k] D.A, P (GradedTensorProduct.of k C.grading D.grading u) := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul x y => exact htm x y
    | add u v hu hv => simpa using hadd _ _ hu hv
  exact key ((GradedTensorProduct.of k C.grading D.grading).symm t)

local notation "Eb" b => MulOpposite.unop (ExtTensor.fT (ZA Z) (regularModule B) b)

lemma lift_comm (t : (tensorAlgebra B B).A) (b : (tensorAlgebra A B).A) :
    lift Z t ∘ₗ (Eb b) = (Eb b) ∘ₗ lift Z t := by
  induction t using tensor_induction with
  | hadd s t hs ht => simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, hs, ht]
  | htm x y =>
    rw [show (show (tensorAlgebra B B).A from
      (x ᵍ⊗ₜ[k] y : (oppAlgebra B).grading ᵍ⊗[k] B.grading)) = tm B x y from rfl, lift_tmul]
    induction b using tensor_induction with
    | hadd s t hs ht => simp only [map_add, MulOpposite.unop_add, LinearMap.add_comp,
        LinearMap.comp_add, hs, ht]
    | htm a c =>
      rw [ExtTensor.fT, GradedTensorProduct.lift_tmul]
      change act₁ Z x ∘ₗ act₂ Z y ∘ₗ (actC' c ∘ₗ actA' a) =
        (actC' c ∘ₗ actA' a) ∘ₗ act₁ Z x ∘ₗ act₂ Z y
      have h1 := comm_of_homogeneous (oppAlgebra B).grading (oppAlgebra A).grading (act₁ Z)
        (ExtTensor.actA (ZA Z) (regularModule B)) (fun i j x a hx ha ↦ act₁_actA hx ha) x a
      have h2 := comm_of_homogeneous B.grading (oppAlgebra A).grading (act₂ Z)
        (ExtTensor.actA (ZA Z) (regularModule B)) (fun i j y a hy ha ↦ act₂_actA hy ha) y a
      have h3 := act₁_actC (Z := Z) x c
      have h4 := act₂_actC (Z := Z) y c
      calc act₁ Z x ∘ₗ act₂ Z y ∘ₗ (actC' c ∘ₗ actA' a)
          = act₁ Z x ∘ₗ ((act₂ Z y ∘ₗ actC' c) ∘ₗ actA' a) := by
            simp only [LinearMap.comp_assoc]
        _ = (act₁ Z x ∘ₗ actC' c) ∘ₗ (act₂ Z y ∘ₗ actA' a) := by
            rw [h4]; simp only [LinearMap.comp_assoc]
        _ = actC' c ∘ₗ ((act₁ Z x ∘ₗ actA' a) ∘ₗ act₂ Z y) := by
            rw [h3, h2]; simp only [LinearMap.comp_assoc]
        _ = (actC' c ∘ₗ actA' a) ∘ₗ act₁ Z x ∘ₗ act₂ Z y := by
            rw [h1]; simp only [LinearMap.comp_assoc]

variable (Z) in
/-- **The bimodule `W_Z`**: `Z ⊗ B` as a `Bᵉ`-`(Aᵒᵖ ⊗ B)` bimodule, where `Bᵉ` acts through the
right `B`-action on `Z` and the left multiplication on `B`. Tensoring with it computes
`Z ⊗_B −`. -/
def W : DifferentialGraded.Bimodule (tensorAlgebra B B) (tensorAlgebra A B) :=
  Part23.mkBimoduleOfLeftModule (wr Z) (lmod Z) (isScalarTower Z) lsmul_mem lleibniz
    (fun t w b ↦ LinearMap.congr_fun (lift_comm t b) w)

end EnvTensor

end GorensteinSymmetry.Part4
