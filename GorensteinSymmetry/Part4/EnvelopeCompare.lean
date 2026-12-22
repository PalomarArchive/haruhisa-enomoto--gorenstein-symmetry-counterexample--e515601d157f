module

public import GorensteinSymmetry.Part4.EnvelopeTensor
public import GorensteinSymmetry.Part4.VertexTensor
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleComposition
public import StacksFrontier.Algebra.DifferentialGraded.Module.Bijective

/-! # Tensoring over the enveloping algebra computes the bimodule tensor product

For a dg `(A, B)`-bimodule `Z` (a right dg module over `Aᵒᵖ ⊗ B`) and a dg `(B, B)`-bimodule `Y`
(a right dg module over `Bᵉ`), `Y ⊗_{Bᵉ} W_Z ≅ Z ⊗_B Y` as right dg modules over `Aᵒᵖ ⊗ B`. The
map sends `y ⊗ (z ⊗ b)` to `(-1)^{|y| |z|} (z ⊗ y) b`; its inverse sends `z ⊗ y` to
`(-1)^{|y| |z|} y ⊗ (z ⊗ 1)`. -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
open scoped TensorProduct

namespace GorensteinSymmetry.Part4

universe u

namespace EnvCompare

open EnvTensor

variable {k : Type u} [Field k] {A B : DifferentialGradedAlgebra.{u, u} k}
  (Z : DifferentialGradedModule.{u, u, u} (tensorAlgebra A B))
  (Y : DifferentialGradedModule.{u, u, u} (tensorAlgebra B B))

/-- `Z` as an `(A, B)`-bimodule. -/
abbrev Zb : Bimodule A B := ofTensorModule A B Z

/-- `Y` as a `(B, B)`-bimodule. -/
abbrev Yb : Bimodule B B := ofTensorModule B B Y

/-- `Z ⊗_B Y`. -/
abbrev Cb : Bimodule A B := compTensor (Zb Z) (Yb Y)

/-- `Z ⊗_B Y` as a right module over `Aᵒᵖ ⊗ B`. -/
abbrev T : DifferentialGradedModule.{u, u, u} (tensorAlgebra A B) := toTensorModule A B (Cb Z Y)

/-- The pure tensors `z ⊗ y` of `Z ⊗_B Y`. -/
abbrev pC : Z.M →ₗ[k] Y.M →ₗ[k] (Cb Z Y).rightModule.M :=
  (tensorPure (Yb Y) (Zb Z).rightModule).toLinearMap

/-- The pure tensors `y ⊗ w` of `Y ⊗_{Bᵉ} W_Z`. -/
abbrev pW : Y.M →ₗ[k] (W Z).rightModule.M →ₗ[k] (tensorObj (W Z) Y).M :=
  (tensorPure (W Z) Y).toLinearMap

/-- `z ⊗ b` as an element of `W_Z`. -/
abbrev tW (z : Z.M) (b : B.A) : (W Z).rightModule.M := (z ⊗ₜ[k] b : Z.M ⊗[k] B.A)

/-! ### The forward map -/

/-- For `y` of degree `q`: `z ⊗ b ↦ (-1)^{q |z|} (z ⊗ y) b`. -/
def fwdH (q : ℤ) : Y.grading q →ₗ[k] ((W Z).rightModule.M →ₗ[k] (Cb Z Y).rightModule.M) where
  toFun y := TensorProduct.lift ((ExtTensor.rmul (Cb Z Y).rightModule).flip ∘ₗ
    (pC Z Y).flip (y : Y.M) ∘ₗ ExtTensor.sign (ZB Z) q)
  map_add' y y' := by
    apply TensorProduct.ext'
    intro z b
    simp only [Submodule.coe_add, map_add, LinearMap.add_comp, LinearMap.comp_add,
      TensorProduct.lift.tmul, LinearMap.add_apply, LinearMap.comp_apply]
    rfl
  map_smul' c y := by
    apply TensorProduct.ext'
    intro z b
    simp only [Submodule.coe_smul, map_smul, LinearMap.smul_comp, LinearMap.comp_smul,
      TensorProduct.lift.tmul, LinearMap.smul_apply, LinearMap.comp_apply, RingHom.id_apply]
    rfl

/-- The forward bilinear map. -/
def fwdBil : Y.M →ₗ[k] (W Z).rightModule.M →ₗ[k] (Cb Z Y).rightModule.M :=
  DirectSum.toModule k ℤ _ (fwdH Z Y) ∘ₗ (DirectSum.decomposeLinearEquiv Y.grading).toLinearMap

variable {Z Y}

lemma fwdBil_tmul {q r : ℤ} {y : Y.M} (hy : y ∈ Y.grading q) {z : Z.M} (hz : z ∈ Z.grading r)
    (b : B.A) :
    fwdBil Z Y y (tW Z z b) =
      ((q * r).negOnePow : ℤ) • (MulOpposite.op b • pC Z Y z y) := by
  rw [fwdBil, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hy,
    ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
  change TensorProduct.lift _ (z ⊗ₜ[k] b) = _
  rw [TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.comp_apply,
    ExtTensor.sign_apply_of_mem (N := ZB Z) q r hz, map_zsmul, LinearMap.flip_apply,
    LinearMap.flip_apply, map_zsmul, ExtTensor.rmul_apply]

lemma pC_mem {r q : ℤ} {z : Z.M} (hz : z ∈ Z.grading r) {y : Y.M} (hy : y ∈ Y.grading q) :
    pC Z Y z y ∈ (Cb Z Y).rightModule.grading (r + q) :=
  (tensorPure (Yb Y) (Zb Z).rightModule).map_grading r q ⟨z, hz⟩ ⟨y, hy⟩

lemma pC_d {r : ℤ} {z : Z.M} (hz : z ∈ Z.grading r) (y : Y.M) :
    (Cb Z Y).rightModule.d (pC Z Y z y) = pC Z Y (Z.d z) y + (r.negOnePow : ℤ) • pC Z Y z (Y.d y) :=
  (tensorPure (Yb Y) (Zb Z).rightModule).map_d r ⟨z, hz⟩ y

lemma fwdBil_mem {p q : ℤ} {y : Y.M} (hy : y ∈ Y.grading p) {w : (W Z).rightModule.M}
    (hw : w ∈ (W Z).rightModule.grading q) :
    fwdBil Z Y y w ∈ (Cb Z Y).rightModule.grading (p + q) := by
  change w ∈ absModGrading (ZA Z) (regularModule B) q at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨s, r, z, b, hz, hb, rfl, rfl⟩ := hw
    rw [fwdBil_tmul hy hz]
    refine Submodule.smul_of_tower_mem _ _ ?_
    have h := (Cb Z Y).rightModule.smul_mem (s + p) r _ b (pC_mem hz hy) hb
    convert h using 2
    omega
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add w w' _ _ hw hw' => rw [map_add]; exact Submodule.add_mem _ hw hw'
  | smul c w _ hw => rw [map_smul]; exact Submodule.smul_mem _ c hw

lemma lin_ext0 {V : Type u} [AddCommGroup V] [Module k V]
    {f g : Z.M ⊗[k] B.A →ₗ[k] V}
    (h : ∀ r s (z : Z.M), z ∈ Z.grading r → ∀ b : B.A, b ∈ B.grading s →
      f (z ⊗ₜ[k] b) = g (z ⊗ₜ[k] b)) : f = g := by
  apply TensorProduct.ext'
  intro z b
  induction z using DirectSum.Decomposition.inductionOn Z.grading with
  | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
  | add z z' hz hz' => rw [TensorProduct.add_tmul, map_add, map_add, hz, hz']
  | @homogeneous r z =>
    induction b using DirectSum.Decomposition.inductionOn B.grading with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
    | add b b' hb hb' => rw [TensorProduct.tmul_add, map_add, map_add, hb, hb']
    | @homogeneous s b => exact h r s z z.2 b b.2

/-- Linear maps out of `W_Z` agree if they agree on `z ⊗ b` with `z` and `b` homogeneous. -/
lemma lin_ext {V : Type u} [AddCommGroup V] [Module k V] {f g : (W Z).rightModule.M →ₗ[k] V}
    (h : ∀ r s (z : Z.M), z ∈ Z.grading r → ∀ b : B.A, b ∈ B.grading s →
      f (tW Z z b) = g (tW Z z b)) : f = g :=
  lin_ext0 (Z := Z) (f := f) (g := g) h

lemma fwdBil_d {p : ℤ} {y : Y.M} (hy : y ∈ Y.grading p) (w : (W Z).rightModule.M) :
    (Cb Z Y).rightModule.d (fwdBil Z Y y w) =
      fwdBil Z Y (Y.d y) w + (p.negOnePow : ℤ) • fwdBil Z Y y ((W Z).rightModule.d w) := by
  have key : (Cb Z Y).rightModule.d ∘ₗ fwdBil Z Y y =
      fwdBil Z Y (Y.d y) + (p.negOnePow : ℤ) • (fwdBil Z Y y ∘ₗ (W Z).rightModule.d) := by
    refine lin_ext fun r s z hz b hb ↦ ?_
    have hdw : (W Z).rightModule.d (tW Z z b) =
        tW Z (Z.d z) b + (r.negOnePow : ℤ) • tW Z z (B.d b) :=
      absModDifferential_tmul (ZA Z) (regularModule B) r ⟨z, hz⟩ b
    have hdy := Y.d_mem p y hy
    have hdz := Z.d_mem r z hz
    rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      hdw, map_add, map_zsmul, fwdBil_tmul hy hz, fwdBil_tmul hdy hz,
      fwdBil_tmul hy hdz, fwdBil_tmul hy hz, map_zsmul,
      (Cb Z Y).rightModule.leibniz (r + p) s _ b (pC_mem hz hy) hb, pC_d hz]
    simp only [smul_add, smul_smul, ← Units.val_mul, ← Int.negOnePow_add, add_mul, one_mul,
      mul_add, mul_one]
    by_cases hp : Even p <;> by_cases hr : Even r <;>
      simp [Int.negOnePow_even, ExtTensor.negOnePow_of_not_even, parity_simps, hp, hr] <;>
      abel
  exact LinearMap.congr_fun key w

/-! ### Balance over `Bᵉ` -/

/-- The total left action on a homogeneous element is the cochain component. -/
lemma lat_of_mem {C D : DifferentialGradedAlgebra.{u, u} k} (N : Bimodule C D) {m q : ℤ}
    (a : C.grading m) (y : N.rightModule.M) (hy : y ∈ N.rightModule.grading q) :
    leftActionTotal C D N.rightModule N.leftAction.val (a : C.A) y =
      ((show N.rightModule.grading (q + m) from
        (N.leftAction.val.action m a).v q (q + m) (by omega) ⟨y, hy⟩) : N.rightModule.M) := by
  rw [leftActionTotal_apply C D N.rightModule N.leftAction.val m a]
  exact totalizeCochain_apply_of_eq D N.rightModule m q (q + m) rfl
    (N.leftAction.val.action m a) ⟨y, hy⟩

lemma W_act {n q : ℤ} (a : (tensorAlgebra B B).grading n) (w : (W Z).rightModule.M)
    (hw : w ∈ (W Z).rightModule.grading q) :
    ((show (W Z).rightModule.grading (q + n) from
        ((W Z).leftAction.val.action n a).v q (q + n) (by omega) ⟨w, hw⟩) :
          (W Z).rightModule.M) = lift Z (a : (tensorAlgebra B B).A) w := by
  rw [← lat_of_mem (W Z) a w hw]
  exact leftActionTotal_mkBimoduleOfLeftModule _ _ _ _ _ _ _ _

lemma sq_sign' {V : Type u} [AddCommGroup V] (n : ℤ) (z : V) :
    (n.negOnePow : ℤ) • ((n.negOnePow : ℤ) • z) = z := by
  rw [ExtTensor.negOnePow_smul_smul, ← two_mul, Int.negOnePow_two_mul, Units.val_one, one_smul]

/-- Moving the left `B`-action of `Y` across the tensor product. -/
lemma pC_inclLeft {i r p : ℤ} {x' : (oppAlgebra B).A} (hx' : x' ∈ (oppAlgebra B).grading i)
    {z : Z.M} (hz : z ∈ Z.grading r) {y : Y.M} (hy : y ∈ Y.grading p) :
    pC Z Y z (MulOpposite.op (show (tensorAlgebra B B).A from
        GradedTensorProduct.includeLeft (oppAlgebra B).grading B.grading x') • y) =
      ((i * p).negOnePow : ℤ) • pC Z Y (ExtTensor.rmul (ZB Z) (ε B x') z) y := by
  have h1 := ofTensorModule_leftAction_apply B B Y (⟨ε B x', ε_mem hx'⟩ : B.grading i)
    (⟨y, hy⟩ : (ofTensorRightModule B B Y).grading p)
  have h2 := (tensorPure (Yb Y) (Zb Z).rightModule).balance r p i ⟨z, hz⟩ ⟨y, hy⟩
    ⟨ε B x', ε_mem hx'⟩
  rw [← lat_of_mem (Yb Y) (⟨ε B x', ε_mem hx'⟩ : B.grading i) y hy] at h2
  have h3 : (DifferentialGradedAlgebra.opposite k B).equiv.symm (ε B x') = x' :=
    LinearEquiv.symm_apply_apply _ _
  simp only [h3] at h1
  have h2' : pC Z Y (ExtTensor.rmul (ZB Z) (ε B x') z) y = pC Z Y z
      (leftActionTotal B B (ofTensorRightModule B B Y) (ofTensorAction B B Y) (ε B x') y) := h2
  rw [h2', h1, Units.smul_def, map_zsmul, sq_sign']

lemma tm_add_left (x x' : (oppAlgebra B).A) (y : B.A) : tm B (x + x') y = tm B x y + tm B x' y := by
  simp only [tm, GradedTensorProduct.tmul, TensorProduct.add_tmul, map_add]

lemma tm_add_right (x : (oppAlgebra B).A) (y y' : B.A) : tm B x (y + y') = tm B x y + tm B x y' := by
  simp only [tm, GradedTensorProduct.tmul, TensorProduct.tmul_add, map_add]

lemma tm_zero_left (y : B.A) : tm B 0 y = 0 := by
  simp only [tm, GradedTensorProduct.tmul, TensorProduct.zero_tmul, map_zero]

lemma tm_zero_right (x : (oppAlgebra B).A) : tm B x 0 = 0 := by
  simp only [tm, GradedTensorProduct.tmul, TensorProduct.tmul_zero, map_zero]

lemma tm_split (x : (oppAlgebra B).A) (y : B.A) :
    tm B x y = (show (tensorAlgebra B B).A from
        GradedTensorProduct.includeLeft (oppAlgebra B).grading B.grading x) *
      (show (tensorAlgebra B B).A from
        GradedTensorProduct.includeRight (oppAlgebra B).grading B.grading y) := by
  rw [GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply,
    GradedTensorProduct.tmul_one_mul_one_tmul]
  rfl

/-- The left `Bᵉ`-action on `W_Z`. -/
abbrev latW (Z : DifferentialGradedModule (tensorAlgebra A B)) (a : (tensorAlgebra B B).A) : (W Z).rightModule.M →ₗ[k] (W Z).rightModule.M :=
  leftActionTotal (tensorAlgebra B B) (tensorAlgebra A B) (W Z).rightModule (W Z).leftAction.val a

lemma latW_tW (a : (tensorAlgebra B B).A) (z : Z.M) (b : B.A) :
    latW Z a (tW Z z b) = lift Z a (z ⊗ₜ[k] b) :=
  leftActionTotal_mkBimoduleOfLeftModule _ _ _ _ _ _ _ _

lemma fwd_balance_tm {i j p : ℤ} {x' : (oppAlgebra B).A} (hx' : x' ∈ (oppAlgebra B).grading i)
    {y' : B.A} (hy' : y' ∈ B.grading j) {y : Y.M} (hy : y ∈ Y.grading p) :
    fwdBil Z Y (MulOpposite.op (tm B x' y') • y) = (fwdBil Z Y y).comp (latW Z (tm B x' y')) := by
  refine lin_ext fun r s z hz b hb ↦ ?_
  have hL : latW Z (tm B x' y') (tW Z z b) =
      (((i + j) * r).negOnePow : ℤ) • tW Z (ExtTensor.rmul (ZB Z) (ε B x') z) (y' * b) := by
    rw [latW_tW]
    exact lsmul_tmul_tmul hx' hy' hz b
  have htm : tm B x' y' ∈ (tensorAlgebra B B).grading (i + j) :=
    DifferentialGradedAlgebra.tmul_mem_grading _ _ i j x' y' hx' hy'
  have hmem : MulOpposite.op (tm B x' y') • y ∈ Y.grading (p + (i + j)) :=
    Y.smul_mem p (i + j) y _ hy htm
  have hxz := rmul_mem (ε_mem hx') hz
  rw [LinearMap.comp_apply, hL, map_zsmul, fwdBil_tmul hy hxz, fwdBil_tmul hmem hz, tm_split,
    MulOpposite.op_mul, mul_smul]
  have hR := (tensorPure (Yb Y) (Zb Z).rightModule).map_right z
    (MulOpposite.op (show (tensorAlgebra B B).A from
      GradedTensorProduct.includeLeft (oppAlgebra B).grading B.grading x') • y) y'
  have hR' : pC Z Y z (MulOpposite.op (show (tensorAlgebra B B).A from
      GradedTensorProduct.includeRight (oppAlgebra B).grading B.grading y') •
        MulOpposite.op (show (tensorAlgebra B B).A from
          GradedTensorProduct.includeLeft (oppAlgebra B).grading B.grading x') • y) =
      MulOpposite.op y' • pC Z Y z (MulOpposite.op (show (tensorAlgebra B B).A from
          GradedTensorProduct.includeLeft (oppAlgebra B).grading B.grading x') • y) := hR
  rw [hR', pC_inclLeft hx' hz hy, smul_comm (MulOpposite.op y') (_ : ℤ),
    smul_comm (MulOpposite.op b) (_ : ℤ)]
  simp only [MulOpposite.op_mul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  congr 2
  negpow

lemma latW_add (a a' : (tensorAlgebra B B).A) : latW Z (a + a') = latW Z a + latW Z a' :=
  map_add _ a a'

lemma latW_zero : latW Z 0 = 0 := map_zero _

lemma fwd_balance (a : (tensorAlgebra B B).A) {p : ℤ} {y : Y.M} (hy : y ∈ Y.grading p)
    (w : (W Z).rightModule.M) :
    fwdBil Z Y (MulOpposite.op a • y) w = fwdBil Z Y y (latW Z a w) := by
  induction a using tensor_induction with
  | hadd s t hs ht =>
    rw [MulOpposite.op_add, add_smul, map_add, LinearMap.add_apply, hs, ht, latW_add,
      LinearMap.add_apply, map_add]
  | htm x' y' =>
    change fwdBil Z Y (MulOpposite.op (tm B x' y') • y) w = fwdBil Z Y y (latW Z (tm B x' y') w)
    induction x' using DirectSum.Decomposition.inductionOn (oppAlgebra B).grading with
    | zero => rw [tm_zero_left, MulOpposite.op_zero, zero_smul, map_zero, latW_zero,
        LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    | add x₁ x₂ h₁ h₂ => rw [tm_add_left, MulOpposite.op_add, add_smul, map_add,
        LinearMap.add_apply, h₁, h₂, latW_add, LinearMap.add_apply, map_add]
    | @homogeneous i x' =>
      induction y' using DirectSum.Decomposition.inductionOn B.grading with
      | zero => rw [tm_zero_right, MulOpposite.op_zero, zero_smul, map_zero, latW_zero,
          LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
      | add y₁ y₂ h₁ h₂ => rw [tm_add_right, MulOpposite.op_add, add_smul, map_add,
          LinearMap.add_apply, h₁, h₂, latW_add, LinearMap.add_apply, map_add]
      | @homogeneous j y' => exact LinearMap.congr_fun (fwd_balance_tm x'.2 y'.2 hy) w

/-! ### Right linearity -/

lemma fwd_right_tm {i j q : ℤ} {a : (oppAlgebra A).A} (ha : a ∈ (oppAlgebra A).grading i)
    {c : B.A} (hc : c ∈ B.grading j) {y : Y.M} (hy : y ∈ Y.grading q) :
    fwdBil Z Y y ∘ₗ ExtTensor.rmul (W Z).rightModule
        (show (tensorAlgebra A B).A from (a ᵍ⊗ₜ[k] c : (oppAlgebra A).grading ᵍ⊗[k] B.grading)) =
      ExtTensor.rmul (T Z Y)
        (show (tensorAlgebra A B).A from (a ᵍ⊗ₜ[k] c : (oppAlgebra A).grading ᵍ⊗[k] B.grading)) ∘ₗ
        fwdBil Z Y y := by
  refine lin_ext fun r s z hz b hb ↦ ?_
  have haz : ExtTensor.rmul (ZA Z) a z ∈ Z.grading (r + i) := (ZA Z).smul_mem r i z a hz ha
  have h := ExtTensor.smul_tmul_tmul (M := ZA Z) (N := regularModule B) ha c z hb
  have hW : ExtTensor.rmul (W Z).rightModule
      (show (tensorAlgebra A B).A from (a ᵍ⊗ₜ[k] c : (oppAlgebra A).grading ᵍ⊗[k] B.grading))
        (tW Z z b) = ((i * s).negOnePow : ℤ) • tW Z (ExtTensor.rmul (ZA Z) a z) (b * c) := h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hW, map_zsmul, fwdBil_tmul hy haz,
    fwdBil_tmul hy hz, map_zsmul]
  have ha' : (DifferentialGradedAlgebra.opposite k A).equiv a ∈ A.grading i :=
    ((DifferentialGradedAlgebra.opposite k A).mem_grading_iff i a).1 ha
  have hmem : MulOpposite.op b • pC Z Y z y ∈ (Cb Z Y).rightModule.grading (r + q + s) :=
    (Cb Z Y).rightModule.smul_mem (r + q) s _ b (pC_mem hz hy) hb
  have hT : ExtTensor.rmul (T Z Y)
      (show (tensorAlgebra A B).A from (a ᵍ⊗ₜ[k] c : (oppAlgebra A).grading ᵍ⊗[k] B.grading))
        (MulOpposite.op b • pC Z Y z y) =
      tensorActionApply A B (Cb Z Y)
        ((a : (oppAlgebra A).A) ᵍ⊗ₜ[k] (c : B.A) : (oppAlgebra A).grading ᵍ⊗[k] B.grading)
        (MulOpposite.op b • pC Z Y z y) := rfl
  have hR : ∀ (z : Z.M) (y : Y.M) (b : B.A), pC Z Y z (ExtTensor.rmul (Yb Y).rightModule b y) =
      ExtTensor.rmul (Cb Z Y).rightModule b (pC Z Y z y) :=
    fun z y b ↦ (tensorPure (Yb Y) (Zb Z).rightModule).map_right z y b
  have hZ := ofTensorModule_leftAction_apply A B Z
    (⟨_, ha'⟩ : A.grading i) (⟨z, hz⟩ : (ofTensorRightModule A B Z).grading r)
  rw [LinearEquiv.symm_apply_apply] at hZ
  rw [hT, tensorActionApply_tmul A B (Cb Z Y) (⟨a, ha⟩ : (oppAlgebra A).grading i)
    (⟨c, hc⟩ : B.grading j) (⟨_, hmem⟩ : (Cb Z Y).rightModule.grading (r + q + s))]
  dsimp only
  rw [← ExtTensor.rmul_apply (Cb Z Y).rightModule b, ← ExtTensor.rmul_apply (Cb Z Y).rightModule c,
    ← hR, ← hR]
  have hL : ∀ w : Y.M, leftActionTotal A B (Cb Z Y).rightModule (Cb Z Y).leftAction.val
      ((DifferentialGradedAlgebra.opposite k A).equiv a) (pC Z Y z w) =
      pC Z Y (leftActionTotal A B (Zb Z).rightModule (Zb Z).leftAction.val
        ((DifferentialGradedAlgebra.opposite k A).equiv a) z) w := fun w ↦
    compTensor_leftActionTotal_tensorPure (Zb Z) (Yb Y) (⟨_, ha'⟩ : A.grading i) z w
  rw [hL, hR, hR]
  change _ = _ • ((i * (r + q + s)).negOnePow • (ExtTensor.rmul (Cb Z Y).rightModule c
    (ExtTensor.rmul (Cb Z Y).rightModule b
    (pC Z Y (leftActionTotal A B (ofTensorRightModule A B Z) (ofTensorAction A B Z) _ z) y))))
  rw [hZ, Units.smul_def, Units.smul_def, map_zsmul, LinearMap.smul_apply, map_zsmul, map_zsmul]
  change _ = _ • _ • _ • ExtTensor.rmul (Cb Z Y).rightModule c
    (ExtTensor.rmul (Cb Z Y).rightModule b (pC Z Y (ExtTensor.rmul (ZA Z) a z) y))
  rw [← ExtTensor.rmul_apply (Cb Z Y).rightModule (b * c), ExtTensor.rmul_mul, LinearMap.comp_apply]
  simp only [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  congr 2
  negpow

lemma fwd_right (t : (tensorAlgebra A B).A) (y : Y.M) :
    fwdBil Z Y y ∘ₗ ExtTensor.rmul (W Z).rightModule t =
      ExtTensor.rmul (T Z Y) t ∘ₗ fwdBil Z Y y := by
  induction y using DirectSum.Decomposition.inductionOn Y.grading with
  | zero => rw [map_zero, LinearMap.zero_comp, LinearMap.comp_zero]
  | add y y' h h' => rw [map_add, LinearMap.add_comp, LinearMap.comp_add, h, h']
  | @homogeneous q y =>
    induction t using tensor_induction with
    | hadd s t hs ht => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
    | htm a c =>
      induction a using DirectSum.Decomposition.inductionOn (oppAlgebra A).grading with
      | zero =>
        have h0 : (show (tensorAlgebra A B).A from
            ((0 : (oppAlgebra A).A) ᵍ⊗ₜ[k] c : (oppAlgebra A).grading ᵍ⊗[k] B.grading)) = 0 := by
          simp only [GradedTensorProduct.tmul, TensorProduct.zero_tmul, map_zero]
        rw [h0, map_zero, map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
      | add a a' h h' =>
        have h2 : (show (tensorAlgebra A B).A from
            ((a + a' : (oppAlgebra A).A) ᵍ⊗ₜ[k] c : (oppAlgebra A).grading ᵍ⊗[k] B.grading)) =
            (show (tensorAlgebra A B).A from
              (a ᵍ⊗ₜ[k] c : (oppAlgebra A).grading ᵍ⊗[k] B.grading)) +
            (show (tensorAlgebra A B).A from
              (a' ᵍ⊗ₜ[k] c : (oppAlgebra A).grading ᵍ⊗[k] B.grading)) := by
          simp only [GradedTensorProduct.tmul, TensorProduct.add_tmul, map_add]
        rw [h2, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, h, h']
      | @homogeneous i a =>
        induction c using DirectSum.Decomposition.inductionOn B.grading with
        | zero =>
          have h0 : (show (tensorAlgebra A B).A from
              ((a : (oppAlgebra A).A) ᵍ⊗ₜ[k] (0 : B.A) :
                (oppAlgebra A).grading ᵍ⊗[k] B.grading)) = 0 := by
            simp only [GradedTensorProduct.tmul, TensorProduct.tmul_zero, map_zero]
          rw [h0, map_zero, map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
        | add c c' h h' =>
          have h2 : (show (tensorAlgebra A B).A from
              ((a : (oppAlgebra A).A) ᵍ⊗ₜ[k] (c + c' : B.A) :
                (oppAlgebra A).grading ᵍ⊗[k] B.grading)) =
              (show (tensorAlgebra A B).A from
                ((a : (oppAlgebra A).A) ᵍ⊗ₜ[k] c : (oppAlgebra A).grading ᵍ⊗[k] B.grading)) +
              (show (tensorAlgebra A B).A from
                ((a : (oppAlgebra A).A) ᵍ⊗ₜ[k] c' : (oppAlgebra A).grading ᵍ⊗[k] B.grading)) := by
            simp only [GradedTensorProduct.tmul, TensorProduct.tmul_add, map_add]
          rw [h2, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, h, h']
        | @homogeneous j c => exact fwd_right_tm a.2 c.2 y.2

variable (Z Y) in
/-- The forward balanced map `Y × W_Z → Z ⊗_B Y`. -/
def fwdBal : BalancedBilinearMap Y (W Z) (T Z Y) where
  toLinearMap := fwdBil Z Y
  map_grading p q x w := fwdBil_mem x.2 w.2
  map_d p x w := fwdBil_d x.2 w
  balance p q n x w a := by
    rw [lat_of_mem (W Z) a w w.2 |>.symm]
    exact fwd_balance (a : (tensorAlgebra B B).A) x.2 (w : (W Z).rightModule.M)
  map_right x w t := LinearMap.congr_fun (fwd_right t x) w

variable (Z Y) in
/-- The comparison `Y ⊗_{Bᵉ} W_Z ⟶ Z ⊗_B Y`. -/
def fwd : DifferentialGradedModule.Hom (tensorObj (W Z) Y) (T Z Y) :=
  ((tensorDGFunctor (W Z)).universal _ _ (fwdBal Z Y)).exists.choose

lemma fwd_pure (y : Y.M) (w : (W Z).rightModule.M) :
    (fwd Z Y).toFun (pW Z Y y w) = fwdBil Z Y y w :=
  ((tensorDGFunctor (W Z)).universal _ _ (fwdBal Z Y)).exists.choose_spec y w

/-! ### The inverse -/

lemma tW_mem {r s : ℤ} {z : Z.M} (hz : z ∈ Z.grading r) {b : B.A} (hb : b ∈ B.grading s) :
    tW Z z b ∈ (W Z).rightModule.grading (r + s) :=
  absModTmul_mem (ZA Z) (regularModule B) r s z b hz hb

lemma one_memB : (1 : B.A) ∈ B.grading 0 := SetLike.GradedOne.one_mem

variable (Z Y) in
/-- For `z` of degree `r`: `y ↦ (-1)^{r |y|} y ⊗ (z ⊗ 1)`. -/
def invH (r : ℤ) : Z.grading r →ₗ[k] (Y.M →ₗ[k] (tensorObj (W Z) Y).M) where
  toFun z := (pW Z Y).flip (tW Z (z : Z.M) 1) ∘ₗ ExtTensor.sign Y r
  map_add' z z' := by
    apply LinearMap.ext
    intro y
    simp only [Submodule.coe_add, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.add_apply]
    rw [← map_add]
    congr 1
    exact TensorProduct.add_tmul _ _ _
  map_smul' c z := by
    apply LinearMap.ext
    intro y
    simp only [Submodule.coe_smul, LinearMap.comp_apply, LinearMap.flip_apply,
      LinearMap.smul_apply, RingHom.id_apply]
    rw [← map_smul]
    exact congrArg _ (TensorProduct.smul_tmul' _ _ _).symm

variable (Z Y) in
/-- The inverse bilinear map. -/
def invBil : Z.M →ₗ[k] Y.M →ₗ[k] (tensorObj (W Z) Y).M :=
  DirectSum.toModule k ℤ _ (invH Z Y) ∘ₗ (DirectSum.decomposeLinearEquiv Z.grading).toLinearMap

lemma invBil_tmul {r q : ℤ} {z : Z.M} (hz : z ∈ Z.grading r) {y : Y.M} (hy : y ∈ Y.grading q) :
    invBil Z Y z y = ((r * q).negOnePow : ℤ) • pW Z Y y (tW Z z 1) := by
  rw [invBil, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hz,
    ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
  change (pW Z Y) (ExtTensor.sign Y r y) (tW Z z 1) = _
  rw [ExtTensor.sign_apply_of_mem (N := Y) r q hy, map_zsmul, LinearMap.smul_apply]

variable (Z Y) in
/-- `Y ⊗_{Bᵉ} W_Z` as a right `B`-module. -/
abbrev PB : DifferentialGradedModule.{u, u, u} B := ofTensorRightModule A B (tensorObj (W Z) Y)

lemma pW_mem {q r : ℤ} {y : Y.M} (hy : y ∈ Y.grading q) {w : (W Z).rightModule.M}
    (hw : w ∈ (W Z).rightModule.grading r) : pW Z Y y w ∈ (tensorObj (W Z) Y).grading (q + r) :=
  (tensorPure (W Z) Y).map_grading q r ⟨y, hy⟩ ⟨w, hw⟩

lemma pW_bal {q r n : ℤ} {y : Y.M} (hy : y ∈ Y.grading q) {w : (W Z).rightModule.M}
    (hw : w ∈ (W Z).rightModule.grading r) (a : (tensorAlgebra B B).grading n) :
    pW Z Y (MulOpposite.op (a : (tensorAlgebra B B).A) • y) w = pW Z Y y (latW Z a w) := by
  rw [lat_of_mem (W Z) a w hw]
  exact (tensorPure (W Z) Y).balance q r n ⟨y, hy⟩ ⟨w, hw⟩ a

lemma ε_one : ε B 1 = 1 := (DifferentialGradedAlgebra.opposite k B).map_one

lemma latW_inclRight {j p : ℤ} {c : B.A} (hc : c ∈ B.grading j) {z : Z.M} (hz : z ∈ Z.grading p) :
    latW Z (tm B 1 c) (tW Z z 1) = ((j * p).negOnePow : ℤ) • tW Z z c := by
  rw [latW_tW]
  have h := lsmul_tmul_tmul (Z := Z) (show (1 : (oppAlgebra B).A) ∈ (oppAlgebra B).grading 0 from
    SetLike.GradedOne.one_mem) hc hz 1
  rw [lsmul_def] at h
  rw [h, ε_one, ExtTensor.rmul_apply, MulOpposite.op_one, one_smul, mul_one, zero_add]
  rfl

lemma rmulW_inclRight (c : B.A) (z : Z.M) :
    ExtTensor.rmul (W Z).rightModule
      (show (tensorAlgebra A B).A from ((1 : (oppAlgebra A).A) ᵍ⊗ₜ[k] c :
        (oppAlgebra A).grading ᵍ⊗[k] B.grading)) (tW Z z 1) = tW Z z c := by
  have h := ExtTensor.smul_tmul_tmul (M := ZA Z) (N := regularModule B)
    (show (1 : (oppAlgebra A).A) ∈ (oppAlgebra A).grading 0 from SetLike.GradedOne.one_mem) c z
    (show (1 : B.A) ∈ B.grading 0 from SetLike.GradedOne.one_mem)
  refine h.trans ?_
  rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, MulOpposite.op_one, one_smul]
  change (z ⊗ₜ[k] (1 * c) : Z.M ⊗[k] B.A) = _
  rw [one_mul]

lemma invBil_mem {p q : ℤ} {z : Z.M} (hz : z ∈ Z.grading p) {y : Y.M} (hy : y ∈ Y.grading q) :
    invBil Z Y z y ∈ (tensorObj (W Z) Y).grading (p + q) := by
  rw [invBil_tmul hz hy]
  refine Submodule.smul_of_tower_mem _ _ ?_
  have h := pW_mem hy (tW_mem hz one_memB)
  rwa [add_zero, add_comm] at h

lemma invBil_d_of_mem {p q : ℤ} {z : Z.M} (hz : z ∈ Z.grading p) {y : Y.M} (hy : y ∈ Y.grading q) :
    (tensorObj (W Z) Y).d (invBil Z Y z y) =
      invBil Z Y (Z.d z) y + (p.negOnePow : ℤ) • invBil Z Y z (Y.d y) := by
  have hdz := Z.d_mem p z hz
  have hdy := Y.d_mem q y hy
  have hdw : (W Z).rightModule.d (tW Z z 1) = tW Z (Z.d z) 1 := by
    have h : (W Z).rightModule.d (tW Z z 1) =
        tW Z (Z.d z) 1 + (p.negOnePow : ℤ) • tW Z z (B.d 1) :=
      absModDifferential_tmul (ZA Z) (regularModule B) p ⟨z, hz⟩ 1
    have h0 : tW Z z 0 = 0 := TensorProduct.tmul_zero _ _
    rw [h, DifferentialGradedAlgebra.d_one_eq_zero, h0, smul_zero, add_zero]
  rw [invBil_tmul hz hy, invBil_tmul hdz hy, invBil_tmul hz hdy, map_zsmul,
    (tensorPure (W Z) Y).map_d q ⟨y, hy⟩ (tW Z z 1)]
  change _ • (pW Z Y (Y.d y) (tW Z z 1) + _ • pW Z Y y ((W Z).rightModule.d (tW Z z 1))) = _
  rw [hdw]
  simp only [smul_add, smul_smul, ← Units.val_mul, ← Int.negOnePow_add, add_mul, one_mul,
    mul_add, mul_one]
  by_cases hp : Even p <;> by_cases hq : Even q <;>
    simp [Int.negOnePow_even, ExtTensor.negOnePow_of_not_even, parity_simps, hp, hq] <;>
    abel

lemma invBil_d {p : ℤ} {z : Z.M} (hz : z ∈ Z.grading p) (y : Y.M) :
    (tensorObj (W Z) Y).d (invBil Z Y z y) =
      invBil Z Y (Z.d z) y + (p.negOnePow : ℤ) • invBil Z Y z (Y.d y) := by
  induction y using DirectSum.Decomposition.inductionOn Y.grading with
  | zero => simp
  | add y y' h h' => simp only [map_add, h, h', smul_add]; abel
  | @homogeneous q y => exact invBil_d_of_mem hz y.2

lemma inclLeft_eq_tm (x : (oppAlgebra B).A) :
    (show (tensorAlgebra B B).A from
      GradedTensorProduct.includeLeft (oppAlgebra B).grading B.grading x) = tm B x 1 := rfl

lemma inclRight_eq_tm (c : B.A) :
    (show (tensorAlgebra B B).A from
      GradedTensorProduct.includeRight (oppAlgebra B).grading B.grading c) = tm B 1 c := rfl

lemma inv_balance {p q n : ℤ} {z : Z.M} (hz : z ∈ Z.grading p) {y : Y.M} (hy : y ∈ Y.grading q)
    {b : B.A} (hb : b ∈ B.grading n) :
    invBil Z Y (ExtTensor.rmul (ZB Z) b z) y =
      invBil Z Y z (leftActionTotal B B (Yb Y).rightModule (Yb Y).leftAction.val b y) := by
  set x' := (DifferentialGradedAlgebra.opposite k B).equiv.symm b with hx'def
  have hx' : x' ∈ (oppAlgebra B).grading n :=
    ((DifferentialGradedAlgebra.opposite k B).mem_grading_iff n x').2 (by
      rw [hx'def, LinearEquiv.apply_symm_apply]; exact hb)
  have hY := ofTensorModule_leftAction_apply B B Y (⟨b, hb⟩ : B.grading n)
    (⟨y, hy⟩ : (ofTensorRightModule B B Y).grading q)
  have hY' : leftActionTotal B B (Yb Y).rightModule (Yb Y).leftAction.val b y =
      ((n * q).negOnePow : ℤ) • (MulOpposite.op (tm B x' 1) • y) := by
    rw [Units.smul_def] at hY
    exact hY
  have htm : tm B x' 1 ∈ (tensorAlgebra B B).grading (n + 0) :=
    DifferentialGradedAlgebra.tmul_mem_grading _ _ n 0 x' 1 hx' one_memB
  have hy' : MulOpposite.op (tm B x' 1) • y ∈ Y.grading (q + (n + 0)) :=
    Y.smul_mem q (n + 0) y _ hy htm
  have hzb := rmul_mem hb hz
  have hL : latW Z (tm B x' 1) (tW Z z 1) =
      (((n + 0) * p).negOnePow : ℤ) • tW Z (ExtTensor.rmul (ZB Z) b z) 1 := by
    rw [latW_tW]
    have h := lsmul_tmul_tmul (Z := Z) hx' one_memB hz 1
    rw [lsmul_def] at h
    rw [h, hx'def, LinearEquiv.apply_symm_apply, mul_one]
    rfl
  rw [hY', map_zsmul, invBil_tmul hzb hy, invBil_tmul hz hy',
    pW_bal hy (tW_mem hz one_memB) ⟨_, htm⟩]
  change _ = _ • _ • pW Z Y y (latW Z (tm B x' 1) (tW Z z 1))
  rw [hL, map_zsmul, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
    ← Int.negOnePow_add, ← Int.negOnePow_add]
  congr 2
  negpow

lemma inv_right {p q j : ℤ} {z : Z.M} (hz : z ∈ Z.grading p) {y : Y.M} (hy : y ∈ Y.grading q)
    {c : B.A} (hc : c ∈ B.grading j) :
    invBil Z Y z (ExtTensor.rmul (Yb Y).rightModule c y) =
      ExtTensor.rmul (PB Z Y) c (invBil Z Y z y) := by
  have htm : tm B 1 c ∈ (tensorAlgebra B B).grading (0 + j) :=
    DifferentialGradedAlgebra.tmul_mem_grading _ _ 0 j 1 c SetLike.GradedOne.one_mem hc
  have hy' : MulOpposite.op (tm B 1 c) • y ∈ Y.grading (q + (0 + j)) :=
    Y.smul_mem q (0 + j) y _ hy htm
  have hyc : ExtTensor.rmul (Yb Y).rightModule c y = MulOpposite.op (tm B 1 c) • y := rfl
  have hPc : ∀ x, ExtTensor.rmul (PB Z Y) c x = ExtTensor.rmul (tensorObj (W Z) Y)
      (show (tensorAlgebra A B).A from ((1 : (oppAlgebra A).A) ᵍ⊗ₜ[k] c :
        (oppAlgebra A).grading ᵍ⊗[k] B.grading)) x := fun x ↦ rfl
  rw [hyc, invBil_tmul hz hy', invBil_tmul hz hy, pW_bal hy (tW_mem hz one_memB) ⟨_, htm⟩, hPc,
    map_zsmul, ExtTensor.rmul_apply, ← (tensorPure (W Z) Y).map_right]
  change ((p * (q + (0 + j))).negOnePow : ℤ) • pW Z Y y (latW Z (tm B 1 c) (tW Z z 1)) =
    ((p * q).negOnePow : ℤ) • pW Z Y y (ExtTensor.rmul (W Z).rightModule
      (show (tensorAlgebra A B).A from ((1 : (oppAlgebra A).A) ᵍ⊗ₜ[k] c :
        (oppAlgebra A).grading ᵍ⊗[k] B.grading)) (tW Z z 1))
  rw [rmulW_inclRight, latW_inclRight hc hz, map_zsmul, smul_smul, ← Units.val_mul,
    ← Int.negOnePow_add]
  congr 2
  negpow

variable (Z Y) in
/-- The inverse balanced map `Z × Y → Y ⊗_{Bᵉ} W_Z`, over `B`. -/
def invBal : BalancedBilinearMap (Zb Z).rightModule (Yb Y) (PB Z Y) where
  toLinearMap := invBil Z Y
  map_grading p q z y := invBil_mem z.2 y.2
  map_d p z y := invBil_d z.2 y
  balance p q n z y b := by
    rw [← lat_of_mem (Yb Y) b (y : (Yb Y).rightModule.M) y.2]
    exact inv_balance z.2 y.2 b.2
  map_right z y c := by
    change invBil Z Y z (ExtTensor.rmul (Yb Y).rightModule c y) =
      ExtTensor.rmul (PB Z Y) c (invBil Z Y z y)
    induction z using DirectSum.Decomposition.inductionOn Z.grading with
    | zero => simp
    | add z z' h h' => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, h, h', map_add]
    | @homogeneous p z =>
      induction y using DirectSum.Decomposition.inductionOn Y.grading with
      | zero => simp
      | add y y' h h' => rw [map_add, map_add, h, h', map_add, map_add]
      | @homogeneous q y =>
        induction c using DirectSum.Decomposition.inductionOn B.grading with
        | zero => simp
        | add c c' h h' => rw [map_add, LinearMap.add_apply, map_add, h, h', map_add,
            LinearMap.add_apply]
        | @homogeneous j c => exact inv_right z.2 y.2 c.2

variable (Z Y) in
/-- The inverse comparison `Z ⊗_B Y ⟶ Y ⊗_{Bᵉ} W_Z`, over `B`. -/
def inv : DifferentialGradedModule.Hom (Cb Z Y).rightModule (PB Z Y) :=
  ((tensorDGFunctor (Yb Y)).universal _ _ (invBal Z Y)).exists.choose

lemma inv_pure (z : Z.M) (y : Y.M) : (inv Z Y).toFun (pC Z Y z y) = invBil Z Y z y :=
  ((tensorDGFunctor (Yb Y)).universal _ _ (invBal Z Y)).exists.choose_spec z y

lemma inv_fwd : (inv Z Y).toFun ∘ₗ (fwd Z Y).toFun = LinearMap.id := by
  refine tensorObj_linearMap_ext (W Z) Y _ _ fun y w ↦ ?_
  revert w
  rw [← funext_iff (f := fun w ↦ ((inv Z Y).toFun ∘ₗ (fwd Z Y).toFun) (pW Z Y y w))
    (g := fun w ↦ LinearMap.id (pW Z Y y w))]
  change ⇑(((inv Z Y).toFun ∘ₗ (fwd Z Y).toFun) ∘ₗ pW Z Y y) = ⇑(pW Z Y y)
  congr 1
  refine lin_ext fun r s z hz b hb ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, fwd_pure]
  induction y using DirectSum.Decomposition.inductionOn Y.grading with
  | zero => simp
  | add y y' h h' => rw [map_add, LinearMap.add_apply, map_add, h, h', map_add, LinearMap.add_apply]
  | @homogeneous q y =>
    rw [fwdBil_tmul y.2 hz, map_zsmul]
    change _ • (inv Z Y).toFun (ExtTensor.rmul (Cb Z Y).rightModule b (pC Z Y z y)) = _
    rw [ExtTensor.rmul_apply, (inv Z Y).map_smul, inv_pure, invBil_tmul hz y.2,
      ← ExtTensor.rmul_apply (PB Z Y), map_zsmul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
      show q * r + r * q = 2 * (q * r) by ring, Int.negOnePow_two_mul, Units.val_one, one_smul]
    have hR : ExtTensor.rmul (PB Z Y) b (pW Z Y y (tW Z z 1)) = pW Z Y y
        (ExtTensor.rmul (W Z).rightModule
          (show (tensorAlgebra A B).A from ((1 : (oppAlgebra A).A) ᵍ⊗ₜ[k] b :
            (oppAlgebra A).grading ᵍ⊗[k] B.grading)) (tW Z z 1)) :=
      ((tensorPure (W Z) Y).map_right _ _ _).symm
    rw [hR, rmulW_inclRight]

lemma fwd_inv : (fwd Z Y).toFun ∘ₗ (inv Z Y).toFun = LinearMap.id := by
  refine tensorObj_linearMap_ext (Yb Y) (Zb Z).rightModule _ _ fun z y ↦ ?_
  change (fwd Z Y).toFun ((inv Z Y).toFun (pC Z Y z y)) = pC Z Y z y
  rw [inv_pure]
  induction z using DirectSum.Decomposition.inductionOn Z.grading with
  | zero => simp
  | add z z' h h' => rw [map_add, LinearMap.add_apply, map_add, h, h', map_add, LinearMap.add_apply]
  | @homogeneous r z =>
    induction y using DirectSum.Decomposition.inductionOn Y.grading with
    | zero => simp
    | add y y' h h' => rw [map_add, map_add, h, h', map_add]
    | @homogeneous q y =>
      rw [invBil_tmul z.2 y.2, map_zsmul, fwd_pure, fwdBil_tmul y.2 z.2, MulOpposite.op_one,
        one_smul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
        show r * q + q * r = 2 * (r * q) by ring, Int.negOnePow_two_mul, Units.val_one, one_smul]

variable (Z Y) in
/-- **G3.** `Y ⊗_{Bᵉ} W_Z ≅ Z ⊗_B Y` as right modules over `Aᵒᵖ ⊗ B`. -/
def iso : tensorObj (W Z) Y ≅ T Z Y :=
  DifferentialGradedModule.Hom.isoOfBijective (fwd Z Y)
    ⟨fun x x' h ↦ by
      have := congrArg (inv Z Y).toFun h
      rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, inv_fwd] at this,
     fun x ↦ ⟨(inv Z Y).toFun x, LinearMap.congr_fun fwd_inv x⟩⟩

end EnvCompare

end GorensteinSymmetry.Part4
