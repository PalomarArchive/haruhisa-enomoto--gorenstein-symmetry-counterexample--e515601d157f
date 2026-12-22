module

public import StacksFrontier.Algebra.DifferentialGraded.Endomorphism.BimoduleToTensor
public import StacksFrontier.Algebra.DifferentialGraded.Endomorphism.BimoduleOfTensor
public import StacksFrontier.Algebra.DifferentialGraded.Module.Restriction
public import StacksFrontier.Algebra.DifferentialGraded.TensorProductLift
public import StacksFrontier.Algebra.DifferentialGraded.TensorProductInclusion
public import StacksFrontier.Algebra.DifferentialGraded.Endomorphism.BimoduleTensorInclusion

/-! # Opposite bimodules

A dg `(A, B)`-bimodule `M` is the same as a dg `(Bᵒᵖ, Aᵒᵖ)`-bimodule: its right `B`-action is a
left `Bᵒᵖ`-action and its left `A`-action is a right `Aᵒᵖ`-action. On tensor modules this is
restriction of scalars along the graded swap `(Bᵒᵖ)ᵒᵖ ⊗ Aᵒᵖ → Aᵒᵖ ⊗ B`, which uses the
identification `(Bᵒᵖ)ᵒᵖ ≅ B`. -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule
open scoped TensorProduct

namespace DifferentialGradedAlgebra

universe u

variable {R : Type u} [CommRing R]

open DifferentialGraded.Bimodule

/-- The identity homomorphism of a dg algebra. -/
def Hom.idd (A : DifferentialGradedAlgebra.{u, u} R) : A.Hom A where
  toAlgebraHom := AlgHom.id R A.A
  map_grading _ _ ha := ha
  map_d _ := rfl

/-- `A → (Aᵒᵖ)ᵒᵖ` on underlying modules. -/
def oppOppLin (A : DifferentialGradedAlgebra.{u, u} R) : A.A →ₗ[R] (oppAlgebra (oppAlgebra A)).A :=
  (opposite R (oppAlgebra A)).equiv.symm.toLinearMap ∘ₗ (opposite R A).equiv.symm.toLinearMap

/-- `(Aᵒᵖ)ᵒᵖ → A` on underlying modules. -/
def oppOppInvLinear (A : DifferentialGradedAlgebra.{u, u} R) :
    (oppAlgebra (oppAlgebra A)).A →ₗ[R] A.A :=
  (opposite R A).equiv.toLinearMap ∘ₗ (opposite R (oppAlgebra A)).equiv.toLinearMap

theorem oppOppInvLinear_oppOppLin (A : DifferentialGradedAlgebra.{u, u} R) (a : A.A) :
    oppOppInvLinear A (oppOppLin A a) = a := by
  simp [oppOppInvLinear, oppOppLin]

theorem oppOppLin_oppOppInvLinear (A : DifferentialGradedAlgebra.{u, u} R)
    (x : (oppAlgebra (oppAlgebra A)).A) : oppOppLin A (oppOppInvLinear A x) = x := by
  simp [oppOppInvLinear, oppOppLin]

private theorem opposite_equiv_symm_mem' {B : DifferentialGradedAlgebra.{u, u} R} {n : ℤ}
    {b : B.A} (hb : b ∈ B.grading n) : (opposite R B).equiv.symm b ∈ (oppAlgebra B).grading n := by
  rw [(opposite R B).mem_grading_iff, LinearEquiv.apply_symm_apply]
  exact hb

theorem oppOppLin_mem (A : DifferentialGradedAlgebra.{u, u} R) {n : ℤ} {a : A.A}
    (ha : a ∈ A.grading n) : oppOppLin A a ∈ (oppAlgebra (oppAlgebra A)).grading n :=
  opposite_equiv_symm_mem' (opposite_equiv_symm_mem' ha)

theorem oppOppLin_mul_of_mem (A : DifferentialGradedAlgebra.{u, u} R) {n m : ℤ} {a b : A.A}
    (ha : a ∈ A.grading n) (hb : b ∈ A.grading m) :
    oppOppLin A (a * b) = oppOppLin A a * oppOppLin A b := by
  have ha' := opposite_equiv_symm_mem' ha
  have hb' := opposite_equiv_symm_mem' hb
  have ha'' := opposite_equiv_symm_mem' ha'
  have hb'' := opposite_equiv_symm_mem' hb'
  simp only [oppOppLin, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  apply (opposite R (oppAlgebra A)).equiv.injective
  rw [(opposite R (oppAlgebra A)).map_mul_of_mem n m _ _ ha'' hb'', LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  apply (opposite R A).equiv.injective
  rw [LinearEquiv.apply_symm_apply, Units.smul_def, map_zsmul,
    (opposite R A).map_mul_of_mem m n _ _ hb' ha', LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, Units.smul_def, smul_smul, show m * n = n * m from mul_comm m n,
    ← Units.val_mul, ← Int.negOnePow_add, show n * m + n * m = 2 * (n * m) by ring,
    Int.negOnePow_two_mul, Units.val_one, one_smul]

theorem oppOppLin_mul (A : DifferentialGradedAlgebra.{u, u} R) (a b : A.A) :
    oppOppLin A (a * b) = oppOppLin A a * oppOppLin A b := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add a a' ha ha' => simp only [add_mul, map_add, ha, ha']
  | @homogeneous n a =>
    induction b using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp
    | add b b' hb hb' => simp only [mul_add, map_add, hb, hb']
    | @homogeneous m b => exact oppOppLin_mul_of_mem A a.property b.property

theorem oppOppLin_one (A : DifferentialGradedAlgebra.{u, u} R) : oppOppLin A 1 = 1 := by
  simp only [oppOppLin, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  apply (opposite R (oppAlgebra A)).equiv.injective
  rw [LinearEquiv.apply_symm_apply, (opposite R (oppAlgebra A)).map_one]
  apply (opposite R A).equiv.injective
  rw [LinearEquiv.apply_symm_apply, (opposite R A).map_one]

/-- **`A → (Aᵒᵖ)ᵒᵖ`** as a homomorphism of dg algebras. -/
def oppOpp (A : DifferentialGradedAlgebra.{u, u} R) : A.Hom (oppAlgebra (oppAlgebra A)) where
  toAlgebraHom := AlgHom.ofLinearMap (oppOppLin A) (oppOppLin_one A) (oppOppLin_mul A)
  map_grading _ _ ha := oppOppLin_mem A ha
  map_d a := by
    change oppOppLin A (A.d a) = (oppAlgebra (oppAlgebra A)).d (oppOppLin A a)
    simp only [oppOppLin, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    apply (opposite R (oppAlgebra A)).equiv.injective
    rw [LinearEquiv.apply_symm_apply, (opposite R (oppAlgebra A)).map_d,
      LinearEquiv.apply_symm_apply]
    apply (opposite R A).equiv.injective
    rw [LinearEquiv.apply_symm_apply, (opposite R A).map_d, LinearEquiv.apply_symm_apply]

theorem oppOppInvLinear_mul (A : DifferentialGradedAlgebra.{u, u} R)
    (x y : (oppAlgebra (oppAlgebra A)).A) :
    oppOppInvLinear A (x * y) = oppOppInvLinear A x * oppOppInvLinear A y := by
  conv_lhs => rw [← oppOppLin_oppOppInvLinear A x, ← oppOppLin_oppOppInvLinear A y,
    ← oppOppLin_mul, oppOppInvLinear_oppOppLin]

theorem oppOppInvLinear_one (A : DifferentialGradedAlgebra.{u, u} R) :
    oppOppInvLinear A 1 = 1 := by
  rw [← oppOppLin_one A, oppOppInvLinear_oppOppLin]

/-- **`(Aᵒᵖ)ᵒᵖ → A`** as a homomorphism of dg algebras. -/
def oppOppInv (A : DifferentialGradedAlgebra.{u, u} R) : (oppAlgebra (oppAlgebra A)).Hom A where
  toAlgebraHom := AlgHom.ofLinearMap (oppOppInvLinear A) (oppOppInvLinear_one A)
    (oppOppInvLinear_mul A)
  map_grading n x hx := by
    change (opposite R A).equiv ((opposite R (oppAlgebra A)).equiv x) ∈ A.grading n
    rw [← (opposite R A).mem_grading_iff, ← (opposite R (oppAlgebra A)).mem_grading_iff]
    exact hx
  map_d x := by
    change (opposite R A).equiv ((opposite R (oppAlgebra A)).equiv _) =
      A.d ((opposite R A).equiv ((opposite R (oppAlgebra A)).equiv x))
    rw [(opposite R (oppAlgebra A)).map_d, (opposite R A).map_d]

theorem oppOppInv_apply (A : DifferentialGradedAlgebra.{u, u} R)
    (x : (oppAlgebra (oppAlgebra A)).A) :
    (oppOppInv A).toAlgebraHom x = (opposite R A).equiv ((opposite R (oppAlgebra A)).equiv x) :=
  rfl

section Swap

variable {P Q P' Q' : DifferentialGradedAlgebra.{u, u} R}

theorem anticommutesAlong_swap (f : P.Hom P') (g : Q.Hom Q') :
    AnticommutesAlong P Q (tensorProduct Q' P') ((tensorInclRight Q' P').comp f)
      ((tensorInclLeft Q' P').comp g) := by
  intro i j a b
  have h := anticommutesAlong_tensorIncl Q' P' j i
    ⟨g.toAlgebraHom b, g.map_grading j _ b.2⟩ ⟨f.toAlgebraHom a, f.map_grading i _ a.2⟩
  simp only [Hom.comp_toAlgebraHom, AlgHom.comp_apply] at h ⊢
  rw [h, smul_smul, ← mul_comm i j, Int.units_mul_self, one_smul]

/-- **The graded swap** `P ⊗ Q → Q' ⊗ P'`, `a ⊗ b ↦ (-1)^{|a||b|} g(b) ⊗ f(a)`. -/
def tensorSwap (f : P.Hom P') (g : Q.Hom Q') : (tensorProduct P Q).Hom (tensorProduct Q' P') :=
  tensorLift (anticommutesAlong_swap f g)

theorem tensorSwap_tmul (f : P.Hom P') (g : Q.Hom Q') (a : P.A) (b : Q.A) :
    (tensorSwap f g).toAlgebraHom ((a ᵍ⊗ₜ[R] b : P.grading ᵍ⊗[R] Q.grading)) =
      GradedTensorProduct.includeRight Q'.grading P'.grading (f.toAlgebraHom a) *
        GradedTensorProduct.includeLeft Q'.grading P'.grading (g.toAlgebraHom b) :=
  rfl

end Swap

end DifferentialGradedAlgebra

namespace DifferentialGraded.Bimodule

universe u

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra.{u, u} R}

open DifferentialGradedAlgebra

/-- The swap `Aᵒᵖ ⊗ B → (Bᵒᵖ)ᵒᵖ ⊗ Aᵒᵖ` used to read a `(Bᵒᵖ, Aᵒᵖ)`-bimodule as an
`(A, B)`-bimodule. -/
abbrev unopSwap (A B : DifferentialGradedAlgebra.{u, u} R) :
    (tensorAlgebra A B).Hom (tensorAlgebra (oppAlgebra B) (oppAlgebra A)) :=
  tensorSwap (Hom.idd (oppAlgebra A)) (oppOpp B)

/-- The swap `(Bᵒᵖ)ᵒᵖ ⊗ Aᵒᵖ → Aᵒᵖ ⊗ B` used to read an `(A, B)`-bimodule as a
`(Bᵒᵖ, Aᵒᵖ)`-bimodule. -/
abbrev opSwap (A B : DifferentialGradedAlgebra.{u, u} R) :
    (tensorAlgebra (oppAlgebra B) (oppAlgebra A)).Hom (tensorAlgebra A B) :=
  tensorSwap (oppOppInv B) (Hom.idd (oppAlgebra A))

/-- **The opposite bimodule.** An `(A, B)`-bimodule read as a `(Bᵒᵖ, Aᵒᵖ)`-bimodule. -/
abbrev opBim (M : Bimodule A B) : Bimodule (oppAlgebra B) (oppAlgebra A) :=
  ofTensorModule _ _ (restrictScalars (opSwap A B) (toTensorModule A B M))

/-- A `(Bᵒᵖ, Aᵒᵖ)`-bimodule read as an `(A, B)`-bimodule. -/
abbrev unopBim (V : Bimodule (oppAlgebra B) (oppAlgebra A)) : Bimodule A B :=
  ofTensorModule _ _ (restrictScalars (unopSwap A B) (toTensorModule _ _ V))

/-- The total left action of a bimodule. -/
abbrev lact {C D : DifferentialGradedAlgebra.{u, u} R} (M : Bimodule C D) (c : C.A) :
    M.rightModule.M →ₗ[R] M.rightModule.M :=
  leftActionTotal C D M.rightModule M.leftAction.val c

/-- The right action of `b ∈ B` on `unopBim V` is the left action of `b` on `V`, with the
Koszul sign. -/
theorem unopBim_rsmul (V : Bimodule (oppAlgebra B) (oppAlgebra A)) {p q : ℤ}
    (x : V.rightModule.M) (hx : x ∈ V.rightModule.grading p) (b : B.A) (hb : b ∈ B.grading q) :
    (MulOpposite.op b • (show (unopBim V).rightModule.M from x)) =
      (q * p).negOnePow • lact V ((opposite R B).equiv.symm b) x := by
  have hc : (oppOpp B).toAlgebraHom b ∈ (oppAlgebra (oppAlgebra B)).grading q :=
    (oppOpp B).map_grading q b hb
  have h := tensorAction_tmul_formula (oppAlgebra B) (oppAlgebra A) V
    (⟨(oppOpp B).toAlgebraHom b, hc⟩ : (oppAlgebra (oppAlgebra B)).grading q)
    (⟨1, SetLike.GradedOne.one_mem⟩ : (oppAlgebra A).grading 0) ⟨x, hx⟩
  have he : (opposite R (oppAlgebra B)).equiv ((oppOpp B).toAlgebraHom b) =
      (opposite R B).equiv.symm b := by
    change (opposite R (oppAlgebra B)).equiv (oppOppLin B b) = _
    simp [oppOppLin]
  simp only [he, MulOpposite.op_one, one_smul] at h
  refine Eq.trans ?_ h
  letI := (toTensorModule (oppAlgebra B) (oppAlgebra A) V).rmodule
  change MulOpposite.op ((unopSwap A B).toAlgebraHom
      (GradedTensorProduct.includeRight (oppAlgebra A).grading B.grading b)) • x = _
  congr 2
  change (unopSwap A B).toAlgebraHom (((1 : (oppAlgebra A).A) ᵍ⊗ₜ[R] b :
    (oppAlgebra A).grading ᵍ⊗[R] B.grading)) = _
  rw [tensorSwap_tmul]
  simp only [map_one, one_mul]
  rfl

/-- The left action of `a ∈ A` on `unopBim V` is the right action of `a` on `V`, with the
Koszul sign. -/
theorem unopBim_lact (V : Bimodule (oppAlgebra B) (oppAlgebra A)) {p m : ℤ}
    (x : V.rightModule.M) (hx : x ∈ V.rightModule.grading p) (a : A.A) (ha : a ∈ A.grading m) :
    lact (unopBim V) a x =
      (m * p).negOnePow • (MulOpposite.op ((opposite R A).equiv.symm a) • x) := by
  have h := ofTensorModule_leftAction_apply A B
    (restrictScalars (unopSwap A B) (toTensorModule _ _ V)) (⟨a, ha⟩ : A.grading m)
    ⟨x, hx⟩
  refine h.trans ?_
  congr 1
  have h2 := tensorAction_tmul_formula (oppAlgebra B) (oppAlgebra A) V
    (⟨1, SetLike.GradedOne.one_mem⟩ : (oppAlgebra (oppAlgebra B)).grading 0)
    (⟨(opposite R A).equiv.symm a, by
      rw [(opposite R A).mem_grading_iff]; simpa using ha⟩ : (oppAlgebra A).grading m) ⟨x, hx⟩
  simp only [zero_mul, Int.negOnePow_zero, one_smul, (opposite R (oppAlgebra B)).map_one] at h2
  rw [leftActionTotal_one] at h2
  refine Eq.trans ?_ h2
  letI := (toTensorModule (oppAlgebra B) (oppAlgebra A) V).rmodule
  change MulOpposite.op ((unopSwap A B).toAlgebraHom
      (GradedTensorProduct.includeLeft (oppAlgebra A).grading B.grading _)) • x = _
  congr 2
  change (unopSwap A B).toAlgebraHom ((((opposite R A).equiv.symm a) ᵍ⊗ₜ[R] (1 : B.A) :
    (oppAlgebra A).grading ᵍ⊗[R] B.grading)) = _
  rw [tensorSwap_tmul]
  simp only [map_one, mul_one]
  rfl

/-- The right action of `a' ∈ Aᵒᵖ` on `opBim M` is the left action of `a'` on `M`, with the
Koszul sign. -/
theorem opBim_rsmul (M : Bimodule A B) {p m : ℤ}
    (x : M.rightModule.M) (hx : x ∈ M.rightModule.grading p) (a : (oppAlgebra A).A)
    (ha : a ∈ (oppAlgebra A).grading m) :
    (MulOpposite.op a • (show (opBim M).rightModule.M from x)) =
      (m * p).negOnePow • lact M ((opposite R A).equiv a) x := by
  have h := tensorAction_tmul_formula A B M
    (⟨a, ha⟩ : (oppAlgebra A).grading m) (⟨1, SetLike.GradedOne.one_mem⟩ : B.grading 0) ⟨x, hx⟩
  simp only [MulOpposite.op_one, one_smul] at h
  refine Eq.trans ?_ h
  letI := (toTensorModule A B M).rmodule
  change MulOpposite.op ((opSwap A B).toAlgebraHom
      (GradedTensorProduct.includeRight (oppAlgebra (oppAlgebra B)).grading
        (oppAlgebra A).grading a)) • x = _
  congr 2
  change (opSwap A B).toAlgebraHom (((1 : (oppAlgebra (oppAlgebra B)).A) ᵍ⊗ₜ[R] a :
    (oppAlgebra (oppAlgebra B)).grading ᵍ⊗[R] (oppAlgebra A).grading)) = _
  rw [tensorSwap_tmul]
  simp only [map_one, one_mul]
  rfl

/-- The left action of `b' ∈ Bᵒᵖ` on `opBim M` is the right action of `b'` on `M`, with the
Koszul sign. -/
theorem opBim_lact (M : Bimodule A B) {p m : ℤ}
    (x : M.rightModule.M) (hx : x ∈ M.rightModule.grading p) (b : (oppAlgebra B).A)
    (hb : b ∈ (oppAlgebra B).grading m) :
    lact (opBim M) b x =
      (m * p).negOnePow • (MulOpposite.op ((opposite R B).equiv b) • x) := by
  have h := ofTensorModule_leftAction_apply (oppAlgebra B) (oppAlgebra A)
    (restrictScalars (opSwap A B) (toTensorModule _ _ M)) (⟨b, hb⟩ : (oppAlgebra B).grading m)
    ⟨x, hx⟩
  refine h.trans ?_
  congr 1
  have hb' : (opposite R B).equiv b ∈ B.grading m := by
    rw [← (opposite R B).mem_grading_iff]; exact hb
  have h2 := tensorAction_tmul_formula A B M
    (⟨1, SetLike.GradedOne.one_mem⟩ : (oppAlgebra A).grading 0)
    (⟨(opposite R B).equiv b, hb'⟩ : B.grading m) ⟨x, hx⟩
  simp only [zero_mul, Int.negOnePow_zero, one_smul, (opposite R A).map_one] at h2
  rw [leftActionTotal_one] at h2
  refine Eq.trans ?_ h2
  letI := (toTensorModule A B M).rmodule
  change MulOpposite.op ((opSwap A B).toAlgebraHom
      (GradedTensorProduct.includeLeft (oppAlgebra (oppAlgebra B)).grading
        (oppAlgebra A).grading _)) • x = _
  congr 2
  change (opSwap A B).toAlgebraHom ((((opposite R (oppAlgebra B)).equiv.symm b) ᵍ⊗ₜ[R]
    (1 : (oppAlgebra A).A) : (oppAlgebra (oppAlgebra B)).grading ᵍ⊗[R] (oppAlgebra A).grading)) = _
  rw [tensorSwap_tmul]
  simp only [map_one, one_mul]
  rw [oppOppInv_apply, LinearEquiv.apply_symm_apply, mul_one]
  rfl

end DifferentialGraded.Bimodule
