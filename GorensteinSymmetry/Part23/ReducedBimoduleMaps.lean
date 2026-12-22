module

public import GorensteinSymmetry.Part23.ReducedVertexDifferential

/-! # The enveloping action on reduced cell comparisons -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open DifferentialGraded DifferentialGradedAlgebra
open scoped TensorProduct

universe u

variable (k : Type u) [Field k]
variable {A : Type u} [Ring A] [Algebra k A]


private theorem baseChangeEnvEquiv_outer (a b : ((degreeZero k A)).A) (z : (baseChangeModule (degreeZero k A) (degreeZero k A)).M) :
    baseChangeEnvEquiv k (baseChangeLeftMul (B_L := (degreeZero k A)) (B_R := (degreeZero k A)) a
      ((baseChangeModule (degreeZero k A) (degreeZero k A)).rmodule.smul (MulOpposite.op b) z)) =
      (a ⊗ₜ[k] MulOpposite.op b) * baseChangeEnvEquiv k z := by
  induction z using baseChange_induction with
  | tmul x y =>
    rw [show (baseChangeModule (degreeZero k A) (degreeZero k A)).rmodule.smul (MulOpposite.op b) (bcTmul (B_L := (degreeZero k A)) (B_R := (degreeZero k A)) x y) =
      bcTmul (B_L := (degreeZero k A)) (B_R := (degreeZero k A)) x (y * b) from
      bcTmul_smul_right (B_L := (degreeZero k A)) (B_R := (degreeZero k A)) x y b,
      baseChangeLeftMul_tmul, baseChangeEnvEquiv_tmul, baseChangeEnvEquiv_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, MulOpposite.op_mul]
  | add x y hx hy =>
    have h := (baseChangeModule (degreeZero k A) (degreeZero k A)).rmodule.smul_add (MulOpposite.op b) x y
    exact (congrArg (fun z : (baseChangeModule (degreeZero k A) (degreeZero k A)).M ↦
      baseChangeEnvEquiv k (baseChangeLeftMul (B_L := (degreeZero k A)) (B_R := (degreeZero k A)) a z)) h).trans (by
        rw [map_add, map_add, map_add, mul_add]
        exact congrArg₂ (· + ·) hx hy)

section Cells

variable {T : FreeGradedQuiverDGA k}
variable (R₁ R₂ : MatrixRep T (degreeZero k A))

private theorem cellPieceTensor_outer (a b : ((degreeZero k A)).A) (z : CellCarrier T R₁ R₂) (i : CellIdx T R₁ R₂) :
    cellPieceTensor k (A := A) (T := T) R₁ R₂ i (cellOuterAct k (R₁ := R₁) (R₂ := R₂) a b z i) =
      baseChangeLeftMul (B_L := (degreeZero k A)) (B_R := (degreeZero k A)) a
        ((baseChangeModule (degreeZero k A) (degreeZero k A)).rmodule.smul (MulOpposite.op b)
          (cellPieceTensor k (A := A) (T := T) R₁ R₂ i (z i))) := by
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
  · unfold cellPieceTensor cellOuterAct cellLeftSMul
    rfl
  · unfold cellPieceTensor cellOuterAct cellLeftSMul
    rfl

theorem cellOuterAct_mem (n : ℤ) (a b : ((degreeZero k A)).A)
    (x : (cellRightModule T R₁ R₂).grading n) :
    cellOuterAct k (R₁ := R₁) (R₂ := R₂) a b x.1 ∈ (cellRightModule T R₁ R₂).grading n := by
  have ha : a ∈ ((degreeZero k A)).grading 0 := by simp [degreeZero, degreeZeroGrading]
  have hb : b ∈ ((degreeZero k A)).grading 0 := by simp [degreeZero, degreeZeroGrading]
  let L := cellLeftModule R₁ R₂
  let R := cellRightModule T R₁ R₂
  have hx : cellRightAct k (R₁ := R₁) (R₂ := R₂) b x.1 ∈ R.grading n := by
    have h := R.smul_mem n 0 x.1 b x.2 hb
    rwa [add_zero] at h
  have h := L.smul_mem 0 n a (cellRightAct k (R₁ := R₁) (R₂ := R₂) b x.1) ha hx
  rwa [zero_add] at h

/-- Under the projective identification the outer actions are multiplication
by a pure enveloping-algebra tensor. -/
theorem cellGradingProjEquiv_outer [Finite T.V] [Finite T.G] (n : ℤ)
    (E : VertexIdempotents k A) (l : ∀ v, R₁.Idx v → Part1.Vertex)
    (r : ∀ v, R₂.Idx v → Part1.Vertex)
    (hl : ∀ v (α : R₁.Idx v), (R₁.idem α).val = E.e (l v α))
    (hr : ∀ v (β : R₂.Idx v), (R₂.idem β).val = E.e (r v β))
    (a b : ((degreeZero k A)).A) (x : (cellRightModule T R₁ R₂).grading n)
    (i : (cellSpec k (A := A) (T := T) R₁ R₂ n l r).Idx) :
    (cellGradingProjEquiv k (A := A) (T := T) R₁ R₂ n E l r hl hr
      ⟨cellOuterAct k (R₁ := R₁) (R₂ := R₂) a b x.1, cellOuterAct_mem k R₁ R₂ n a b x⟩ i).1 =
      (a ⊗ₜ[k] MulOpposite.op b : EnvAlg k A) *
        (cellGradingProjEquiv k (A := A) (T := T) R₁ R₂ n E l r hl hr x i).1 := by
  rw [cellGradingProjEquiv_apply_val, cellGradingProjEquiv_apply_val]
  exact (congrArg (baseChangeEnvEquiv k (A := A)) (cellPieceTensor_outer k R₁ R₂ a b x.1 i.1)).trans
    (baseChangeEnvEquiv_outer k a b (cellPieceTensor k R₁ R₂ i.1 (x.1 i.1)))

/-- The reduced cell differential commutes with the two ordinary algebra actions. -/
theorem cellTotalD_outer_degreeZero (n : ℤ) (a b : ((degreeZero k A)).A)
    (x : (cellRightModule T R₁ R₂).grading n) :
    cellTotalD R₁ R₂ (cellOuterAct k (R₁ := R₁) (R₂ := R₂) a b x.1) =
      cellOuterAct k (R₁ := R₁) (R₂ := R₂) a b (cellTotalD R₁ R₂ x.1) := by
  have ha : a ∈ ((degreeZero k A)).grading 0 := by simp [degreeZero, degreeZeroGrading]
  have hb : b ∈ ((degreeZero k A)).grading 0 := by simp [degreeZero, degreeZeroGrading]
  have hx : cellRightAct k (R₁ := R₁) (R₂ := R₂) b x.1 ∈ (cellRightModule T R₁ R₂).grading n := by
    have h := (cellRightModule T R₁ R₂).smul_mem n 0 x.1 b x.2 hb
    rwa [add_zero] at h
  have h₁ := (cellLeftModule R₁ R₂).leibniz 0 n a (cellRightAct k b x.1) ha hx
  change cellTotalD R₁ R₂ (cellOuterAct k a b x.1) =
    cellLeftSMul (((degreeZero k A)).d a) (cellRightAct k b x.1) +
      ((0 : ℤ).negOnePow : ℤ) • cellLeftSMul a (cellTotalD R₁ R₂ (cellRightAct k b x.1)) at h₁
  have h₂ := cellTotalD_rightLeibniz R₁ R₂ n 0 x.1 b x.2 hb
  change cellTotalD R₁ R₂ (cellRightAct k b x.1) =
    cellRightAct k b (cellTotalD R₁ R₂ x.1) + (n.negOnePow : ℤ) • cellRightAct k (((degreeZero k A)).d b) x.1 at h₂
  have hzero : cellRightAct k (((degreeZero k A)).d b) x.1 = 0 := by
    change (cellRightModule T R₁ R₂).rmodule.smul 0 x.1 = 0
    exact (cellRightModule T R₁ R₂).rmodule.zero_smul x.1
  rw [hzero, smul_zero, add_zero] at h₂
  rw [h₁, h₂]
  simp only [degreeZero, LinearMap.zero_apply, cellLeftSMul_zero_left, Int.negOnePow_zero,
    Units.val_one, one_zsmul, zero_add]

end Cells

end GorensteinSymmetry.Part23
