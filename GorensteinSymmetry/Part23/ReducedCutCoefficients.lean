module

public import GorensteinSymmetry.Part23.ReducedPathCuts
public import GorensteinSymmetry.Part23.ReducedCellBasis

/-! # Enveloping coefficients of path cuts -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open DifferentialGraded DifferentialGradedAlgebra
open scoped TensorProduct

universe u

variable (k : Type u) [Field k]
variable {T : FreeGradedQuiverDGA k} {A : Type u} [Ring A] [Algebra k A]
variable (R₁ R₂ : MatrixRep T (degreeZero k A))

/-- Read the enveloping coefficient at a reduced cell. -/
@[expose] def cellEnvelopeCoefficient (i : CellIdx T R₁ R₂) : CellCarrier T R₁ R₂ →ₗ[k] EnvAlg k A :=
  (baseChangeEnvEquiv k).toLinearMap.comp ((cellPieceTensor k R₁ R₂ i).comp (LinearMap.proj i))

/-- The projected coefficient agrees with the corresponding projective component. -/
theorem cellEnvelopeCoefficient_equiv [Finite T.V] [Finite T.G] {E : VertexIdempotents k A}
    (L : ReducedCellLabels k E R₁ R₂) (n : ℤ) (x : (cellRightModule T R₁ R₂).grading n) (i : (L.spec n).Idx) :
    (L.equiv n x i).1 = cellEnvelopeCoefficient k R₁ R₂ i.1 x.1 :=
  cellGradingProjEquiv_apply_val k R₁ R₂ n E L.leftLabel L.rightLabel L.leftIdem L.rightIdem x i

/-- The coefficient of a pure generator cell at its own index. -/
theorem cellEnvelopeCoefficient_cell1 (g : T.G) (α : R₁.Idx (T.src g)) (β : R₂.Idx (T.tgt g))
    (a b : (degreeZero k A).A) :
    cellEnvelopeCoefficient k R₁ R₂ (Sum.inr ⟨g, α, β⟩) (cell1 (R_L := R₁) (R_R := R₂) g α β a b) =
      (a * (R₁.idem α).val) ⊗ₜ[k] MulOpposite.op ((R₂.idem β).val * b) := by
  change baseChangeEnvEquiv k (cellPieceTensor k R₁ R₂ (Sum.inr ⟨g, α, β⟩)
    (cell1 (R_L := R₁) (R_R := R₂) g α β a b (Sum.inr ⟨g, α, β⟩))) = _
  rw [cell1_apply_eq]
  unfold cellPieceTensor cornerTmul
  exact baseChangeEnvEquiv_tmul k _ _

/-- The coefficient of a pure generator cell at every other index is zero. -/
theorem cellEnvelopeCoefficient_cell1_ne (g : T.G) (α : R₁.Idx (T.src g)) (β : R₂.Idx (T.tgt g))
    (a b : (degreeZero k A).A) (i : CellIdx T R₁ R₂) (hi : i ≠ Sum.inr ⟨g, α, β⟩) :
    cellEnvelopeCoefficient k R₁ R₂ i (cell1 (R_L := R₁) (R_R := R₂) g α β a b) = 0 := by
  change baseChangeEnvEquiv k (cellPieceTensor k R₁ R₂ i (cell1 (R_L := R₁) (R_R := R₂) g α β a b i)) = 0
  rw [cell1_apply_ne _ _ _ _ _ hi, map_zero, map_zero]

/-- Reading a cut at its own generator and copies gives the tensor of
its two evaluated outside paths. -/
theorem cellEnvelopeCoefficient_cut {u w : T.V} (c : CellPathCut T.toFreeGradedQuiver u w)
    (α : R₁.Idx u) (β : R₂.Idx w) (γ : R₁.Idx (T.src c.g)) (δ : R₂.Idx (T.tgt c.g)) :
    cellEnvelopeCoefficient k R₁ R₂ (Sum.inr ⟨c.g, γ, δ⟩) (evalCellPathCut k R₁ R₂ α β c) =
      R₁.evalPath c.leftPath α γ ⊗ₜ[k] MulOpposite.op (R₂.evalPath c.rightPath δ β) := by
  classical
  simp only [evalCellPathCut, map_sum]
  rw [Finset.sum_eq_single γ]
  · rw [Finset.sum_eq_single δ]
    · rw [cellEnvelopeCoefficient_cell1, R₁.evalPath_idem_right, R₂.evalPath_idem_left]
    · intro δ' _ hδ
      apply cellEnvelopeCoefficient_cell1_ne
      intro h
      exact hδ ((Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2.eq |> Prod.mk.inj |>.2).symm
    · simp
  · intro γ' _ hγ
    refine Finset.sum_eq_zero fun δ' _ ↦ ?_
    apply cellEnvelopeCoefficient_cell1_ne
    intro h
    exact hγ ((Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2.eq |> Prod.mk.inj |>.1).symm
  · simp

/-- Reading a cut at a different generator gives zero. -/
theorem cellEnvelopeCoefficient_cut_other {u w : T.V} (c : CellPathCut T.toFreeGradedQuiver u w)
    (α : R₁.Idx u) (β : R₂.Idx w) (g : T.G) (γ : R₁.Idx (T.src g)) (δ : R₂.Idx (T.tgt g))
    (h : c.g ≠ g) :
    cellEnvelopeCoefficient k R₁ R₂ (Sum.inr ⟨g, γ, δ⟩) (evalCellPathCut k R₁ R₂ α β c) = 0 := by
  simp only [evalCellPathCut, map_sum]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  apply cellEnvelopeCoefficient_cell1_ne
  intro he
  exact h (congrArg Sigma.fst (Sum.inr.inj he)).symm

/-- A cut has its leftmost and rightmost vertex idempotents as outer support. -/
theorem evalCellPathCut_outer_idem {u w : T.V} (c : CellPathCut T.toFreeGradedQuiver u w)
    (α : R₁.Idx u) (β : R₂.Idx w) :
    cellOuterAct k (R₁.idem α).val (R₂.idem β).val (evalCellPathCut k R₁ R₂ α β c) =
      evalCellPathCut k R₁ R₂ α β c := by
  change cellOuterLinear k (R₁ := R₁) (R₂ := R₂) (R₁.idem α).val (R₂.idem β).val
    (evalCellPathCut k R₁ R₂ α β c) = _
  simp only [evalCellPathCut, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  change cellOuterAct k (R₁.idem α).val (R₂.idem β).val (cell1 c.g a b
    (R₁.evalPath c.leftPath α a) (R₂.evalPath c.rightPath b β)) = _
  rw [cellOuterAct_cell1, R₁.evalPath_idem_left, R₂.evalPath_idem_right]

/-- The entire degree-zero derivative has the same outside support. -/
theorem cellDerivPath_outer_idem {u w : T.V} (p : GPath T.toFreeGradedQuiver u w) (hp : p.deg = 0)
    (α : R₁.Idx u) (β : R₂.Idx w) :
    cellOuterAct k (R₁.idem α).val (R₂.idem β).val (cellDerivPath R₁ R₂ p α β) =
      cellDerivPath R₁ R₂ p α β := by
  change cellOuterLinear k (R₁ := R₁) (R₂ := R₂) (R₁.idem α).val (R₂.idem β).val
    (cellDerivPath R₁ R₂ p α β) = _
  rw [cellDerivPath_eq_cuts k R₁ R₂ p hp α β, map_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun c _ ↦ evalCellPathCut_outer_idem k R₁ R₂ c α β))

end GorensteinSymmetry.Part23
