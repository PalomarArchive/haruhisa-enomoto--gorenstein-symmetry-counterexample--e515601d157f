module

public import GorensteinSymmetry.Part23.ReducedCutCoefficients

/-! # The action of ordinary substitution on differentiated paths -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1
open scoped TensorProduct

universe u

variable (k : Type u) [Field k]

/-- The full ordinary coordinate corresponding to a reduced matrix copy. -/
abbrev relationFullCoordOfCopy (v : Vertex) (α : RelationCopyIdx v) : FullCoord m₀ :=
  ⟨v, α.1, relationCoord v α⟩

/-- The quotient of an evaluated degree-zero graded path transforms by
ordinary matrix substitution. -/
theorem relationOrdinarySubst_evalPath {v w : Vertex} (p : GPath relationGradedQuiver v w) (hp : p.deg = 0)
    (α : RelationCopyIdx v) (β : RelationCopyIdx w) :
    (relationOrdinarySubst k).F ((relationReducedRep k).evalPath p PUnit.unit PUnit.unit)
      (relationFullCoordOfCopy v α) (relationFullCoordOfCopy w β) = (relationGammaRep k).evalPath p α β := by
  obtain ⟨q, rfl⟩ := exists_relationOrdinaryPath_of_degree_zero p hp
  rw [relationReduced_evalPath_ordinary, relationOrdinarySubst_poly,
    relationPathMat_inside, substPoly_ofPath, relationGamma_evalPath_ordinary]

private abbrev R := relationReducedRep
private abbrev G := relationGammaRep

private def gammaEnvEntry (a b : FullCoord m₀ × FullCoord m₀) :
    EnvAlg k (RelationH0 k) →ₗ[k] EnvAlg k (RelationH0 k) :=
  (Matrix.entryLinearMap k (EnvAlg k (RelationH0 k)) a b).comp (relationOrdinarySubst k).gammaEnv

/-- At the level of individual cuts, replacing the left and right
coefficients by their substituted entries gives the copied derivative. -/
private theorem relationGammaCut_coeff {v w : Vertex} (p : GPath relationGradedQuiver v w) (hp : p.deg = 0)
    (α : RelationCopyIdx v) (β : RelationCopyIdx w) (g : RelationGenerator)
    (γ : RelationCopyIdx (relationGradedQuiver.src g)) (δ : RelationCopyIdx (relationGradedQuiver.tgt g))
    (c : CellPathCut relationGradedQuiver v w) (hc : c ∈ CellPathCut.ofPath p) :
    cellEnvelopeCoefficient k (G k) (G k) (Sum.inr ⟨g, γ, δ⟩) (evalCellPathCut k (G k) (G k) α β c) =
      (relationOrdinarySubst k).gammaEnv
        (cellEnvelopeCoefficient k (R k) (R k) (Sum.inr ⟨g, PUnit.unit, PUnit.unit⟩)
          (evalCellPathCut k (R k) (R k) PUnit.unit PUnit.unit c))
        (relationFullCoordOfCopy v α, relationFullCoordOfCopy w β)
        (relationFullCoordOfCopy _ γ, relationFullCoordOfCopy _ δ) := by
  by_cases h : c.g = g
  · subst g
    obtain ⟨hL, _, hR⟩ := CellPathCut.degree_zero_of_mem k (T := relationDGA k) hp hc
    let F := relationOrdinarySubst k
    let source := (relationFullCoordOfCopy v α, relationFullCoordOfCopy w β)
    let target := (relationFullCoordOfCopy _ γ, relationFullCoordOfCopy _ δ)
    let a := (R k).evalPath c.leftPath PUnit.unit PUnit.unit
    let b := (R k).evalPath c.rightPath PUnit.unit PUnit.unit
    calc
      _ = (G k).evalPath c.leftPath α γ ⊗ₜ[k] MulOpposite.op ((G k).evalPath c.rightPath δ β) :=
        cellEnvelopeCoefficient_cut k (G k) (G k) c α β γ δ
      _ = F.gammaEnv (a ⊗ₜ[k] MulOpposite.op b) source target :=
        (congrArg₂ (fun x y : RelationH0 k ↦ x ⊗ₜ[k] MulOpposite.op y)
          (relationOrdinarySubst_evalPath k c.leftPath hL α γ).symm
          (relationOrdinarySubst_evalPath k c.rightPath hR δ β).symm).trans
          (F.gammaEnv_tmul a b source target).symm
      _ = _ := congrArg (fun x : EnvAlg k (RelationH0 k) ↦ F.gammaEnv x source target)
        (cellEnvelopeCoefficient_cut k (R k) (R k) c PUnit.unit PUnit.unit PUnit.unit PUnit.unit).symm
  · rw [cellEnvelopeCoefficient_cut_other k (G k) (G k) c α β g γ δ h,
      cellEnvelopeCoefficient_cut_other k (R k) (R k) c PUnit.unit PUnit.unit g PUnit.unit PUnit.unit h, map_zero]
    rfl

/-- The derivative coefficients of the substituted reduced diagonal are
the ordinary derivative coefficients with their two outside paths substituted. -/
theorem relationGammaDerivativePath_coeff {v w : Vertex} (p : GPath relationGradedQuiver v w) (hp : p.deg = 0)
    (α : RelationCopyIdx v) (β : RelationCopyIdx w) (g : RelationGenerator)
    (γ : RelationCopyIdx (relationGradedQuiver.src g)) (δ : RelationCopyIdx (relationGradedQuiver.tgt g)) :
    cellEnvelopeCoefficient k (relationGammaRep k) (relationGammaRep k) (Sum.inr ⟨g, γ, δ⟩)
      (cellDerivPath (relationGammaRep k) (relationGammaRep k) p α β) =
      (relationOrdinarySubst k).gammaEnv
        (cellEnvelopeCoefficient k (relationReducedRep k) (relationReducedRep k)
          (Sum.inr ⟨g, PUnit.unit, PUnit.unit⟩)
          (cellDerivPath (relationReducedRep k) (relationReducedRep k) p PUnit.unit PUnit.unit))
        (relationFullCoordOfCopy v α, relationFullCoordOfCopy w β)
        (relationFullCoordOfCopy _ γ, relationFullCoordOfCopy _ δ) := by
  rw [cellDerivPath_eq_cuts k (G k) (G k) p hp α β,
    cellDerivPath_eq_cuts k (R k) (R k) p hp PUnit.unit PUnit.unit]
  change _ = gammaEnvEntry k (relationFullCoordOfCopy v α, relationFullCoordOfCopy w β)
    (relationFullCoordOfCopy _ γ, relationFullCoordOfCopy _ δ) (_)
  simp only [map_list_sum, List.map_map]
  apply congrArg List.sum
  exact List.map_congr_left (fun c hc ↦ relationGammaCut_coeff k p hp α β g γ δ c hc)

/-- The coefficient identity for a polynomial in the ordinary arrows. -/
theorem relationGammaDerivativePoly_coeff {v w : Vertex} (p : PathPoly k m₀ v w)
    (α : RelationCopyIdx v) (β : RelationCopyIdx w) (g : RelationGenerator)
    (γ : RelationCopyIdx (relationGradedQuiver.src g)) (δ : RelationCopyIdx (relationGradedQuiver.tgt g)) :
    cellEnvelopeCoefficient k (relationGammaRep k) (relationGammaRep k) (Sum.inr ⟨g, γ, δ⟩)
      (cellDeriv (relationGammaRep k) (relationGammaRep k) v w α β (relationOrdinaryPoly k p)) =
      (relationOrdinarySubst k).gammaEnv
        (cellEnvelopeCoefficient k (relationReducedRep k) (relationReducedRep k)
          (Sum.inr ⟨g, PUnit.unit, PUnit.unit⟩)
          (cellDeriv (relationReducedRep k) (relationReducedRep k) v w PUnit.unit PUnit.unit (relationOrdinaryPoly k p)))
        (relationFullCoordOfCopy v α, relationFullCoordOfCopy w β)
        (relationFullCoordOfCopy _ γ, relationFullCoordOfCopy _ δ) := by
  change _ = gammaEnvEntry k (relationFullCoordOfCopy v α, relationFullCoordOfCopy w β)
    (relationFullCoordOfCopy _ γ, relationFullCoordOfCopy _ δ) (_)
  induction p using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p c =>
    simp only [relationOrdinaryPoly_single, map_smul]
    rw [cellDeriv_ofPath (G k) (G k) (relationOrdinaryPath p) α β,
      cellDeriv_ofPath (R k) (R k) (relationOrdinaryPath p) PUnit.unit PUnit.unit]
    exact congrArg (c • ·) (relationGammaDerivativePath_coeff k (relationOrdinaryPath p)
      (degree_relationOrdinaryPath p) α β g γ δ)

/-- An ordinary relation polynomial has its matrix-copy endpoints as the
outside support of its derivative in the reduced complex. -/
theorem relationCellDeriv_outer_idem
    (R₁ R₂ : MatrixRep (relationDGA k) (DifferentialGradedAlgebra.degreeZero k (RelationH0 k)))
    {v w : Vertex} (p : PathPoly k m₀ v w) (α : R₁.Idx v) (β : R₂.Idx w) :
    cellOuterAct k (R₁.idem α).val (R₂.idem β).val (cellDeriv R₁ R₂ v w α β (relationOrdinaryPoly k p)) =
      cellDeriv R₁ R₂ v w α β (relationOrdinaryPoly k p) := by
  change cellOuterLinear k (R₁ := R₁) (R₂ := R₂) (R₁.idem α).val (R₂.idem β).val
    (cellDeriv R₁ R₂ v w α β (relationOrdinaryPoly k p)) = _
  induction p using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p c =>
    simp only [relationOrdinaryPoly_single, map_smul]
    rw [cellDeriv_ofPath R₁ R₂ (relationOrdinaryPath p) α β]
    exact congrArg (c • ·) (cellDerivPath_outer_idem k R₁ R₂ (relationOrdinaryPath p)
      (degree_relationOrdinaryPath p) α β)

end GorensteinSymmetry.Part23
