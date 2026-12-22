module

public import GorensteinSymmetry.Part23.GammaPathCoefficients
public import GorensteinSymmetry.Part23.RelationProjectiveMultiplicity

/-! # Matrix substitution of the reduced relation differential -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1
open DifferentialGradedAlgebra

universe u

variable (k : Type u) [Field k]

private theorem relationProjectiveRelationD_basis_coeff
    {R₁ R₂ : MatrixRep (relationDGA k) (degreeZero k (RelationH0 k))}
    (L : ReducedCellLabels k (relationVertexIdempotents k) R₁ R₂)
    (r : ARel) (α : R₁.Idx r.src) (β : R₂.Idx r.tgt) (i : (L.spec (-1)).Idx) :
    (relationProjectiveD k L (-2) (-1) (by decide)
      (ProjBimod.basisGen (L.spec (-2)) ⟨Sum.inr ⟨Sum.inr r, α, β⟩, rfl⟩) i).1 =
      -cellEnvelopeCoefficient k R₁ R₂ i.1
        (cellDeriv R₁ R₂ r.src r.tgt α β (relationOrdinaryPoly k (aRelPoly k r))) := by
  let E := relationVertexIdempotents k
  let g : RelationGenerator := Sum.inr r
  let a := E.e (L.leftLabel r.src α)
  let b := E.e (L.rightLabel r.tgt β)
  let x := cell1 (R_L := R₁) (R_R := R₂) g α β a b
  have hx : x ∈ (cellRightModule (relationDGA k) R₁ R₂).grading (-2) :=
    cell1_mem_grading_degreeZero k R₁ R₂ g α β a b
  have hgen := L.equiv_cell1_basisGen g α β
  change L.equiv (-2) ⟨x, hx⟩ = ProjBimod.basisGen (L.spec (-2)) ⟨Sum.inr ⟨Sum.inr r, α, β⟩, rfl⟩ at hgen
  rw [← hgen, relationProjectiveD_apply, cellEnvelopeCoefficient_equiv]
  change cellEnvelopeCoefficient k R₁ R₂ i.1 (cellTotalD R₁ R₂ x) = _
  have ha : a * (R₁.idem α).val = (R₁.idem α).val := by
    change E.e (L.leftLabel r.src α) * (R₁.idem α).val = _
    rw [L.leftIdem, E.e_mul_self]
  have hb : (R₂.idem β).val * b = (R₂.idem β).val := by
    change (R₂.idem β).val * E.e (L.rightLabel r.tgt β) = _
    rw [L.rightIdem, E.e_mul_self]
  have h := cellTotalD_degreeZero_neg_gen k R₁ R₂ g (by change (-1 : ℤ) ≠ 0; decide) α β a b
  rw [ha, hb] at h
  exact (congrArg (cellEnvelopeCoefficient k R₁ R₂ i.1) h).trans
    ((congrArg (cellEnvelopeCoefficient k R₁ R₂ i.1 ∘ Neg.neg)
      (relationCellDeriv_outer_idem k R₁ R₂ (aRelPoly k r) α β)).trans (map_neg _ _))

private theorem gammaReindex_basisGen (n : ℤ) (s : (relationGammaSpec k n).Idx) :
    relationGammaProjReindex k n (ProjBimod.basisGen (E := relationVertexIdempotents k) _ s) =
      ProjBimod.basisGen ((relationDiagSpec k n).gamma m₀) (relationGammaSpecEquiv k n s) := by
  unfold relationGammaProjReindex
  exact ProjBimod.equivOfIdxEquiv_basisGen _ _ _ s

/-- Operating on the ordinary relation differential by `Γ` gives the
substituted relation differential under the identification of cell indices. -/
theorem relationGammaProjectiveRelationD_eq_gamma :
    (relationOrdinarySubst k).gammaMap (relationProjectiveRelationD k) =
      (relationGammaProjReindex k (-1)).toLinearMap.comp
        ((relationProjectiveGammaRelationD k).comp (relationGammaProjReindex k (-2)).symm.toLinearMap) := by
  let F := relationOrdinarySubst k
  let e₁ := relationGammaProjReindex k (-1)
  let e₂ := relationGammaProjReindex k (-2)
  let M := ProjMat.ofLinearMap (relationProjectiveRelationD k)
  let N := ProjMat.ofLinearMap (e₁.toLinearMap.comp ((relationProjectiveGammaRelationD k).comp e₂.symm.toLinearMap))
  change (F.gammaMat M).toLinearMap = _
  rw [← ProjMat.toLinearMap_ofLinearMap (e₁.toLinearMap.comp
    ((relationProjectiveGammaRelationD k).comp e₂.symm.toLinearMap))]
  apply congrArg ProjMat.toLinearMap
  change F.gammaMat M = N
  ext s t
  obtain ⟨s', rfl⟩ := (relationGammaSpecEquiv k (-2)).surjective s
  obtain ⟨t', rfl⟩ := (relationGammaSpecEquiv k (-1)).surjective t
  obtain ⟨⟨r, α, β⟩, rfl⟩ := (relationGammaRelIdx k).surjective s'
  obtain ⟨⟨⟨v, w, g⟩, γ, δ⟩, rfl⟩ := (relationGammaArrowIdx k).surjective t'
  let s₀ : (relationGammaSpec k (-2)).Idx := relationGammaRelIdx k ⟨r, α, β⟩
  let t₀ : (relationGammaSpec k (-1)).Idx := relationGammaArrowIdx k ⟨⟨v, w, g⟩, γ, δ⟩
  let s₁ := relationGammaSpecEquiv k (-2) s₀
  let t₁ := relationGammaSpecEquiv k (-1) t₀
  change F.gammaEnv (M.entry s₁.1 t₁.1) (MatrixSubst.gammaCoord s₁) (MatrixSubst.gammaCoord t₁) =
    (e₁ (relationProjectiveGammaRelationD k (e₂.symm (ProjBimod.basisGen _ s₁))) t₁).1
  rw [← gammaReindex_basisGen k (-2) s₀, LinearEquiv.symm_apply_apply]
  have hreindex := relationGammaProjReindex_apply_val k (-1)
    (relationProjectiveGammaRelationD k (ProjBimod.basisGen (relationGammaSpec k (-2)) s₀)) t₁
  refine Eq.trans ?_ hreindex.symm
  change _ = (relationProjectiveGammaRelationD k (ProjBimod.basisGen (relationGammaSpec k (-2)) s₀)
    ((relationGammaSpecEquiv k (-1)).symm (relationGammaSpecEquiv k (-1) t₀))).1
  rw [Equiv.symm_apply_apply]
  have h₁ := relationProjectiveRelationD_basis_coeff k (relationDiagLabels k) r PUnit.unit PUnit.unit t₁.1
  have h₂ := relationProjectiveRelationD_basis_coeff k (relationGammaLabels k) r α β t₀
  change M.entry s₁.1 t₁.1 = _ at h₁
  rw [h₁, map_neg, Matrix.neg_apply]
  refine Eq.trans ?_ h₂.symm
  exact congrArg Neg.neg (relationGammaDerivativePoly_coeff k (aRelPoly k r) α β (Sum.inl ⟨v, w, g⟩) γ δ).symm

end GorensteinSymmetry.Part23
