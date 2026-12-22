module

public import GorensteinSymmetry.Part23.ReducedVertexDifferential

/-! # Vertex coboundaries in the substituted reduced diagonal -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

local notation "X₀" => relationRegularRep k
local notation "Y₀" => relationDualRep k
local notation "X₁" => F'_obj k (A'Rep.toCRep (ARep.toA'Rep X₀))
local notation "Y₁" => F'_obj k (A'Rep.toCRep (ARep.toA'Rep Y₀))

private abbrev GammaVertexFunctional (k : Type u) [Field k] :=
  Module.Dual k ((cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading 0)

private theorem gammaVertexBlock (f : GammaVertexFunctional k)
    (v : Vertex) (α β : RelationCopyIdx v) :
    relationBlockEquiv (X₀).toCRep (Y₀).toCRep v v (relationGammaDualZero k f v) α β =
      relationGammaDualZeroBlocks k f ⟨v, α, β⟩ := by
  exact congrFun ((relationVertexBlockEquiv k (X₀).toCRep (Y₀).toCRep).apply_symm_apply
    (relationGammaDualZeroBlocks k f)) ⟨v, α, β⟩

/-- The substituted endpoint differential is the negative of the
coboundary on vertex maps after dualizing. -/
theorem relationGammaDualOne_differential
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading 0)) :
    @Eq (CVariation k (F'_obj k (relationRegularRep k).toCRep).toCRep
      (F'_obj k (relationDualRep k).toCRep).toCRep)
      (relationGammaDualOne k (Module.Dual.transpose (relationGammaArrowD k) f))
      (- CVertexMap.coboundary k (relationGammaDualZero k f)) := by
  apply (relationVariationBlockEquiv k (X₀).toCRep (Y₀).toCRep).injective
  funext i
  rcases i with ⟨⟨v, w, g⟩, α, β⟩
  apply LinearMap.ext
  intro a
  apply (relationDualVertexEquiv k β.1).injective
  apply LinearMap.ext
  intro b
  let d (γ : RelationCopyIdx w) := (relationGammaRep k).matGen (Sum.inl ⟨v, w, g⟩) α γ
  let c (γ : RelationCopyIdx v) := (relationGammaRep k).matGen (Sum.inl ⟨v, w, g⟩) γ β
  let a' (γ : RelationCopyIdx w) :=
    relationBlockEquiv (X₀).toCRep (X₀).toCRep v w ((X₁).arrowMap g) α γ a
  have ha' (γ : RelationCopyIdx w) : (a' γ).1 = a.1 * d γ := by
    exact (relationGamma_blockArrowMap k (RelationH0 k) g α γ a).trans
      (congrArg (a.1 * ·) ((relationGammaRep k).evalPath_single (Sum.inl ⟨v, w, g⟩) α γ))
  let b' (γ : RelationCopyIdx v) : leftRegularVertexSpace (relationVertexIdempotents k) γ.1 :=
    ⟨c γ * b.1, (mem_leftRegularVertexSpace (relationVertexIdempotents k) γ.1 _).mpr (by
      rw [← mul_assoc]
      apply congrArg (· * b.1)
      change relationVertex k γ.1 * c γ = c γ
      rw [← relationGammaRep_idem k v γ]
      exact (relationGammaRep k).matGen_idem_left (Sum.inl ⟨v, w, g⟩) γ β)⟩
  let E : (Y₀).X β.1 →ₗ[k] k :=
    (LinearMap.applyₗ (R := k) (M₂ := k) b.1).comp
      (relationVertexSpace k (LeftRegularDual k (RelationH0 k)) β.1).subtype
  have hleft := congrFun ((relationVariationBlockEquiv k (X₀).toCRep (Y₀).toCRep).apply_symm_apply
    (relationGammaDualOneBlocks k (Module.Dual.transpose (relationGammaArrowD k) f))) ⟨⟨v, w, g⟩, α, β⟩
  rw [relationDualVertexEquiv_apply, relationDualVertexEquiv_apply]
  refine (congrArg (fun l : (X₀).X α.1 →ₗ[k] (Y₀).X β.1 ↦ E (l a)) hleft).trans ?_
  change ((relationGammaDualOneBlocks k (Module.Dual.transpose (relationGammaArrowD k) f)
    ⟨⟨v, w, g⟩, α, β⟩ a).1 : Module.Dual k (RelationH0 k)) b.1 =
    E (relationBlockEquiv (X₀).toCRep (Y₀).toCRep v w
    (- (((Y₁).arrowMap g).comp (relationGammaDualZero k f v) -
      (relationGammaDualZero k f w).comp ((X₁).arrowMap g))) α β a)
  rw [relationGammaDualOneBlocks_eval]
  rw [relationInDegreeFunctional_dualD k (relationGammaRep k) (relationGammaRep k) (-1) 0 (by decide) f _
    (cell1_mem_grading_degreeZero k (relationGammaRep k) (relationGammaRep k) (Sum.inl ⟨v, w, g⟩) α β a.1 b.1)]
  rw [cellTotalD_degreeZero_of_dGen_eq_zero k (relationGammaRep k) (relationGammaRep k) (Sum.inl ⟨v, w, g⟩) rfl α β a.1 b.1]
  simp only [neg_sub, map_sub, Pi.sub_apply, LinearMap.sub_apply, relationBlockEquiv_comp_apply,
    map_sum, gammaVertexBlock]
  apply congrArg₂ (· - ·)
  · refine Finset.sum_congr rfl fun γ _ ↦ ?_
    change relationInDegreeFunctional k (relationGammaRep k) (relationGammaRep k) 0 f (cell0 w γ β (a.1 * d γ) b.1) =
      E (relationGammaDualZeroBlocks k f ⟨w, γ, β⟩ (a' γ))
    exact (congrArg (fun z : RelationH0 k ↦ relationInDegreeFunctional k (relationGammaRep k) (relationGammaRep k) 0 f
      (cell0 w γ β z b.1)) (ha' γ).symm).trans (relationGammaDualZeroBlocks_eval k f w γ β (a' γ) b).symm
  · refine Finset.sum_congr rfl fun γ _ ↦ ?_
    change relationInDegreeFunctional k (relationGammaRep k) (relationGammaRep k) 0 f (cell0 v α γ a.1 (b' γ).1) =
      E (relationBlockEquiv (Y₀).toCRep (Y₀).toCRep v w ((Y₁).arrowMap g) γ β
        (relationGammaDualZeroBlocks k f ⟨v, α, γ⟩ a))
    rw [← relationGammaDualZeroBlocks_eval k f v α γ a (b' γ)]
    let y := relationGammaDualZeroBlocks k f ⟨v, α, γ⟩ a
    exact congrArg (fun ψ : LeftRegularDual k (RelationH0 k) ↦ ψ b.1)
      ((relationGamma_blockArrowMap k (LeftRegularDual k (RelationH0 k)) g γ β y).trans
        (congrArg (fun m : RelationH0 k ↦ MulOpposite.op m • y.1)
          ((relationGammaRep k).evalPath_single (Sum.inl ⟨v, w, g⟩) γ β))).symm

/-- The degree-zero dual comparison sends a vertex map to its copies on
the diagonal of the substituted vertex spaces. -/
theorem relationGammaDualZero_map
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading 0)) :
    relationGammaDualZero k (Module.Dual.transpose (relationReducedMapInDegree k 0) f) =
      fun v ↦ (matrixDiagMap (m := m₀) (relationReducedDualZero k f)).toFun v := by
  let B := relationVertexBlockEquiv k (X₀).toCRep (Y₀).toCRep
  apply B.injective
  funext i
  rcases i with ⟨v, α, β⟩
  change relationBlockEquiv (X₀).toCRep (Y₀).toCRep v v
    (relationGammaDualZero k (Module.Dual.transpose (relationReducedMapInDegree k 0) f) v) α β = _
  rw [gammaVertexBlock]
  apply LinearMap.ext
  intro a
  apply (relationDualVertexEquiv k β.1).injective
  apply LinearMap.ext
  intro b
  rw [relationDualVertexEquiv_apply, relationDualVertexEquiv_apply, relationGammaDualZeroBlocks_eval]
  let x := cell0 (R_L := relationGammaRep k) (R_R := relationGammaRep k) v α β a.1 b.1
  have hx := cell0_mem_grading_degreeZero k (relationGammaRep k) (relationGammaRep k) v α β a.1 b.1
  rw [relationInDegreeFunctional_apply_of_mem k (relationGammaRep k) (relationGammaRep k) 0
    (Module.Dual.transpose (relationReducedMapInDegree k 0) f) x hx]
  let S := relationMatrixSubst k
  rw [Module.Dual.transpose_apply, LinearMap.comp_apply]
  change f ⟨S.diagComparisonLin (relationQuotHom k) (relationQuotHom k) x, _⟩ = _
  have hx' := S.diagComparisonLin_mem_grading (relationQuotHom k) (relationQuotHom k) 0 x hx
  refine (relationInDegreeFunctional_apply_of_mem k (relationReducedRep k) (relationReducedRep k)
    0 f _ hx').symm.trans ?_
  dsimp only [x]
  rw [S.diagComparisonLin_cell0 (relationQuotHom k) (relationQuotHom k) v α β a.1 b.1]
  change relationInDegreeFunctional k (relationReducedRep k) (relationReducedRep k) 0 f
    (if α = β then cell0 (R_L := relationReducedRep k) (R_R := relationReducedRep k)
      α.1 PUnit.unit PUnit.unit a.1 b.1 else 0) =
    ((relationBlockEquiv (X₀).toCRep (Y₀).toCRep v v
    ((matrixDiagMap (m := m₀) (relationReducedDualZero k f)).toFun v) α β a).1 :
      Module.Dual k (RelationH0 k)) b.1
  refine Eq.trans ?_ (congrArg (fun y : (Y₀).X β.1 ↦ (y.1 : Module.Dual k (RelationH0 k)) b.1)
    (relationBlockEquiv_apply (X₀).toCRep (Y₀).toCRep v v _ α β a).symm)
  change _ = ((relationReducedDualZero k f β.1
    (MatrixSpace.single (k := k) v α.1 (relationCoord v α) a β.1 (relationCoord v β))).1 :
      Module.Dual k (RelationH0 k)) b.1
  by_cases h : α = β
  · subst β
    rw [ite_eq_left rfl, MatrixSpace.single_apply_same]
    exact (relationReducedDualZero_eval k f α.1 a b).symm
  · rw [ite_eq_right h, map_zero]
    have hsingle : MatrixSpace.single (k := k) v α.1 (relationCoord v α) a β.1 (relationCoord v β) = 0 := by
      rcases α with ⟨i, c⟩
      rcases β with ⟨j, d⟩
      by_cases hij : i = j
      · subst j
        have hcd : relationCoord v ⟨i, c⟩ ≠ relationCoord v ⟨i, d⟩ := by
          intro e
          apply h
          calc
            ⟨i, c⟩ = relationCopyOfCoord v i (relationCoord v ⟨i, c⟩) := (relationCopyOfCoord_coord v _).symm
            _ = relationCopyOfCoord v i (relationCoord v ⟨i, d⟩) := congrArg (relationCopyOfCoord v i) e
            _ = ⟨i, d⟩ := relationCopyOfCoord_coord v ⟨i, d⟩
        exact (MatrixSpace.single_apply_eq_ite v i _ _ a).trans (ite_eq_right hcd)
      · exact MatrixSpace.single_apply_ne_label v hij _ _ a
    rw [hsingle, map_zero]
    exact (LinearMap.zero_apply (σ₁₂ := RingHom.id k) (M₂ := k) b.1).symm

end GorensteinSymmetry.Part23
