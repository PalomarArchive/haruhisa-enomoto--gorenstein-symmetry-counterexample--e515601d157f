module

public import GorensteinSymmetry.Part23.ReducedRelationComparison
public import GorensteinSymmetry.Part23.RelationRegularRepresentations
public import GorensteinSymmetry.Part23.RelationBlockMaps
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The degree-two cochains of the ordinary reduced diagonal -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

/-- The cells of degree minus two in the ordinary reduced diagonal are
indexed by the displayed relations. -/
def relationDiagRelIdx : ARel ≃ (relationDiagSpec k (-2)).Idx where
  toFun r := ⟨Sum.inr ⟨Sum.inr r, PUnit.unit, PUnit.unit⟩, rfl⟩
  invFun i := by
    rcases i with ⟨⟨v, α, β⟩ | ⟨g, α, β⟩, hi⟩
    · exact (by decide : (0 : ℤ) ≠ -2) hi |>.elim
    · cases g with
      | inl a => exact (by decide : (-1 : ℤ) ≠ -2) hi |>.elim
      | inr r => exact r
  left_inv r := rfl
  right_inv i := by
    rcases i with ⟨⟨v, α, β⟩ | ⟨g, α, β⟩, hi⟩
    · exact ((by decide : (0 : ℤ) ≠ -2) hi).elim
    · cases g with
      | inl a => exact ((by decide : (-1 : ℤ) ≠ -2) hi).elim
      | inr r =>
        cases α
        cases β
        rfl

/-- The degree-two cochains are the raw relation assignments for the regular
representation and the dual regular representation. -/
def relationReducedDualTwo :
    Module.Dual k ((cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading (-2)) ≃ₗ[k]
      ARelAssign k (relationRegularRep k).toCRep (relationDualRep k).toCRep :=
  let S := relationDiagSpec k (-2)
  letI : DecidableEq S.Idx := S.decEqIdx
  let P (i : S.Idx) := ((relationVertexIdempotents k).elemProj (S.src i) (S.tgt i)).restrictScalars k
  (LinearEquiv.arrowCongr (relationDiagProjEquiv k (-2)) (LinearEquiv.refl k k)).trans
    ((LinearMap.lsum k (fun i : S.Idx ↦ P i) k).symm.trans
      ((LinearEquiv.piCongrLeft' k (fun i : S.Idx ↦ Module.Dual k (P i)) (relationDiagRelIdx k).symm).trans
        (LinearEquiv.piCongrRight fun r : ARel ↦ relationCellDualEquiv k r.src r.tgt)))

/-- The substituted relation cells are indexed by a relation and one copy
at each of its endpoints. -/
abbrev RelationCellCopies := Σ r : ARel, RelationCopyIdx r.src × RelationCopyIdx r.tgt

@[expose] def relationGammaRelIdx : RelationCellCopies ≃ (relationGammaSpec k (-2)).Idx where
  toFun r := ⟨Sum.inr ⟨Sum.inr r.1, r.2.1, r.2.2⟩, rfl⟩
  invFun i := by
    rcases i with ⟨⟨v, α, β⟩ | ⟨g, α, β⟩, hi⟩
    · exact ((by decide : (0 : ℤ) ≠ -2) hi).elim
    · cases g with
      | inl a => exact ((by decide : (-1 : ℤ) ≠ -2) hi).elim
      | inr r => exact ⟨r, α, β⟩
  left_inv r := by rcases r with ⟨r, α, β⟩; rfl
  right_inv i := by
    rcases i with ⟨⟨v, α, β⟩ | ⟨g, α, β⟩, hi⟩
    · exact ((by decide : (0 : ℤ) ≠ -2) hi).elim
    · cases g with
      | inl a => exact ((by decide : (-1 : ℤ) ≠ -2) hi).elim
      | inr r => rfl

/-- The cochains of the substituted reduced diagonal in degree two,
indexed by the individual matrix blocks. -/
def relationGammaDualTwoBlocks :
    Module.Dual k ((cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading (-2)) ≃ₗ[k]
      (∀ r : RelationCellCopies, (relationRegularRep k).X r.2.1.1 →ₗ[k] (relationDualRep k).X r.2.2.1) :=
  let S := relationGammaSpec k (-2)
  letI : DecidableEq S.Idx := S.decEqIdx
  let P (i : S.Idx) := ((relationVertexIdempotents k).elemProj (S.src i) (S.tgt i)).restrictScalars k
  (LinearEquiv.arrowCongr (relationGammaProjEquiv k (-2)) (LinearEquiv.refl k k)).trans
    ((LinearMap.lsum k (fun i : S.Idx ↦ P i) k).symm.trans
      ((LinearEquiv.piCongrLeft' k (fun i : S.Idx ↦ Module.Dual k (P i)) (relationGammaRelIdx k).symm).trans
        (LinearEquiv.piCongrRight fun r : RelationCellCopies ↦ relationCellDualEquiv k r.2.1.1 r.2.2.1)))

/-- The comparison map on homogeneous reduced cell terms. -/
@[expose] def relationReducedMapInDegree (n : ℤ) :
    (cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading n →ₗ[k]
      (cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading n :=
  (((relationMatrixSubst k).diagComparisonLin (relationQuotHom k) (relationQuotHom k)).comp
    ((cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading n).subtype).codRestrict
      _ (fun x ↦ (relationMatrixSubst k).diagComparisonLin_mem_grading
        (relationQuotHom k) (relationQuotHom k) n x.1 x.2)

/-- Transpose of the comparison map on the relation terms. -/
@[expose] def relationReducedDualMapTwo :
    Module.Dual k ((cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading (-2)) →ₗ[k]
      Module.Dual k ((cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading (-2)) :=
  Module.Dual.transpose (relationReducedMapInDegree k (-2))

/-- Evaluate a relation cochain on a pure tensor in its cell. -/
theorem relationReducedDualTwo_eval
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading (-2)))
    (r : ARel) (a : (relationRegularRep k).X r.src)
    (b : leftRegularVertexSpace (relationVertexIdempotents k) r.tgt) :
    ((relationReducedDualTwo k f r a).1 : Module.Dual k (RelationH0 k)) b.1 =
      f ⟨cell1 (R_L := relationReducedRep k) (R_R := relationReducedRep k)
          (Sum.inr r) PUnit.unit PUnit.unit a.1 b.1,
        cell1_mem_grading_degreeZero k (relationReducedRep k) (relationReducedRep k)
          (Sum.inr r) PUnit.unit PUnit.unit a.1 b.1⟩ := by
  let S := relationDiagSpec k (-2)
  let _ : DecidableEq S.Idx := S.decEqIdx
  let P (i : S.Idx) := ((relationVertexIdempotents k).elemProj (S.src i) (S.tgt i)).restrictScalars k
  change ((relationCellDualEquiv k r.src r.tgt
    ((f.comp (relationDiagProjEquiv k (-2)).symm.toLinearMap).comp
      (LinearMap.single k (fun i : S.Idx ↦ P i) (relationDiagRelIdx k r))) a).1 :
        Module.Dual k (RelationH0 k)) b.1 = _
  rw [relationCellDualEquiv_apply]
  change f ((relationDiagProjEquiv k (-2)).symm
    (Pi.single (relationDiagRelIdx k r)
      (vertexSpaceTensor (relationVertexIdempotents k) (relationRegularVertexEquiv k r.src a) b))) = _
  have h := cellGradingProjEquiv_cell1 (relationVertexIdempotents k)
    (relationReducedRep k) (relationReducedRep k) (fun v _ ↦ v) (fun v _ ↦ v)
    (fun v _ ↦ relationReducedRep_idem k v) (fun v _ ↦ relationReducedRep_idem k v)
    (Sum.inr r) PUnit.unit PUnit.unit (relationRegularVertexEquiv k r.src a) b
  apply congrArg f
  apply (relationDiagProjEquiv k (-2)).injective
  rw [LinearEquiv.apply_symm_apply]
  unfold relationDiagRelIdx
  exact h.symm

/-- Evaluate a substituted relation cochain on one pure matrix entry. -/
theorem relationGammaDualTwoBlocks_eval
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading (-2)))
    (r : ARel) (α : RelationCopyIdx r.src) (β : RelationCopyIdx r.tgt)
    (a : (relationRegularRep k).X α.1) (b : leftRegularVertexSpace (relationVertexIdempotents k) β.1) :
    ((relationGammaDualTwoBlocks k f ⟨r, α, β⟩ a).1 : Module.Dual k (RelationH0 k)) b.1 =
      f ⟨cell1 (R_L := relationGammaRep k) (R_R := relationGammaRep k)
          (Sum.inr r) α β a.1 b.1,
        cell1_mem_grading_degreeZero k (relationGammaRep k) (relationGammaRep k)
          (Sum.inr r) α β a.1 b.1⟩ := by
  let S := relationGammaSpec k (-2)
  let _ : DecidableEq S.Idx := S.decEqIdx
  let P (i : S.Idx) := ((relationVertexIdempotents k).elemProj (S.src i) (S.tgt i)).restrictScalars k
  change ((relationCellDualEquiv k α.1 β.1
    ((f.comp (relationGammaProjEquiv k (-2)).symm.toLinearMap).comp
      (LinearMap.single k (fun i : S.Idx ↦ P i) (relationGammaRelIdx k ⟨r, α, β⟩))) a).1 :
        Module.Dual k (RelationH0 k)) b.1 = _
  rw [relationCellDualEquiv_apply]
  change f ((relationGammaProjEquiv k (-2)).symm
    (Pi.single (relationGammaRelIdx k ⟨r, α, β⟩)
      (vertexSpaceTensor (relationVertexIdempotents k) (relationRegularVertexEquiv k α.1 a) b))) = _
  have h := cellGradingProjEquiv_cell1 (relationVertexIdempotents k)
    (relationGammaRep k) (relationGammaRep k) (fun _ α ↦ α.1) (fun _ β ↦ β.1)
    (relationGammaRep_idem k) (relationGammaRep_idem k) (Sum.inr r) α β (relationRegularVertexEquiv k α.1 a) b
  apply congrArg f
  apply (relationGammaProjEquiv k (-2)).injective
  rw [LinearEquiv.apply_symm_apply]
  unfold relationGammaRelIdx
  exact h.symm

/-- A pure tensor in the degree-minus-two ordinary diagonal. -/
abbrev relationPureCell (r : ARel) (a b : RelationH0 k) :
    (cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading (-2) :=
  ⟨cell1 (R_L := relationReducedRep k) (R_R := relationReducedRep k) (Sum.inr r) PUnit.unit PUnit.unit a b,
    cell1_mem_grading_degreeZero k (relationReducedRep k) (relationReducedRep k)
      (Sum.inr r) PUnit.unit PUnit.unit a b⟩

/-- A pure tensor in a matrix entry of the degree-minus-two substituted diagonal. -/
abbrev relationGammaPureCell (r : ARel) (α : RelationCopyIdx r.src) (β : RelationCopyIdx r.tgt)
    (a b : RelationH0 k) :
    (cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading (-2) :=
  ⟨cell1 (R_L := relationGammaRep k) (R_R := relationGammaRep k) (Sum.inr r) α β a b,
    cell1_mem_grading_degreeZero k (relationGammaRep k) (relationGammaRep k) (Sum.inr r) α β a b⟩

/-- Evaluating a relation polynomial against a cochain is evaluation on the
corresponding linear combination of pure cells. -/
theorem relationReducedDualTwo_evalPoly
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading (-2)))
    {v w : Vertex} (p : RelPoly k v w) (a : (relationRegularRep k).X v)
    (b : leftRegularVertexSpace (relationVertexIdempotents k) w) :
    ((evalRelPoly k (relationReducedDualTwo k f) p a).1 : Module.Dual k (RelationH0 k)) b.1 =
      f (∑ r ∈ p.support, p r • relationPureCell k r.1 a.1 b.1) := by
  let E : (relationDualRep k).X w →ₗ[k] k :=
    (LinearMap.applyₗ (R := k) (M₂ := k) b.1).comp (relationVertexSpace k (LeftRegularDual k (RelationH0 k)) w).subtype
  change E (evalRelPoly k (relationReducedDualTwo k f) p a) = _
  rw [evalRelPoly, Finsupp.sum, LinearMap.sum_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨r, rfl, rfl⟩ _
  rw [LinearMap.smul_apply, map_smul, map_smul]
  exact congrArg ((p ⟨r, rfl, rfl⟩) • ·) (relationReducedDualTwo_eval k f r a b)

/-- The dual comparison in degree two is substitution on relation assignments,
entry by entry. -/
theorem relationReducedDualMapTwo_eval
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading (-2)))
    (r : ARel) (α : RelationCopyIdx r.src) (β : RelationCopyIdx r.tgt) :
    relationGammaDualTwoBlocks k (relationReducedDualMapTwo k f) ⟨r, α, β⟩ =
      evalRelPoly k (relationReducedDualTwo k f)
        (substRel k r α.1 β.1 (relationCoord r.src α) (relationCoord r.tgt β)) := by
  apply LinearMap.ext
  intro a
  apply (relationDualVertexEquiv k β.1).injective
  apply LinearMap.ext
  intro b
  rw [relationDualVertexEquiv_apply, relationDualVertexEquiv_apply]
  rw [relationGammaDualTwoBlocks_eval, relationReducedDualTwo_evalPoly]
  change f (relationReducedMapInDegree k (-2) (relationGammaPureCell k r α β a.1 b.1)) = _
  apply congrArg f
  apply Subtype.ext
  let M := cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)
  let p := substRel k r α.1 β.1 (relationCoord r.src α) (relationCoord r.tgt β)
  change (relationMatrixSubst k).diagComparisonLin (relationQuotHom k) (relationQuotHom k)
    (cell1 (R_L := relationGammaRep k) (R_R := relationGammaRep k) (Sum.inr r) α β a.1 b.1) =
      (M.grading (-2)).subtype (∑ s ∈ p.support, p s • relationPureCell k s.1 a.1 b.1)
  simp only [map_sum, map_smul]
  have ha : a.1 * relationVertex k α.1 = a.1 :=
    (mem_relationVertexSpace k (RelationH0 k) α.1 a.1).mp a.2
  exact relationReducedComparison_pure k r α β a.1 b.1 ha
    ((mem_leftRegularVertexSpace (relationVertexIdempotents k) β.1 b.1).mp b.2)

/-- A relation assignment between substituted representations, written in
matrix blocks. -/
@[expose] def relationAssignmentBlockEquiv (X Y : CRep k m₀) :
    ARelAssign k (F'_obj k X).toCRep (F'_obj k Y).toCRep ≃ₗ[k]
      (∀ r : RelationCellCopies, X.X r.2.1.1 →ₗ[k] Y.X r.2.2.1) where
  toFun f r := relationBlockEquiv X Y r.1.src r.1.tgt (f r.1) r.2.1 r.2.2
  invFun f r := (relationBlockEquiv X Y r.src r.tgt).symm (fun α β ↦ f ⟨r, α, β⟩)
  left_inv f := by
    funext r
    exact (relationBlockEquiv X Y r.src r.tgt).symm_apply_apply (f r)
  right_inv f := by
    funext r
    rcases r with ⟨r, α, β⟩
    exact congrFun (congrFun
      ((relationBlockEquiv X Y r.src r.tgt).apply_symm_apply (fun a b ↦ f ⟨r, a, b⟩)) α) β
  map_add' f g := by
    funext r
    exact congrFun (congrFun (map_add (relationBlockEquiv X Y r.1.src r.1.tgt) (f r.1) (g r.1))
      r.2.1) r.2.2
  map_smul' c f := by
    funext r
    exact congrFun (congrFun (map_smul (relationBlockEquiv X Y r.1.src r.1.tgt) c (f r.1))
      r.2.1) r.2.2

/-- Identify the dual of the substituted relation term with assignments
between the substituted regular representations. -/
@[expose] def relationGammaDualTwo :
    Module.Dual k ((cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading (-2)) ≃ₗ[k]
      ARelAssign k (F'_obj k (relationRegularRep k).toCRep).toCRep
        (F'_obj k (relationDualRep k).toCRep).toCRep :=
  (relationGammaDualTwoBlocks k).trans
    (relationAssignmentBlockEquiv k (relationRegularRep k).toCRep (relationDualRep k).toCRep).symm

/-- The dual of the comparison on relation terms is the ordinary pullback
of raw assignments. -/
theorem relationGammaDualTwo_map
    (f : Module.Dual k
      ((cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading (-2))) :
    relationGammaDualTwo k (relationReducedDualMapTwo k f) =
      substRelPullback k (relationRegularRep k).toCRep (relationDualRep k).toCRep (relationReducedDualTwo k f) := by
  let B := relationAssignmentBlockEquiv k (relationRegularRep k).toCRep (relationDualRep k).toCRep
  apply B.injective
  change B (B.symm (relationGammaDualTwoBlocks k (relationReducedDualMapTwo k f))) = _
  rw [LinearEquiv.apply_symm_apply]
  funext r
  rcases r with ⟨r, α, β⟩
  exact (relationReducedDualMapTwo_eval k f r α β).trans
    (relationBlockEquiv_substRelPullback (relationRegularRep k).toCRep (relationDualRep k).toCRep
      (relationReducedDualTwo k f) r α β).symm

/-- The comparison is surjective on the relation term itself. -/
theorem relationReducedMapInDegree_negTwo_surjective :
    Function.Surjective (relationReducedMapInDegree k (-2)) := by
  apply LinearMap.dualMap_injective_iff.mp
  change Function.Injective (relationReducedDualMapTwo k)
  intro f g h
  apply (relationReducedDualTwo k).injective
  apply substRelPullback_injective k (relationRegularRep k).toCRep (relationDualRep k).toCRep
  rw [← relationGammaDualTwo_map, ← relationGammaDualTwo_map, h]

end GorensteinSymmetry.Part23
