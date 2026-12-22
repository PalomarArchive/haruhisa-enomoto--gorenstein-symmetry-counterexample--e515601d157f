module

public import GorensteinSymmetry.Part23.ReducedRelationDual
public import GorensteinSymmetry.Part23.RelationPathPrescriptions

/-! # The degree-one cochains of the reduced relation diagonal -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1
open DifferentialGradedAlgebra

universe u

variable (k : Type u) [Field k]

/-- A block of maps between the two regular representations. -/
abbrev relationRegularBlock (v w : Vertex) :=
  (relationRegularRep k).X v →ₗ[k] (relationDualRep k).X w

section TermDual

variable (R₁ R₂ : MatrixRep (relationDGA k) (degreeZero k (RelationH0 k)))
variable (l : ∀ v, R₁.Idx v → Vertex) (r : ∀ v, R₂.Idx v → Vertex)
variable (hl : ∀ v (α : R₁.Idx v), (R₁.idem α).val = relationVertex k (l v α))
variable (hr : ∀ v (β : R₂.Idx v), (R₂.idem β).val = relationVertex k (r v β))

/-- The dual of a reduced term, indexed by the projective summands of its
degree and expressed as maps of regular vertex spaces. -/
def relationTermDualEquiv (n : ℤ) :
    Module.Dual k ((cellRightModule (relationDGA k) R₁ R₂).grading n) ≃ₗ[k]
      (∀ i : (cellSpec k R₁ R₂ n l r).Idx,
        (relationRegularRep k).X ((cellSpec k R₁ R₂ n l r).src i) →ₗ[k]
          (relationDualRep k).X ((cellSpec k R₁ R₂ n l r).tgt i)) :=
  let S := cellSpec k R₁ R₂ n l r
  letI : DecidableEq S.Idx := S.decEqIdx
  let E := relationVertexIdempotents k
  let P (i : S.Idx) := (E.elemProj (S.src i) (S.tgt i)).restrictScalars k
  let C := cellGradingProjEquiv k R₁ R₂ n E l r hl hr
  (LinearEquiv.arrowCongr C (LinearEquiv.refl k k)).trans
    ((LinearMap.lsum k (fun i : S.Idx ↦ P i) k).symm.trans
      (LinearEquiv.piCongrRight fun i : S.Idx ↦ relationCellDualEquiv k (S.src i) (S.tgt i)))

/-- Evaluate a dual block on its corresponding pure tensor. -/
theorem relationTermDualEquiv_eval (n : ℤ)
    (f : Module.Dual k ((cellRightModule (relationDGA k) R₁ R₂).grading n))
    (i : (cellSpec k R₁ R₂ n l r).Idx)
    (a : (relationRegularRep k).X ((cellSpec k R₁ R₂ n l r).src i))
    (b : leftRegularVertexSpace (relationVertexIdempotents k) ((cellSpec k R₁ R₂ n l r).tgt i))
    (x : (cellRightModule (relationDGA k) R₁ R₂).grading n)
    (hx : cellGradingProjEquiv k R₁ R₂ n (relationVertexIdempotents k) l r hl hr x =
      @Pi.single (cellSpec k R₁ R₂ n l r).Idx _ _ (cellSpec k R₁ R₂ n l r).decEqIdx i
        (vertexSpaceTensor (relationVertexIdempotents k) (relationRegularVertexEquiv k _ a) b)) :
    ((relationTermDualEquiv k R₁ R₂ l r hl hr n f i a).1 : Module.Dual k (RelationH0 k)) b.1 =
      f x := by
  let S := cellSpec k R₁ R₂ n l r
  let _ : DecidableEq S.Idx := S.decEqIdx
  let P (i : S.Idx) := ((relationVertexIdempotents k).elemProj (S.src i) (S.tgt i)).restrictScalars k
  let C := cellGradingProjEquiv k R₁ R₂ n (relationVertexIdempotents k) l r hl hr
  change ((relationCellDualEquiv k (S.src i) (S.tgt i)
    ((f.comp C.symm.toLinearMap).comp (LinearMap.single k (fun i : S.Idx ↦ P i) i)) a).1 : Module.Dual k (RelationH0 k)) b.1 = _
  rw [relationCellDualEquiv_apply]
  change f (C.symm (Pi.single i
    (vertexSpaceTensor (relationVertexIdempotents k) (relationRegularVertexEquiv k _ a) b))) = _
  rw [← hx, C.symm_apply_apply]

/-- Evaluate a block on the pure generator cell from which it is obtained. -/
theorem relationTermDualEquiv_eval_cell1
    (g : RelationGenerator) (α : R₁.Idx (relationGradedQuiver.src g))
    (β : R₂.Idx (relationGradedQuiver.tgt g))
    (f : Module.Dual k ((cellRightModule (relationDGA k) R₁ R₂).grading ((relationDGA k).deg g - 1)))
    (a : (relationRegularRep k).X (l (relationGradedQuiver.src g) α))
    (b : leftRegularVertexSpace (relationVertexIdempotents k) (r (relationGradedQuiver.tgt g) β)) :
    ((relationTermDualEquiv k R₁ R₂ l r hl hr ((relationDGA k).deg g - 1) f
      ⟨Sum.inr ⟨g, α, β⟩, rfl⟩ a).1 : Module.Dual k (RelationH0 k)) b.1 =
      f ⟨cell1 (R_L := R₁) (R_R := R₂) g α β a.1 b.1,
        cell1_mem_grading_degreeZero k R₁ R₂ g α β a.1 b.1⟩ :=
  relationTermDualEquiv_eval k R₁ R₂ l r hl hr _ f ⟨Sum.inr ⟨g, α, β⟩, rfl⟩ a b _
    (cellGradingProjEquiv_cell1 (relationVertexIdempotents k) R₁ R₂ l r hl hr g α β
      (relationRegularVertexEquiv k _ a) b)

end TermDual

/-- The cells of degree minus one in the ordinary reduced diagonal are
indexed by the arrows. -/
@[expose] def relationDiagArrowIdx : RelationArrowIdx ≃ (relationDiagSpec k (-1)).Idx where
  toFun a := ⟨Sum.inr ⟨Sum.inl a, PUnit.unit, PUnit.unit⟩, rfl⟩
  invFun i := by
    rcases i with ⟨⟨v, α, β⟩ | ⟨g, α, β⟩, hi⟩
    · exact ((by decide : (0 : ℤ) ≠ -1) hi).elim
    · cases g with
      | inl a => exact a
      | inr r => exact ((by decide : (-2 : ℤ) ≠ -1) hi).elim
  left_inv a := rfl
  right_inv i := by
    rcases i with ⟨⟨v, α, β⟩ | ⟨g, α, β⟩, hi⟩
    · exact ((by decide : (0 : ℤ) ≠ -1) hi).elim
    · cases g with
      | inl a =>
        cases α
        cases β
        rfl
      | inr r => exact ((by decide : (-2 : ℤ) ≠ -1) hi).elim

/-- The substituted arrow cells carry two additional copy indices. -/
abbrev RelationArrowCopies :=
  Σ a : RelationArrowIdx, RelationCopyIdx a.1 × RelationCopyIdx a.2.1

@[expose] def relationGammaArrowIdx : RelationArrowCopies ≃ (relationGammaSpec k (-1)).Idx where
  toFun a := ⟨Sum.inr ⟨Sum.inl a.1, a.2.1, a.2.2⟩, rfl⟩
  invFun i := by
    rcases i with ⟨⟨v, α, β⟩ | ⟨g, α, β⟩, hi⟩
    · exact ((by decide : (0 : ℤ) ≠ -1) hi).elim
    · cases g with
      | inl a => exact ⟨a, α, β⟩
      | inr r => exact ((by decide : (-2 : ℤ) ≠ -1) hi).elim
  left_inv a := by rcases a with ⟨a, α, β⟩; rfl
  right_inv i := by
    rcases i with ⟨⟨v, α, β⟩ | ⟨g, α, β⟩, hi⟩
    · exact ((by decide : (0 : ℤ) ≠ -1) hi).elim
    · cases g with
      | inl a => rfl
      | inr r => exact ((by decide : (-2 : ℤ) ≠ -1) hi).elim

private def arrowVariationEquiv (X Y : CRep k m₀) :
    (∀ a : RelationArrowIdx, X.X a.1 →ₗ[k] Y.X a.2.1) ≃ₗ[k] CVariation k X Y where
  toFun f := fun {v w} a ↦ f ⟨v, w, a⟩
  invFun f := fun a ↦ f a.2.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[expose] def relationRegularBlockReindex (S : ProjSpec) {ι : Type} (e : ι ≃ S.Idx) :
    (∀ i : S.Idx, relationRegularBlock k (S.src i) (S.tgt i)) ≃ₗ[k]
      (∀ a : ι, relationRegularBlock k (S.src (e a)) (S.tgt (e a))) :=
  LinearEquiv.piCongrLeft' k (fun i : S.Idx ↦ relationRegularBlock k (S.src i) (S.tgt i)) e.symm

/-- Duals of arrow cells recover variations of the arrows. -/
def relationReducedDualOne :
    Module.Dual k ((cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading (-1)) ≃ₗ[k]
      CVariation k (relationRegularRep k).toCRep (relationDualRep k).toCRep :=
  (relationTermDualEquiv k (relationReducedRep k) (relationReducedRep k) (fun v _ ↦ v) (fun v _ ↦ v)
    (fun v _ ↦ relationReducedRep_idem k v) (fun v _ ↦ relationReducedRep_idem k v) (-1)).trans
    ((relationRegularBlockReindex k (relationDiagSpec k (-1)) (relationDiagArrowIdx k)).trans
      (arrowVariationEquiv k (relationRegularRep k).toCRep (relationDualRep k).toCRep))

/-- Duals of the substituted arrow cells, indexed by matrix blocks. -/
def relationGammaDualOneBlocks :
    Module.Dual k ((cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading (-1)) ≃ₗ[k]
      (∀ a : RelationArrowCopies, (relationRegularRep k).X a.2.1.1 →ₗ[k] (relationDualRep k).X a.2.2.1) :=
  (relationTermDualEquiv k (relationGammaRep k) (relationGammaRep k) (fun _ α ↦ α.1) (fun _ β ↦ β.1)
    (relationGammaRep_idem k) (relationGammaRep_idem k) (-1)).trans
    (relationRegularBlockReindex k (relationGammaSpec k (-1)) (relationGammaArrowIdx k))

/-- Read a variation of the substituted arrow in the given matrix block. -/
@[expose] def relationVariationBlockEquiv (X Y : CRep k m₀) :
    CVariation k (F'_obj k X).toCRep (F'_obj k Y).toCRep ≃ₗ[k]
      (∀ a : RelationArrowCopies, X.X a.2.1.1 →ₗ[k] Y.X a.2.2.1) where
  toFun f a := relationBlockEquiv X Y a.1.1 a.1.2.1 (f a.1.2.2) a.2.1 a.2.2
  invFun f := fun {v w} a ↦ (relationBlockEquiv X Y v w).symm (fun α β ↦ f ⟨⟨v, w, a⟩, α, β⟩)
  left_inv f := by
    funext v w a
    exact (relationBlockEquiv X Y v w).symm_apply_apply (f a)
  right_inv f := by
    funext i
    rcases i with ⟨⟨v, w, a⟩, α, β⟩
    exact congrFun (congrFun
      ((relationBlockEquiv X Y v w).apply_symm_apply (fun i j ↦ f ⟨⟨v, w, a⟩, i, j⟩)) α) β
  map_add' f g := by
    funext i
    rcases i with ⟨⟨v, w, a⟩, α, β⟩
    exact congrFun (congrFun (map_add (relationBlockEquiv X Y v w) (f a) (g a)) α) β
  map_smul' c f := by
    funext i
    rcases i with ⟨⟨v, w, a⟩, α, β⟩
    exact congrFun (congrFun (map_smul (relationBlockEquiv X Y v w) c (f a)) α) β

/-- Duals of substituted arrow cells recover variations of the substituted
representations. -/
@[expose] def relationGammaDualOne :
    Module.Dual k ((cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading (-1)) ≃ₗ[k]
      CVariation k (F'_obj k (relationRegularRep k).toCRep).toCRep
        (F'_obj k (relationDualRep k).toCRep).toCRep :=
  (relationGammaDualOneBlocks k).trans
    (relationVariationBlockEquiv k (relationRegularRep k).toCRep (relationDualRep k).toCRep).symm

/-- Extend a functional on a homogeneous term by first projecting to that
degree of the full cell carrier. -/
def relationInDegreeFunctional
    (R₁ R₂ : MatrixRep (relationDGA k) (degreeZero k (RelationH0 k))) (n : ℤ)
    (f : Module.Dual k ((cellRightModule (relationDGA k) R₁ R₂).grading n)) :
    Module.Dual k (CellCarrier (relationDGA k) R₁ R₂) :=
  let M := cellRightModule (relationDGA k) R₁ R₂
  f.comp ((DirectSum.component k ℤ (fun n : ℤ ↦ M.grading n) n).comp
    (DirectSum.decomposeLinearEquiv M.grading).toLinearMap)

theorem relationInDegreeFunctional_apply_of_mem
    (R₁ R₂ : MatrixRep (relationDGA k) (degreeZero k (RelationH0 k))) (n : ℤ)
    (f : Module.Dual k ((cellRightModule (relationDGA k) R₁ R₂).grading n))
    (x : CellCarrier (relationDGA k) R₁ R₂)
    (hx : x ∈ (cellRightModule (relationDGA k) R₁ R₂).grading n) :
    relationInDegreeFunctional k R₁ R₂ n f x = f ⟨x, hx⟩ := by
  apply congrArg f
  apply Subtype.ext
  exact @DirectSum.decompose_of_mem_same ℤ _ _ _ _ _ _
    (cellRightModule (relationDGA k) R₁ R₂).grading
    (cellRightModule (relationDGA k) R₁ R₂).decomposition x n hx

/-- Pair a pure arrow cell with the corresponding ordinary variation. -/
theorem relationReducedDualOne_eval
    (f : Module.Dual k
      ((cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading (-1)))
    {v w : Vertex} (g : CArrow m₀ v w)
    (a : (relationRegularRep k).X v) (b : leftRegularVertexSpace (relationVertexIdempotents k) w) :
    ((relationReducedDualOne k f g a).1 : Module.Dual k (RelationH0 k)) b.1 =
      relationInDegreeFunctional k (relationReducedRep k) (relationReducedRep k) (-1) f
        (cell1 (R_L := relationReducedRep k) (R_R := relationReducedRep k)
          (Sum.inl ⟨v, w, g⟩) PUnit.unit PUnit.unit a.1 b.1) := by
  refine Eq.trans ?_ (relationInDegreeFunctional_apply_of_mem k
    (relationReducedRep k) (relationReducedRep k) (-1) f _
    (cell1_mem_grading_degreeZero k (relationReducedRep k) (relationReducedRep k)
      (Sum.inl ⟨v, w, g⟩) PUnit.unit PUnit.unit a.1 b.1)).symm
  exact relationTermDualEquiv_eval_cell1 k (relationReducedRep k) (relationReducedRep k)
    (fun v _ ↦ v) (fun v _ ↦ v) (fun v _ ↦ relationReducedRep_idem k v)
    (fun v _ ↦ relationReducedRep_idem k v) (Sum.inl ⟨v, w, g⟩) PUnit.unit PUnit.unit f a b

/-- Pair a pure substituted arrow cell with the indicated block of the
substituted variation. -/
theorem relationGammaDualOneBlocks_eval
    (f : Module.Dual k
      ((cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading (-1)))
    {v w : Vertex} (g : CArrow m₀ v w) (α : RelationCopyIdx v) (β : RelationCopyIdx w)
    (a : (relationRegularRep k).X α.1) (b : leftRegularVertexSpace (relationVertexIdempotents k) β.1) :
    ((relationGammaDualOneBlocks k f ⟨⟨v, w, g⟩, α, β⟩ a).1 : Module.Dual k (RelationH0 k)) b.1 =
      relationInDegreeFunctional k (relationGammaRep k) (relationGammaRep k) (-1) f
        (cell1 (R_L := relationGammaRep k) (R_R := relationGammaRep k) (Sum.inl ⟨v, w, g⟩) α β a.1 b.1) := by
  refine Eq.trans ?_ (relationInDegreeFunctional_apply_of_mem k
    (relationGammaRep k) (relationGammaRep k) (-1) f _
    (cell1_mem_grading_degreeZero k (relationGammaRep k) (relationGammaRep k)
      (Sum.inl ⟨v, w, g⟩) α β a.1 b.1)).symm
  exact relationTermDualEquiv_eval_cell1 k (relationGammaRep k) (relationGammaRep k)
    (fun _ α ↦ α.1) (fun _ β ↦ β.1) (relationGammaRep_idem k) (relationGammaRep_idem k)
    (Sum.inl ⟨v, w, g⟩) α β f a b

end GorensteinSymmetry.Part23
