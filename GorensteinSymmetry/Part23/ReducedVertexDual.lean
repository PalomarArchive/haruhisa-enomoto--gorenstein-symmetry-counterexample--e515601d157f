module

public import GorensteinSymmetry.Part23.ReducedRelationCycles

/-! # The degree-zero cochains of the reduced relation diagonal -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1
open DifferentialGradedAlgebra

universe u

variable (k : Type u) [Field k]

/-- The cells of degree zero in the ordinary reduced diagonal are indexed
by the vertices. -/
@[expose] def relationDiagVertexIdx : Vertex ≃ (relationDiagSpec k 0).Idx where
  toFun v := ⟨Sum.inl ⟨v, PUnit.unit, PUnit.unit⟩, rfl⟩
  invFun i := by
    rcases i with ⟨⟨v, α, β⟩ | ⟨g, α, β⟩, hi⟩
    · exact v
    · cases g with
      | inl a => exact ((by decide : (-1 : ℤ) ≠ 0) hi).elim
      | inr r => exact ((by decide : (-2 : ℤ) ≠ 0) hi).elim
  left_inv _ := rfl
  right_inv i := by
    rcases i with ⟨⟨v, α, β⟩ | ⟨g, α, β⟩, hi⟩
    · cases α; cases β; rfl
    · cases g with
      | inl a => exact ((by decide : (-1 : ℤ) ≠ 0) hi).elim
      | inr r => exact ((by decide : (-2 : ℤ) ≠ 0) hi).elim

/-- The substituted vertex cells carry two copies of the original vertex. -/
abbrev RelationVertexCopies := Σ v : Vertex, RelationCopyIdx v × RelationCopyIdx v

@[expose] def relationGammaVertexIdx : RelationVertexCopies ≃ (relationGammaSpec k 0).Idx where
  toFun i := ⟨Sum.inl ⟨i.1, i.2.1, i.2.2⟩, rfl⟩
  invFun i := by
    rcases i with ⟨⟨v, α, β⟩ | ⟨g, α, β⟩, hi⟩
    · exact ⟨v, α, β⟩
    · cases g with
      | inl a => exact ((by decide : (-1 : ℤ) ≠ 0) hi).elim
      | inr r => exact ((by decide : (-2 : ℤ) ≠ 0) hi).elim
  left_inv i := by rcases i with ⟨v, α, β⟩; rfl
  right_inv i := by
    rcases i with ⟨⟨v, α, β⟩ | ⟨g, α, β⟩, hi⟩
    · rfl
    · cases g with
      | inl a => exact ((by decide : (-1 : ℤ) ≠ 0) hi).elim
      | inr r => exact ((by decide : (-2 : ℤ) ≠ 0) hi).elim

/-- Duals of the ordinary vertex cells recover maps of vertex spaces. -/
@[expose] def relationReducedDualZero :
    Module.Dual k ((cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading 0) ≃ₗ[k]
      CVertexMap k (relationRegularRep k).toCRep (relationDualRep k).toCRep :=
  (relationTermDualEquiv k (relationReducedRep k) (relationReducedRep k) (fun v _ ↦ v) (fun v _ ↦ v)
    (fun v _ ↦ relationReducedRep_idem k v) (fun v _ ↦ relationReducedRep_idem k v) 0).trans
    (relationRegularBlockReindex k (relationDiagSpec k 0) (relationDiagVertexIdx k))

/-- Duals of the substituted vertex cells recover the individual blocks of
maps of substituted vertex spaces. -/
@[expose] def relationGammaDualZeroBlocks :
    Module.Dual k ((cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading 0) ≃ₗ[k]
      (∀ i : RelationVertexCopies, (relationRegularRep k).X i.2.1.1 →ₗ[k] (relationDualRep k).X i.2.2.1) :=
  (relationTermDualEquiv k (relationGammaRep k) (relationGammaRep k) (fun _ α ↦ α.1) (fun _ β ↦ β.1)
    (relationGammaRep_idem k) (relationGammaRep_idem k) 0).trans
    (relationRegularBlockReindex k (relationGammaSpec k 0) (relationGammaVertexIdx k))

/-- Vertex maps of substituted representations in their matrix blocks. -/
@[expose] def relationVertexBlockEquiv (X Y : CRep k m₀) :
    CVertexMap k (F'_obj k X).toCRep (F'_obj k Y).toCRep ≃ₗ[k]
      (∀ i : RelationVertexCopies, X.X i.2.1.1 →ₗ[k] Y.X i.2.2.1) where
  toFun f i := relationBlockEquiv X Y i.1 i.1 (f i.1) i.2.1 i.2.2
  invFun f v := (relationBlockEquiv X Y v v).symm (fun α β ↦ f ⟨v, α, β⟩)
  left_inv f := by
    funext v
    exact (relationBlockEquiv X Y v v).symm_apply_apply (f v)
  right_inv f := by
    funext i
    rcases i with ⟨v, α, β⟩
    exact congrFun (congrFun
      ((relationBlockEquiv X Y v v).apply_symm_apply (fun a b ↦ f ⟨v, a, b⟩)) α) β
  map_add' f g := by
    funext i
    exact congrFun (congrFun (map_add (relationBlockEquiv X Y i.1 i.1) (f i.1) (g i.1))
      i.2.1) i.2.2
  map_smul' c f := by
    funext i
    exact congrFun (congrFun (map_smul (relationBlockEquiv X Y i.1 i.1) c (f i.1))
      i.2.1) i.2.2

/-- Assemble the vertex blocks of a substituted functional. -/
@[expose] def relationGammaDualZero :
    Module.Dual k ((cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading 0) ≃ₗ[k]
      CVertexMap k (F'_obj k (relationRegularRep k).toCRep).toCRep
        (F'_obj k (relationDualRep k).toCRep).toCRep :=
  (relationGammaDualZeroBlocks k).trans
    (relationVertexBlockEquiv k (relationRegularRep k).toCRep (relationDualRep k).toCRep).symm

private theorem relationTermDualEquiv_eval_cell0
    (R₁ R₂ : MatrixRep (relationDGA k) (degreeZero k (RelationH0 k)))
    (l : ∀ v, R₁.Idx v → Vertex) (r : ∀ v, R₂.Idx v → Vertex)
    (hl : ∀ v (α : R₁.Idx v), (R₁.idem α).val = relationVertex k (l v α))
    (hr : ∀ v (β : R₂.Idx v), (R₂.idem β).val = relationVertex k (r v β))
    (v : Vertex) (α : R₁.Idx v) (β : R₂.Idx v)
    (f : Module.Dual k ((cellRightModule (relationDGA k) R₁ R₂).grading 0))
    (a : (relationRegularRep k).X (l v α))
    (b : leftRegularVertexSpace (relationVertexIdempotents k) (r v β)) :
    ((relationTermDualEquiv k R₁ R₂ l r hl hr 0 f ⟨Sum.inl ⟨v, α, β⟩, rfl⟩ a).1 :
      Module.Dual k (RelationH0 k)) b.1 =
      relationInDegreeFunctional k R₁ R₂ 0 f (cell0 (R_L := R₁) (R_R := R₂) v α β a.1 b.1) := by
  refine (relationTermDualEquiv_eval k R₁ R₂ l r hl hr 0 f ⟨Sum.inl ⟨v, α, β⟩, rfl⟩ a b _
    (cellGradingProjEquiv_cell0 (relationVertexIdempotents k) R₁ R₂ l r hl hr v α β
      (relationRegularVertexEquiv k _ a) b)).trans ?_
  exact (relationInDegreeFunctional_apply_of_mem k R₁ R₂ 0 f _
    (cell0_mem_grading_degreeZero k R₁ R₂ v α β a.1 b.1)).symm

/-- Evaluate the ordinary vertex map on its pure vertex cell. -/
theorem relationReducedDualZero_eval
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading 0))
    (v : Vertex) (a : (relationRegularRep k).X v) (b : leftRegularVertexSpace (relationVertexIdempotents k) v) :
    ((relationReducedDualZero k f v a).1 : Module.Dual k (RelationH0 k)) b.1 =
      relationInDegreeFunctional k (relationReducedRep k) (relationReducedRep k) 0 f
        (cell0 (R_L := relationReducedRep k) (R_R := relationReducedRep k) v PUnit.unit PUnit.unit a.1 b.1) := by
  refine Eq.trans ?_ (relationTermDualEquiv_eval_cell0 k (relationReducedRep k) (relationReducedRep k)
    (fun v _ ↦ v) (fun v _ ↦ v) (fun v _ ↦ relationReducedRep_idem k v)
    (fun v _ ↦ relationReducedRep_idem k v) v PUnit.unit PUnit.unit f a b)
  rfl

/-- Evaluate one substituted vertex block on its pure vertex cell. -/
theorem relationGammaDualZeroBlocks_eval
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading 0))
    (v : Vertex) (α β : RelationCopyIdx v)
    (a : (relationRegularRep k).X α.1) (b : leftRegularVertexSpace (relationVertexIdempotents k) β.1) :
    ((relationGammaDualZeroBlocks k f ⟨v, α, β⟩ a).1 : Module.Dual k (RelationH0 k)) b.1 =
      relationInDegreeFunctional k (relationGammaRep k) (relationGammaRep k) 0 f
        (cell0 (R_L := relationGammaRep k) (R_R := relationGammaRep k) v α β a.1 b.1) := by
  refine Eq.trans ?_ (relationTermDualEquiv_eval_cell0 k (relationGammaRep k) (relationGammaRep k)
    (fun _ α ↦ α.1) (fun _ β ↦ β.1) (relationGammaRep_idem k) (relationGammaRep_idem k) v α β f a b)
  rfl

end GorensteinSymmetry.Part23
