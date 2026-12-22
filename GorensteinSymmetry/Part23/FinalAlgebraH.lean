module

public import GorensteinSymmetry.Part23.FinalAlgebraFirst
public import GorensteinSymmetry.Part23.GenExtSpec
public import GorensteinSymmetry.Part23.ReducedFoxCorner

/-! # Substitutes for the generators of `H`

In degree minus two the reduced cells of `L₁` are the relation cells and the
cells of `H`. A pair of a relation cycle and an element of `H` gives a cycle of
reduced cells, and each substituted generator of `H` is sent to a corner cycle
whose reduced derivative is the image of its generator under the second
projection of the block elimination. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1 DifferentialGradedAlgebra
open scoped TensorProduct

universe u

variable {k : Type u} [Field k]

theorem ProjBimod.ePair_smul_basisGen {A : Type u} [Ring A] [Algebra k A] {E : VertexIdempotents k A}
    (S : ProjSpec) (s : S.Idx) :
    E.ePair (S.src s) (S.tgt s) • ProjBimod.basisGen (E := E) S s = ProjBimod.basisGen S s := by
  funext t
  by_cases h : t = s
  · subst t
    apply Subtype.ext
    change E.ePair (S.src s) (S.tgt s) * (ProjBimod.basisGen (E := E) S s s).1 = _
    simp only [ProjBimod.basisGen, ↓reduceDIte, VertexIdempotents.elemProjGen, E.ePair_mul_self]
  · apply Subtype.ext
    change E.ePair (S.src s) (S.tgt s) * (ProjBimod.basisGen (E := E) S s t).1 = _
    simp only [ProjBimod.basisGen, h, ↓reduceDIte]
    exact mul_zero _

theorem ProjBimod.basisGen_self_val {A : Type u} [Ring A] [Algebra k A] {E : VertexIdempotents k A}
    (S : ProjSpec) (s : S.Idx) : (ProjBimod.basisGen (E := E) S s s).1 = E.ePair (S.src s) (S.tgt s) := by
  simp only [ProjBimod.basisGen, ↓reduceDIte, VertexIdempotents.elemProjGen]

theorem ProjBimod.basisGen_ne_val {A : Type u} [Ring A] [Algebra k A] {E : VertexIdempotents k A}
    (S : ProjSpec) {s t : S.Idx} (h : t ≠ s) : (ProjBimod.basisGen (E := E) S s t).1 = 0 := by
  simp only [ProjBimod.basisGen, h, ↓reduceDIte]
  rfl

namespace RelationBlockData

variable (D : RelationBlockData k)

/-- The new cells of `L₁` in degree minus two are the summands of `H`. -/
def newIdx₁ : (D.E₁.newSpec D.rep₁ D.rep₁ (-2) D.lab₁.leftLabel D.lab₁.rightLabel).Idx ≃ D.H.Idx where
  toFun x := x.1.1
  invFun h := ⟨⟨h, PUnit.unit, PUnit.unit⟩, show (-1 : ℤ) - 1 = -2 by norm_num⟩
  left_inv := by rintro ⟨⟨h, ⟨⟩, ⟨⟩⟩, _⟩; rfl
  right_inv _ := rfl

/-- The old cells of `L₁` are the relation cells. -/
def relIdx (n : ℤ) : ((D.E₁.restrictLabels D.rep₁ D.rep₁ D.lab₁).spec n).Idx ≃ ((relationDiagLabels k).spec n).Idx where
  toFun
    | ⟨Sum.inl ⟨v, _, _⟩, h⟩ => ⟨Sum.inl ⟨v, PUnit.unit, PUnit.unit⟩, h⟩
    | ⟨Sum.inr ⟨g, _, _⟩, h⟩ => ⟨Sum.inr ⟨g, PUnit.unit, PUnit.unit⟩, h⟩
  invFun
    | ⟨Sum.inl ⟨v, _, _⟩, h⟩ => ⟨Sum.inl ⟨v, PUnit.unit, PUnit.unit⟩, h⟩
    | ⟨Sum.inr ⟨g, _, _⟩, h⟩ => ⟨Sum.inr ⟨g, PUnit.unit, PUnit.unit⟩, h⟩
  left_inv := by rintro ⟨⟨v, ⟨⟩, ⟨⟩⟩ | ⟨g, ⟨⟩, ⟨⟩⟩, h⟩ <;> rfl
  right_inv := by rintro ⟨⟨v, ⟨⟩, ⟨⟩⟩ | ⟨g, ⟨⟩, ⟨⟩⟩, h⟩ <;> rfl

lemma relIdx_src (n : ℤ) (s : ((D.E₁.restrictLabels D.rep₁ D.rep₁ D.lab₁).spec n).Idx) :
    ((relationDiagLabels k).spec n).src (D.relIdx n s) = ((D.E₁.restrictLabels D.rep₁ D.rep₁ D.lab₁).spec n).src s := by
  rcases s with ⟨⟨v, _, _⟩ | ⟨g, _, _⟩, h⟩ <;> rfl

lemma relIdx_tgt (n : ℤ) (s : ((D.E₁.restrictLabels D.rep₁ D.rep₁ D.lab₁).spec n).Idx) :
    ((relationDiagLabels k).spec n).tgt (D.relIdx n s) = ((D.E₁.restrictLabels D.rep₁ D.rep₁ D.lab₁).spec n).tgt s := by
  rcases s with ⟨⟨v, _, _⟩ | ⟨g, _, _⟩, h⟩ <;> rfl

/-- The degree minus two term of `L₁` is the relation term times `H`. -/
def ρ₁ : ProjBimod (relationVertexIdempotents k) (D.lab₁.spec (-2)) ≃ₗ[relationEnv k]
    ProjBimod (relationVertexIdempotents k) ((relationDiagLabels k).spec (-2)) ×
      ProjBimod (relationVertexIdempotents k) D.H :=
  (D.E₁.splitProj D.rep₁ D.rep₁ D.lab₁ (-2)).trans
    (LinearEquiv.prodCongr (ProjBimod.equivOfIdxEquiv (D.relIdx (-2)) (D.relIdx_src (-2)) (D.relIdx_tgt (-2)))
      (ProjBimod.equivOfIdxEquiv D.newIdx₁ (fun _ ↦ rfl) (fun _ ↦ rfl)))

theorem ρ₁_apply_fst (y : ProjBimod (relationVertexIdempotents k) (D.lab₁.spec (-2)))
    (t : ((relationDiagLabels k).spec (-2)).Idx) :
    ((D.ρ₁ y).1 t).1 =
      (y ((D.E₁.splitIdx D.rep₁ D.rep₁ (-2) D.lab₁.leftLabel D.lab₁.rightLabel).symm
        (Sum.inl ((D.relIdx (-2)).symm t)))).1 := rfl

theorem ρ₁_apply_snd (y : ProjBimod (relationVertexIdempotents k) (D.lab₁.spec (-2))) (h : D.H.Idx) :
    ((D.ρ₁ y).2 h).1 =
      (y ((D.E₁.splitIdx D.rep₁ D.rep₁ (-2) D.lab₁.leftLabel D.lab₁.rightLabel).symm
        (Sum.inr (D.newIdx₁.symm h)))).1 := rfl

/-- Included relation cells form the first factor. -/
theorem ρ₁_ι₁ (y : (cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading (-2)) :
    D.ρ₁ (D.lab₁.equiv (-2) ⟨D.ι₁ y.1, D.ι₁_mem_grading y.2⟩) = ((relationDiagLabels k).equiv (-2) y, 0) := by
  refine Prod.ext (ProjBimod.ext_val fun t ↦ ?_) (ProjBimod.ext_val fun h ↦ ?_)
  · rw [ρ₁_apply_fst, cellEnvelopeCoefficient_equiv, cellEnvelopeCoefficient_equiv]
    rcases t with ⟨⟨v, ⟨⟩, ⟨⟩⟩ | ⟨g, ⟨⟩, ⟨⟩⟩, ht⟩
    · exact (D.E₁.coeff_cellIncl_inl D.rep₁ D.rep₁ _ v PUnit.unit PUnit.unit).trans
        (cellEnvelopeCoefficient_cellCast D.restrict_rep₁.symm D.restrict_rep₁.symm
          (Sum.inl ⟨v, PUnit.unit, PUnit.unit⟩) (Sum.inl ⟨v, PUnit.unit, PUnit.unit⟩) HEq.rfl y.1)
    · exact (D.E₁.coeff_cellIncl_inr_inl D.rep₁ D.rep₁ _ g PUnit.unit PUnit.unit).trans
        (cellEnvelopeCoefficient_cellCast D.restrict_rep₁.symm D.restrict_rep₁.symm
          (Sum.inr ⟨g, PUnit.unit, PUnit.unit⟩) (Sum.inr ⟨g, PUnit.unit, PUnit.unit⟩) HEq.rfl y.1)
  · rw [ρ₁_apply_snd, cellEnvelopeCoefficient_equiv]
    exact D.E₁.coeff_cellIncl_inr_inr D.rep₁ D.rep₁ _ h PUnit.unit PUnit.unit

/-- The pure cell of a generator of `H`. -/
abbrev hCell (h : D.H.Idx) : CellCarrier D.L₁ D.rep₁ D.rep₁ :=
  cell1 (R_L := D.rep₁) (R_R := D.rep₁) (Sum.inr h) PUnit.unit PUnit.unit
    ((relationVertexIdempotents k).e (D.H.src h)) ((relationVertexIdempotents k).e (D.H.tgt h))

lemma hCell_mem (h : D.H.Idx) : D.hCell h ∈ (cellRightModule D.L₁ D.rep₁ D.rep₁).grading (-2) :=
  cell1_mem_grading_degreeZero k D.rep₁ D.rep₁ (Sum.inr h) PUnit.unit PUnit.unit _ _

/-- A cell of a generator of `H` is a distinguished generator of the second factor. -/
theorem ρ₁_hCell (h : D.H.Idx) :
    D.ρ₁ (D.lab₁.equiv (-2) ⟨D.hCell h, D.hCell_mem h⟩) = (0, ProjBimod.basisGen D.H h) := by
  refine Prod.ext (ProjBimod.ext_val fun t ↦ ?_) (ProjBimod.ext_val fun h' ↦ ?_)
  · rw [ρ₁_apply_fst, cellEnvelopeCoefficient_equiv]
    rcases t with ⟨⟨v, ⟨⟩, ⟨⟩⟩ | ⟨g, ⟨⟩, ⟨⟩⟩, ht⟩
    · exact cellEnvelopeCoefficient_cell1_ne k D.rep₁ D.rep₁ _ _ _ _ _ (Sum.inl ⟨v, PUnit.unit, PUnit.unit⟩)
        Sum.inl_ne_inr
    · exact cellEnvelopeCoefficient_cell1_ne k D.rep₁ D.rep₁ _ _ _ _ _
        (Sum.inr ⟨Sum.inl g, PUnit.unit, PUnit.unit⟩) (by simp)
  · rw [ρ₁_apply_snd, cellEnvelopeCoefficient_equiv]
    by_cases hh : h' = h
    · subst h'
      change cellEnvelopeCoefficient k D.rep₁ D.rep₁ (Sum.inr ⟨Sum.inr h, PUnit.unit, PUnit.unit⟩) (D.hCell h) = _
      rw [cellEnvelopeCoefficient_cell1, ProjBimod.basisGen_self_val, D.rep₁_idem, D.rep₁_idem]
      change ((relationVertexIdempotents k).e (D.H.src h) * (relationVertexIdempotents k).e (D.H.src h)) ⊗ₜ[k]
        MulOpposite.op ((relationVertexIdempotents k).e (D.H.tgt h) * (relationVertexIdempotents k).e (D.H.tgt h)) = _
      rw [(relationVertexIdempotents k).e_mul_self, (relationVertexIdempotents k).e_mul_self]
      rfl
    · refine (cellEnvelopeCoefficient_cell1_ne k D.rep₁ D.rep₁ _ _ _ _ _ _ ?_).trans ?_
      · intro e
        exact hh (Sum.inr.inj (congrArg Sigma.fst (Sum.inr.inj e)))
      · exact (ProjBimod.basisGen_ne_val _ hh).symm

/-- The reduced cells of `L₁` in degree minus two attached to a relation term
and an element of `H`. -/
def cellOf₁ (P : ProjBimod (relationVertexIdempotents k) ((relationDiagLabels k).spec (-2)) ×
    ProjBimod (relationVertexIdempotents k) D.H) : CellCarrier D.L₁ D.rep₁ D.rep₁ :=
  ((D.lab₁.equiv (-2)).symm (D.ρ₁.symm P)).1

lemma cellOf₁_mem (P) : D.cellOf₁ P ∈ (cellRightModule D.L₁ D.rep₁ D.rep₁).grading (-2) :=
  ((D.lab₁.equiv (-2)).symm (D.ρ₁.symm P)).2

lemma lab₁_equiv_cellOf₁ (P) :
    D.lab₁.equiv (-2) ⟨D.cellOf₁ P, D.cellOf₁_mem P⟩ = D.ρ₁.symm P :=
  (D.lab₁.equiv (-2)).apply_symm_apply _

lemma cellTotalD_hCell (h : D.H.Idx) : cellTotalD D.rep₁ D.rep₁ (D.hCell h) = 0 := by
  rw [cellTotalD_degreeZero_neg_gen k D.rep₁ D.rep₁ (Sum.inr h) (by change (-1 : ℤ) ≠ 0; decide)]
  have h0 : D.L₁.dGen (Sum.inr h) = 0 := map_zero D.E₁.incl
  rw [h0, map_zero]
  change -cellOuterLinear k (R₁ := D.rep₁) (R₂ := D.rep₁) _ _ 0 = 0
  rw [map_zero, neg_zero]

lemma projD_ρ₁_symm_snd (b : ProjBimod (relationVertexIdempotents k) D.H) :
    projD D.lab₁ (-2) (-1) (by norm_num) (D.ρ₁.symm (0, b)) = 0 := by
  have hlin : (projD D.lab₁ (-2) (-1) (by norm_num)).comp
      (D.ρ₁.symm.toLinearMap.comp (LinearMap.inr (relationEnv k) _ _)) = 0 := by
    refine ProjBimod.linearMap_ext fun h ↦ ?_
    change projD D.lab₁ (-2) (-1) _ (D.ρ₁.symm (0, ProjBimod.basisGen D.H h)) = 0
    rw [← D.ρ₁_hCell h, LinearEquiv.symm_apply_apply, projD_apply]
    have : cellDIn k D.rep₁ D.rep₁ (-2) (-1) (by norm_num) ⟨D.hCell h, D.hCell_mem h⟩ = 0 :=
      Subtype.ext (D.cellTotalD_hCell h)
    rw [this, map_zero]
  exact LinearMap.congr_fun hlin b

lemma projD_ρ₁_symm_fst (y : (cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading (-2)) :
    projD D.lab₁ (-2) (-1) (by norm_num) (D.ρ₁.symm ((relationDiagLabels k).equiv (-2) y, 0)) =
      D.lab₁.equiv (-1) ⟨D.ι₁ (cellTotalD _ _ y.1), D.ι₁_mem_grading (by
        have := (cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).d_mem (-2) y.1 y.2
        rw [show (-2 : ℤ) + 1 = -1 by norm_num] at this
        exact this)⟩ := by
  rw [← D.ρ₁_ι₁ y, LinearEquiv.symm_apply_apply, projD_apply]
  congr 1
  exact Subtype.ext (D.ι₁_cellTotalD y.1)

/-- A relation cycle together with an element of `H` gives a cycle. -/
theorem cellTotalD_cellOf₁ (P) (hP : P.1 ∈ relationProjectiveCycles k) :
    cellTotalD D.rep₁ D.rep₁ (D.cellOf₁ P) = 0 := by
  obtain ⟨a, b⟩ := P
  obtain ⟨y, rfl⟩ := ((relationDiagLabels k).equiv (-2)).surjective a
  have hy : cellTotalD _ _ y.1 = 0 := by
    have h₁ := relationProjectiveD_apply k (relationDiagLabels k) (-2) (-1) (by decide) y
    have h₂ : relationProjectiveRelationD k ((relationDiagLabels k).equiv (-2) y) = 0 := LinearMap.mem_ker.mp hP
    change relationProjectiveD k (relationDiagLabels k) (-2) (-1) _ _ = 0 at h₂
    rw [h₁, LinearEquiv.map_eq_zero_iff] at h₂
    exact congrArg Subtype.val h₂
  have hsum : D.ρ₁.symm ((relationDiagLabels k).equiv (-2) y, b) =
      D.ρ₁.symm ((relationDiagLabels k).equiv (-2) y, 0) + D.ρ₁.symm (0, b) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hD : projD D.lab₁ (-2) (-1) (by norm_num) (D.lab₁.equiv (-2)
      ⟨D.cellOf₁ ((relationDiagLabels k).equiv (-2) y, b), D.cellOf₁_mem _⟩) = 0 := by
    rw [lab₁_equiv_cellOf₁, hsum, map_add, projD_ρ₁_symm_snd, projD_ρ₁_symm_fst, add_zero]
    rw [LinearEquiv.map_eq_zero_iff]
    exact Subtype.ext ((congrArg D.ι₁ hy).trans (map_zero _))
  rw [projD_apply, LinearEquiv.map_eq_zero_iff] at hD
  exact congrArg Subtype.val hD

/-- Elements supported at a pair of vertices give cells supported there. -/
theorem cellOf₁_corner (P) (u v : Vertex)
    (hP : (relationVertexIdempotents k).ePair u v • P = P) :
    cellOuterAct k (D.π₁.toAlgebraHom (PathAlg.e u)) (D.π₁.toAlgebraHom (PathAlg.e v)) (D.cellOf₁ P) =
      D.cellOf₁ P := by
  have hu : D.π₁.toAlgebraHom (PathAlg.e u) = (relationVertexIdempotents k).e u := D.rep₁_idem u PUnit.unit
  have hv : D.π₁.toAlgebraHom (PathAlg.e v) = (relationVertexIdempotents k).e v := D.rep₁_idem v PUnit.unit
  have h := D.lab₁.equiv_smul (-2) ((relationVertexIdempotents k).e u) ((relationVertexIdempotents k).e v)
    ⟨D.cellOf₁ P, D.cellOf₁_mem P⟩
  rw [lab₁_equiv_cellOf₁] at h
  change _ = (relationVertexIdempotents k).ePair u v • D.ρ₁.symm P at h
  rw [← map_smul, hP, ← D.lab₁_equiv_cellOf₁ P] at h
  rw [hu, hv]
  exact congrArg Subtype.val ((D.lab₁.equiv (-2)).injective h)

/-- The distinguished generator of the substituted `H` term at a pair of copies. -/
abbrev hGammaIdx (h : D.H.Idx) (α : RelationCopyIdx (D.H.src h)) (β : RelationCopyIdx (D.H.tgt h)) :
    (D.H.gamma m₀).Idx :=
  ⟨h, α.1, β.1, relationCoord _ α, relationCoord _ β⟩

/-- The target of a substituted generator of `H`: the second projection of its
distinguished generator, ordered as relation term and `H` term. -/
def hTarget (h : D.H.Idx) (α : RelationCopyIdx (D.H.src h)) (β : RelationCopyIdx (D.H.tgt h)) :
    ProjBimod (relationVertexIdempotents k) ((relationDiagLabels k).spec (-2)) ×
      ProjBimod (relationVertexIdempotents k) D.H :=
  let y := D.result.qi.projY (ProjBimod.basisGen (D.H.gamma m₀) (D.hGammaIdx h α β), 0)
  (y.2.1, y.1)

lemma hTarget_cycle (h : D.H.Idx) (α : RelationCopyIdx (D.H.src h)) (β : RelationCopyIdx (D.H.tgt h)) :
    (D.hTarget h α β).1 ∈ relationProjectiveCycles k :=
  (D.result.qi.projY (ProjBimod.basisGen (D.H.gamma m₀) (D.hGammaIdx h α β), 0)).2.2

lemma hTarget_corner (h : D.H.Idx) (α : RelationCopyIdx (D.H.src h)) (β : RelationCopyIdx (D.H.tgt h)) :
    (relationVertexIdempotents k).ePair α.1 β.1 • D.hTarget h α β = D.hTarget h α β := by
  let bg : ProjBimod D.input.idemp (D.result.H.gamma D.input.m) :=
    ProjBimod.basisGen (D.H.gamma m₀) (D.hGammaIdx h α β)
  have hb : D.input.idemp.ePair α.1 β.1 • bg = bg :=
    ProjBimod.ePair_smul_basisGen (E := D.input.idemp) (D.H.gamma m₀) (D.hGammaIdx h α β)
  have hy : D.input.idemp.ePair α.1 β.1 • D.result.qi.projY (bg, 0) = D.result.qi.projY (bg, 0) := by
    rw [← map_smul]
    exact congrArg D.result.qi.projY (Prod.ext hb (smul_zero _))
  exact Prod.ext (congrArg (fun z ↦ z.2.1) hy) (congrArg Prod.fst hy)

lemma exists_hSub (h : D.H.Idx) (α : RelationCopyIdx (D.H.src h)) (β : RelationCopyIdx (D.H.tgt h)) :
    ∃ c ∈ PathAlg.corner (k := k) (Q := D.L₁.toFreeGradedQuiver) α.1 β.1,
      c ∈ PathAlg.grading (k := k) (Q := D.L₁.toFreeGradedQuiver) (-1) ∧
      D.L₁.d c = 0 ∧ FoxReduction.foxDelta D.π₁ c = D.cellOf₁ (D.hTarget h α β) := by
  have h₁ := D.cellOf₁_mem (D.hTarget h α β)
  have h₂ := D.cellTotalD_cellOf₁ _ (D.hTarget_cycle h α β)
  have h₃ := D.cellOf₁_corner _ _ _ (D.hTarget_corner h α β)
  exact exists_corner_cycle D.isH0Quotient_π₁ D.lab₁ α.1 β.1 h₁ h₂ h₃

/-- The substitute of a generator of `H` at a pair of copies. -/
def hSub (h : D.H.Idx) (α : RelationCopyIdx (D.H.src h)) (β : RelationCopyIdx (D.H.tgt h)) :
    PathAlg k D.L₁.toFreeGradedQuiver :=
  (D.exists_hSub h α β).choose

lemma hSub_spec (h : D.H.Idx) (α : RelationCopyIdx (D.H.src h)) (β : RelationCopyIdx (D.H.tgt h)) :
    D.hSub h α β ∈ PathAlg.corner (k := k) (Q := D.L₁.toFreeGradedQuiver) α.1 β.1 ∧
      D.hSub h α β ∈ PathAlg.grading (k := k) (Q := D.L₁.toFreeGradedQuiver) (-1) ∧
      D.L₁.d (D.hSub h α β) = 0 ∧ FoxReduction.foxDelta D.π₁ (D.hSub h α β) = D.cellOf₁ (D.hTarget h α β) := by
  unfold hSub
  exact (D.exists_hSub h α β).choose_spec

/-- The substitution data of the generators of `H`. -/
def substH : D.E₁.SubstData (relationMatrixSubst k) where
  s := D.hSub
  s_corner h α β := (D.hSub_spec h α β).1
  s_deg h α β := (D.hSub_spec h α β).2.1
  s_d h α β := by
    rw [(D.hSub_spec h α β).2.2.1]
    exact ((congrArg D.E₁.incl (map_zero _)).trans (map_zero _)).symm

/-- The extended substitution on `L₁`. -/
abbrev S₁ : DGMatrixSubst D.L₁ := D.E₁.extendSubst (relationMatrixSubst k) D.substH

/-- The cell of `L₁` in degree minus two attached to a generator of `W`: minus
its differential in the block elimination. -/
def wTarget (w : D.W.Idx) :
    ProjBimod (relationVertexIdempotents k) ((relationDiagLabels k).spec (-2)) ×
      ProjBimod (relationVertexIdempotents k) D.H :=
  (-(D.result.θ (ProjBimod.basisGen D.W w)).1.1, -D.result.D₀ (ProjBimod.basisGen D.W w))

lemma wTarget_cycle (w : D.W.Idx) : (D.wTarget w).1 ∈ relationProjectiveCycles k :=
  Submodule.neg_mem _ (D.result.θ (ProjBimod.basisGen D.W w)).1.2

lemma wTarget_corner (w : D.W.Idx) :
    (relationVertexIdempotents k).ePair (D.W.src w) (D.W.tgt w) • D.wTarget w = D.wTarget w := by
  have hb := ProjBimod.ePair_smul_basisGen (E := D.input.idemp) D.W w
  refine Prod.ext ?_ ?_
  · have h := (map_smul D.result.θ _ _).symm.trans (congrArg D.result.θ hb)
    exact (smul_neg _ _).trans (congrArg (fun z : D.input.J ↦ -z.1.1) h)
  · have h := (map_smul D.result.D₀ _ _).symm.trans (congrArg D.result.D₀ hb)
    exact (smul_neg _ _).trans (congrArg Neg.neg h)

lemma exists_wDiff (w : D.W.Idx) :
    ∃ c ∈ PathAlg.corner (k := k) (Q := D.L₁.toFreeGradedQuiver) (D.W.src w) (D.W.tgt w),
      c ∈ PathAlg.grading (k := k) (Q := D.L₁.toFreeGradedQuiver) (-1) ∧
      D.L₁.d c = 0 ∧ FoxReduction.foxDelta D.π₁ c = D.cellOf₁ (D.wTarget w) :=
  exists_corner_cycle D.isH0Quotient_π₁ D.lab₁ _ _ (D.cellOf₁_mem _)
    (D.cellTotalD_cellOf₁ _ (D.wTarget_cycle w)) (D.cellOf₁_corner _ _ _ (D.wTarget_corner w))

/-- The differential of a generator of `W`. -/
def wDiff (w : D.W.Idx) : PathAlg k D.L₁.toFreeGradedQuiver := (D.exists_wDiff w).choose

lemma wDiff_spec (w : D.W.Idx) :
    D.wDiff w ∈ PathAlg.corner (k := k) (Q := D.L₁.toFreeGradedQuiver) (D.W.src w) (D.W.tgt w) ∧
      D.wDiff w ∈ PathAlg.grading (k := k) (Q := D.L₁.toFreeGradedQuiver) (-1) ∧
      D.L₁.d (D.wDiff w) = 0 ∧ FoxReduction.foxDelta D.π₁ (D.wDiff w) = D.cellOf₁ (D.wTarget w) := by
  unfold wDiff
  exact (D.exists_wDiff w).choose_spec

/-- Adjoin the summands of `W` in degree minus two. -/
def E₂ : GenExt k D.L₁ where
  X := D.W.Idx
  src := D.W.src
  tgt := D.W.tgt
  deg _ := -2
  deg_neg _ := by norm_num
  dX := D.wDiff
  dX_corner w := (D.wDiff_spec w).1
  dX_deg w := by
    have h := (D.wDiff_spec w).2.1
    norm_num
    exact h
  dX_cycle w := (D.wDiff_spec w).2.2.1

/-- The final algebra. -/
abbrev L : FreeGradedQuiverDGA k := D.E₂.toDGA

end RelationBlockData

end GorensteinSymmetry.Part23
