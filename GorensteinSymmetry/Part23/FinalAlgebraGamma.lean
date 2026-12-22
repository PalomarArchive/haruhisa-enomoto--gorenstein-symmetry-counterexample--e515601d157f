module

public import GorensteinSymmetry.Part23.FinalAlgebraH

/-! # The substituted cells of `L₁` in degree minus two

In degree minus two the substituted reduced cells of `L₁` are the substituted
relation cells and the substituted cells of `H`. The comparison sends them to
the ordinary cells by the relation comparison and the second projection of the
block elimination. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1 DifferentialGradedAlgebra
open scoped TensorProduct

universe u

variable {k : Type u} [Field k]

namespace RelationBlockData

variable (D : RelationBlockData k)

/-! ### Ordinary cells: the differential -/

theorem cellTotalD_cellOf₁_eq
    (y : (cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading (-2))
    (b : ProjBimod (relationVertexIdempotents k) D.H) :
    cellTotalD D.rep₁ D.rep₁ (D.cellOf₁ ((relationDiagLabels k).equiv (-2) y, b)) =
      D.ι₁ (cellTotalD _ _ y.1) := by
  have hsum : D.ρ₁.symm ((relationDiagLabels k).equiv (-2) y, b) =
      D.ρ₁.symm ((relationDiagLabels k).equiv (-2) y, 0) + D.ρ₁.symm (0, b) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hD : projD D.lab₁ (-2) (-1) (by norm_num) (D.lab₁.equiv (-2)
      ⟨D.cellOf₁ ((relationDiagLabels k).equiv (-2) y, b), D.cellOf₁_mem _⟩) =
      D.lab₁.equiv (-1) ⟨D.ι₁ (cellTotalD _ _ y.1), D.ι₁_mem_grading (by
        have := (cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).d_mem (-2) y.1 y.2
        rw [show (-2 : ℤ) + 1 = -1 by norm_num] at this
        exact this)⟩ := by
    rw [lab₁_equiv_cellOf₁, hsum, map_add, projD_ρ₁_symm_snd, projD_ρ₁_symm_fst, add_zero]
  rw [projD_apply] at hD
  exact congrArg Subtype.val ((D.lab₁.equiv (-1)).injective hD)

/-- A pair gives a cycle exactly when its relation term is a cycle. -/
theorem cellTotalD_cellOf₁_eq_zero_iff (P) :
    cellTotalD D.rep₁ D.rep₁ (D.cellOf₁ P) = 0 ↔ P.1 ∈ relationProjectiveCycles k := by
  refine ⟨fun h ↦ ?_, D.cellTotalD_cellOf₁ P⟩
  obtain ⟨a, b⟩ := P
  obtain ⟨y, rfl⟩ := ((relationDiagLabels k).equiv (-2)).surjective a
  rw [cellTotalD_cellOf₁_eq] at h
  have hy : cellTotalD _ _ y.1 = 0 := D.ι₁_injective (h.trans (map_zero _).symm)
  change relationProjectiveD k (relationDiagLabels k) (-2) (-1) (by decide) _ = 0
  rw [relationProjectiveD_apply, LinearEquiv.map_eq_zero_iff]
  exact Subtype.ext hy

lemma cellOf₁_add (P Q) : D.cellOf₁ (P + Q) = D.cellOf₁ P + D.cellOf₁ Q := by
  unfold cellOf₁
  rw [map_add, map_add]
  rfl

lemma cellOf₁_neg (P) : D.cellOf₁ (-P) = -D.cellOf₁ P := by
  unfold cellOf₁
  rw [map_neg, map_neg]
  rfl

lemma cellOf₁_zero : D.cellOf₁ 0 = 0 := by
  unfold cellOf₁
  rw [map_zero, map_zero]
  rfl

lemma cellOf₁_injective : Function.Injective D.cellOf₁ := fun P Q h ↦ by
  unfold cellOf₁ at h
  exact D.ρ₁.symm.injective ((D.lab₁.equiv (-2)).symm.injective (Subtype.ext h))

/-- Every cell of `L₁` in degree minus two is attached to a pair. -/
lemma exists_cellOf₁ {x : CellCarrier D.L₁ D.rep₁ D.rep₁}
    (hx : x ∈ (cellRightModule D.L₁ D.rep₁ D.rep₁).grading (-2)) : ∃ P, D.cellOf₁ P = x :=
  ⟨D.ρ₁ (D.lab₁.equiv (-2) ⟨x, hx⟩), by
    unfold cellOf₁
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]⟩

/-! ### Substituted cells -/

/-- The substituted representation of `L₁`. -/
abbrev repΓ₁ : MatrixRep D.L₁ (degreeZero k (RelationH0 k)) := D.S₁.toMatrixRep.map D.π₁

lemma repΓ₁_idem (v : Vertex) (α : D.repΓ₁.Idx v) : (D.repΓ₁.idem α).val = relationVertex k α.1 := by
  change D.π₁.toAlgebraHom (PathAlg.e α.1) = _
  rw [GenExt.extHom_e]
  exact relationReducedRep_idem k α.1

/-- Labels of the substituted cells. -/
def labΓ₁ : ReducedCellLabels k (relationVertexIdempotents k) D.repΓ₁ D.repΓ₁ where
  leftLabel _ α := α.1
  rightLabel _ β := β.1
  leftIdem v α := D.repΓ₁_idem v α
  rightIdem v β := D.repΓ₁_idem v β

lemma restrict_repΓ₁ : D.E₁.restrictRep D.repΓ₁ = relationGammaRep k :=
  D.E₁.restrictRep_extendSubst_map _ _ _ _

/-- The inclusion of the substituted relation cells. -/
def ιΓ₁ : CellCarrier (relationDGA k) (relationGammaRep k) (relationGammaRep k) →ₗ[k]
    CellCarrier D.L₁ D.repΓ₁ D.repΓ₁ :=
  (D.E₁.cellIncl D.repΓ₁ D.repΓ₁).comp (cellCast D.restrict_repΓ₁.symm D.restrict_repΓ₁.symm).toLinearMap

lemma ιΓ₁_mem_grading {n : ℤ} {z : CellCarrier (relationDGA k) (relationGammaRep k) (relationGammaRep k)}
    (hz : z ∈ (cellRightModule _ _ _).grading n) : D.ιΓ₁ z ∈ (cellRightModule _ D.repΓ₁ D.repΓ₁).grading n :=
  D.E₁.cellIncl_mem_grading _ _ n _ (cellCast_mem_grading _ _ hz)

lemma ιΓ₁_cellTotalD (z : CellCarrier (relationDGA k) (relationGammaRep k) (relationGammaRep k)) :
    cellTotalD D.repΓ₁ D.repΓ₁ (D.ιΓ₁ z) = D.ιΓ₁ (cellTotalD _ _ z) := by
  change cellTotalD D.repΓ₁ D.repΓ₁ (D.E₁.cellIncl _ _ (cellCast _ _ z)) = D.E₁.cellIncl _ _ (cellCast _ _ _)
  rw [D.E₁.cellTotalD_incl, cellCast_cellTotalD]

lemma ιΓ₁_injective : Function.Injective D.ιΓ₁ := fun _ _ h ↦
  (cellCast D.restrict_repΓ₁.symm D.restrict_repΓ₁.symm).injective (D.E₁.cellIncl_injective _ _ h)

/-- The old substituted cells are the substituted relation cells. -/
def relIdxΓ (n : ℤ) : ((D.E₁.restrictLabels D.repΓ₁ D.repΓ₁ D.labΓ₁).spec n).Idx ≃
    ((relationGammaLabels k).spec n).Idx where
  toFun
    | ⟨Sum.inl ⟨v, α, β⟩, h⟩ => ⟨Sum.inl ⟨v, α, β⟩, h⟩
    | ⟨Sum.inr ⟨g, α, β⟩, h⟩ => ⟨Sum.inr ⟨g, α, β⟩, h⟩
  invFun
    | ⟨Sum.inl ⟨v, α, β⟩, h⟩ => ⟨Sum.inl ⟨v, α, β⟩, h⟩
    | ⟨Sum.inr ⟨g, α, β⟩, h⟩ => ⟨Sum.inr ⟨g, α, β⟩, h⟩
  left_inv := by rintro ⟨⟨v, α, β⟩ | ⟨g, α, β⟩, h⟩ <;> rfl
  right_inv := by rintro ⟨⟨v, α, β⟩ | ⟨g, α, β⟩, h⟩ <;> rfl

lemma relIdxΓ_src (n : ℤ) (s : ((D.E₁.restrictLabels D.repΓ₁ D.repΓ₁ D.labΓ₁).spec n).Idx) :
    ((relationGammaLabels k).spec n).src (D.relIdxΓ n s) =
      ((D.E₁.restrictLabels D.repΓ₁ D.repΓ₁ D.labΓ₁).spec n).src s := by
  rcases s with ⟨⟨v, _, _⟩ | ⟨g, _, _⟩, h⟩ <;> rfl

lemma relIdxΓ_tgt (n : ℤ) (s : ((D.E₁.restrictLabels D.repΓ₁ D.repΓ₁ D.labΓ₁).spec n).Idx) :
    ((relationGammaLabels k).spec n).tgt (D.relIdxΓ n s) =
      ((D.E₁.restrictLabels D.repΓ₁ D.repΓ₁ D.labΓ₁).spec n).tgt s := by
  rcases s with ⟨⟨v, _, _⟩ | ⟨g, _, _⟩, h⟩ <;> rfl

/-- The new substituted cells in degree minus two are the substituted summands of `H`. -/
def newIdxΓ : (D.E₁.newSpec D.repΓ₁ D.repΓ₁ (-2) D.labΓ₁.leftLabel D.labΓ₁.rightLabel).Idx ≃
    (D.H.gamma m₀).Idx where
  toFun x := D.hGammaIdx x.1.1 x.1.2.1 x.1.2.2
  invFun s := ⟨⟨s.1, relationCopyOfCoord _ s.2.1 s.2.2.2.1, relationCopyOfCoord _ s.2.2.1 s.2.2.2.2⟩,
    show (-1 : ℤ) - 1 = -2 by norm_num⟩
  left_inv := by
    rintro ⟨⟨h, α, β⟩, hh⟩
    exact Subtype.ext (congrArg₂ (fun a b ↦ (⟨h, a, b⟩ :
      Σ x : D.H.Idx, RelationCopyIdx (D.H.src x) × RelationCopyIdx (D.H.tgt x)))
      (relationCopyOfCoord_coord _ α) (relationCopyOfCoord_coord _ β))
  right_inv := by
    rintro ⟨h, a, b, c, d⟩
    exact congrArg₂ (fun c' d' ↦ (⟨h, a, b, c', d'⟩ : (D.H.gamma m₀).Idx))
      (relationCoord_copyOfCoord _ a c) (relationCoord_copyOfCoord _ b d)

/-- The degree minus two substituted term of `L₁`. -/
def ρΓ₁ : ProjBimod (relationVertexIdempotents k) (D.labΓ₁.spec (-2)) ≃ₗ[relationEnv k]
    ProjBimod (relationVertexIdempotents k) ((relationGammaLabels k).spec (-2)) ×
      ProjBimod (relationVertexIdempotents k) (D.H.gamma m₀) :=
  (D.E₁.splitProj D.repΓ₁ D.repΓ₁ D.labΓ₁ (-2)).trans
    (LinearEquiv.prodCongr (ProjBimod.equivOfIdxEquiv (D.relIdxΓ (-2)) (D.relIdxΓ_src (-2)) (D.relIdxΓ_tgt (-2)))
      (ProjBimod.equivOfIdxEquiv D.newIdxΓ (fun _ ↦ rfl) (fun _ ↦ rfl)))

theorem ρΓ₁_apply_fst (y : ProjBimod (relationVertexIdempotents k) (D.labΓ₁.spec (-2)))
    (t : ((relationGammaLabels k).spec (-2)).Idx) :
    ((D.ρΓ₁ y).1 t).1 =
      (y ((D.E₁.splitIdx D.repΓ₁ D.repΓ₁ (-2) D.labΓ₁.leftLabel D.labΓ₁.rightLabel).symm
        (Sum.inl ((D.relIdxΓ (-2)).symm t)))).1 := rfl

theorem ρΓ₁_apply_snd (y : ProjBimod (relationVertexIdempotents k) (D.labΓ₁.spec (-2)))
    (s : (D.H.gamma m₀).Idx) :
    ((D.ρΓ₁ y).2 s).1 =
      (y ((D.E₁.splitIdx D.repΓ₁ D.repΓ₁ (-2) D.labΓ₁.leftLabel D.labΓ₁.rightLabel).symm
        (Sum.inr (D.newIdxΓ.symm s)))).1 := rfl

theorem ρΓ₁_ιΓ₁ (y : (cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading (-2)) :
    D.ρΓ₁ (D.labΓ₁.equiv (-2) ⟨D.ιΓ₁ y.1, D.ιΓ₁_mem_grading y.2⟩) = ((relationGammaLabels k).equiv (-2) y, 0) := by
  refine Prod.ext (ProjBimod.ext_val fun t ↦ ?_) (ProjBimod.ext_val fun s ↦ ?_)
  · rw [ρΓ₁_apply_fst, cellEnvelopeCoefficient_equiv, cellEnvelopeCoefficient_equiv]
    rcases t with ⟨⟨v, α, β⟩ | ⟨g, α, β⟩, ht⟩
    · exact (D.E₁.coeff_cellIncl_inl D.repΓ₁ D.repΓ₁ _ v α β).trans
        (cellEnvelopeCoefficient_cellCast D.restrict_repΓ₁.symm D.restrict_repΓ₁.symm
          (Sum.inl ⟨v, α, β⟩) (Sum.inl ⟨v, α, β⟩) HEq.rfl y.1)
    · exact (D.E₁.coeff_cellIncl_inr_inl D.repΓ₁ D.repΓ₁ _ g α β).trans
        (cellEnvelopeCoefficient_cellCast D.restrict_repΓ₁.symm D.restrict_repΓ₁.symm
          (Sum.inr ⟨g, α, β⟩) (Sum.inr ⟨g, α, β⟩) HEq.rfl y.1)
  · rw [ρΓ₁_apply_snd, cellEnvelopeCoefficient_equiv]
    exact D.E₁.coeff_cellIncl_inr_inr D.repΓ₁ D.repΓ₁ _ _ _ _

/-- The pure substituted cell of a generator of `H`. -/
abbrev hCellΓ (h : D.H.Idx) (α : RelationCopyIdx (D.H.src h)) (β : RelationCopyIdx (D.H.tgt h)) :
    CellCarrier D.L₁ D.repΓ₁ D.repΓ₁ :=
  cell1 (R_L := D.repΓ₁) (R_R := D.repΓ₁) (Sum.inr h) α β
    ((relationVertexIdempotents k).e α.1) ((relationVertexIdempotents k).e β.1)

lemma hCellΓ_mem (h : D.H.Idx) (α : RelationCopyIdx (D.H.src h)) (β : RelationCopyIdx (D.H.tgt h)) :
    D.hCellΓ h α β ∈ (cellRightModule D.L₁ D.repΓ₁ D.repΓ₁).grading (-2) :=
  cell1_mem_grading_degreeZero k D.repΓ₁ D.repΓ₁ (Sum.inr h) α β _ _

theorem ρΓ₁_hCellΓ (h : D.H.Idx) (α : RelationCopyIdx (D.H.src h)) (β : RelationCopyIdx (D.H.tgt h)) :
    D.ρΓ₁ (D.labΓ₁.equiv (-2) ⟨D.hCellΓ h α β, D.hCellΓ_mem h α β⟩) =
      (0, ProjBimod.basisGen (D.H.gamma m₀) (D.hGammaIdx h α β)) := by
  refine Prod.ext (ProjBimod.ext_val fun t ↦ ?_) (ProjBimod.ext_val fun s ↦ ?_)
  · rw [ρΓ₁_apply_fst, cellEnvelopeCoefficient_equiv]
    rcases t with ⟨⟨v, α', β'⟩ | ⟨g, α', β'⟩, ht⟩
    · exact cellEnvelopeCoefficient_cell1_ne k D.repΓ₁ D.repΓ₁ _ _ _ _ _ (Sum.inl ⟨v, α', β'⟩)
        Sum.inl_ne_inr
    · refine cellEnvelopeCoefficient_cell1_ne k D.repΓ₁ D.repΓ₁ _ _ _ _ _
        (Sum.inr ⟨Sum.inl g, α', β'⟩) fun e ↦ ?_
      exact Sum.inl_ne_inr (Sigma.mk.inj_iff.mp (Sum.inr.inj e)).1
  · rw [ρΓ₁_apply_snd, cellEnvelopeCoefficient_equiv]
    obtain ⟨⟨⟨h', α', β'⟩, hh'⟩, rfl⟩ := D.newIdxΓ.surjective s
    rw [Equiv.symm_apply_apply]
    by_cases he : h' = h ∧ HEq α' α ∧ HEq β' β
    · obtain ⟨rfl, hα, hβ⟩ := he
      cases hα
      cases hβ
      refine (cellEnvelopeCoefficient_cell1 k D.repΓ₁ D.repΓ₁ (Sum.inr h' : D.L₁.G) α' β' _ _).trans ?_
      refine Eq.trans ?_ (ProjBimod.basisGen_self_val (E := relationVertexIdempotents k)
        (D.H.gamma m₀) (D.hGammaIdx h' α' β')).symm
      rw [D.repΓ₁_idem, D.repΓ₁_idem]
      change ((relationVertexIdempotents k).e α'.1 * (relationVertexIdempotents k).e α'.1) ⊗ₜ[k]
        MulOpposite.op ((relationVertexIdempotents k).e β'.1 * (relationVertexIdempotents k).e β'.1) = _
      rw [(relationVertexIdempotents k).e_mul_self, (relationVertexIdempotents k).e_mul_self]
      rfl
    · have hne : D.newIdxΓ ⟨⟨h', α', β'⟩, hh'⟩ ≠ D.hGammaIdx h α β := by
        intro e
        apply he
        have hr : D.hGammaIdx h α β = D.newIdxΓ ⟨⟨h, α, β⟩, show (-1 : ℤ) - 1 = -2 by norm_num⟩ := rfl
        have e₁ := congrArg Subtype.val (D.newIdxΓ.injective (e.trans hr))
        obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.mp e₁
        subst h₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h₂)
        exact ⟨rfl, HEq.rfl, HEq.rfl⟩
      refine (cellEnvelopeCoefficient_cell1_ne k D.repΓ₁ D.repΓ₁ _ _ _ _ _ _ ?_).trans
        (ProjBimod.basisGen_ne_val _ hne).symm
      intro e
      apply he
      obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj e)
      obtain rfl := Sum.inr.inj h₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h₂)
      exact ⟨rfl, HEq.rfl, HEq.rfl⟩

/-- The substituted cells of `L₁` in degree minus two attached to a substituted
relation term and an element of the substituted `H`. -/
def cellOfΓ₁ (P : ProjBimod (relationVertexIdempotents k) ((relationGammaLabels k).spec (-2)) ×
    ProjBimod (relationVertexIdempotents k) (D.H.gamma m₀)) : CellCarrier D.L₁ D.repΓ₁ D.repΓ₁ :=
  ((D.labΓ₁.equiv (-2)).symm (D.ρΓ₁.symm P)).1

lemma cellOfΓ₁_mem (P) : D.cellOfΓ₁ P ∈ (cellRightModule D.L₁ D.repΓ₁ D.repΓ₁).grading (-2) :=
  ((D.labΓ₁.equiv (-2)).symm (D.ρΓ₁.symm P)).2

lemma labΓ₁_equiv_cellOfΓ₁ (P) :
    D.labΓ₁.equiv (-2) ⟨D.cellOfΓ₁ P, D.cellOfΓ₁_mem P⟩ = D.ρΓ₁.symm P :=
  (D.labΓ₁.equiv (-2)).apply_symm_apply _

lemma cellOfΓ₁_add (P Q) : D.cellOfΓ₁ (P + Q) = D.cellOfΓ₁ P + D.cellOfΓ₁ Q := by
  unfold cellOfΓ₁
  rw [map_add, map_add]
  rfl

lemma cellOfΓ₁_injective : Function.Injective D.cellOfΓ₁ := fun P Q h ↦ by
  unfold cellOfΓ₁ at h
  exact D.ρΓ₁.symm.injective ((D.labΓ₁.equiv (-2)).symm.injective (Subtype.ext h))

lemma exists_cellOfΓ₁ {x : CellCarrier D.L₁ D.repΓ₁ D.repΓ₁}
    (hx : x ∈ (cellRightModule D.L₁ D.repΓ₁ D.repΓ₁).grading (-2)) : ∃ P, D.cellOfΓ₁ P = x :=
  ⟨D.ρΓ₁ (D.labΓ₁.equiv (-2) ⟨x, hx⟩), by
    unfold cellOfΓ₁
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]⟩

lemma cellTotalD_hCellΓ (h : D.H.Idx) (α : RelationCopyIdx (D.H.src h)) (β : RelationCopyIdx (D.H.tgt h)) :
    cellTotalD D.repΓ₁ D.repΓ₁ (D.hCellΓ h α β) = 0 := by
  refine (cellTotalD_degreeZero_neg_gen k D.repΓ₁ D.repΓ₁ (Sum.inr h) (by change (-1 : ℤ) ≠ 0; decide)
    α β _ _).trans ?_
  have h0 : D.L₁.dGen (Sum.inr h) = 0 := map_zero D.E₁.incl
  rw [h0, map_zero]
  change -cellOuterLinear k (R₁ := D.repΓ₁) (R₂ := D.repΓ₁) _ _ 0 = 0
  rw [map_zero, neg_zero]

lemma projD_ρΓ₁_symm_snd (b : ProjBimod (relationVertexIdempotents k) (D.H.gamma m₀)) :
    projD D.labΓ₁ (-2) (-1) (by norm_num) (D.ρΓ₁.symm (0, b)) = 0 := by
  have hlin : (projD D.labΓ₁ (-2) (-1) (by norm_num)).comp
      (D.ρΓ₁.symm.toLinearMap.comp (LinearMap.inr (relationEnv k) _ _)) = 0 := by
    refine ProjBimod.linearMap_ext fun s ↦ ?_
    obtain ⟨⟨⟨h, α, β⟩, hh⟩, rfl⟩ := D.newIdxΓ.surjective s
    change projD D.labΓ₁ (-2) (-1) _ (D.ρΓ₁.symm (0, ProjBimod.basisGen (D.H.gamma m₀) (D.hGammaIdx h α β))) = 0
    rw [← D.ρΓ₁_hCellΓ h α β, LinearEquiv.symm_apply_apply, projD_apply]
    have : cellDIn k D.repΓ₁ D.repΓ₁ (-2) (-1) (by norm_num) ⟨D.hCellΓ h α β, D.hCellΓ_mem h α β⟩ = 0 :=
      Subtype.ext (D.cellTotalD_hCellΓ h α β)
    rw [this, map_zero]
  exact LinearMap.congr_fun hlin b

lemma projD_ρΓ₁_symm_fst (y : (cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading (-2)) :
    projD D.labΓ₁ (-2) (-1) (by norm_num) (D.ρΓ₁.symm ((relationGammaLabels k).equiv (-2) y, 0)) =
      D.labΓ₁.equiv (-1) ⟨D.ιΓ₁ (cellTotalD _ _ y.1), D.ιΓ₁_mem_grading (by
        have := (cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).d_mem (-2) y.1 y.2
        rw [show (-2 : ℤ) + 1 = -1 by norm_num] at this
        exact this)⟩ := by
  rw [← D.ρΓ₁_ιΓ₁ y, LinearEquiv.symm_apply_apply, projD_apply]
  congr 1
  exact Subtype.ext (D.ιΓ₁_cellTotalD y.1)

theorem cellTotalD_cellOfΓ₁_eq
    (y : (cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading (-2))
    (b : ProjBimod (relationVertexIdempotents k) (D.H.gamma m₀)) :
    cellTotalD D.repΓ₁ D.repΓ₁ (D.cellOfΓ₁ ((relationGammaLabels k).equiv (-2) y, b)) =
      D.ιΓ₁ (cellTotalD _ _ y.1) := by
  have hsum : D.ρΓ₁.symm ((relationGammaLabels k).equiv (-2) y, b) =
      D.ρΓ₁.symm ((relationGammaLabels k).equiv (-2) y, 0) + D.ρΓ₁.symm (0, b) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hD : projD D.labΓ₁ (-2) (-1) (by norm_num) (D.labΓ₁.equiv (-2)
      ⟨D.cellOfΓ₁ ((relationGammaLabels k).equiv (-2) y, b), D.cellOfΓ₁_mem _⟩) =
      D.labΓ₁.equiv (-1) ⟨D.ιΓ₁ (cellTotalD _ _ y.1), D.ιΓ₁_mem_grading (by
        have := (cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).d_mem (-2) y.1 y.2
        rw [show (-2 : ℤ) + 1 = -1 by norm_num] at this
        exact this)⟩ := by
    rw [labΓ₁_equiv_cellOfΓ₁, hsum, map_add, projD_ρΓ₁_symm_snd, projD_ρΓ₁_symm_fst, add_zero]
  rw [projD_apply] at hD
  exact congrArg Subtype.val ((D.labΓ₁.equiv (-1)).injective hD)

/-- A substituted pair gives a cycle exactly when its relation term is a cycle. -/
theorem cellTotalD_cellOfΓ₁_eq_zero_iff (P) :
    cellTotalD D.repΓ₁ D.repΓ₁ (D.cellOfΓ₁ P) = 0 ↔ P.1 ∈ relationProjectiveGammaCycles k := by
  obtain ⟨a, b⟩ := P
  obtain ⟨y, rfl⟩ := ((relationGammaLabels k).equiv (-2)).surjective a
  rw [cellTotalD_cellOfΓ₁_eq]
  change _ ↔ relationProjectiveD k (relationGammaLabels k) (-2) (-1) (by decide) _ = 0
  rw [relationProjectiveD_apply, LinearEquiv.map_eq_zero_iff]
  constructor
  · intro h
    exact Subtype.ext (D.ιΓ₁_injective (h.trans (map_zero _).symm))
  · intro h
    exact (congrArg D.ιΓ₁ (congrArg Subtype.val h)).trans (map_zero _)

/-! ### The comparison in degree minus two -/

/-- The comparison of `L₁`. -/
abbrev f₁ : CellCarrier D.L₁ D.repΓ₁ D.repΓ₁ →ₗ[k] CellCarrier D.L₁ D.rep₁ D.rep₁ :=
  D.S₁.diagComparisonLin D.π₁ D.π₁

theorem f₁_ιΓ₁ (z : CellCarrier (relationDGA k) (relationGammaRep k) (relationGammaRep k)) :
    D.f₁ (D.ιΓ₁ z) = D.ι₁ ((relationMatrixSubst k).diagComparisonLin (relationQuotHom k) (relationQuotHom k) z) := by
  change D.S₁.diagComparisonLin D.π₁ D.π₁ (D.E₁.cellIncl _ _ (cellCast _ _ z)) = D.E₁.cellIncl _ _ (cellCast _ _ _)
  rw [D.E₁.diagComparisonLin_extendSubst_cellIncl, cellCast_cellCast_symm, cellCast_symm_apply]

theorem f₁_hCellΓ (h : D.H.Idx) (α : RelationCopyIdx (D.H.src h)) (β : RelationCopyIdx (D.H.tgt h)) :
    D.f₁ (D.hCellΓ h α β) = D.cellOf₁ (D.hTarget h α β) := by
  have h₁ := DGMatrixSubst.diagComparisonLin_cell1 D.S₁ D.π₁ D.π₁ (Sum.inr h) α β
    ((relationVertexIdempotents k).e α.1) ((relationVertexIdempotents k).e β.1)
  have hs : D.S₁.substGen (Sum.inr h) α β = D.hSub h α β := rfl
  rw [hs, ← foxDelta_of_mem_corner D.π₁ (D.hSub_spec h α β).1, (D.hSub_spec h α β).2.2.2] at h₁
  refine h₁.trans ?_
  have hu : D.π₁.toAlgebraHom (PathAlg.e α.1) = (relationVertexIdempotents k).e α.1 := D.rep₁_idem α.1 PUnit.unit
  have hv : D.π₁.toAlgebraHom (PathAlg.e β.1) = (relationVertexIdempotents k).e β.1 := D.rep₁_idem β.1 PUnit.unit
  have h₂ := D.cellOf₁_corner (D.hTarget h α β) α.1 β.1 (D.hTarget_corner h α β)
  rw [hu, hv] at h₂
  exact h₂

/-- The comparison of `L₁` in degree minus two, on projective bimodules. -/
def Φ₁ : ProjBimod (relationVertexIdempotents k) ((relationGammaLabels k).spec (-2)) ×
      ProjBimod (relationVertexIdempotents k) (D.H.gamma m₀) →ₗ[relationEnv k]
    ProjBimod (relationVertexIdempotents k) ((relationDiagLabels k).spec (-2)) ×
      ProjBimod (relationVertexIdempotents k) D.H :=
  D.ρ₁.toLinearMap.comp ((projComp D.S₁ D.π₁ D.labΓ₁ D.lab₁ (-2)).comp D.ρΓ₁.symm.toLinearMap)

theorem f₁_cellOfΓ₁ (P) : D.f₁ (D.cellOfΓ₁ P) = D.cellOf₁ (D.Φ₁ P) := by
  have h := projComp_apply D.S₁ D.π₁ D.labΓ₁ D.lab₁ (-2) ⟨D.cellOfΓ₁ P, D.cellOfΓ₁_mem P⟩
  rw [labΓ₁_equiv_cellOfΓ₁] at h
  unfold cellOf₁ Φ₁
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rw [h, LinearEquiv.symm_apply_apply]
  rfl

theorem Φ₁_inl (x : ProjBimod (relationVertexIdempotents k) ((relationGammaLabels k).spec (-2))) :
    D.Φ₁ (x, 0) = (relationProjectiveMap k (-2) x, 0) := by
  obtain ⟨y, rfl⟩ := ((relationGammaLabels k).equiv (-2)).surjective x
  unfold Φ₁
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← D.ρΓ₁_ιΓ₁ y, LinearEquiv.symm_apply_apply, projComp_apply, relationProjectiveMap_apply]
  have hz : cellCompIn k D.S₁ D.π₁ (-2) ⟨D.ιΓ₁ y.1, D.ιΓ₁_mem_grading y.2⟩ =
      ⟨D.ι₁ (relationReducedMapInDegree k (-2) y).1, D.ι₁_mem_grading (relationReducedMapInDegree k (-2) y).2⟩ :=
    Subtype.ext (D.f₁_ιΓ₁ y.1)
  rw [hz]
  exact D.ρ₁_ι₁ _

/-- The projections of the block elimination with their relation types. -/
def projY : ProjBimod (relationVertexIdempotents k) (D.H.gamma m₀) ×
      (ProjBimod (relationVertexIdempotents k) D.U × relationProjectiveCycles k) →ₗ[relationEnv k]
    ProjBimod (relationVertexIdempotents k) D.H × relationProjectiveCycles k :=
  D.result.qi.projY

def projX : ProjBimod (relationVertexIdempotents k) (D.W.gamma m₀) →ₗ[relationEnv k]
    ProjBimod (relationVertexIdempotents k) D.W :=
  D.result.qi.projX

/-- The second projection of the block elimination, ordered as relation term and `H` term. -/
def projYSwap : ProjBimod (relationVertexIdempotents k) (D.H.gamma m₀) →ₗ[relationEnv k]
    ProjBimod (relationVertexIdempotents k) ((relationDiagLabels k).spec (-2)) ×
      ProjBimod (relationVertexIdempotents k) D.H :=
  LinearMap.prod ((relationProjectiveCycles k).subtype.comp
      ((LinearMap.snd _ _ _).comp (D.projY.comp (LinearMap.inl _ _ _))))
    ((LinearMap.fst _ _ _).comp (D.projY.comp (LinearMap.inl _ _ _)))

/-- The identification of substituted relation cycles used by the block elimination. -/
abbrev eqv : relationProjectiveGammaCycles k ≃ₗ[relationEnv k]
    ProjBimod (relationVertexIdempotents k) D.U × relationProjectiveCycles k :=
  D.q.trans (D.e.prodCongr (LinearEquiv.refl (relationEnv k) (relationProjectiveCycles k)))

theorem Φ₁_inr (P : ProjBimod (relationVertexIdempotents k) (D.H.gamma m₀)) :
    D.Φ₁ (0, P) = D.projYSwap P := by
  have hlin : D.Φ₁.comp (LinearMap.inr (relationEnv k) _ _) = D.projYSwap := by
    refine ProjBimod.linearMap_ext fun s ↦ ?_
    obtain ⟨⟨⟨h, α, β⟩, hh⟩, rfl⟩ := D.newIdxΓ.surjective s
    change D.Φ₁ (0, ProjBimod.basisGen (D.H.gamma m₀) (D.hGammaIdx h α β)) =
      D.projYSwap (ProjBimod.basisGen (D.H.gamma m₀) (D.hGammaIdx h α β))
    rw [← D.ρΓ₁_hCellΓ h α β]
    unfold Φ₁
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    rw [projComp_apply]
    have hz : cellCompIn k D.S₁ D.π₁ (-2) ⟨D.hCellΓ h α β, D.hCellΓ_mem h α β⟩ =
        ⟨D.cellOf₁ (D.hTarget h α β), D.cellOf₁_mem _⟩ :=
      Subtype.ext (D.f₁_hCellΓ h α β)
    rw [hz, lab₁_equiv_cellOf₁, LinearEquiv.apply_symm_apply]
    rfl
  exact LinearMap.congr_fun hlin P

/-- On substituted cycles the comparison is the second projection of the block elimination. -/
theorem Φ₁_cycle (x : relationProjectiveGammaCycles k) (P : ProjBimod (relationVertexIdempotents k) (D.H.gamma m₀)) :
    D.Φ₁ (x.1, P) = ((D.projY (P, D.eqv x)).2.1, (D.projY (P, D.eqv x)).1) := by
  have h₁ : D.Φ₁ (x.1, P) = D.Φ₁ (x.1, 0) + D.Φ₁ (0, P) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have h₂ : D.projY (P, D.eqv x) = D.projY (P, 0) + D.projY (0, D.eqv x) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have h₃ : D.projY (0, D.eqv x) = (0, (D.eqv x).2) := D.result.projY_on_UV (D.eqv x).1 (D.eqv x).2
  have h₄ : (D.eqv x).2 = relationProjectiveCycleMap k x := D.hq x
  rw [h₁, Φ₁_inl, Φ₁_inr, h₂, h₃, h₄]
  refine Prod.ext ?_ ?_
  · change relationProjectiveMap k (-2) x.1 + (D.projY (P, 0)).2.1 =
      ((D.projY (P, 0)).2 + relationProjectiveCycleMap k x).1
    rw [Submodule.coe_add, add_comm]
    rfl
  · change 0 + (D.projY (P, 0)).1 = (D.projY (P, 0)).1 + 0
    rw [zero_add, add_zero]

end RelationBlockData

end GorensteinSymmetry.Part23
