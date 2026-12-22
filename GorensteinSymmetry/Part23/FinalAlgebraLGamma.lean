module

public import GorensteinSymmetry.Part23.FinalAlgebraWSub

/-! # The substituted cells of the final algebra

The substituted reduced cells of `L` in degree minus two are those of `L₁`,
and those in degree minus three are the substituted summands of `W`, with
differential the first differential of the block elimination. The
comparison sends them to the ordinary cells through the two projections of
the block elimination. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1 DifferentialGradedAlgebra FoxReduction
open scoped TensorProduct

universe u

variable {k : Type u} [Field k]

namespace GenExt

variable {T : FreeGradedQuiverDGA k} (E : GenExt k T) [Finite T.V] [Finite T.G]
variable {A : Type u} [Ring A] [Algebra k A] {Ev : VertexIdempotents k A}
variable (R₁ R₂ : MatrixRep E.toDGA (degreeZero k A))

attribute [local instance] finite_V finite_G

/-- In a degree avoided by the new cells, every cell comes from the old algebra. -/
theorem exists_cellIncl (L : ReducedCellLabels k Ev R₁ R₂) {n : ℤ} (hn : ∀ x, E.deg x - 1 ≠ n)
    {z : CellCarrier E.toDGA R₁ R₂} (hz : z ∈ (cellRightModule E.toDGA R₁ R₂).grading n) :
    ∃ z' ∈ (cellRightModule T (E.restrictRep R₁) (E.restrictRep R₂)).grading n, E.cellIncl R₁ R₂ z' = z := by
  let z' := ((E.restrictLabels R₁ R₂ L).equiv n).symm (E.splitProj R₁ R₂ L n (L.equiv n ⟨z, hz⟩)).1
  refine ⟨z'.1, z'.2, ?_⟩
  have h := E.splitProj_equiv_cellIncl R₁ R₂ L n z'
  have h₁ : ((E.restrictLabels R₁ R₂ L).equiv n) z' = (E.splitProj R₁ R₂ L n (L.equiv n ⟨z, hz⟩)).1 :=
    LinearEquiv.apply_symm_apply _ _
  have h₂ : (E.splitProj R₁ R₂ L n (L.equiv n ⟨z, hz⟩)).2 = 0 :=
    ProjBimod.ext_val fun s ↦ absurd s.2 (hn s.1.1)
  have h₃ : E.splitProj R₁ R₂ L n (L.equiv n ⟨E.cellIncl R₁ R₂ z'.1, E.cellIncl_mem_grading R₁ R₂ n z'.1 z'.2⟩) =
      E.splitProj R₁ R₂ L n (L.equiv n ⟨z, hz⟩) :=
    h.trans (Prod.ext h₁ h₂.symm)
  exact congrArg Subtype.val ((L.equiv n).injective ((E.splitProj R₁ R₂ L n).injective h₃))

end GenExt

/-- Both cell complexes vanish in a degree: the comparison is elementwise a
homology isomorphism there. -/
theorem cellElementwise_of_eq_zero {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L D_L : MatrixRep T B_L} {R_R D_R : MatrixRep T B_R}
    (f : CellCarrier T R_L R_R →ₗ[k] CellCarrier T D_L D_R) (n : ℤ)
    (hR : ∀ x ∈ (cellRightModule T R_L R_R).grading n, x = 0)
    (hD : ∀ y ∈ (cellRightModule T D_L D_R).grading n, y = 0) : CellElementwise f n := by
  refine ⟨fun y hy _ ↦ ⟨0, Submodule.zero_mem _, map_zero _, 0, Submodule.zero_mem _, ?_⟩,
    fun x hx _ _ _ _ ↦ ⟨0, Submodule.zero_mem _, (map_zero _).trans (hR x hx).symm⟩⟩
  rw [hD y hy, map_zero, map_zero]
  exact (sub_zero _).symm

namespace RelationBlockData

variable (D : RelationBlockData k)

/-! ### Old cells of `L` -/

lemma exists_ιL {n : ℤ} (hn : n ≠ -3) {x : CellCarrier D.L D.repL D.repL}
    (hx : x ∈ (cellRightModule D.L D.repL D.repL).grading n) :
    ∃ y ∈ (cellRightModule D.L₁ D.rep₁ D.rep₁).grading n, D.ιL y = x := by
  obtain ⟨z', hz', rfl⟩ := D.E₂.exists_cellIncl D.repL D.repL D.labL
    (fun _ ↦ by change (-2 : ℤ) - 1 ≠ n; omega) hx
  refine ⟨cellCast D.restrict_repL D.restrict_repL z', cellCast_mem_grading _ _ hz', ?_⟩
  rw [ιL_apply]
  exact congrArg (D.E₂.cellIncl D.repL D.repL)
    (cellCast_cellCast_symm D.restrict_repL.symm D.restrict_repL.symm z')

lemma cellOfL₃_add (P Q) : D.cellOfL₃ (P + Q) = D.cellOfL₃ P + D.cellOfL₃ Q := by
  unfold cellOfL₃
  rw [map_add, map_add]
  rfl

lemma cellOfΓ₁_neg (P) : D.cellOfΓ₁ (-P) = -D.cellOfΓ₁ P := by
  unfold cellOfΓ₁
  rw [map_neg, map_neg]
  rfl

/-! ### The substituted representation of `L` -/

/-- The substituted representation of `L`. -/
abbrev repΓL : MatrixRep D.L (degreeZero k (RelationH0 k)) := D.S_L.toMatrixRep.map D.πL

lemma repΓL_idem (v : Vertex) (α : D.repΓL.Idx v) : (D.repΓL.idem α).val = relationVertex k α.1 := by
  change D.πL.toAlgebraHom (PathAlg.e α.1) = _
  exact D.πL_e α.1

/-- Labels of the substituted cells of `L`. -/
def labΓL : ReducedCellLabels k (relationVertexIdempotents k) D.repΓL D.repΓL where
  leftLabel _ α := α.1
  rightLabel _ β := β.1
  leftIdem v α := D.repΓL_idem v α
  rightIdem v β := D.repΓL_idem v β

lemma restrict_repΓL : D.E₂.restrictRep D.repΓL = D.repΓ₁ :=
  D.E₂.restrictRep_extendSubst_map _ _ _ _

/-- The inclusion of the substituted cells of `L₁`. -/
def ιΓL : CellCarrier D.L₁ D.repΓ₁ D.repΓ₁ →ₗ[k] CellCarrier D.L D.repΓL D.repΓL :=
  (D.E₂.cellIncl D.repΓL D.repΓL).comp (cellCast D.restrict_repΓL.symm D.restrict_repΓL.symm).toLinearMap

theorem ιΓL_eq : D.ιΓL = (D.E₂.cellIncl D.repΓL D.repΓL).comp
    (cellCast D.restrict_repΓL.symm D.restrict_repΓL.symm).toLinearMap := rfl

theorem ιΓL_apply (z : CellCarrier D.L₁ D.repΓ₁ D.repΓ₁) :
    D.ιΓL z = D.E₂.cellIncl D.repΓL D.repΓL (cellCast D.restrict_repΓL.symm D.restrict_repΓL.symm z) := by
  rw [ιΓL, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

lemma ιΓL_mem_grading {n : ℤ} {z : CellCarrier D.L₁ D.repΓ₁ D.repΓ₁}
    (hz : z ∈ (cellRightModule _ _ _).grading n) : D.ιΓL z ∈ (cellRightModule _ D.repΓL D.repΓL).grading n := by
  rw [ιΓL_apply]
  exact D.E₂.cellIncl_mem_grading D.repΓL D.repΓL n _
    (cellCast_mem_grading D.restrict_repΓL.symm D.restrict_repΓL.symm hz)

lemma ιΓL_cellTotalD (z : CellCarrier D.L₁ D.repΓ₁ D.repΓ₁) :
    cellTotalD D.repΓL D.repΓL (D.ιΓL z) = D.ιΓL (cellTotalD _ _ z) := by
  rw [ιΓL_apply, ιΓL_apply, D.E₂.cellTotalD_incl, cellCast_cellTotalD]

lemma ιΓL_injective : Function.Injective D.ιΓL := fun a b h ↦ by
  rw [ιΓL_apply, ιΓL_apply] at h
  exact (cellCast D.restrict_repΓL.symm D.restrict_repΓL.symm).injective (D.E₂.cellIncl_injective _ _ h)

lemma exists_ιΓL {n : ℤ} (hn : n ≠ -3) {x : CellCarrier D.L D.repΓL D.repΓL}
    (hx : x ∈ (cellRightModule D.L D.repΓL D.repΓL).grading n) :
    ∃ y ∈ (cellRightModule D.L₁ D.repΓ₁ D.repΓ₁).grading n, D.ιΓL y = x := by
  obtain ⟨z', hz', rfl⟩ := D.E₂.exists_cellIncl D.repΓL D.repΓL D.labΓL
    (fun _ ↦ by change (-2 : ℤ) - 1 ≠ n; omega) hx
  refine ⟨cellCast D.restrict_repΓL D.restrict_repΓL z', cellCast_mem_grading _ _ hz', ?_⟩
  rw [ιΓL_apply]
  exact congrArg (D.E₂.cellIncl D.repΓL D.repΓL)
    (cellCast_cellCast_symm D.restrict_repΓL.symm D.restrict_repΓL.symm z')

/-- The comparison of `L`. -/
abbrev fL : CellCarrier D.L D.repΓL D.repΓL →ₗ[k] CellCarrier D.L D.repL D.repL :=
  D.S_L.diagComparisonLin D.πL D.πL

theorem fL_ιΓL (z : CellCarrier D.L₁ D.repΓ₁ D.repΓ₁) : D.fL (D.ιΓL z) = D.ιL (D.f₁ z) := by
  rw [ιΓL_apply, ιL_apply]
  rw [D.E₂.diagComparisonLin_extendSubst_cellIncl, cellCast_cellCast_symm, cellCast_symm_apply]

/-! ### Degree minus three -/

/-- The new substituted cells in degree minus three are the substituted summands of `W`. -/
def newIdxΓL : (D.E₂.newSpec D.repΓL D.repΓL (-3) D.labΓL.leftLabel D.labΓL.rightLabel).Idx ≃
    (D.W.gamma m₀).Idx where
  toFun x := D.wGammaIdx x.1.1 x.1.2.1 x.1.2.2
  invFun s := ⟨⟨s.1, relationCopyOfCoord _ s.2.1 s.2.2.2.1, relationCopyOfCoord _ s.2.2.1 s.2.2.2.2⟩,
    show (-2 : ℤ) - 1 = -3 by norm_num⟩
  left_inv := by
    rintro ⟨⟨w, α, β⟩, hw⟩
    exact Subtype.ext (congrArg₂ (fun a b ↦ (⟨w, a, b⟩ :
      Σ x : D.W.Idx, RelationCopyIdx (D.W.src x) × RelationCopyIdx (D.W.tgt x)))
      (relationCopyOfCoord_coord _ α) (relationCopyOfCoord_coord _ β))
  right_inv := by
    rintro ⟨w, a, b, c, d⟩
    exact congrArg₂ (fun c' d' ↦ (⟨w, a, b, c', d'⟩ : (D.W.gamma m₀).Idx))
      (relationCoord_copyOfCoord _ a c) (relationCoord_copyOfCoord _ b d)

lemma isEmpty_oldSpecΓL₃ : IsEmpty ((D.E₂.restrictLabels D.repΓL D.repΓL D.labΓL).spec (-3)).Idx :=
  ⟨fun x ↦ D.L₁_shift_ne (le_refl _) x.1 x.2⟩

/-- The degree minus three substituted term of `L`. -/
def ρΓL₃ : ProjBimod (relationVertexIdempotents k) (D.labΓL.spec (-3)) ≃ₗ[relationEnv k]
    ProjBimod (relationVertexIdempotents k) (D.W.gamma m₀) :=
  (D.E₂.splitProj D.repΓL D.repΓL D.labΓL (-3)).trans
    ((ProjBimod.prodEmptyLeft D.isEmpty_oldSpecΓL₃).trans
      (ProjBimod.equivOfIdxEquiv D.newIdxΓL (fun _ ↦ rfl) (fun _ ↦ rfl)))

/-- The pure substituted cell of a generator of `W`. -/
abbrev wCellΓ (w : D.W.Idx) (α : RelationCopyIdx (D.W.src w)) (β : RelationCopyIdx (D.W.tgt w)) :
    CellCarrier D.L D.repΓL D.repΓL :=
  cell1 (R_L := D.repΓL) (R_R := D.repΓL) (Sum.inr w) α β
    ((relationVertexIdempotents k).e α.1) ((relationVertexIdempotents k).e β.1)

lemma wCellΓ_mem (w : D.W.Idx) (α : RelationCopyIdx (D.W.src w)) (β : RelationCopyIdx (D.W.tgt w)) :
    D.wCellΓ w α β ∈ (cellRightModule D.L D.repΓL D.repΓL).grading (-3) :=
  cell1_mem_grading_degreeZero k D.repΓL D.repΓL (Sum.inr w) α β _ _

theorem ρΓL₃_wCellΓ (w : D.W.Idx) (α : RelationCopyIdx (D.W.src w)) (β : RelationCopyIdx (D.W.tgt w)) :
    D.ρΓL₃ (D.labΓL.equiv (-3) ⟨D.wCellΓ w α β, D.wCellΓ_mem w α β⟩) =
      ProjBimod.basisGen (D.W.gamma m₀) (D.wGammaIdx w α β) := by
  have h := D.E₂.splitProj_equiv_new D.repΓL D.repΓL D.labΓL w α β
  unfold ρΓL₃
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  erw [h]
  exact ProjBimod.equivOfIdxEquiv_basisGen _ _ _ _

/-- The substituted cells of `L` in degree minus three attached to an element of the substituted `W`. -/
def cellOfΓL₃ (a : ProjBimod (relationVertexIdempotents k) (D.W.gamma m₀)) : CellCarrier D.L D.repΓL D.repΓL :=
  ((D.labΓL.equiv (-3)).symm (D.ρΓL₃.symm a)).1

lemma cellOfΓL₃_mem (a) : D.cellOfΓL₃ a ∈ (cellRightModule D.L D.repΓL D.repΓL).grading (-3) :=
  ((D.labΓL.equiv (-3)).symm (D.ρΓL₃.symm a)).2

lemma labΓL_equiv_cellOfΓL₃ (a) :
    D.labΓL.equiv (-3) ⟨D.cellOfΓL₃ a, D.cellOfΓL₃_mem a⟩ = D.ρΓL₃.symm a :=
  (D.labΓL.equiv (-3)).apply_symm_apply _

lemma cellOfΓL₃_add (a b) : D.cellOfΓL₃ (a + b) = D.cellOfΓL₃ a + D.cellOfΓL₃ b := by
  unfold cellOfΓL₃
  rw [map_add, map_add]
  rfl

lemma exists_cellOfΓL₃ {x : CellCarrier D.L D.repΓL D.repΓL}
    (hx : x ∈ (cellRightModule D.L D.repΓL D.repΓL).grading (-3)) : ∃ a, D.cellOfΓL₃ a = x :=
  ⟨D.ρΓL₃ (D.labΓL.equiv (-3) ⟨x, hx⟩), by
    unfold cellOfΓL₃
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]⟩

/-- The comparison on a pure substituted cell of a generator of `W`. -/
theorem fL_wCellΓ (w : D.W.Idx) (α : RelationCopyIdx (D.W.src w)) (β : RelationCopyIdx (D.W.tgt w)) :
    D.fL (D.wCellΓ w α β) = D.cellOfL₃ (D.wSubTarget w α β) := by
  have h₁ := DGMatrixSubst.diagComparisonLin_cell1 D.S_L D.πL D.πL (Sum.inr w) α β
    ((relationVertexIdempotents k).e α.1) ((relationVertexIdempotents k).e β.1)
  have hs : D.S_L.substGen (Sum.inr w) α β = D.wSub w α β := rfl
  rw [hs, ← foxDelta_of_mem_corner D.πL (D.wSub_spec w α β).1, (D.wSub_spec w α β).2.2.2] at h₁
  refine h₁.trans ?_
  have h₂ := D.cellOfL₃_corner (D.wSubTarget w α β) α.1 β.1 (D.wSubTarget_corner w α β)
  rw [D.πL_e, D.πL_e] at h₂
  exact h₂

/-- The comparison of `L` in degree minus three, on projective bimodules. -/
def ΦL₃ : ProjBimod (relationVertexIdempotents k) (D.W.gamma m₀) →ₗ[relationEnv k]
    ProjBimod (relationVertexIdempotents k) D.W :=
  D.ρL₃.toLinearMap.comp ((projComp D.S_L D.πL D.labΓL D.labL (-3)).comp D.ρΓL₃.symm.toLinearMap)

theorem ΦL₃_eq : D.ΦL₃ = D.projX := by
  refine ProjBimod.linearMap_ext fun s ↦ ?_
  obtain ⟨⟨⟨w, α, β⟩, hw⟩, rfl⟩ := D.newIdxΓL.surjective s
  change D.ΦL₃ (ProjBimod.basisGen (D.W.gamma m₀) (D.wGammaIdx w α β)) =
    D.projX (ProjBimod.basisGen (D.W.gamma m₀) (D.wGammaIdx w α β))
  refine (congrArg D.ΦL₃ (D.ρΓL₃_wCellΓ w α β).symm).trans ?_
  unfold ΦL₃
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rw [projComp_apply]
  have hz : cellCompIn k D.S_L D.πL (-3) ⟨D.wCellΓ w α β, D.wCellΓ_mem w α β⟩ =
      ⟨D.cellOfL₃ (D.wSubTarget w α β), D.cellOfL₃_mem _⟩ :=
    Subtype.ext (D.fL_wCellΓ w α β)
  rw [hz, labL_equiv_cellOfL₃, LinearEquiv.apply_symm_apply]
  rfl

theorem fL_cellOfΓL₃ (a) : D.fL (D.cellOfΓL₃ a) = D.cellOfL₃ (D.projX a) := by
  have h := projComp_apply D.S_L D.πL D.labΓL D.labL (-3) ⟨D.cellOfΓL₃ a, D.cellOfΓL₃_mem a⟩
  rw [labΓL_equiv_cellOfΓL₃] at h
  have h₂ : D.ΦL₃ a = D.projX a := LinearMap.congr_fun D.ΦL₃_eq a
  change D.ρL₃ (projComp D.S_L D.πL D.labΓL D.labL (-3) (D.ρΓL₃.symm a)) = _ at h₂
  rw [h] at h₂
  have h₃ : D.labL.equiv (-3) (cellCompIn k D.S_L D.πL (-3) ⟨D.cellOfΓL₃ a, D.cellOfΓL₃_mem a⟩) =
      D.labL.equiv (-3) ⟨D.cellOfL₃ (D.projX a), D.cellOfL₃_mem _⟩ := by
    rw [labL_equiv_cellOfL₃]
    exact (D.ρL₃.symm_apply_apply _).symm.trans (congrArg D.ρL₃.symm h₂)
  exact congrArg Subtype.val ((D.labL.equiv (-3)).injective h₃)

/-! ### Degree minus two -/

/-- The old substituted cells of `L` are the substituted cells of `L₁`. -/
def oldIdxΓL (n : ℤ) : ((D.E₂.restrictLabels D.repΓL D.repΓL D.labΓL).spec n).Idx ≃ (D.labΓ₁.spec n).Idx where
  toFun
    | ⟨Sum.inl ⟨v, α, β⟩, h⟩ => ⟨Sum.inl ⟨v, α, β⟩, h⟩
    | ⟨Sum.inr ⟨g, α, β⟩, h⟩ => ⟨Sum.inr ⟨g, α, β⟩, h⟩
  invFun
    | ⟨Sum.inl ⟨v, α, β⟩, h⟩ => ⟨Sum.inl ⟨v, α, β⟩, h⟩
    | ⟨Sum.inr ⟨g, α, β⟩, h⟩ => ⟨Sum.inr ⟨g, α, β⟩, h⟩
  left_inv := by rintro ⟨⟨v, α, β⟩ | ⟨g, α, β⟩, h⟩ <;> rfl
  right_inv := by rintro ⟨⟨v, α, β⟩ | ⟨g, α, β⟩, h⟩ <;> rfl

lemma oldIdxΓL_src (n : ℤ) (s : ((D.E₂.restrictLabels D.repΓL D.repΓL D.labΓL).spec n).Idx) :
    (D.labΓ₁.spec n).src (D.oldIdxΓL n s) = ((D.E₂.restrictLabels D.repΓL D.repΓL D.labΓL).spec n).src s := by
  rcases s with ⟨⟨v, _, _⟩ | ⟨g, _, _⟩, h⟩ <;> rfl

lemma oldIdxΓL_tgt (n : ℤ) (s : ((D.E₂.restrictLabels D.repΓL D.repΓL D.labΓL).spec n).Idx) :
    (D.labΓ₁.spec n).tgt (D.oldIdxΓL n s) = ((D.E₂.restrictLabels D.repΓL D.repΓL D.labΓL).spec n).tgt s := by
  rcases s with ⟨⟨v, _, _⟩ | ⟨g, _, _⟩, h⟩ <;> rfl

lemma isEmpty_newSpecΓL₂ :
    IsEmpty (D.E₂.newSpec D.repΓL D.repΓL (-2) D.labΓL.leftLabel D.labΓL.rightLabel).Idx :=
  ⟨fun x ↦ absurd x.2 (by change (-2 : ℤ) - 1 ≠ -2; norm_num)⟩

/-- Identify the old part of a degree of the substituted cells of `L` with the
substituted cells of `L₁`. -/
def oldEquivΓL (n : ℤ) :
    ProjBimod (relationVertexIdempotents k) ((D.E₂.restrictLabels D.repΓL D.repΓL D.labΓL).spec n)
      ≃ₗ[relationEnv k] ProjBimod (relationVertexIdempotents k) (D.labΓ₁.spec n) :=
  ProjBimod.equivOfIdxEquiv (D.oldIdxΓL n) (D.oldIdxΓL_src n) (D.oldIdxΓL_tgt n)

/-- The degree minus two substituted term of `L`. -/
def ρΓL₂ : ProjBimod (relationVertexIdempotents k) (D.labΓL.spec (-2)) ≃ₗ[relationEnv k]
    ProjBimod (relationVertexIdempotents k) ((relationGammaLabels k).spec (-2)) ×
      ProjBimod (relationVertexIdempotents k) (D.H.gamma m₀) :=
  ((D.E₂.splitProj D.repΓL D.repΓL D.labΓL (-2)).trans
    ((ProjBimod.prodEmptyRight D.isEmpty_newSpecΓL₂).trans (D.oldEquivΓL (-2)))).trans D.ρΓ₁

theorem oldEquivΓL_ιΓL {n : ℤ} (y : (cellRightModule D.L₁ D.repΓ₁ D.repΓ₁).grading n) :
    D.oldEquivΓL n (D.E₂.splitProj D.repΓL D.repΓL D.labΓL n
      (D.labΓL.equiv n ⟨D.ιΓL y.1, D.ιΓL_mem_grading y.2⟩)).1 = D.labΓ₁.equiv n y := by
  refine ProjBimod.ext_val fun t ↦ ?_
  change (D.labΓL.equiv n ⟨D.ιΓL y.1, D.ιΓL_mem_grading y.2⟩
    ((D.E₂.splitIdx D.repΓL D.repΓL n D.labΓL.leftLabel D.labΓL.rightLabel).symm
      (Sum.inl ((D.oldIdxΓL n).symm t)))).1 = _
  rw [cellEnvelopeCoefficient_equiv, cellEnvelopeCoefficient_equiv]
  rcases t with ⟨⟨v, α, β⟩ | ⟨g, α, β⟩, ht⟩
  · exact (D.E₂.coeff_cellIncl_inl D.repΓL D.repΓL _ v α β).trans
      (cellEnvelopeCoefficient_cellCast D.restrict_repΓL.symm D.restrict_repΓL.symm
        (Sum.inl ⟨v, α, β⟩) (Sum.inl ⟨v, α, β⟩) HEq.rfl y.1)
  · exact (D.E₂.coeff_cellIncl_inr_inl D.repΓL D.repΓL _ g α β).trans
      (cellEnvelopeCoefficient_cellCast D.restrict_repΓL.symm D.restrict_repΓL.symm
        (Sum.inr ⟨g, α, β⟩) (Sum.inr ⟨g, α, β⟩) HEq.rfl y.1)

theorem ρΓL₂_ιΓL (y : (cellRightModule D.L₁ D.repΓ₁ D.repΓ₁).grading (-2)) :
    D.ρΓL₂ (D.labΓL.equiv (-2) ⟨D.ιΓL y.1, D.ιΓL_mem_grading y.2⟩) = D.ρΓ₁ (D.labΓ₁.equiv (-2) y) :=
  congrArg D.ρΓ₁ (D.oldEquivΓL_ιΓL y)

/-- The substituted cells of `L` in degree minus two attached to a substituted
relation term and an element of the substituted `H`. -/
def cellOfΓL₂ (P : ProjBimod (relationVertexIdempotents k) ((relationGammaLabels k).spec (-2)) ×
    ProjBimod (relationVertexIdempotents k) (D.H.gamma m₀)) : CellCarrier D.L D.repΓL D.repΓL :=
  ((D.labΓL.equiv (-2)).symm (D.ρΓL₂.symm P)).1

lemma cellOfΓL₂_mem (P) : D.cellOfΓL₂ P ∈ (cellRightModule D.L D.repΓL D.repΓL).grading (-2) :=
  ((D.labΓL.equiv (-2)).symm (D.ρΓL₂.symm P)).2

lemma labΓL_equiv_cellOfΓL₂ (P) :
    D.labΓL.equiv (-2) ⟨D.cellOfΓL₂ P, D.cellOfΓL₂_mem P⟩ = D.ρΓL₂.symm P :=
  (D.labΓL.equiv (-2)).apply_symm_apply _

theorem ιΓL_cellOfΓ₁ (P) : D.ιΓL (D.cellOfΓ₁ P) = D.cellOfΓL₂ P := by
  have h := D.ρΓL₂_ιΓL ⟨D.cellOfΓ₁ P, D.cellOfΓ₁_mem P⟩
  rw [labΓ₁_equiv_cellOfΓ₁, LinearEquiv.apply_symm_apply] at h
  have h' : D.labΓL.equiv (-2) ⟨D.ιΓL (D.cellOfΓ₁ P), D.ιΓL_mem_grading (D.cellOfΓ₁_mem P)⟩ =
      D.labΓL.equiv (-2) ⟨D.cellOfΓL₂ P, D.cellOfΓL₂_mem P⟩ := by
    rw [labΓL_equiv_cellOfΓL₂]
    exact (D.ρΓL₂.symm_apply_apply _).symm.trans (congrArg D.ρΓL₂.symm h)
  exact congrArg Subtype.val ((D.labΓL.equiv (-2)).injective h')

/-! ### The differential from degree minus three -/

/-- The differential of the pure substituted cell of a generator of `W`. -/
theorem cellTotalD_wCellΓ (w : D.W.Idx) (α : RelationCopyIdx (D.W.src w)) (β : RelationCopyIdx (D.W.tgt w)) :
    cellTotalD D.repΓL D.repΓL (D.wCellΓ w α β) =
      -D.ιΓL (cellDeriv D.repΓ₁ D.repΓ₁ (D.W.src w) (D.W.tgt w) α β (D.wDiff w)) := by
  refine (cellTotalD_degreeZero_neg_gen k D.repΓL D.repΓL (Sum.inr w) (by change (-2 : ℤ) ≠ 0; norm_num)
    α β _ _).trans ?_
  have e₁ : (D.repΓL.idem α).val = (relationVertexIdempotents k).e α.1 := D.repΓL_idem _ α
  have e₂ : (D.repΓL.idem β).val = (relationVertexIdempotents k).e β.1 := D.repΓL_idem _ β
  have hidem := cellDeriv_outer_idem D.repΓL D.repΓL (D.W.src w) (D.W.tgt w) α β (D.E₂.incl (D.wDiff w))
  rw [e₁, e₂] at hidem
  change -cellOuterAct k ((relationVertexIdempotents k).e α.1 * (D.repΓL.idem α).val)
    ((D.repΓL.idem β).val * (relationVertexIdempotents k).e β.1)
    (cellDeriv D.repΓL D.repΓL (D.W.src w) (D.W.tgt w) α β (D.E₂.incl (D.wDiff w))) = _
  have hc : cellDeriv D.repΓL D.repΓL (D.W.src w) (D.W.tgt w) α β (D.E₂.incl (D.wDiff w)) =
      D.E₂.cellIncl D.repΓL D.repΓL (cellDeriv (D.E₂.restrictRep D.repΓL) (D.E₂.restrictRep D.repΓL)
        (D.W.src w) (D.W.tgt w) α β (D.wDiff w)) :=
    D.E₂.cellDeriv_incl (R_L := D.repΓL) (R_R := D.repΓL) (D.W.src w) (D.W.tgt w) α β (D.wDiff w)
  rw [e₁, e₂, (relationVertexIdempotents k).e_mul_self, (relationVertexIdempotents k).e_mul_self, hidem, hc]
  congr 1
  rw [ιΓL_apply]
  congr 1
  exact (cellCast_cellDeriv (T := D.L₁) D.restrict_repΓL.symm D.restrict_repΓL.symm (D.W.src w) (D.W.tgt w)
    α β α β HEq.rfl HEq.rfl (D.wDiff w)).symm

/-- The differential from degree minus three to degree minus two of the
substituted cells of `L`, on projectives. -/
def dΓL : ProjBimod (relationVertexIdempotents k) (D.W.gamma m₀) →ₗ[relationEnv k]
    ProjBimod (relationVertexIdempotents k) ((relationGammaLabels k).spec (-2)) ×
      ProjBimod (relationVertexIdempotents k) (D.H.gamma m₀) :=
  D.ρΓL₂.toLinearMap.comp ((projD D.labΓL (-3) (-2) (by norm_num)).comp D.ρΓL₃.symm.toLinearMap)

/-- The first differential of the block elimination, ordered as substituted
relation term and substituted `H` term. -/
def d₁Swap : ProjBimod (relationVertexIdempotents k) (D.W.gamma m₀) →ₗ[relationEnv k]
    ProjBimod (relationVertexIdempotents k) ((relationGammaLabels k).spec (-2)) ×
      ProjBimod (relationVertexIdempotents k) (D.H.gamma m₀) :=
  LinearMap.prod ((relationProjectiveGammaCycles k).subtype.comp
      (D.eqv.symm.toLinearMap.comp ((LinearMap.snd _ _ _).comp D.d₁)))
    ((LinearMap.fst _ _ _).comp D.d₁)

theorem dΓL_eq : D.dΓL = D.d₁Swap := by
  refine ProjBimod.linearMap_ext fun s ↦ ?_
  obtain ⟨⟨⟨w, α, β⟩, hw⟩, rfl⟩ := D.newIdxΓL.surjective s
  set bg := ProjBimod.basisGen (E := relationVertexIdempotents k) (D.W.gamma m₀) (D.wGammaIdx w α β)
  change D.dΓL bg = D.d₁Swap bg
  refine (congrArg D.dΓL (D.ρΓL₃_wCellΓ w α β).symm).trans ?_
  change D.ρΓL₂ (projD D.labΓL (-3) (-2) _ (D.ρΓL₃.symm (D.ρΓL₃ _))) = _
  rw [LinearEquiv.symm_apply_apply, projD_apply]
  have hP : (relationGammaCycleLift k (D.J.subtype.comp D.θ') bg).1 = (D.eqv.symm (D.d₁ bg).2).1 := by
    change _ = (D.eqv.symm (D.eqv (relationGammaCycleLift k (D.J.subtype.comp D.θ') bg))).1
    rw [LinearEquiv.symm_apply_apply]
  have h : cellDIn k D.repΓL D.repΓL (-3) (-2) (by norm_num) ⟨D.wCellΓ w α β, D.wCellΓ_mem w α β⟩ =
      ⟨D.cellOfΓL₂ (D.d₁Swap bg), D.cellOfΓL₂_mem _⟩ := by
    refine Subtype.ext ?_
    change cellTotalD D.repΓL D.repΓL (D.wCellΓ w α β) = _
    refine (D.cellTotalD_wCellΓ w α β).trans ?_
    refine (congrArg (fun z ↦ -D.ιΓL z) (D.cellDeriv_wDiff w α β)).trans ?_
    rw [← map_neg, ← cellOfΓ₁_neg, ιΓL_cellOfΓ₁]
    congr 1
    refine Prod.ext ?_ ?_
    · exact (neg_neg _).trans hP
    · exact neg_neg _
  rw [h, labΓL_equiv_cellOfΓL₂, LinearEquiv.apply_symm_apply]

/-- The differential of an attached substituted cell in degree minus three. -/
theorem cellTotalD_cellOfΓL₃ (a) : cellTotalD D.repΓL D.repΓL (D.cellOfΓL₃ a) = D.cellOfΓL₂ (D.d₁Swap a) := by
  have h := projD_apply D.labΓL (-3) (-2) (by norm_num) ⟨D.cellOfΓL₃ a, D.cellOfΓL₃_mem a⟩
  have h₂ : D.dΓL a = D.d₁Swap a := LinearMap.congr_fun D.dΓL_eq a
  change D.ρΓL₂ (projD D.labΓL (-3) (-2) _ (D.ρΓL₃.symm a)) = _ at h₂
  rw [← D.labΓL_equiv_cellOfΓL₃ a, h] at h₂
  have h₃ : D.labΓL.equiv (-2) (cellDIn k D.repΓL D.repΓL (-3) (-2) (by norm_num)
      ⟨D.cellOfΓL₃ a, D.cellOfΓL₃_mem a⟩) = D.labΓL.equiv (-2) ⟨D.cellOfΓL₂ (D.d₁Swap a), D.cellOfΓL₂_mem _⟩ := by
    rw [labΓL_equiv_cellOfΓL₂]
    exact (D.ρΓL₂.symm_apply_apply _).symm.trans (congrArg D.ρΓL₂.symm h₂)
  exact congrArg Subtype.val ((D.labΓL.equiv (-2)).injective h₃)

end RelationBlockData

end GorensteinSymmetry.Part23
