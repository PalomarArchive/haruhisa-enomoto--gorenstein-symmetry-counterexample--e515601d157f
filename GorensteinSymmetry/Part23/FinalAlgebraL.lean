module

public import GorensteinSymmetry.Part23.FinalAlgebraWDiff

/-! # The ordinary cells of the final algebra

The final algebra `L` adjoins the summands of `W` in degree minus two to `L₁`.
Its reduced cells in degree minus two are those of `L₁`, and those in degree
minus three are the summands of `W`, with differential the second
differential of the block elimination. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1 DifferentialGradedAlgebra FoxReduction
open scoped TensorProduct

universe u

variable {k : Type u} [Field k]

namespace ProjBimod

variable {A : Type u} [Ring A] [Algebra k A] {E : VertexIdempotents k A}

/-- Drop a factor without summands on the right. -/
def prodEmptyRight {S S' : ProjSpec} (h : IsEmpty S'.Idx) :
    (ProjBimod E S × ProjBimod E S') ≃ₗ[EnvAlg k A] ProjBimod E S where
  toFun := Prod.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := (x, 0)
  left_inv p := Prod.ext rfl (ProjBimod.ext_val fun s ↦ (h.false s).elim)
  right_inv _ := rfl

/-- Drop a factor without summands on the left. -/
def prodEmptyLeft {S S' : ProjSpec} (h : IsEmpty S.Idx) :
    (ProjBimod E S × ProjBimod E S') ≃ₗ[EnvAlg k A] ProjBimod E S' where
  toFun := Prod.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := (0, x)
  left_inv p := Prod.ext (ProjBimod.ext_val fun s ↦ (h.false s).elim) rfl
  right_inv _ := rfl

end ProjBimod

namespace RelationBlockData

variable (D : RelationBlockData k)

lemma E₂_dX_quot (w : D.E₂.X) : D.π₁.toAlgebraHom (D.E₂.dX w) = 0 :=
  π_of_mem_ne D.π₁ (by norm_num : (-1 : ℤ) ≠ 0) (D.wDiff_spec w).2.1

/-- The `H⁰` quotient of the final algebra. -/
abbrev πL : D.L.toDGA.Hom (degreeZero k (RelationH0 k)) := D.E₂.extHom D.π₁ D.E₂_dX_quot

lemma isH0Quotient_πL : IsH0Quotient D.πL := D.E₂.isH0Quotient_extHom _ _ D.isH0Quotient_π₁

instance (priority := low) : Finite D.L.G :=
  inferInstanceAs (Finite ((RelationGenerator ⊕ D.H.Idx) ⊕ D.W.Idx))
instance (priority := low) : Finite D.L.V := inferInstanceAs (Finite Vertex)

/-- The one-copy representation of `L`. -/
abbrev repL : MatrixRep D.L (degreeZero k (RelationH0 k)) := MatrixRep.ofHom D.L D.πL

lemma πL_e (v : Vertex) : D.πL.toAlgebraHom (PathAlg.e v) = relationVertex k v := by
  rw [GenExt.extHom_e]
  exact D.rep₁_idem v PUnit.unit

lemma repL_idem (v : Vertex) (α : D.repL.Idx v) : (D.repL.idem α).val = relationVertex k v :=
  D.πL_e v

/-- The labels of the reduced cells of `L`. -/
def labL : ReducedCellLabels k (relationVertexIdempotents k) D.repL D.repL where
  leftLabel v _ := v
  rightLabel v _ := v
  leftIdem v α := D.repL_idem v α
  rightIdem v α := D.repL_idem v α

lemma restrict_repL : D.E₂.restrictRep D.repL = D.rep₁ := D.E₂.restrictRep_ofHom_extHom _ _

/-- The inclusion of the reduced cells of `L₁`. -/
def ιL : CellCarrier D.L₁ D.rep₁ D.rep₁ →ₗ[k] CellCarrier D.L D.repL D.repL :=
  (D.E₂.cellIncl D.repL D.repL).comp (cellCast D.restrict_repL.symm D.restrict_repL.symm).toLinearMap

theorem ιL_apply (z : CellCarrier D.L₁ D.rep₁ D.rep₁) :
    D.ιL z = D.E₂.cellIncl D.repL D.repL (cellCast D.restrict_repL.symm D.restrict_repL.symm z) := by
  rw [ιL, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

lemma ιL_mem_grading {n : ℤ} {z : CellCarrier D.L₁ D.rep₁ D.rep₁}
    (hz : z ∈ (cellRightModule _ _ _).grading n) : D.ιL z ∈ (cellRightModule _ D.repL D.repL).grading n := by
  rw [ιL_apply]
  exact D.E₂.cellIncl_mem_grading D.repL D.repL n _
    (cellCast_mem_grading D.restrict_repL.symm D.restrict_repL.symm hz)

lemma ιL_cellTotalD (z : CellCarrier D.L₁ D.rep₁ D.rep₁) :
    cellTotalD D.repL D.repL (D.ιL z) = D.ιL (cellTotalD _ _ z) := by
  rw [ιL_apply, ιL_apply, D.E₂.cellTotalD_incl, cellCast_cellTotalD]

lemma ιL_injective : Function.Injective D.ιL := fun a b h ↦ by
  rw [ιL_apply, ιL_apply] at h
  exact (cellCast D.restrict_repL.symm D.restrict_repL.symm).injective (D.E₂.cellIncl_injective _ _ h)

/-! ### Degrees of the cells -/

lemma L₁_deg_ge (g : D.L₁.G) : -1 ≤ D.L₁.deg g := by
  rcases g with (a | r) | h
  · change (-1 : ℤ) ≤ 0; norm_num
  · change (-1 : ℤ) ≤ -1; norm_num
  · change (-1 : ℤ) ≤ -1; norm_num

lemma L_deg_ge (g : D.L.G) : -2 ≤ D.L.deg g := by
  rcases g with g | w
  · have := D.L₁_deg_ge g
    change -2 ≤ D.L₁.deg g
    omega
  · change (-2 : ℤ) ≤ -2; norm_num

lemma L₁_shift_ne {B₁ B₂ : DifferentialGradedAlgebra.{u, u} k} {R₁ : MatrixRep D.L₁ B₁} {R₂ : MatrixRep D.L₁ B₂}
    {n : ℤ} (hn : n ≤ -3) (i : CellIdx D.L₁ R₁ R₂) : cellShift k i ≠ n := by
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
  · change (0 : ℤ) ≠ n; omega
  · have := D.L₁_deg_ge g
    change D.L₁.deg g - 1 ≠ n
    omega

lemma L_shift_ne {B₁ B₂ : DifferentialGradedAlgebra.{u, u} k} {R₁ : MatrixRep D.L B₁} {R₂ : MatrixRep D.L B₂}
    {n : ℤ} (hn : n ≤ -4) (i : CellIdx D.L R₁ R₂) : cellShift k i ≠ n := by
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
  · change (0 : ℤ) ≠ n; omega
  · have := D.L_deg_ge g
    change D.L.deg g - 1 ≠ n
    omega

lemma L_shift_ne_pos {B₁ B₂ : DifferentialGradedAlgebra.{u, u} k} {R₁ : MatrixRep D.L B₁}
    {R₂ : MatrixRep D.L B₂} {n : ℤ} (hn : 1 ≤ n) (i : CellIdx D.L R₁ R₂) : cellShift k i ≠ n := by
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
  · change (0 : ℤ) ≠ n; omega
  · have := D.L.deg_nonpos g
    change D.L.deg g - 1 ≠ n
    omega

/-- `L₁` has no reduced derivative in degree minus three. -/
lemma foxDelta_π₁_eq_zero {x : PathAlg k D.L₁.toFreeGradedQuiver} (hx : x ∈ PathAlg.grading (-2)) :
    foxDelta D.π₁ x = 0 :=
  D.lab₁.eq_zero_of_shift_ne (D.L₁_shift_ne (by norm_num : (-2 : ℤ) - 1 ≤ -3)) (foxDelta_mem_grading D.π₁ hx)

/-! ### Degree minus two -/

/-- The old cells of `L` are the cells of `L₁`. -/
def oldIdxL (n : ℤ) : ((D.E₂.restrictLabels D.repL D.repL D.labL).spec n).Idx ≃ (D.lab₁.spec n).Idx where
  toFun
    | ⟨Sum.inl ⟨v, _, _⟩, h⟩ => ⟨Sum.inl ⟨v, PUnit.unit, PUnit.unit⟩, h⟩
    | ⟨Sum.inr ⟨g, _, _⟩, h⟩ => ⟨Sum.inr ⟨g, PUnit.unit, PUnit.unit⟩, h⟩
  invFun
    | ⟨Sum.inl ⟨v, _, _⟩, h⟩ => ⟨Sum.inl ⟨v, PUnit.unit, PUnit.unit⟩, h⟩
    | ⟨Sum.inr ⟨g, _, _⟩, h⟩ => ⟨Sum.inr ⟨g, PUnit.unit, PUnit.unit⟩, h⟩
  left_inv := by rintro ⟨⟨v, ⟨⟩, ⟨⟩⟩ | ⟨g, ⟨⟩, ⟨⟩⟩, h⟩ <;> rfl
  right_inv := by rintro ⟨⟨v, ⟨⟩, ⟨⟩⟩ | ⟨g, ⟨⟩, ⟨⟩⟩, h⟩ <;> rfl

lemma oldIdxL_src (n : ℤ) (s : ((D.E₂.restrictLabels D.repL D.repL D.labL).spec n).Idx) :
    (D.lab₁.spec n).src (D.oldIdxL n s) = ((D.E₂.restrictLabels D.repL D.repL D.labL).spec n).src s := by
  rcases s with ⟨⟨v, _, _⟩ | ⟨g, _, _⟩, h⟩ <;> rfl

lemma oldIdxL_tgt (n : ℤ) (s : ((D.E₂.restrictLabels D.repL D.repL D.labL).spec n).Idx) :
    (D.lab₁.spec n).tgt (D.oldIdxL n s) = ((D.E₂.restrictLabels D.repL D.repL D.labL).spec n).tgt s := by
  rcases s with ⟨⟨v, _, _⟩ | ⟨g, _, _⟩, h⟩ <;> rfl

lemma isEmpty_newSpecL₂ :
    IsEmpty (D.E₂.newSpec D.repL D.repL (-2) D.labL.leftLabel D.labL.rightLabel).Idx :=
  ⟨fun x ↦ absurd x.2 (by change (-2 : ℤ) - 1 ≠ -2; norm_num)⟩

/-- Identify the old part of a degree of `L` with the cells of `L₁`. -/
def oldEquivL (n : ℤ) : ProjBimod (relationVertexIdempotents k) ((D.E₂.restrictLabels D.repL D.repL D.labL).spec n)
    ≃ₗ[relationEnv k] ProjBimod (relationVertexIdempotents k) (D.lab₁.spec n) :=
  ProjBimod.equivOfIdxEquiv (D.oldIdxL n) (D.oldIdxL_src n) (D.oldIdxL_tgt n)

/-- The degree minus two term of `L`. -/
def ρL₂ : ProjBimod (relationVertexIdempotents k) (D.labL.spec (-2)) ≃ₗ[relationEnv k]
    ProjBimod (relationVertexIdempotents k) ((relationDiagLabels k).spec (-2)) ×
      ProjBimod (relationVertexIdempotents k) D.H :=
  ((D.E₂.splitProj D.repL D.repL D.labL (-2)).trans
    ((ProjBimod.prodEmptyRight D.isEmpty_newSpecL₂).trans (D.oldEquivL (-2)))).trans D.ρ₁

theorem oldEquivL_ιL {n : ℤ} (y : (cellRightModule D.L₁ D.rep₁ D.rep₁).grading n) :
    D.oldEquivL n (D.E₂.splitProj D.repL D.repL D.labL n
      (D.labL.equiv n ⟨D.ιL y.1, D.ιL_mem_grading y.2⟩)).1 = D.lab₁.equiv n y := by
  refine ProjBimod.ext_val fun t ↦ ?_
  change (D.labL.equiv n ⟨D.ιL y.1, D.ιL_mem_grading y.2⟩
    ((D.E₂.splitIdx D.repL D.repL n D.labL.leftLabel D.labL.rightLabel).symm
      (Sum.inl ((D.oldIdxL n).symm t)))).1 = _
  rw [cellEnvelopeCoefficient_equiv, cellEnvelopeCoefficient_equiv]
  rcases t with ⟨⟨v, ⟨⟩, ⟨⟩⟩ | ⟨g, ⟨⟩, ⟨⟩⟩, ht⟩
  · exact (D.E₂.coeff_cellIncl_inl D.repL D.repL _ v PUnit.unit PUnit.unit).trans
      (cellEnvelopeCoefficient_cellCast D.restrict_repL.symm D.restrict_repL.symm
        (Sum.inl ⟨v, PUnit.unit, PUnit.unit⟩) (Sum.inl ⟨v, PUnit.unit, PUnit.unit⟩) HEq.rfl y.1)
  · exact (D.E₂.coeff_cellIncl_inr_inl D.repL D.repL _ g PUnit.unit PUnit.unit).trans
      (cellEnvelopeCoefficient_cellCast D.restrict_repL.symm D.restrict_repL.symm
        (Sum.inr ⟨g, PUnit.unit, PUnit.unit⟩) (Sum.inr ⟨g, PUnit.unit, PUnit.unit⟩) HEq.rfl y.1)

theorem ρL₂_ιL (y : (cellRightModule D.L₁ D.rep₁ D.rep₁).grading (-2)) :
    D.ρL₂ (D.labL.equiv (-2) ⟨D.ιL y.1, D.ιL_mem_grading y.2⟩) = D.ρ₁ (D.lab₁.equiv (-2) y) :=
  congrArg D.ρ₁ (D.oldEquivL_ιL y)

/-- The reduced cells of `L` in degree minus two attached to a relation term and
an element of `H`. -/
def cellOfL₂ (P : ProjBimod (relationVertexIdempotents k) ((relationDiagLabels k).spec (-2)) ×
    ProjBimod (relationVertexIdempotents k) D.H) : CellCarrier D.L D.repL D.repL :=
  ((D.labL.equiv (-2)).symm (D.ρL₂.symm P)).1

lemma cellOfL₂_mem (P) : D.cellOfL₂ P ∈ (cellRightModule D.L D.repL D.repL).grading (-2) :=
  ((D.labL.equiv (-2)).symm (D.ρL₂.symm P)).2

lemma cellOfL₂_neg (P) : D.cellOfL₂ (-P) = -D.cellOfL₂ P := by
  unfold cellOfL₂
  rw [map_neg, map_neg]
  rfl

lemma labL_equiv_cellOfL₂ (P) :
    D.labL.equiv (-2) ⟨D.cellOfL₂ P, D.cellOfL₂_mem P⟩ = D.ρL₂.symm P :=
  (D.labL.equiv (-2)).apply_symm_apply _

theorem ιL_cellOf₁ (P) : D.ιL (D.cellOf₁ P) = D.cellOfL₂ P := by
  have h := D.ρL₂_ιL ⟨D.cellOf₁ P, D.cellOf₁_mem P⟩
  rw [lab₁_equiv_cellOf₁, LinearEquiv.apply_symm_apply] at h
  have h' : D.labL.equiv (-2) ⟨D.ιL (D.cellOf₁ P), D.ιL_mem_grading (D.cellOf₁_mem P)⟩ =
      D.labL.equiv (-2) ⟨D.cellOfL₂ P, D.cellOfL₂_mem P⟩ := by
    rw [labL_equiv_cellOfL₂]
    exact (D.ρL₂.symm_apply_apply _).symm.trans (congrArg D.ρL₂.symm h)
  exact congrArg Subtype.val ((D.labL.equiv (-2)).injective h')

lemma cellOfL₂_injective : Function.Injective D.cellOfL₂ := fun P Q h ↦ by
  unfold cellOfL₂ at h
  exact D.ρL₂.symm.injective ((D.labL.equiv (-2)).symm.injective (Subtype.ext h))

lemma exists_cellOfL₂ {x : CellCarrier D.L D.repL D.repL}
    (hx : x ∈ (cellRightModule D.L D.repL D.repL).grading (-2)) : ∃ P, D.cellOfL₂ P = x :=
  ⟨D.ρL₂ (D.labL.equiv (-2) ⟨x, hx⟩), by
    unfold cellOfL₂
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]⟩

theorem cellTotalD_cellOfL₂_eq_zero_iff (P) :
    cellTotalD D.repL D.repL (D.cellOfL₂ P) = 0 ↔ P.1 ∈ relationProjectiveCycles k := by
  rw [← D.ιL_cellOf₁, ιL_cellTotalD, ← D.cellTotalD_cellOf₁_eq_zero_iff]
  constructor
  · intro h
    exact D.ιL_injective (h.trans (map_zero _).symm)
  · intro h
    rw [h, map_zero]

/-! ### Degree minus three -/

/-- The new cells of `L` in degree minus three are the summands of `W`. -/
def newIdxL : (D.E₂.newSpec D.repL D.repL (-3) D.labL.leftLabel D.labL.rightLabel).Idx ≃ D.W.Idx where
  toFun x := x.1.1
  invFun w := ⟨⟨w, PUnit.unit, PUnit.unit⟩, show (-2 : ℤ) - 1 = -3 by norm_num⟩
  left_inv := by rintro ⟨⟨w, ⟨⟩, ⟨⟩⟩, _⟩; rfl
  right_inv _ := rfl

lemma isEmpty_oldSpecL₃ : IsEmpty ((D.E₂.restrictLabels D.repL D.repL D.labL).spec (-3)).Idx :=
  ⟨fun x ↦ D.L₁_shift_ne (le_refl _) x.1 x.2⟩

/-- The degree minus three term of `L`. -/
def ρL₃ : ProjBimod (relationVertexIdempotents k) (D.labL.spec (-3)) ≃ₗ[relationEnv k]
    ProjBimod (relationVertexIdempotents k) D.W :=
  (D.E₂.splitProj D.repL D.repL D.labL (-3)).trans
    ((ProjBimod.prodEmptyLeft D.isEmpty_oldSpecL₃).trans
      (ProjBimod.equivOfIdxEquiv D.newIdxL (fun _ ↦ rfl) (fun _ ↦ rfl)))

theorem ρL₃_apply (y : ProjBimod (relationVertexIdempotents k) (D.labL.spec (-3))) (w : D.W.Idx) :
    (D.ρL₃ y w).1 =
      (y ((D.E₂.splitIdx D.repL D.repL (-3) D.labL.leftLabel D.labL.rightLabel).symm
        (Sum.inr (D.newIdxL.symm w)))).1 := rfl

/-- The pure cell of a generator of `W`. -/
abbrev wCell (w : D.W.Idx) : CellCarrier D.L D.repL D.repL :=
  cell1 (R_L := D.repL) (R_R := D.repL) (Sum.inr w) PUnit.unit PUnit.unit
    ((relationVertexIdempotents k).e (D.W.src w)) ((relationVertexIdempotents k).e (D.W.tgt w))

lemma wCell_mem (w : D.W.Idx) : D.wCell w ∈ (cellRightModule D.L D.repL D.repL).grading (-3) :=
  cell1_mem_grading_degreeZero k D.repL D.repL (Sum.inr w) PUnit.unit PUnit.unit _ _

theorem ρL₃_wCell (w : D.W.Idx) :
    D.ρL₃ (D.labL.equiv (-3) ⟨D.wCell w, D.wCell_mem w⟩) = ProjBimod.basisGen D.W w := by
  refine ProjBimod.ext_val fun w' ↦ ?_
  rw [ρL₃_apply, cellEnvelopeCoefficient_equiv]
  by_cases hw : w' = w
  · subst w'
    change cellEnvelopeCoefficient k D.repL D.repL (Sum.inr ⟨Sum.inr w, PUnit.unit, PUnit.unit⟩) (D.wCell w) = _
    rw [cellEnvelopeCoefficient_cell1, ProjBimod.basisGen_self_val, D.repL_idem, D.repL_idem]
    change ((relationVertexIdempotents k).e (D.W.src w) * (relationVertexIdempotents k).e (D.W.src w)) ⊗ₜ[k]
      MulOpposite.op ((relationVertexIdempotents k).e (D.W.tgt w) * (relationVertexIdempotents k).e (D.W.tgt w)) = _
    rw [(relationVertexIdempotents k).e_mul_self, (relationVertexIdempotents k).e_mul_self]
    rfl
  · refine (cellEnvelopeCoefficient_cell1_ne k D.repL D.repL _ _ _ _ _ _ ?_).trans ?_
    · intro e
      exact hw (Sum.inr.inj (Sigma.mk.inj_iff.mp (Sum.inr.inj e)).1)
    · exact (ProjBimod.basisGen_ne_val _ hw).symm

/-- The reduced cells of `L` in degree minus three attached to an element of `W`. -/
def cellOfL₃ (c : ProjBimod (relationVertexIdempotents k) D.W) : CellCarrier D.L D.repL D.repL :=
  ((D.labL.equiv (-3)).symm (D.ρL₃.symm c)).1

lemma cellOfL₃_mem (c) : D.cellOfL₃ c ∈ (cellRightModule D.L D.repL D.repL).grading (-3) :=
  ((D.labL.equiv (-3)).symm (D.ρL₃.symm c)).2

lemma labL_equiv_cellOfL₃ (c) :
    D.labL.equiv (-3) ⟨D.cellOfL₃ c, D.cellOfL₃_mem c⟩ = D.ρL₃.symm c :=
  (D.labL.equiv (-3)).apply_symm_apply _

lemma cellOfL₃_injective : Function.Injective D.cellOfL₃ := fun P Q h ↦ by
  unfold cellOfL₃ at h
  exact D.ρL₃.symm.injective ((D.labL.equiv (-3)).symm.injective (Subtype.ext h))

lemma exists_cellOfL₃ {x : CellCarrier D.L D.repL D.repL}
    (hx : x ∈ (cellRightModule D.L D.repL D.repL).grading (-3)) : ∃ c, D.cellOfL₃ c = x :=
  ⟨D.ρL₃ (D.labL.equiv (-3) ⟨x, hx⟩), by
    unfold cellOfL₃
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]⟩

lemma cellOfL₃_basisGen (w : D.W.Idx) : D.cellOfL₃ (ProjBimod.basisGen D.W w) = D.wCell w := by
  rw [← D.ρL₃_wCell w]
  unfold cellOfL₃
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- Elements supported at a pair of vertices give cells supported there. -/
theorem cellOfL₃_corner (c) (u v : Vertex) (hc : (relationVertexIdempotents k).ePair u v • c = c) :
    cellOuterAct k (D.πL.toAlgebraHom (PathAlg.e u)) (D.πL.toAlgebraHom (PathAlg.e v)) (D.cellOfL₃ c) =
      D.cellOfL₃ c := by
  have h := D.labL.equiv_smul (-3) ((relationVertexIdempotents k).e u) ((relationVertexIdempotents k).e v)
    ⟨D.cellOfL₃ c, D.cellOfL₃_mem c⟩
  rw [labL_equiv_cellOfL₃] at h
  change _ = (relationVertexIdempotents k).ePair u v • D.ρL₃.symm c at h
  rw [← map_smul, hc, ← D.labL_equiv_cellOfL₃ c] at h
  rw [D.πL_e, D.πL_e]
  exact congrArg Subtype.val ((D.labL.equiv (-3)).injective h)

/-- The differential of the pure cell of a generator of `W`. -/
theorem cellTotalD_wCell (w : D.W.Idx) :
    cellTotalD D.repL D.repL (D.wCell w) = -D.cellOfL₂ (D.wTarget w) := by
  refine (cellTotalD_degreeZero_neg_gen k D.repL D.repL (Sum.inr w) (by change (-2 : ℤ) ≠ 0; norm_num)
    PUnit.unit PUnit.unit _ _).trans ?_
  rw [D.repL_idem, D.repL_idem]
  change -cellOuterAct k ((relationVertexIdempotents k).e (D.W.src w) * (relationVertexIdempotents k).e (D.W.src w))
    ((relationVertexIdempotents k).e (D.W.tgt w) * (relationVertexIdempotents k).e (D.W.tgt w))
    (cellDeriv D.repL D.repL (D.W.src w) (D.W.tgt w) PUnit.unit PUnit.unit (D.E₂.incl (D.wDiff w))) = _
  rw [(relationVertexIdempotents k).e_mul_self, (relationVertexIdempotents k).e_mul_self]
  have hidem := cellDeriv_outer_idem D.repL D.repL (D.W.src w) (D.W.tgt w) PUnit.unit PUnit.unit
    (D.E₂.incl (D.wDiff w))
  rw [D.repL_idem, D.repL_idem] at hidem
  rw [show cellOuterAct k ((relationVertexIdempotents k).e (D.W.src w)) ((relationVertexIdempotents k).e (D.W.tgt w))
      (cellDeriv D.repL D.repL (D.W.src w) (D.W.tgt w) PUnit.unit PUnit.unit (D.E₂.incl (D.wDiff w))) = _ from hidem, D.E₂.cellDeriv_incl]
  congr 1
  rw [← D.ιL_cellOf₁, ← D.wDiff_spec w |>.2.2.2, foxDelta_of_mem_corner D.π₁ (D.wDiff_spec w).1]
  change _ = D.E₂.cellIncl _ _ (cellCast _ _ _)
  congr 1
  exact (cellCast_cellDeriv (T := D.L₁) D.restrict_repL.symm D.restrict_repL.symm (D.W.src w) (D.W.tgt w)
    PUnit.unit PUnit.unit PUnit.unit PUnit.unit HEq.rfl HEq.rfl (D.wDiff w)).symm

/-- The differential from degree minus three to degree minus two of `L`, on projectives. -/
def dL : ProjBimod (relationVertexIdempotents k) D.W →ₗ[relationEnv k]
    ProjBimod (relationVertexIdempotents k) ((relationDiagLabels k).spec (-2)) ×
      ProjBimod (relationVertexIdempotents k) D.H :=
  D.ρL₂.toLinearMap.comp ((projD D.labL (-3) (-2) (by norm_num)).comp D.ρL₃.symm.toLinearMap)

/-- The second differential of the block elimination, ordered as relation term and `H` term. -/
def d₂Swap : ProjBimod (relationVertexIdempotents k) D.W →ₗ[relationEnv k]
    ProjBimod (relationVertexIdempotents k) ((relationDiagLabels k).spec (-2)) ×
      ProjBimod (relationVertexIdempotents k) D.H :=
  LinearMap.prod ((relationProjectiveCycles k).subtype.comp ((LinearMap.snd _ _ _).comp D.d₂))
    ((LinearMap.fst _ _ _).comp D.d₂)

theorem dL_eq : D.dL = D.d₂Swap := by
  refine ProjBimod.linearMap_ext fun w ↦ ?_
  change D.ρL₂ (projD D.labL (-3) (-2) _ (D.ρL₃.symm (ProjBimod.basisGen D.W w))) = _
  rw [← D.ρL₃_wCell w, LinearEquiv.symm_apply_apply, projD_apply]
  have h : cellDIn k D.repL D.repL (-3) (-2) (by norm_num) ⟨D.wCell w, D.wCell_mem w⟩ =
      ⟨D.cellOfL₂ (-D.wTarget w), D.cellOfL₂_mem _⟩ := by
    refine Subtype.ext ?_
    change cellTotalD D.repL D.repL (D.wCell w) = _
    exact (D.cellTotalD_wCell w).trans (D.cellOfL₂_neg _).symm
  rw [h, labL_equiv_cellOfL₂, LinearEquiv.apply_symm_apply, D.ρL₃_wCell w]
  refine Prod.ext ?_ ?_
  · change -(-(D.result.θ (ProjBimod.basisGen D.W w)).1.1) = ((D.θ' (ProjBimod.basisGen D.W w)).1).1
    rw [neg_neg]
    rfl
  · change -(-D.result.D₀ (ProjBimod.basisGen D.W w)) = D.D₀' (ProjBimod.basisGen D.W w)
    rw [neg_neg]
    rfl

/-- The differential of an attached cell in degree minus three. -/
theorem cellTotalD_cellOfL₃ (c) : cellTotalD D.repL D.repL (D.cellOfL₃ c) = D.cellOfL₂ (D.d₂Swap c) := by
  have h := projD_apply D.labL (-3) (-2) (by norm_num) ⟨D.cellOfL₃ c, D.cellOfL₃_mem c⟩
  have h₂ : D.dL c = D.d₂Swap c := LinearMap.congr_fun D.dL_eq c
  change D.ρL₂ (projD D.labL (-3) (-2) _ (D.ρL₃.symm c)) = _ at h₂
  rw [← D.labL_equiv_cellOfL₃ c, h] at h₂
  have h₃ : D.labL.equiv (-2) (cellDIn k D.repL D.repL (-3) (-2) (by norm_num) ⟨D.cellOfL₃ c, D.cellOfL₃_mem c⟩) =
      D.labL.equiv (-2) ⟨D.cellOfL₂ (D.d₂Swap c), D.cellOfL₂_mem _⟩ := by
    rw [labL_equiv_cellOfL₂, ← h₂, LinearEquiv.symm_apply_apply]
  exact congrArg Subtype.val ((D.labL.equiv (-2)).injective h₃)

end RelationBlockData

end GorensteinSymmetry.Part23
