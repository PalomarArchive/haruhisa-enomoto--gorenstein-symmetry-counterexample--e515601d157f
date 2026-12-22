module

public import GorensteinSymmetry.Part23.FinalAlgebraL

/-! # Substitutes for the generators of `W`

For each generator of `W` and each pair of copies we choose a corner element
of `L` in degree minus two whose differential is the substituted differential
of the generator, and whose reduced derivative is the cell of the first
projection of the block elimination. Together with the substitutes of `L₁`
they give a dg matrix substitution of `L`. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1 DifferentialGradedAlgebra FoxReduction

universe u

variable {k : Type u} [Field k]

/-- Entries of a substitution lie in the corner of their copies. -/
theorem DGMatrixSubst.evalEntry_mem_corner {T : FreeGradedQuiverDGA k} (S : DGMatrixSubst T) (u v : T.V)
    (α : CopyIdx T S.mult u) (β : CopyIdx T S.mult v) (x : PathAlg k T.toFreeGradedQuiver) :
    S.toMatrixRep.evalEntry u v α β x ∈ PathAlg.corner (k := k) (Q := T.toFreeGradedQuiver) α.1 β.1 := by
  have h₁ := S.toMatrixRep.evalEntry_idem_left u v α β x
  have h₂ := S.toMatrixRep.evalEntry_idem_right u v α β x
  rw [← h₁, ← h₂, ← mul_assoc]
  exact PathAlg.e_mul_mul_e_mem_corner α.1 β.1 _

namespace RelationBlockData

variable (D : RelationBlockData k)

/-- The term of `W` that the substitute of a generator of `W` must reach. -/
def wSubTarget (w : D.W.Idx) (α : RelationCopyIdx (D.W.src w)) (β : RelationCopyIdx (D.W.tgt w)) :
    ProjBimod (relationVertexIdempotents k) D.W :=
  D.projX (ProjBimod.basisGen _ (D.wGammaIdx w α β))

lemma wSubTarget_corner (w : D.W.Idx) (α : RelationCopyIdx (D.W.src w)) (β : RelationCopyIdx (D.W.tgt w)) :
    (relationVertexIdempotents k).ePair α.1 β.1 • D.wSubTarget w α β = D.wSubTarget w α β := by
  unfold wSubTarget
  rw [← map_smul]
  exact congrArg D.projX
    (ProjBimod.ePair_smul_basisGen (E := relationVertexIdempotents k) (D.W.gamma m₀) (D.wGammaIdx w α β))

/-- The substituted differential of a generator of `W` at a pair of copies. -/
abbrev wEntry (w : D.W.Idx) (α : RelationCopyIdx (D.W.src w)) (β : RelationCopyIdx (D.W.tgt w)) :
    PathAlg k D.L₁.toFreeGradedQuiver :=
  D.S₁.toMatrixRep.evalEntry (D.W.src w) (D.W.tgt w) α β (D.wDiff w)

lemma wEntry_corner (w : D.W.Idx) (α : RelationCopyIdx (D.W.src w)) (β : RelationCopyIdx (D.W.tgt w)) :
    D.wEntry w α β ∈ PathAlg.corner (k := k) (Q := D.L₁.toFreeGradedQuiver) α.1 β.1 :=
  D.S₁.evalEntry_mem_corner _ _ α β _

lemma wEntry_mem (w : D.W.Idx) (α : RelationCopyIdx (D.W.src w)) (β : RelationCopyIdx (D.W.tgt w)) :
    D.wEntry w α β ∈ PathAlg.grading (k := k) (Q := D.L₁.toFreeGradedQuiver) (-1) :=
  D.S₁.toMatrixRep.evalEntry_mem (D.W.src w) (D.W.tgt w) α β (n := -1) (x := D.wDiff w) (D.wDiff_spec w).2.1

lemma wEntry_d (w : D.W.Idx) (α : RelationCopyIdx (D.W.src w)) (β : RelationCopyIdx (D.W.tgt w)) :
    D.L₁.d (D.wEntry w α β) = 0 := by
  have h := D.S₁.toMatrixRep.evalEntry_d (D.W.src w) (D.W.tgt w) α β (D.wDiff w)
  change D.L₁.toDGA.d (D.wEntry w α β) = 0
  refine h.trans ?_
  change D.S₁.toMatrixRep.evalEntry (D.W.src w) (D.W.tgt w) α β (D.L₁.d (D.wDiff w)) = 0
  rw [(D.wDiff_spec w).2.2.1, map_zero]

/-- The reduced derivative of the substituted differential of a generator of `W`. -/
theorem wEntry_foxDelta (w : D.W.Idx) (α : RelationCopyIdx (D.W.src w)) (β : RelationCopyIdx (D.W.tgt w)) :
    foxDelta D.π₁ (D.wEntry w α β) = -D.cellOf₁ (D.d₂Swap (D.wSubTarget w α β)) := by
  rw [foxDelta_of_mem_corner D.π₁ (D.wEntry_corner w α β)]
  have h₁ := D.S₁.diagComparisonLin_cellDeriv D.π₁ D.π₁ (D.W.src w) (D.W.tgt w) α β (D.wDiff w)
  refine h₁.symm.trans ?_
  have h₂ := D.cellDeriv_wDiff w α β
  refine (congrArg D.f₁ h₂).trans ?_
  refine (D.f₁_cellOfΓ₁ _).trans ?_
  rw [← cellOf₁_neg]
  congr 1
  set bg := ProjBimod.basisGen (E := relationVertexIdempotents k) (D.W.gamma m₀) (D.wGammaIdx w α β)
  refine (D.Φ₁_cycle (-(relationGammaCycleLift k (D.J.subtype.comp D.θ') bg)) _).trans ?_
  have hP : (-(relationOrdinarySubst k).gammaMap D.D₀' bg,
      D.eqv (-(relationGammaCycleLift k (D.J.subtype.comp D.θ') bg))) = -D.d₁ bg :=
    Prod.ext rfl (show D.eqv (-(relationGammaCycleLift k (D.J.subtype.comp D.θ') bg)) =
      -D.eqv (relationGammaCycleLift k (D.J.subtype.comp D.θ') bg) from map_neg D.eqv _)
  rw [hP, map_neg D.projY, projY_d₁]
  rfl

/-- A substitute for a generator of `W` at a pair of copies exists. -/
theorem exists_wSub (w : D.W.Idx) (α : RelationCopyIdx (D.W.src w)) (β : RelationCopyIdx (D.W.tgt w)) :
    ∃ s ∈ PathAlg.corner (k := k) (Q := D.L.toFreeGradedQuiver) α.1 β.1,
      s ∈ PathAlg.grading (k := k) (Q := D.L.toFreeGradedQuiver) (-2) ∧
      D.L.d s = D.E₂.incl (D.wEntry w α β) ∧ foxDelta D.πL s = D.cellOfL₃ (D.wSubTarget w α β) := by
  obtain ⟨X, hXc, hX, hXf⟩ := exists_corner_foxDelta D.isH0Quotient_πL D.labL (n := -3) (by norm_num)
    (by norm_num) α.1 β.1 (D.cellOfL₃_mem _) (D.cellOfL₃_corner _ α.1 β.1 (D.wSubTarget_corner w α β))
  have hX' : X ∈ PathAlg.grading (k := k) (Q := D.L.toFreeGradedQuiver) (-2) := by
    have h : (-3 : ℤ) + 1 = -2 := by norm_num
    rw [h] at hX
    exact hX
  have hdX : D.L.d X ∈ PathAlg.grading (k := k) (Q := D.L.toFreeGradedQuiver) (-1) := by
    have h := D.L.toDGA.d_mem (-2) X hX'
    have h' : (-2 : ℤ) + 1 = -1 := by norm_num
    rw [h'] at h
    exact h
  set y := D.wEntry w α β with hy
  set z := D.E₂.incl y - D.L.d X with hz_def
  have hz : z ∈ PathAlg.grading (k := k) (Q := D.L.toFreeGradedQuiver) (-1) :=
    Submodule.sub_mem _ (D.E₂.incl_mem_grading _ _ (D.wEntry_mem w α β)) hdX
  have hzi : D.E₂.incl (D.E₂.retr z) = z :=
    D.E₂.incl_retr_of_mem (n := -1) (fun x ↦ by change (-2 : ℤ) < -1; norm_num) z hz
  have hz₁ : D.E₂.retr z ∈ PathAlg.grading (k := k) (Q := D.L₁.toFreeGradedQuiver) (-1) :=
    D.E₂.retr_mem_grading _ _ hz
  have hddX : D.L.d (D.L.d X) = 0 := LinearMap.congr_fun D.L.toDGA.d_comp_d X
  have hdz : D.L.d z = 0 := by
    rw [hz_def, map_sub, hddX, sub_zero]
    change D.E₂.toDGA.d (D.E₂.incl y) = 0
    rw [D.E₂.toDGA_d_incl, hy, D.wEntry_d w α β, map_zero]
  have hdz₁ : D.L₁.d (D.E₂.retr z) = 0 := by
    rw [← D.E₂.retr_incl (D.L₁.d (D.E₂.retr z))]
    rw [← D.E₂.toDGA_d_incl, hzi]
    change D.E₂.retr (D.L.d z) = 0
    rw [hdz, map_zero]
  have hfX : foxDelta D.πL (D.L.d X) = -D.cellOfL₂ (D.d₂Swap (D.wSubTarget w α β)) := by
    have h := cellTotalD_foxDelta_of_ne D.πL (by norm_num : (-2 : ℤ) ≠ 0) hX'
    rw [hXf, cellTotalD_cellOfL₃] at h
    rw [← neg_neg (foxDelta D.πL (D.L.d X)), ← h]
  have hfz : foxDelta D.πL z = 0 := by
    rw [hz_def, map_sub, hfX, D.E₂.foxDelta_incl, ← ιL_apply, hy, wEntry_foxDelta, map_neg, ιL_cellOf₁, sub_neg_eq_add,
      neg_add_cancel]
  have hfz₁ : foxDelta D.π₁ (D.E₂.retr z) = 0 := by
    refine D.ιL_injective ?_
    rw [map_zero, ιL_apply, ← D.E₂.foxDelta_incl, hzi, hfz]
  obtain ⟨c₁, hc₁, hdc₁⟩ := exists_boundary_of_foxDelta D.isH0Quotient_π₁ hz₁ hdz₁ hfz₁
  have hc₁' : D.E₂.incl c₁ ∈ PathAlg.grading (k := k) (Q := D.L.toFreeGradedQuiver) (-2) :=
    D.E₂.incl_mem_grading _ _ hc₁
  have hcorner : PathAlg.e (k := k) (Q := D.L.toFreeGradedQuiver) α.1 * z *
      PathAlg.e (k := k) (Q := D.L.toFreeGradedQuiver) β.1 = z := by
    have hyc := D.E₂.incl_mem_corner _ (D.wEntry_corner w α β)
    have h₁ : PathAlg.e (k := k) (Q := D.L.toFreeGradedQuiver) α.1 * D.E₂.incl y *
        PathAlg.e (k := k) (Q := D.L.toFreeGradedQuiver) β.1 = D.E₂.incl y := by
      rw [PathAlg.e_mul_of_mem_corner hyc, PathAlg.mul_e_of_mem_corner hyc]
    have hXe : PathAlg.e (k := k) (Q := D.L.toFreeGradedQuiver) α.1 * X *
        PathAlg.e (k := k) (Q := D.L.toFreeGradedQuiver) β.1 = X := by
      rw [PathAlg.e_mul_of_mem_corner hXc, PathAlg.mul_e_of_mem_corner hXc]
    have h₂ : PathAlg.e (k := k) (Q := D.L.toFreeGradedQuiver) α.1 * D.L.d X *
        PathAlg.e (k := k) (Q := D.L.toFreeGradedQuiver) β.1 = D.L.d X := by
      rw [← d_e_mul_mul_e α.1 β.1 hX', hXe]
    rw [hz_def, mul_sub, sub_mul, h₁, h₂]
  have hd : D.L.d (X + PathAlg.e (k := k) (Q := D.L.toFreeGradedQuiver) α.1 * D.E₂.incl c₁ *
      PathAlg.e (k := k) (Q := D.L.toFreeGradedQuiver) β.1) = D.E₂.incl y := by
    rw [map_add, d_e_mul_mul_e α.1 β.1 hc₁']
    change D.L.d X + PathAlg.e α.1 * D.E₂.toDGA.d (D.E₂.incl c₁) * PathAlg.e β.1 = _
    rw [D.E₂.toDGA_d_incl, hdc₁, hzi, hcorner, hz_def, add_sub_cancel]
  have hf : foxDelta D.πL (X + PathAlg.e (k := k) (Q := D.L.toFreeGradedQuiver) α.1 * D.E₂.incl c₁ *
      PathAlg.e (k := k) (Q := D.L.toFreeGradedQuiver) β.1) = D.cellOfL₃ (D.wSubTarget w α β) := by
    rw [map_add, foxDelta_e_mul_mul_e, D.E₂.foxDelta_incl, ← ιL_apply, D.foxDelta_π₁_eq_zero hc₁, map_zero]
    exact (congrArg (foxDelta D.πL X + ·) (map_zero (cellOuterLinear k (R₁ := D.repL) (R₂ := D.repL)
      (D.πL.toAlgebraHom (PathAlg.e α.1)) (D.πL.toAlgebraHom (PathAlg.e β.1))))).trans ((add_zero _).trans hXf)
  have hc : PathAlg.e (k := k) (Q := D.L.toFreeGradedQuiver) α.1 * D.E₂.incl c₁ *
      PathAlg.e (k := k) (Q := D.L.toFreeGradedQuiver) β.1 ∈
        PathAlg.corner (k := k) (Q := D.L.toFreeGradedQuiver) α.1 β.1 :=
    PathAlg.e_mul_mul_e_mem_corner (T := D.L) α.1 β.1 (D.E₂.incl c₁)
  have hg : PathAlg.e (k := k) (Q := D.L.toFreeGradedQuiver) α.1 * D.E₂.incl c₁ *
      PathAlg.e (k := k) (Q := D.L.toFreeGradedQuiver) β.1 ∈
        PathAlg.grading (k := k) (Q := D.L.toFreeGradedQuiver) (-2) :=
    e_mul_mul_e_mem_grading (T := D.L) α.1 β.1 hc₁'
  refine ⟨X + PathAlg.e (k := k) (Q := D.L.toFreeGradedQuiver) α.1 * D.E₂.incl c₁ *
      PathAlg.e (k := k) (Q := D.L.toFreeGradedQuiver) β.1, ?_, ?_, hd, hf⟩
  · exact (PathAlg.corner (k := k) (Q := D.L.toFreeGradedQuiver) α.1 β.1).add_mem hXc hc
  · exact (PathAlg.grading (k := k) (Q := D.L.toFreeGradedQuiver) (-2)).add_mem hX' hg

/-- The substitute of a generator of `W` at a pair of copies. -/
def wSub (w : D.W.Idx) (α : RelationCopyIdx (D.W.src w)) (β : RelationCopyIdx (D.W.tgt w)) :
    PathAlg k D.L.toFreeGradedQuiver :=
  (D.exists_wSub w α β).choose

lemma wSub_spec (w : D.W.Idx) (α : RelationCopyIdx (D.W.src w)) (β : RelationCopyIdx (D.W.tgt w)) :
    D.wSub w α β ∈ PathAlg.corner (k := k) (Q := D.L.toFreeGradedQuiver) α.1 β.1 ∧
      D.wSub w α β ∈ PathAlg.grading (k := k) (Q := D.L.toFreeGradedQuiver) (-2) ∧
      D.L.d (D.wSub w α β) = D.E₂.incl (D.wEntry w α β) ∧
      foxDelta D.πL (D.wSub w α β) = D.cellOfL₃ (D.wSubTarget w α β) := by
  unfold wSub
  exact (D.exists_wSub w α β).choose_spec

/-- The substitution data of the generators of `W`. -/
def substW : D.E₂.SubstData D.S₁ where
  s := D.wSub
  s_corner w α β := (D.wSub_spec w α β).1
  s_deg w α β := (D.wSub_spec w α β).2.1
  s_d w α β := (D.wSub_spec w α β).2.2.1

/-- The dg matrix substitution of the final algebra. -/
abbrev S_L : DGMatrixSubst D.L := D.E₂.extendSubst D.S₁ D.substW

end RelationBlockData

end GorensteinSymmetry.Part23
