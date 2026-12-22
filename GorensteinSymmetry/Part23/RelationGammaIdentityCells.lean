module

public import GorensteinSymmetry.Part23.RelationIdentitySubmodule
public import GorensteinSymmetry.Part23.ReducedGammaDerivative

/-! # Cells giving the substituted relation identities -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1
open scoped TensorProduct BigOperators

universe u

variable (k : Type u) [Field k]

private abbrev R := relationReducedRep
private abbrev G := relationGammaRep
private abbrev GammaTerm (k : Type u) [Field k] :=
  (cellRightModule (relationDGA k) (G k) (G k)).grading (-2)

private def gammaIdentityTerm {u w : Vertex} (α : RelationCopyIdx u) (β : RelationCopyIdx w)
    (t : RelTerm u w) : GammaTerm k :=
  ∑ γ : RelationCopyIdx t.1.src, ∑ δ : RelationCopyIdx t.1.tgt,
    relationGammaPureCell k t.1 γ δ
      ((G k).evalPath (relationOrdinaryPath t.2.2) α γ)
      ((G k).evalPath (relationOrdinaryPath t.2.1) δ β)

/-- A substituted expression sums over the two intermediate matrix copies
of each relation occurrence. -/
def relationGammaIdentityCell {u w : Vertex} (α : RelationCopyIdx u) (β : RelationCopyIdx w) :
    RelExpr k u w →ₗ[k] (cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading (-2) :=
  Finsupp.linearCombination k (gammaIdentityTerm k α β)

private theorem ordinaryIdentityTerm_coeff {u w : Vertex} (t : RelTerm u w) (r : ARel) :
    cellEnvelopeCoefficient k (R k) (R k) (Sum.inr ⟨Sum.inr r, PUnit.unit, PUnit.unit⟩)
      (relationPureCell k t.1
        ((relationIdemRegularVec k u).1 * relationH0Poly k (PathPoly.ofPath t.2.2))
        (relationH0Poly k (PathPoly.ofPath t.2.1) * (relationIdemLeftVec k w).1)).1 =
      if t.1 = r then relationH0Poly k (PathPoly.ofPath t.2.2) ⊗ₜ[k]
        MulOpposite.op (relationH0Poly k (PathPoly.ofPath t.2.1)) else 0 := by
  classical
  by_cases h : t.1 = r
  · subst r
    rw [ite_eq_left rfl, cellEnvelopeCoefficient_cell1, relationReducedRep_idem k t.1.src,
      relationReducedRep_idem k t.1.tgt]
    change ((relationVertex k u * relationH0Poly k (PathPoly.ofPath t.2.2)) * relationVertex k t.1.src) ⊗ₜ[k]
      MulOpposite.op (relationVertex k t.1.tgt * (relationH0Poly k (PathPoly.ofPath t.2.1) * relationVertex k w)) = _
    rw [relationVertex_mul_path, relationPath_mul_vertex, relationPath_mul_vertex, relationVertex_mul_path]
  · rw [ite_eq_right h]
    apply cellEnvelopeCoefficient_cell1_ne
    intro he
    exact h (Sum.inr.inj ((Sigma.mk.inj_iff.mp (Sum.inr.inj he)).1)).symm

private theorem gammaIdentityTerm_coeff_own {u w : Vertex} (α : RelationCopyIdx u) (β : RelationCopyIdx w)
    (t : RelTerm u w) (γ : RelationCopyIdx t.1.src) (δ : RelationCopyIdx t.1.tgt) :
    cellEnvelopeCoefficient k (G k) (G k) (Sum.inr ⟨Sum.inr t.1, γ, δ⟩)
      (gammaIdentityTerm k α β t).1 =
      (G k).evalPath (relationOrdinaryPath t.2.2) α γ ⊗ₜ[k]
        MulOpposite.op ((G k).evalPath (relationOrdinaryPath t.2.1) δ β) := by
  classical
  let C := cellEnvelopeCoefficient k (G k) (G k) (Sum.inr ⟨Sum.inr t.1, γ, δ⟩)
  change (C.comp ((cellRightModule (relationDGA k) (G k) (G k)).grading (-2)).subtype) (∑ a, ∑ b, _) = _
  simp only [map_sum]
  rw [Finset.sum_eq_single γ]
  · rw [Finset.sum_eq_single δ]
    · change cellEnvelopeCoefficient k (G k) (G k) (Sum.inr ⟨Sum.inr t.1, γ, δ⟩)
        (cell1 (R_L := G k) (R_R := G k) (Sum.inr t.1) γ δ _ _) = _
      refine (cellEnvelopeCoefficient_cell1 k (G k) (G k) (Sum.inr t.1) γ δ _ _).trans ?_
      exact congrArg₂ (fun a b : RelationH0 k ↦ a ⊗ₜ[k] MulOpposite.op b)
        ((G k).evalPath_idem_right (relationOrdinaryPath t.2.2) α γ)
        ((G k).evalPath_idem_left (relationOrdinaryPath t.2.1) δ β)
    · intro b _ hb
      apply cellEnvelopeCoefficient_cell1_ne
      intro h
      exact hb ((Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2.eq |> Prod.mk.inj |>.2).symm
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    apply cellEnvelopeCoefficient_cell1_ne
    intro h
    exact ha ((Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2.eq |> Prod.mk.inj |>.1).symm
  · simp

private theorem gammaIdentityTerm_coeff {u w : Vertex} (α : RelationCopyIdx u) (β : RelationCopyIdx w)
    (t : RelTerm u w) (r : ARel) (γ : RelationCopyIdx r.src) (δ : RelationCopyIdx r.tgt) :
    cellEnvelopeCoefficient k (G k) (G k) (Sum.inr ⟨Sum.inr r, γ, δ⟩)
      (gammaIdentityTerm k α β t).1 =
      (relationOrdinarySubst k).gammaEnv
        (cellEnvelopeCoefficient k (R k) (R k) (Sum.inr ⟨Sum.inr r, PUnit.unit, PUnit.unit⟩)
          (relationPureCell k t.1
            ((relationIdemRegularVec k u).1 * relationH0Poly k (PathPoly.ofPath t.2.2))
            (relationH0Poly k (PathPoly.ofPath t.2.1) * (relationIdemLeftVec k w).1)).1)
        (relationFullCoordOfCopy u α, relationFullCoordOfCopy w β)
        (relationFullCoordOfCopy r.src γ, relationFullCoordOfCopy r.tgt δ) := by
  classical
  rw [ordinaryIdentityTerm_coeff]
  by_cases h : t.1 = r
  · subst r
    rw [ite_eq_left rfl, gammaIdentityTerm_coeff_own, MatrixSubst.gammaEnv_tmul]
    have pathEntry {a b : Vertex} (p : CPath m₀ a b) (x : RelationCopyIdx a) (y : RelationCopyIdx b) :
        (relationOrdinarySubst k).F (relationH0Poly k (PathPoly.ofPath p))
          (relationFullCoordOfCopy a x) (relationFullCoordOfCopy b y) =
          (G k).evalPath (relationOrdinaryPath p) x y := by
      rw [← relationReduced_evalPath_ordinary]
      exact relationOrdinarySubst_evalPath k (relationOrdinaryPath p) (degree_relationOrdinaryPath p) x y
    rw [pathEntry t.2.2, pathEntry t.2.1]
  · rw [ite_eq_right h, map_zero]
    let C := cellEnvelopeCoefficient k (G k) (G k) (Sum.inr ⟨Sum.inr r, γ, δ⟩)
    change (C.comp ((cellRightModule (relationDGA k) (G k) (G k)).grading (-2)).subtype) (∑ a, ∑ b, _) = 0
    simp only [map_sum]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    apply cellEnvelopeCoefficient_cell1_ne
    intro he
    exact h (Sum.inr.inj ((Sigma.mk.inj_iff.mp (Sum.inr.inj he)).1)).symm

/-- Ordinary substitution of the coefficients of an expression gives the
coefficients of its substituted cell. -/
theorem relationGammaIdentityCell_coeff {u w : Vertex} (E : RelExpr k u w)
    (α : RelationCopyIdx u) (β : RelationCopyIdx w) (r : ARel)
    (γ : RelationCopyIdx r.src) (δ : RelationCopyIdx r.tgt) :
    cellEnvelopeCoefficient k (relationGammaRep k) (relationGammaRep k) (Sum.inr ⟨Sum.inr r, γ, δ⟩)
      (relationGammaIdentityCell k α β E).1 =
      (relationOrdinarySubst k).gammaEnv
        (cellEnvelopeCoefficient k (relationReducedRep k) (relationReducedRep k) (Sum.inr ⟨Sum.inr r, PUnit.unit, PUnit.unit⟩)
          (relationExprCell k (relationIdemRegularVec k u) (relationIdemLeftVec k w) E).1)
        (relationFullCoordOfCopy u α, relationFullCoordOfCopy w β)
        (relationFullCoordOfCopy r.src γ, relationFullCoordOfCopy r.tgt δ) := by
  let C := cellEnvelopeCoefficient k (G k) (G k) (Sum.inr ⟨Sum.inr r, γ, δ⟩)
  let B := cellEnvelopeCoefficient k (R k) (R k) (Sum.inr ⟨Sum.inr r, PUnit.unit, PUnit.unit⟩)
  let F := (Matrix.entryLinearMap k (relationEnv k)
    (relationFullCoordOfCopy u α, relationFullCoordOfCopy w β)
    (relationFullCoordOfCopy r.src γ, relationFullCoordOfCopy r.tgt δ)).comp (relationOrdinarySubst k).gammaEnv
  let L := C.comp ((cellRightModule (relationDGA k) (G k) (G k)).grading (-2)).subtype
  let M := (F.comp B).comp ((cellRightModule (relationDGA k) (R k) (R k)).grading (-2)).subtype
  change L (relationGammaIdentityCell k α β E) =
    M (relationExprCell k (relationIdemRegularVec k u) (relationIdemLeftVec k w) E)
  induction E using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single t c =>
    have hc : relationGammaIdentityCell k α β (Finsupp.single t c) = c • gammaIdentityTerm k α β t :=
      Finsupp.linearCombination_single _ _ _
    rw [hc, relationExprCell_single, map_smul, map_smul]
    exact congrArg (c • ·) (gammaIdentityTerm_coeff k α β t r γ δ)

private theorem projMat_basisGen_entry {S T : ProjSpec}
    (M : ProjMat (relationVertexIdempotents k) S T) (s : S.Idx) (t : T.Idx) :
    (M.toLinearMap (ProjBimod.basisGen S s) t).1 = M.entry s t := by
  classical
  rw [ProjMat.toLinearMap_apply_val, Finset.sum_eq_single s]
  · simp only [ProjBimod.basisGen, ↓reduceDIte, VertexIdempotents.elemProjGen]
    exact M.corner_left s t
  · intro s' _ hs'
    simp only [ProjBimod.basisGen, hs', ↓reduceDIte, Submodule.coe_zero]
    exact zero_mul _
  · intro hs
    exact (hs (Finset.mem_univ s)).elim

/-- The substituted projective presentation sends each copied identity
generator to the corresponding substituted cell. -/
theorem relationGammaIdentityPresentation_basisGen
    (i : Part1IdentityIdx k) (α : RelationCopyIdx (part1IdentityExpr k i).1)
    (β : RelationCopyIdx (part1IdentityExpr k i).2.1) :
    (relationGammaCycleLift k (relationIdentityPresentation k)
      (ProjBimod.basisGen ((relationIdentitySpec k).gamma m₀)
        ⟨i, α.1, β.1, relationCoord _ α, relationCoord _ β⟩)).1 =
      (relationGammaLabels k).equiv (-2) (relationGammaIdentityCell k α β (part1IdentityExpr k i).2.2) := by
  let J := relationIdentityPresentation k
  let C : relationProjectiveCycles k →ₗ[relationEnv k]
      ProjBimod (relationVertexIdempotents k) (relationDiagSpec k (-2)) := (relationProjectiveCycles k).subtype
  let reindex := relationGammaProjReindex k (-2)
  let F := relationOrdinarySubst k
  let j : ((relationIdentitySpec k).gamma m₀).Idx :=
    ⟨i, α.1, β.1, relationCoord _ α, relationCoord _ β⟩
  let x := ProjBimod.basisGen (E := relationVertexIdempotents k) ((relationIdentitySpec k).gamma m₀) j
  let Y := (relationGammaLabels k).equiv (-2) (relationGammaIdentityCell k α β (part1IdentityExpr k i).2.2)
  change reindex.symm (F.gammaMap (C.comp J) x) = Y
  refine reindex.symm_apply_eq.mpr ?_
  funext t
  apply Subtype.ext
  obtain ⟨⟨r, γ, δ⟩, rfl⟩ := ((relationGammaRelIdx k).trans (relationGammaSpecEquiv k (-2))).surjective t
  let s := relationGammaRelIdx k ⟨r, γ, δ⟩
  let t := relationGammaSpecEquiv k (-2) s
  have hreindex := relationGammaProjReindex_apply_val k (-2) Y t
  change (F.gammaMap (C.comp J) x t).1 = (reindex Y t).1
  refine (projMat_basisGen_entry k (F.gammaMat (ProjMat.ofLinearMap (C.comp J))) j t).trans
    (Eq.trans ?_ hreindex.symm)
  change F.gammaEnv ((C.comp J) (ProjBimod.basisGen (relationIdentitySpec k) i) t.1).1
    (MatrixSubst.gammaCoord j) (MatrixSubst.gammaCoord t) =
    (Y ((relationGammaSpecEquiv k (-2)).symm (relationGammaSpecEquiv k (-2) s))).1
  rw [Equiv.symm_apply_apply, LinearMap.comp_apply]
  change F.gammaEnv (C (relationIdentityPresentation k (ProjBimod.basisGen (relationIdentitySpec k) i)) t.1).1
    (MatrixSubst.gammaCoord j) (MatrixSubst.gammaCoord t) =
    ((relationGammaLabels k).equiv (-2) (relationGammaIdentityCell k α β (part1IdentityExpr k i).2.2) s).1
  rw [relationIdentityPresentation_basisGen, cellEnvelopeCoefficient_equiv k (G k) (G k) (relationGammaLabels k)]
  have h := relationGammaIdentityCell_coeff k (part1IdentityExpr k i).2.2 α β r γ δ
  refine (Eq.trans ?_ h.symm)
  apply congrArg (fun z : relationEnv k ↦ F.gammaEnv z (MatrixSubst.gammaCoord j) (MatrixSubst.gammaCoord t))
  rw [relationIdentityCycle]
  exact cellEnvelopeCoefficient_equiv k (R k) (R k) (relationDiagLabels k) (-2)
    (relationExprCell k (relationIdemRegularVec k _) (relationIdemLeftVec k _) (part1IdentityExpr k i).2.2) t.1

private abbrev X := relationRegularRep
private abbrev Y := relationDualRep
private abbrev FX (k : Type u) [Field k] := F'_obj k (X k).toCRep
private abbrev FY (k : Type u) [Field k] := F'_obj k (Y k).toCRep

private theorem gammaIdentityTerm_pair {u w : Vertex} (α : RelationCopyIdx u) (β : RelationCopyIdx w)
    (a : (X k).X α.1) (b : leftRegularVertexSpace (relationVertexIdempotents k) β.1)
    (t : RelTerm u w) (f : Module.Dual k (GammaTerm k)) :
    relationInDegreeFunctional k (G k) (G k) (-2) f
      (cellOuterAct k (R₁ := G k) (R₂ := G k) a.1 b.1 (gammaIdentityTerm k α β t).1) =
      ((relationBlockEquiv (X k).toCRep (Y k).toCRep u w
        (((FY k).toCRep.evalPath t.2.1).comp
          ((relationGammaDualTwo k f t.1).comp ((FX k).toCRep.evalPath t.2.2))) α β a).1 :
        Module.Dual k (RelationH0 k)) b.1 := by
  let r := t.1
  let p := t.2.2
  let q := t.2.1
  let F := relationInDegreeFunctional k (G k) (G k) (-2) f
  let L := (F.comp (cellOuterLinear k (R₁ := G k) (R₂ := G k) a.1 b.1)).comp (GammaTerm k).subtype
  let ev : (Y k).X β.1 →ₗ[k] k :=
    (LinearMap.applyₗ (R := k) (M₂ := k) b.1).comp
      (relationVertexSpace k (LeftRegularDual k (RelationH0 k)) β.1).subtype
  change L (∑ γ : RelationCopyIdx r.src, ∑ δ : RelationCopyIdx r.tgt, relationGammaPureCell k r γ δ
    ((G k).evalPath (relationOrdinaryPath p) α γ) ((G k).evalPath (relationOrdinaryPath q) δ β)) =
    ev (relationBlockEquiv (X k).toCRep (Y k).toCRep u w
      (((FY k).toCRep.evalPath q).comp (relationGammaDualTwo k f r) |>.comp ((FX k).toCRep.evalPath p)) α β a)
  rw [relationBlockEquiv_comp_apply]
  simp only [map_sum, relationBlockEquiv_comp_apply]
  apply Finset.sum_congr rfl
  intro γ _
  apply Finset.sum_congr rfl
  intro δ _
  let c := (G k).evalPath (relationOrdinaryPath p) α γ
  let d := (G k).evalPath (relationOrdinaryPath q) δ β
  let a' := relationBlockEquiv (X k).toCRep (X k).toCRep u r.src ((FX k).toCRep.evalPath p) α γ a
  let b' : leftRegularVertexSpace (relationVertexIdempotents k) δ.1 :=
    ⟨d * b.1, (mem_leftRegularVertexSpace _ _ _).mpr (by
      rw [← mul_assoc]
      apply congrArg (· * b.1)
      change relationVertex k δ.1 * d = d
      rw [← relationGammaRep_idem k r.tgt δ]
      exact (G k).evalPath_idem_left (relationOrdinaryPath q) δ β)⟩
  let z := relationGammaDualTwoBlocks k f ⟨r, γ, δ⟩ a'
  have ha : a'.1 = a.1 * c := relationGamma_blockEvalPath k (RelationH0 k) p α γ a
  have hz : relationBlockEquiv (X k).toCRep (Y k).toCRep r.src r.tgt (relationGammaDualTwo k f r) γ δ a' = z := by
    have h := (relationAssignmentBlockEquiv k (X k).toCRep (Y k).toCRep).apply_symm_apply (relationGammaDualTwoBlocks k f)
    exact congrArg (fun g ↦ g ⟨r, γ, δ⟩ a') h
  rw [hz]
  have hb := congrArg (fun φ : LeftRegularDual k (RelationH0 k) ↦ φ b.1)
    (relationGamma_blockEvalPath k (LeftRegularDual k (RelationH0 k)) q δ β z)
  change F (cellOuterAct k (R₁ := G k) (R₂ := G k) a.1 b.1
    (cell1 (R_L := G k) (R_R := G k) (Sum.inr r) γ δ c d)) = _
  have hOuter := cellOuterAct_cell1 k (R₁ := G k) (R₂ := G k) (Sum.inr r) γ δ a.1 c b.1 d
  refine (congrArg F hOuter).trans ?_
  rw [← ha]
  have he := relationInDegreeFunctional_apply_of_mem k (G k) (G k) (-2) f
    (cell1 (R_L := G k) (R_R := G k) (Sum.inr r) γ δ a'.1 b'.1)
    (cell1_mem_grading_degreeZero k (G k) (G k) (Sum.inr r) γ δ a'.1 b'.1)
  refine he.trans ((relationGammaDualTwoBlocks_eval k f r γ δ a' b').symm.trans ?_)
  exact hb.symm

/-- Pairing a substituted identity after the two outside multiplications
evaluates the corresponding block of the raw assignment on the expression. -/
theorem relationGammaIdentityCell_pair {u w : Vertex} (α : RelationCopyIdx u) (β : RelationCopyIdx w)
    (a : (relationRegularRep k).X α.1) (b : leftRegularVertexSpace (relationVertexIdempotents k) β.1)
    (E : RelExpr k u w)
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationGammaRep k) (relationGammaRep k)).grading (-2))) :
    relationInDegreeFunctional k (relationGammaRep k) (relationGammaRep k) (-2) f
      (cellOuterAct k (R₁ := relationGammaRep k) (R₂ := relationGammaRep k) a.1 b.1
        (relationGammaIdentityCell k α β E).1) =
      ((relationBlockEquiv (relationRegularRep k).toCRep (relationDualRep k).toCRep u w
        (RelExpr.evalAssign k (relationGammaDualTwo k f) E) α β a).1 : Module.Dual k (RelationH0 k)) b.1 := by
  let L := ((relationInDegreeFunctional k (G k) (G k) (-2) f).comp
    (cellOuterLinear k (R₁ := G k) (R₂ := G k) a.1 b.1)).comp (GammaTerm k).subtype
  let ev : (Y k).X β.1 →ₗ[k] k :=
    (LinearMap.applyₗ (R := k) (M₂ := k) b.1).comp
      (relationVertexSpace k (LeftRegularDual k (RelationH0 k)) β.1).subtype
  let H := (ev.comp (LinearMap.applyₗ (R := k) (M₂ := (Y k).X β.1) a)).comp
    (((LinearMap.proj β).comp (LinearMap.proj α)).comp
      (relationBlockEquiv (X k).toCRep (Y k).toCRep u w).toLinearMap)
  change L (relationGammaIdentityCell k α β E) = H (RelExpr.evalAssign k (relationGammaDualTwo k f) E)
  induction E using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add E₁ E₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single t c =>
    have h₁ : relationGammaIdentityCell k α β (Finsupp.single t c) = c • gammaIdentityTerm k α β t :=
      Finsupp.linearCombination_single _ _ _
    have h₂ : Finsupp.single t c = c • RelExpr.single k t.1 t.2.1 t.2.2 := by
      rcases t with ⟨r, p, q⟩
      simp [RelExpr.single, Finsupp.smul_single]
    rw [h₁, map_smul, h₂, map_smul, map_smul, RelExpr.evalAssign_single]
    exact congrArg (c • ·) (gammaIdentityTerm_pair k α β a b t f)

end GorensteinSymmetry.Part23
