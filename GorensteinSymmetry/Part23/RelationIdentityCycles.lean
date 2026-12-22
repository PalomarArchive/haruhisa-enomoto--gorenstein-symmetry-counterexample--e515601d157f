module

public import GorensteinSymmetry.Part23.ReducedRelationCycles
public import GorensteinSymmetry.Part23.ReducedVertexDifferential
public import GorensteinSymmetry.Part23.RelationProjectiveCone
public import GorensteinSymmetry.Part1.RelationIdentities

/-! # The reduced cells of formal relation identities -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1
open scoped TensorProduct

universe u

variable (k : Type u) [Field k]

private abbrev X := relationRegularRep
private abbrev Y := relationDualRep
private abbrev R := relationReducedRep

private theorem regular_evalPath_val {v w : Vertex} (p : CPath m₀ v w) (a : (X k).X v) :
    ((X k).toCRep.evalPath p a).1 = a.1 * relationH0Poly k (PathPoly.ofPath p) := by
  rw [← CRep.evalPoly_ofPath]
  exact congrArg Subtype.val (LinearMap.congr_fun (relationModuleCRep_evalPoly k (RelationH0 k) _) a)

private theorem dual_evalPath_val {v w : Vertex} (p : CPath m₀ v w) (a : (Y k).X v) (b : RelationH0 k) :
    (((Y k).toCRep.evalPath p a).1 : Module.Dual k (RelationH0 k)) b =
      (a.1 : Module.Dual k (RelationH0 k)) (relationH0Poly k (PathPoly.ofPath p) * b) := by
  rw [← CRep.evalPoly_ofPath]
  exact congrArg (fun ψ : LeftRegularDual k (RelationH0 k) ↦ ψ b)
    (congrArg Subtype.val (LinearMap.congr_fun (relationModuleCRep_evalPoly k (LeftRegularDual k (RelationH0 k)) _) a))

private def relationExprCellTerm {u w : Vertex} (a : (X k).X u)
    (b : leftRegularVertexSpace (relationVertexIdempotents k) w) (t : RelTerm u w) :
    (cellRightModule (relationDGA k) (R k) (R k)).grading (-2) :=
  ⟨cell1 (R_L := R k) (R_R := R k) (Sum.inr t.1) PUnit.unit PUnit.unit
      (a.1 * relationH0Poly k (PathPoly.ofPath t.2.2)) (relationH0Poly k (PathPoly.ofPath t.2.1) * b.1),
    cell1_mem_grading_degreeZero k (R k) (R k) (Sum.inr t.1) PUnit.unit PUnit.unit _ _⟩

/-- Replace every formal relation multiple by the corresponding reduced
relation cell with its two outside coefficients. -/
def relationExprCell {u w : Vertex} (a : (relationRegularRep k).X u)
    (b : leftRegularVertexSpace (relationVertexIdempotents k) w) :
    RelExpr k u w →ₗ[k]
      (cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading (-2) :=
  Finsupp.linearCombination k (relationExprCellTerm k a b)

/-- A single formal relation multiple inserts its two outside paths. -/
theorem relationExprCell_single {u w : Vertex} (a : (relationRegularRep k).X u)
    (b : leftRegularVertexSpace (relationVertexIdempotents k) w) (t : RelTerm u w) (c : k) :
    relationExprCell k a b (Finsupp.single t c) = c • relationPureCell k t.1
      (a.1 * relationH0Poly k (PathPoly.ofPath t.2.2)) (relationH0Poly k (PathPoly.ofPath t.2.1) * b.1) :=
  Finsupp.linearCombination_single _ _ _

private theorem relationExprCellTerm_pair {u w : Vertex} (a : (X k).X u)
    (b : leftRegularVertexSpace (relationVertexIdempotents k) w) (t : RelTerm u w)
    (f : Module.Dual k ((cellRightModule (relationDGA k) (R k) (R k)).grading (-2))) :
    f (relationExprCellTerm k a b t) =
      (((Y k).toCRep.evalPath t.2.1 (relationReducedDualTwo k f t.1 ((X k).toCRep.evalPath t.2.2 a))).1 :
        Module.Dual k (RelationH0 k)) b.1 := by
  let a' := (X k).toCRep.evalPath t.2.2 a
  let b' : leftRegularVertexSpace (relationVertexIdempotents k) t.1.tgt :=
    ⟨relationH0Poly k (PathPoly.ofPath t.2.1) * b.1,
      (mem_leftRegularVertexSpace _ _ _).mpr (by
        rw [← mul_assoc]
        exact congrArg (· * b.1) (relationVertex_mul_path k (PathPoly.ofPath t.2.1)))⟩
  have h := relationReducedDualTwo_eval k f t.1 a' b'
  refine (Eq.trans ?_ h.symm).trans ?_
  · apply congrArg f
    apply Subtype.ext
    exact congrArg (fun c : RelationH0 k ↦ cell1 (R_L := R k) (R_R := R k) (Sum.inr t.1)
      PUnit.unit PUnit.unit c b'.1) (regular_evalPath_val k t.2.2 a).symm
  · exact (dual_evalPath_val k t.2.1 (relationReducedDualTwo k f t.1 a') b.1).symm

/-- Pairing a formal relation expression with a reduced cochain evaluates
the corresponding ordinary raw assignment. -/
theorem relationExprCell_pair {u w : Vertex} (a : (relationRegularRep k).X u)
    (b : leftRegularVertexSpace (relationVertexIdempotents k) w) (E : RelExpr k u w)
    (f : Module.Dual k ((cellRightModule (relationDGA k) (relationReducedRep k) (relationReducedRep k)).grading (-2))) :
    f (relationExprCell k a b E) =
      ((RelExpr.evalAssign k (relationReducedDualTwo k f) E a).1 : Module.Dual k (RelationH0 k)) b.1 := by
  let H : (Y k).X w →ₗ[k] k :=
    (LinearMap.applyₗ (R := k) (M₂ := k) b.1).comp (relationVertexSpace k (LeftRegularDual k (RelationH0 k)) w).subtype
  change f (relationExprCell k a b E) = H (RelExpr.evalAssign k (relationReducedDualTwo k f) E a)
  induction E using Finsupp.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | single t c =>
    have h₁ : relationExprCell k a b (Finsupp.single t c) = c • relationExprCellTerm k a b t :=
      Finsupp.linearCombination_single _ _ _
    have h₂ : Finsupp.single t c = c • RelExpr.single k t.1 t.2.1 t.2.2 := by
      rcases t with ⟨r, pL, pR⟩
      simp [RelExpr.single, Finsupp.smul_single]
    rw [h₁, map_smul, h₂, map_smul, LinearMap.smul_apply, map_smul, RelExpr.evalAssign_single,
      LinearMap.comp_apply, LinearMap.comp_apply]
    exact congrArg (c • ·) (relationExprCellTerm_pair k a b t f)

/-- Each formal relation identity gives a cycle in the reduced relation term. -/
theorem relationExprCell_mem_cycles {u w : Vertex} (a : (relationRegularRep k).X u)
    (b : leftRegularVertexSpace (relationVertexIdempotents k) w) (E : RelExpr k u w)
    (hE : RelExpr.evalPoly k E = 0) : relationExprCell k a b E ∈ LinearMap.ker (relationReducedRelationD k) := by
  apply LinearMap.mem_ker.mpr
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro f
  let F := Module.Dual.transpose (relationReducedRelationD k) f
  change F (relationExprCell k a b E) = 0
  rw [relationExprCell_pair, relationReducedDualTwo_differential]
  have h := varToRelAssign_respects_identity k (X := X k) (Y := Y k) (relationReducedDualOne k f) E hE
  have hs := RelExpr.evalAssign_smul_assign k (-1 : k) (varToRelAssign k (relationReducedDualOne k f)) E
  rw [neg_one_smul] at hs
  rw [hs, h, smul_zero, LinearMap.zero_apply]
  exact LinearMap.zero_apply _

/-- The regular vertex vector given by the vertex idempotent. -/
@[expose] def relationIdemRegularVec (v : Vertex) : (relationRegularRep k).X v :=
  ⟨relationVertex k v, (mem_relationVertexSpace k (RelationH0 k) v _).mpr (relationVertex_sq k v)⟩

/-- The corresponding left regular vertex vector. -/
@[expose] def relationIdemLeftVec (v : Vertex) : leftRegularVertexSpace (relationVertexIdempotents k) v :=
  ⟨relationVertex k v, (mem_leftRegularVertexSpace _ _ _).mpr (relationVertex_sq k v)⟩

/-- A formal identity, evaluated with its two outside idempotents, gives a
projective relation cycle. -/
@[expose] def relationExprProjectiveCycle {u w : Vertex} (E : RelExpr k u w) (hE : RelExpr.evalPoly k E = 0) :
    relationProjectiveCycles k := by
  let a := relationIdemRegularVec k u
  let b := relationIdemLeftVec k w
  let x := relationExprCell k a b E
  let L := relationDiagLabels k
  refine ⟨L.equiv (-2) x, ?_⟩
  have hz := LinearMap.mem_ker.mp (relationExprCell_mem_cycles k a b E hE)
  change relationProjectiveD k L (-2) (-1) (by decide) (L.equiv (-2) x) = 0
  rw [relationProjectiveD_apply]
  exact (congrArg (L.equiv (-1)) hz).trans (map_zero _)

private theorem relationExprCell_outer {u w : Vertex} (E : RelExpr k u w) :
    cellOuterAct k (R₁ := R k) (R₂ := R k) (relationVertex k u) (relationVertex k w)
      (relationExprCell k (relationIdemRegularVec k u) (relationIdemLeftVec k w) E).1 =
      (relationExprCell k (relationIdemRegularVec k u) (relationIdemLeftVec k w) E).1 := by
  let a := relationIdemRegularVec k u
  let b := relationIdemLeftVec k w
  let U := (cellRightModule (relationDGA k) (R k) (R k)).grading (-2)
  let act := (cellOuterLinear k (R₁ := R k) (R₂ := R k) (relationVertex k u) (relationVertex k w)).comp U.subtype
  change act (relationExprCell k a b E) = U.subtype (relationExprCell k a b E)
  induction E using Finsupp.induction_linear with
  | zero => simp only [map_zero]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]; rfl
  | single t c =>
    have h : relationExprCell k a b (Finsupp.single t c) = c • relationExprCellTerm k a b t :=
      Finsupp.linearCombination_single _ _ _
    rw [h, map_smul, map_smul]
    apply congrArg (c • ·)
    change cellOuterAct k (R₁ := R k) (R₂ := R k) (relationVertex k u) (relationVertex k w)
      (cell1 (R_L := R k) (R_R := R k) (Sum.inr t.1) PUnit.unit PUnit.unit
        (a.1 * relationH0Poly k (PathPoly.ofPath t.2.2)) (relationH0Poly k (PathPoly.ofPath t.2.1) * b.1)) = _
    rw [cellOuterAct_cell1, ← mul_assoc, mul_assoc (relationH0Poly k (PathPoly.ofPath t.2.1))]
    have ha : relationVertex k u * a.1 = a.1 := relationVertex_sq k u
    have hb : b.1 * relationVertex k w = b.1 := relationVertex_sq k w
    rw [ha, hb]
    rfl

/-- A cycle from a formal identity has the pair idempotent of its endpoints. -/
theorem relationExprProjectiveCycle_support {u w : Vertex} (E : RelExpr k u w) (hE : RelExpr.evalPoly k E = 0) :
    (relationVertexIdempotents k).ePair u w • relationExprProjectiveCycle k E hE =
      relationExprProjectiveCycle k E hE := by
  apply Subtype.ext
  let L := relationDiagLabels k
  let x := relationExprCell k (relationIdemRegularVec k u) (relationIdemLeftVec k w) E
  let a := relationVertex k u
  let b := relationVertex k w
  funext i
  apply Subtype.ext
  have h := cellGradingProjEquiv_outer k (R k) (R k) (-2) (relationVertexIdempotents k)
    L.leftLabel L.rightLabel L.leftIdem L.rightIdem a b x i
  refine h.symm.trans ?_
  exact congrArg (fun y : (cellRightModule (relationDGA k) (R k) (R k)).grading (-2) ↦ (L.equiv (-2) y i).1)
    (Subtype.ext (relationExprCell_outer k E))

/-- The two outside coefficients act on the projective identity cycle by
ordinary multiplication on the corresponding reduced cell. -/
theorem relationExprProjectiveCycle_smul {u w : Vertex} (E : RelExpr k u w) (hE : RelExpr.evalPoly k E = 0)
    (a : (relationRegularRep k).X u) (b : leftRegularVertexSpace (relationVertexIdempotents k) w) :
    ((a.1 ⊗ₜ[k] MulOpposite.op b.1 : EnvAlg k (RelationH0 k)) • relationExprProjectiveCycle k E hE).1 =
      (relationDiagLabels k).equiv (-2) (relationExprCell k a b E) := by
  let L := relationDiagLabels k
  let S := (cellRightModule (relationDGA k) (R k) (R k)).grading (-2)
  let A := (cellOuterLinear k (R₁ := R k) (R₂ := R k) a.1 b.1).comp S.subtype
  let a₀ := relationIdemRegularVec k u
  let b₀ := relationIdemLeftVec k w
  have he : A (relationExprCell k a₀ b₀ E) = S.subtype (relationExprCell k a b E) := by
    clear hE
    have ha : a.1 * a₀.1 = a.1 := (mem_relationVertexSpace k (RelationH0 k) u _).mp a.2
    have hb : b₀.1 * b.1 = b.1 := (mem_leftRegularVertexSpace _ _ _).mp b.2
    induction E using Finsupp.induction_linear with
    | zero => simp only [map_zero]; rfl
    | add x y hx hy => simp only [map_add, hx, hy]; rfl
    | single t c =>
      rw [relationExprCell_single, relationExprCell_single, map_smul, map_smul]
      apply congrArg (c • ·)
      change cellOuterAct k (R₁ := R k) (R₂ := R k) a.1 b.1
        (cell1 (R_L := R k) (R_R := R k) (Sum.inr t.1) PUnit.unit PUnit.unit
          (a₀.1 * relationH0Poly k (PathPoly.ofPath t.2.2)) (relationH0Poly k (PathPoly.ofPath t.2.1) * b₀.1)) = _
      rw [cellOuterAct_cell1, ← mul_assoc, mul_assoc (relationH0Poly k (PathPoly.ofPath t.2.1)), ha, hb]
      rfl
  let x := relationExprCell k a₀ b₀ E
  refine (L.equiv_smul (-2) a.1 b.1 x).symm.trans ?_
  exact congrArg (L.equiv (-2)) (Subtype.ext he)

end GorensteinSymmetry.Part23
