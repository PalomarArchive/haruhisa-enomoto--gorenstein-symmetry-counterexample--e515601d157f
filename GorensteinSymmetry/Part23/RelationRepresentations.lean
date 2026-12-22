module

public import GorensteinSymmetry.Part23.RelationCohomology
public import Mathlib.Algebra.Algebra.Opposite

/-! # Quiver representations from modules over the degree-zero quotient -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1
open scoped MulOpposite

universe u

variable (k : Type u) [Field k]
variable (M : Type u) [AddCommGroup M]
variable [Module k M] [Module (RelationH0 k)ᵐᵒᵖ M]
variable [SMulCommClass (RelationH0 k)ᵐᵒᵖ k M]
variable [IsScalarTower k (RelationH0 k)ᵐᵒᵖ M]

/-- The vertex subspace of a right module, cut out by the vertex idempotent. -/
def relationVertexSpace (v : Vertex) : Submodule k M :=
  LinearMap.ker (DistribSMul.toLinearMap k M (MulOpposite.op (relationVertex k v)) - LinearMap.id)

omit [IsScalarTower k (RelationH0 k)ᵐᵒᵖ M] in
theorem mem_relationVertexSpace (v : Vertex) (x : M) :
    x ∈ relationVertexSpace k M v ↔ MulOpposite.op (relationVertex k v) • x = x := by
  simp [relationVertexSpace, LinearMap.mem_ker, DistribSMul.toLinearMap, sub_eq_zero]

/-- Action of an ordinary path polynomial between its vertex subspaces. -/
def relationPolyAction {v w : Vertex} :
    PathPoly k m₀ v w →ₗ[k] (relationVertexSpace k M v →ₗ[k] relationVertexSpace k M w) where
  toFun p := ((DistribSMul.toLinearMap k M (MulOpposite.op (relationH0Poly k p))).comp
    (relationVertexSpace k M v).subtype).codRestrict (relationVertexSpace k M w) fun x ↦ by
      rw [mem_relationVertexSpace]
      change MulOpposite.op (relationVertex k w) • (MulOpposite.op (relationH0Poly k p) • x.1) =
        MulOpposite.op (relationH0Poly k p) • x.1
      rw [← mul_smul, ← MulOpposite.op_mul, relationPath_mul_vertex]
  map_add' p q := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change MulOpposite.op (relationH0Poly k (p + q)) • x.1 =
      MulOpposite.op (relationH0Poly k p) • x.1 + MulOpposite.op (relationH0Poly k q) • x.1
    rw [map_add, MulOpposite.op_add, add_smul]
  map_smul' c p := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change MulOpposite.op (relationH0Poly k (c • p)) • x.1 =
      c • (MulOpposite.op (relationH0Poly k p) • x.1)
    rw [map_smul, MulOpposite.op_smul, smul_assoc]

theorem relationPolyAction_zero_of_relation (r : ARel) :
    relationPolyAction k M (aRelPoly k r) = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change MulOpposite.op (relationH0Poly k (aRelPoly k r)) • x.1 = 0
  rw [relationH0Poly_aRelPoly, MulOpposite.op_zero, zero_smul]

@[simp]
theorem relationPolyAction_one (v : Vertex) :
    relationPolyAction k M (PathPoly.one v) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact (mem_relationVertexSpace k M v x.1).mp x.2

theorem relationPolyAction_comp {u v w : Vertex}
    (q : PathPoly k m₀ v w) (p : PathPoly k m₀ u v) :
    relationPolyAction k M (q.comp p) =
      (relationPolyAction k M q).comp (relationPolyAction k M p) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change MulOpposite.op (relationH0Poly k (q.comp p)) • x.1 =
    MulOpposite.op (relationH0Poly k q) • (MulOpposite.op (relationH0Poly k p) • x.1)
  rw [relationH0Poly_comp, MulOpposite.op_mul, mul_smul]

/-- The quiver representation underlying a module over the ordinary quotient. -/
abbrev relationModuleCRep : CRep k m₀ where
  X v := relationVertexSpace k M v
  arrowMap a := relationPolyAction k M (PathPoly.ofArrow a)

theorem relationModuleCRep_evalPath {v w : Vertex} (p : CPath m₀ v w) :
    (relationModuleCRep k M).evalPath p = relationPolyAction k M (PathPoly.ofPath p) := by
  induction p with
  | nil =>
    rw [CRep.evalPath]
    exact (relationPolyAction_one k M v).symm
  | @cons u w a p ih =>
    rw [CRep.evalPath, ih]
    have hc := relationPolyAction_comp k M (PathPoly.ofArrow a) (PathPoly.ofPath p)
    rw [PathPoly.ofArrow, PathPoly.ofPath_comp] at hc
    exact hc.symm

theorem relationModuleCRep_evalPoly {v w : Vertex} (p : PathPoly k m₀ v w) :
    (relationModuleCRep k M).evalPoly p = relationPolyAction k M p := by
  classical
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => rw [CRep.evalPoly_add, map_add, hp, hq]
  | single p c =>
    have hc : (Finsupp.single p c : PathPoly k m₀ v w) = c • PathPoly.ofPath p := by
      simp [PathPoly.ofPath, Finsupp.smul_single]
    rw [hc, CRep.evalPoly_smul, map_smul, CRep.evalPoly_ofPath, relationModuleCRep_evalPath]

/-- Every right module over the degree-zero quotient satisfies the displayed
ordinary relations on its vertex spaces. -/
def relationModuleARep : ARep k where
  toCRep := relationModuleCRep k M
  struct_rel r := (relationModuleCRep_evalPoly k M _).trans
    (relationPolyAction_zero_of_relation k M (Sum.inl r))
  test_rel r := (relationModuleCRep_evalPoly k M _).trans
    (relationPolyAction_zero_of_relation k M (Sum.inr r))

end GorensteinSymmetry.Part23
