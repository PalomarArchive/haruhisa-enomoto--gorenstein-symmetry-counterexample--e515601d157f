module

public import GorensteinSymmetry.Part23.RelationRepresentations
public import GorensteinSymmetry.Part23.ReducedCellDual

/-! # Regular representations for the dual reduced comparison -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

/-- The dual of the left regular module, with its right action given by
precomposition with left multiplication. -/
abbrev LeftRegularDual (k A : Type u) [Field k] [Ring A] [Algebra k A] := Module.Dual k A

namespace LeftRegularDual

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

instance : Module Aᵐᵒᵖ (LeftRegularDual k A) where
  smul a f := f.comp (LinearMap.mulLeft k a.unop)
  one_smul f := by
    apply LinearMap.ext
    intro x
    change f (1 * x) = f x
    rw [one_mul]
  mul_smul a b f := by
    apply LinearMap.ext
    intro x
    change f ((b.unop * a.unop) * x) = f (b.unop * (a.unop * x))
    rw [mul_assoc]
  smul_zero a := by
    apply LinearMap.ext
    intro x
    rfl
  smul_add a f g := by
    apply LinearMap.ext
    intro x
    rfl
  add_smul a b f := by
    apply LinearMap.ext
    intro x
    change f ((a.unop + b.unop) * x) = f (a.unop * x) + f (b.unop * x)
    rw [add_mul, map_add]
  zero_smul f := by
    apply LinearMap.ext
    intro x
    change f (0 * x) = 0
    rw [zero_mul, map_zero]

instance : SMulCommClass Aᵐᵒᵖ k (LeftRegularDual k A) where
  smul_comm a c f := by
    apply LinearMap.ext
    intro x
    rfl

instance : IsScalarTower k Aᵐᵒᵖ (LeftRegularDual k A) where
  smul_assoc c a f := by
    apply LinearMap.ext
    intro x
    change f ((c • a.unop) * x) = c • f (a.unop * x)
    rw [smul_mul_assoc, map_smul]

theorem op_smul_apply (a : A) (f : LeftRegularDual k A) (b : A) :
    (MulOpposite.op a • f : LeftRegularDual k A) b = f (a * b) :=
  rfl

end LeftRegularDual

variable (k : Type u) [Field k]

/-- The right regular representation of the ordinary quotient. -/
abbrev relationRegularRep : ARep k :=
  relationModuleARep k (RelationH0 k)

/-- The dual of the left regular representation as a right module. -/
abbrev relationDualRep : ARep k :=
  relationModuleARep k (LeftRegularDual k (RelationH0 k))

/-- The regular representation has precisely the right regular vertex spaces. -/
@[expose] def relationRegularVertexEquiv (v : Vertex) :
    (relationRegularRep k).X v ≃ₗ[k] regularVertexSpace (relationVertexIdempotents k) v where
  toFun x := ⟨x.1, (mem_regularVertexSpace _ _ _).mpr
    ((mem_relationVertexSpace k (RelationH0 k) v x.1).mp x.2)⟩
  invFun x := ⟨x.1, (mem_relationVertexSpace k (RelationH0 k) v x.1).mpr
    ((mem_regularVertexSpace _ _ _).mp x.2)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private def relationLeftProj (v : Vertex) : RelationH0 k →ₗ[k]
    leftRegularVertexSpace (relationVertexIdempotents k) v :=
  (LinearMap.mulLeft k (relationVertex k v)).codRestrict _ fun a ↦
    (mem_leftRegularVertexSpace _ _ _).mpr (by
      change relationVertex k v * (relationVertex k v * a) = relationVertex k v * a
      rw [← mul_assoc, relationVertex_sq])

/-- Restriction gives the dual of the left regular vertex space. Its inverse
extends a functional by projection onto that space. -/
def relationDualVertexEquiv (v : Vertex) :
    (relationDualRep k).X v ≃ₗ[k] Module.Dual k (leftRegularVertexSpace (relationVertexIdempotents k) v) where
  toFun x := (x.1 : Module.Dual k (RelationH0 k)).comp (leftRegularVertexSpace _ _).subtype
  invFun f := ⟨f.comp (relationLeftProj k v), by
    apply (mem_relationVertexSpace k (LeftRegularDual k (RelationH0 k)) v _).mpr
    apply LinearMap.ext
    intro a
    change f (relationLeftProj k v (relationVertex k v * a)) = f (relationLeftProj k v a)
    apply congrArg f
    apply Subtype.ext
    change relationVertex k v * (relationVertex k v * a) = relationVertex k v * a
    rw [← mul_assoc, relationVertex_sq]⟩
  left_inv x := by
    apply Subtype.ext
    exact (mem_relationVertexSpace k (LeftRegularDual k (RelationH0 k)) v _).mp x.2
  right_inv f := by
    apply LinearMap.ext
    intro a
    change f (relationLeftProj k v a.1) = f a
    apply congrArg f
    apply Subtype.ext
    exact (mem_leftRegularVertexSpace _ _ _).mp a.2
  map_add' x y := rfl
  map_smul' c x := rfl

theorem relationDualVertexEquiv_apply (v : Vertex) (x : (relationDualRep k).X v)
    (b : leftRegularVertexSpace (relationVertexIdempotents k) v) :
    relationDualVertexEquiv k v x b = (x.1 : Module.Dual k (RelationH0 k)) b.1 := by
  unfold relationDualVertexEquiv
  rfl

/-- A functional on an elementary projective, expressed as the block map
between the two regular representations. -/
def relationCellDualEquiv (v w : Vertex) :
    Module.Dual k (((relationVertexIdempotents k).elemProj v w).restrictScalars k) ≃ₗ[k]
      ((relationRegularRep k).X v →ₗ[k] (relationDualRep k).X w) :=
  (cornerDualEquiv (relationVertexIdempotents k) v w).trans
    (LinearEquiv.arrowCongr (relationRegularVertexEquiv k v).symm (relationDualVertexEquiv k w).symm)

theorem relationCellDualEquiv_apply {v w : Vertex}
    (f : Module.Dual k (((relationVertexIdempotents k).elemProj v w).restrictScalars k))
    (a : (relationRegularRep k).X v) (b : leftRegularVertexSpace (relationVertexIdempotents k) w) :
    ((relationCellDualEquiv k v w f a).1 : Module.Dual k (RelationH0 k)) b.1 =
      f (vertexSpaceTensor (relationVertexIdempotents k) (relationRegularVertexEquiv k v a) b) := by
  change cornerDualEquiv (relationVertexIdempotents k) v w f
    (relationRegularVertexEquiv k v a) (relationLeftProj k w b.1) = _
  have hb : relationLeftProj k w b.1 = b := Subtype.ext
    ((mem_leftRegularVertexSpace _ _ _).mp b.2)
  rw [hb]
  exact cornerDualEquiv_apply (relationVertexIdempotents k) f (relationRegularVertexEquiv k v a) b

end GorensteinSymmetry.Part23
