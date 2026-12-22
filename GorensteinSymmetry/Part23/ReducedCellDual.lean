module

public import GorensteinSymmetry.Part23.ReducedProjectives
public import Mathlib.LinearAlgebra.Dual.Defs

/-! # Linear duals of ordinary corner bimodules -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1
open scoped TensorProduct

universe u

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable (E : VertexIdempotents k A)

/-- The vertex space of the right regular module. -/
def regularVertexSpace (v : Vertex) : Submodule k A :=
  LinearMap.ker (LinearMap.mulRight k (E.e v) - LinearMap.id)

/-- The left-multiplication corner whose dual is the vertex space of the
dual of the left regular module. -/
def leftRegularVertexSpace (v : Vertex) : Submodule k A :=
  LinearMap.ker (LinearMap.mulLeft k (E.e v) - LinearMap.id)

theorem mem_regularVertexSpace (v : Vertex) (a : A) :
    a ∈ regularVertexSpace E v ↔ a * E.e v = a := by
  simp [regularVertexSpace, sub_eq_zero]

theorem mem_leftRegularVertexSpace (v : Vertex) (a : A) :
    a ∈ leftRegularVertexSpace E v ↔ E.e v * a = a := by
  simp [leftRegularVertexSpace, sub_eq_zero]

private def regularProj (v : Vertex) : A →ₗ[k] regularVertexSpace E v :=
  (LinearMap.mulRight k (E.e v)).codRestrict _ fun a ↦
    (mem_regularVertexSpace E v _).mpr (by
      change (a * E.e v) * E.e v = a * E.e v
      rw [mul_assoc, E.e_mul_self])

private def leftRegularProj (v : Vertex) : A →ₗ[k] leftRegularVertexSpace E v :=
  (LinearMap.mulLeft k (E.e v)).codRestrict _ fun a ↦
    (mem_leftRegularVertexSpace E v _).mpr (by
      change E.e v * (E.e v * a) = E.e v * a
      rw [← mul_assoc, E.e_mul_self])

private def rightFactorProj (v : Vertex) : Aᵐᵒᵖ →ₗ[k] leftRegularVertexSpace E v :=
  (leftRegularProj E v).comp (MulOpposite.opLinearEquiv k).symm.toLinearMap

private def rightFactorInclusion (v : Vertex) : leftRegularVertexSpace E v →ₗ[k] Aᵐᵒᵖ :=
  (MulOpposite.opLinearEquiv k).toLinearMap.comp (leftRegularVertexSpace E v).subtype

private def cornerTensorProj (v w : Vertex) : EnvAlg k A →ₗ[k]
    (regularVertexSpace E v ⊗[k] leftRegularVertexSpace E w) :=
  TensorProduct.map (regularProj E v) (rightFactorProj E w)

private def cornerTensorIncl (v w : Vertex) : (regularVertexSpace E v ⊗[k] leftRegularVertexSpace E w) →ₗ[k]
    EnvAlg k A :=
  TensorProduct.map (regularVertexSpace E v).subtype (rightFactorInclusion E w)

private theorem cornerTensorIncl_proj (v w : Vertex) (x : EnvAlg k A) :
    cornerTensorIncl E v w (cornerTensorProj E v w x) = x * E.ePair v w := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, add_mul, hx, hy]
  | tmul a b =>
    rw [cornerTensorProj, TensorProduct.map_tmul, cornerTensorIncl, TensorProduct.map_tmul,
      VertexIdempotents.ePair, Algebra.TensorProduct.tmul_mul_tmul]
    exact congrArg (fun z : Aᵐᵒᵖ ↦ (a * E.e v) ⊗ₜ[k] z)
      (show MulOpposite.op (E.e w * b.unop) = b * MulOpposite.op (E.e w) from rfl)

private theorem cornerTensorProj_incl (v w : Vertex)
    (x : regularVertexSpace E v ⊗[k] leftRegularVertexSpace E w) :
    cornerTensorProj E v w (cornerTensorIncl E v w x) = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b =>
    rw [cornerTensorIncl, TensorProduct.map_tmul, cornerTensorProj, TensorProduct.map_tmul]
    apply congrArg₂ (fun a b ↦ a ⊗ₜ[k] b) <;> apply Subtype.ext
    · exact (mem_regularVertexSpace E v a.1).mp a.2
    · exact (mem_leftRegularVertexSpace E w b.1).mp b.2

/-- The elementary projective bimodule is the tensor product of the two
regular vertex spaces. -/
def cornerTensorEquiv (v w : Vertex) : (E.elemProj v w).restrictScalars k ≃ₗ[k]
    (regularVertexSpace E v ⊗[k] leftRegularVertexSpace E w) where
  toFun x := cornerTensorProj E v w x.1
  invFun x := ⟨cornerTensorIncl E v w x, by
    change cornerTensorIncl E v w x * E.ePair v w = cornerTensorIncl E v w x
    rw [← cornerTensorIncl_proj E v w, cornerTensorProj_incl E v w]⟩
  left_inv x := Subtype.ext ((cornerTensorIncl_proj E v w x.1).trans x.2)
  right_inv := cornerTensorProj_incl E v w
  map_add' a b := (cornerTensorProj E v w).map_add a.1 b.1
  map_smul' c a := (cornerTensorProj E v w).map_smul c a.1

/-- The vector-space dual of an elementary projective is the space of maps
from the right regular vertex space into the dual left vertex space. -/
def cornerDualEquiv (v w : Vertex) :
    Module.Dual k ((E.elemProj v w).restrictScalars k) ≃ₗ[k]
      (regularVertexSpace E v →ₗ[k] Module.Dual k (leftRegularVertexSpace E w)) :=
  (LinearEquiv.arrowCongr (cornerTensorEquiv E v w) (LinearEquiv.refl k k)).trans
    (TensorProduct.lift.equiv (RingHom.id k) (regularVertexSpace E v) (leftRegularVertexSpace E w) k).symm

/-- The pure enveloping tensor determined by two elements of the vertex
spaces. -/
@[expose] def vertexSpaceTensor {v w : Vertex} (a : regularVertexSpace E v) (b : leftRegularVertexSpace E w) :
    (E.elemProj v w).restrictScalars k :=
  ⟨a.1 ⊗ₜ[k] MulOpposite.op b.1, by
    change (a.1 ⊗ₜ[k] MulOpposite.op b.1) * E.ePair v w = _
    rw [VertexIdempotents.ePair, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
      (mem_regularVertexSpace E v a.1).mp a.2, (mem_leftRegularVertexSpace E w b.1).mp b.2]⟩

theorem cornerDualEquiv_apply {v w : Vertex}
    (f : Module.Dual k ((E.elemProj v w).restrictScalars k))
    (a : regularVertexSpace E v) (b : leftRegularVertexSpace E w) :
    cornerDualEquiv E v w f a b = f (vertexSpaceTensor E a b) := by
  have he : (cornerTensorEquiv E v w).symm (a ⊗ₜ[k] b) = vertexSpaceTensor E a b := by
    apply Subtype.ext
    change cornerTensorIncl E v w (a ⊗ₜ[k] b) = a.1 ⊗ₜ[k] MulOpposite.op b.1
    rw [cornerTensorIncl, TensorProduct.map_tmul]
    rfl
  change f ((cornerTensorEquiv E v w).symm (a ⊗ₜ[k] b)) = _
  rw [he]

/-- A pure vertex cell corresponds to a single pure enveloping tensor in
the projective specification. -/
theorem cellGradingProjEquiv_cell0 {T : FreeGradedQuiverDGA k} [Finite T.V] [Finite T.G]
    (R₁ R₂ : MatrixRep T (DifferentialGradedAlgebra.degreeZero k A))
    (l : ∀ v, R₁.Idx v → Vertex) (r : ∀ v, R₂.Idx v → Vertex)
    (hl : ∀ v (α : R₁.Idx v), (R₁.idem α).val = E.e (l v α))
    (hr : ∀ v (β : R₂.Idx v), (R₂.idem β).val = E.e (r v β))
    (v : T.V) (α : R₁.Idx v) (β : R₂.Idx v)
    (a : regularVertexSpace E (l v α)) (b : leftRegularVertexSpace E (r v β)) :
    cellGradingProjEquiv k R₁ R₂ 0 E l r hl hr
        ⟨cell0 (R_L := R₁) (R_R := R₂) v α β a.1 b.1,
          cell0_mem_grading_degreeZero k R₁ R₂ v α β a.1 b.1⟩ =
      @Pi.single (cellSpec k R₁ R₂ 0 l r).Idx _ _
        (cellSpec k R₁ R₂ 0 l r).decEqIdx
        ⟨Sum.inl ⟨v, α, β⟩, rfl⟩ (vertexSpaceTensor E a b) := by
  let S := cellSpec k R₁ R₂ 0 l r
  let _ : DecidableEq S.Idx := S.decEqIdx
  let j : S.Idx := ⟨Sum.inl ⟨v, α, β⟩, rfl⟩
  funext i
  apply Subtype.ext
  rw [cellGradingProjEquiv_apply_val]
  dsimp only
  by_cases hi : i = j
  · subst i
    rw [Pi.single_eq_same, cell0_apply_eq]
    unfold cellPieceTensor cornerTmul
    change baseChangeEnvEquiv k (bcTmul (a.1 * (R₁.idem α).val) ((R₂.idem β).val * b.1)) = _
    rw [baseChangeEnvEquiv_tmul, hl, hr, (mem_regularVertexSpace E _ _).mp a.2,
      (mem_leftRegularVertexSpace E _ _).mp b.2]
    rfl
  · have hi' : i.1 ≠ (Sum.inl ⟨v, α, β⟩ : CellIdx T R₁ R₂) :=
      fun h ↦ hi (Subtype.ext h)
    rw [Pi.single_eq_of_ne hi, cell0_apply_ne _ _ _ _ _ hi', map_zero, map_zero]
    rfl


/-- A pure generator cell corresponds to a single pure enveloping tensor in
the projective specification. -/
theorem cellGradingProjEquiv_cell1 {T : FreeGradedQuiverDGA k} [Finite T.V] [Finite T.G]
    (R₁ R₂ : MatrixRep T (DifferentialGradedAlgebra.degreeZero k A))
    (l : ∀ v, R₁.Idx v → Vertex) (r : ∀ v, R₂.Idx v → Vertex)
    (hl : ∀ v (α : R₁.Idx v), (R₁.idem α).val = E.e (l v α))
    (hr : ∀ v (β : R₂.Idx v), (R₂.idem β).val = E.e (r v β))
    (g : T.G) (α : R₁.Idx (T.src g)) (β : R₂.Idx (T.tgt g))
    (a : regularVertexSpace E (l (T.src g) α)) (b : leftRegularVertexSpace E (r (T.tgt g) β)) :
    cellGradingProjEquiv k R₁ R₂ (T.deg g - 1) E l r hl hr
        ⟨cell1 (R_L := R₁) (R_R := R₂) g α β a.1 b.1,
          cell1_mem_grading_degreeZero k R₁ R₂ g α β a.1 b.1⟩ =
      @Pi.single (cellSpec k R₁ R₂ (T.deg g - 1) l r).Idx _ _
        (cellSpec k R₁ R₂ (T.deg g - 1) l r).decEqIdx
        ⟨Sum.inr ⟨g, α, β⟩, rfl⟩ (vertexSpaceTensor E a b) := by
  let S := cellSpec k R₁ R₂ (T.deg g - 1) l r
  let _ : DecidableEq S.Idx := S.decEqIdx
  let j : S.Idx := ⟨Sum.inr ⟨g, α, β⟩, rfl⟩
  funext i
  apply Subtype.ext
  rw [cellGradingProjEquiv_apply_val]
  dsimp only
  by_cases hi : i = j
  · subst i
    rw [Pi.single_eq_same, cell1_apply_eq]
    unfold cellPieceTensor cornerTmul
    change baseChangeEnvEquiv k (bcTmul (a.1 * (R₁.idem α).val) ((R₂.idem β).val * b.1)) = _
    rw [baseChangeEnvEquiv_tmul, hl, hr, (mem_regularVertexSpace E _ _).mp a.2,
      (mem_leftRegularVertexSpace E _ _).mp b.2]
    rfl
  · have hi' : i.1 ≠ (Sum.inr ⟨g, α, β⟩ : CellIdx T R₁ R₂) :=
      fun h ↦ hi (Subtype.ext h)
    rw [Pi.single_eq_of_ne hi, cell1_apply_ne _ _ _ _ _ hi', map_zero, map_zero]
    rfl

end GorensteinSymmetry.Part23
