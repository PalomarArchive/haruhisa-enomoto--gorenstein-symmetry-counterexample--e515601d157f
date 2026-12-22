module

public import GorensteinSymmetry.Part23.RelationReducedComplex

/-! # Projective ordinary bimodules underlying the reduced cells -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open DifferentialGraded DifferentialGradedAlgebra
open scoped TensorProduct

universe u

variable (k : Type u) [Field k]
variable {A : Type u} [Ring A] [Algebra k A]

local notation "D" => degreeZero k A

/-- Identify the underlying tensor product with the enveloping algebra by
taking the opposite on the second factor. -/
def baseChangeEnvEquiv : (baseChangeModule D D).M ≃ₗ[k] EnvAlg k A :=
  (GradedTensorProduct.of k (D).grading (D).grading).symm.trans
    (TensorProduct.congr (LinearEquiv.refl k A) (MulOpposite.opLinearEquiv k))

@[simp]
theorem baseChangeEnvEquiv_tmul (a b : A) :
    baseChangeEnvEquiv k (bcTmul (B_L := D) (B_R := D) a b) = a ⊗ₜ[k] MulOpposite.op b := by
  unfold baseChangeEnvEquiv
  change TensorProduct.congr (LinearEquiv.refl k A) (MulOpposite.opLinearEquiv k)
    ((GradedTensorProduct.of k (D).grading (D).grading).symm
      ((GradedTensorProduct.of k (D).grading (D).grading) (a ⊗ₜ[k] b))) = _
  simp

/-- The corner projection becomes right multiplication by the corresponding
enveloping idempotent. -/
theorem baseChangeEnvEquiv_cornerIdem (E : VertexIdempotents k A)
    (v w : Part1.Vertex) (p q : DGIdem D) (hp : p.val = E.e v) (hq : q.val = E.e w)
    (z : (baseChangeModule D D).M) :
    baseChangeEnvEquiv k ((cornerIdem p q).toFun z) =
      baseChangeEnvEquiv k z * E.ePair v w := by
  induction z using baseChange_induction with
  | tmul a b =>
    change baseChangeEnvEquiv k (gradedTensorMap (LinearMap.mulRight k p.val)
      (LinearMap.mulLeft k q.val) (bcTmul a b)) = _
    rw [gradedTensorMap_tmul, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
    rw [baseChangeEnvEquiv_tmul, baseChangeEnvEquiv_tmul, VertexIdempotents.ePair,
      Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, hp, hq]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy, add_mul]

/-- A reduced corner is the elementary projective bimodule for its two
vertex labels, viewed as a vector space. -/
def cornerEnvEquiv (E : VertexIdempotents k A)
    (v w : Part1.Vertex) (p q : DGIdem D) (hp : p.val = E.e v) (hq : q.val = E.e w) :
    (cornerMod p q).M ≃ₗ[k] (E.elemProj v w).restrictScalars k where
  toFun x := ⟨baseChangeEnvEquiv k x.1, by
    change baseChangeEnvEquiv k x.1 * E.ePair v w = baseChangeEnvEquiv k x.1
    rw [← baseChangeEnvEquiv_cornerIdem k E v w p q hp hq, x.2]⟩
  invFun x := ⟨(baseChangeEnvEquiv k).symm x.1, by
    change (cornerIdem p q).toFun ((baseChangeEnvEquiv k).symm x.1) =
      (baseChangeEnvEquiv k).symm x.1
    apply (baseChangeEnvEquiv k).injective
    rw [baseChangeEnvEquiv_cornerIdem k E v w p q hp hq, LinearEquiv.apply_symm_apply]
    exact x.2⟩
  left_inv x := Subtype.ext ((baseChangeEnvEquiv k).symm_apply_apply x.1)
  right_inv x := Subtype.ext ((baseChangeEnvEquiv k).apply_symm_apply x.1)
  map_add' x y := Subtype.ext (map_add (baseChangeEnvEquiv k) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (baseChangeEnvEquiv k) c x.1)

section ProjectiveCells

variable {T : FreeGradedQuiverDGA k}
variable (R₁ R₂ : MatrixRep T (degreeZero k A))

/-- The elementary projective indexed by a reduced cell uses the label of
each matrix copy at its corresponding endpoint. -/
abbrev cellSpec [Finite T.V] [Finite T.G] (n : ℤ)
    (l : ∀ v, R₁.Idx v → Part1.Vertex) (r : ∀ v, R₂.Idx v → Part1.Vertex) : ProjSpec where
  Idx := {i : CellIdx T R₁ R₂ // cellShift k i = n}
  fintypeIdx := Fintype.ofFinite _
  decEqIdx := Classical.decEq _
  src i := match i.1 with
    | .inl ⟨v, α, _⟩ => l v α
    | .inr ⟨g, α, _⟩ => l (T.src g) α
  tgt i := match i.1 with
    | .inl ⟨v, _, β⟩ => r v β
    | .inr ⟨g, _, β⟩ => r (T.tgt g) β

/-- The degree of the reduced diagonal as a direct sum of elementary
projective bimodules, on the underlying vector spaces. -/
def cellGradingProjEquiv [Finite T.V] [Finite T.G] (n : ℤ) (E : VertexIdempotents k A)
    (l : ∀ v, R₁.Idx v → Part1.Vertex) (r : ∀ v, R₂.Idx v → Part1.Vertex)
    (hl : ∀ v (α : R₁.Idx v), (R₁.idem α).val = E.e (l v α))
    (hr : ∀ v (β : R₂.Idx v), (R₂.idem β).val = E.e (r v β)) :
    (cellRightModule T R₁ R₂).grading n ≃ₗ[k]
      (∀ i : (cellSpec k R₁ R₂ n l r).Idx,
        (E.elemProj ((cellSpec k R₁ R₂ n l r).src i)
          ((cellSpec k R₁ R₂ n l r).tgt i)).restrictScalars k) := by
  refine (cellGradingEquiv k R₁ R₂ n).trans (LinearEquiv.piCongrRight fun i ↦ ?_)
  rcases i with ⟨⟨v, α, β⟩ | ⟨g, α, β⟩, hi⟩
  · exact cornerEnvEquiv k E (l v α) (r v β) (R₁.idem α) (R₂.idem β) (hl v α) (hr v β)
  · exact cornerEnvEquiv k E (l (T.src g) α) (r (T.tgt g) β)
      (R₁.idem α) (R₂.idem β) (hl _ α) (hr _ β)

/-- The underlying tensor of a reduced cell element. -/
@[expose] def cellPieceTensor (i : CellIdx T R₁ R₂) :
    (cellPiece T R₁ R₂ i).M →ₗ[k] (baseChangeModule D D).M := by
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
  · exact (idempotentSummandSubmodule (baseChangeModule D D)
      (cornerIdem (R₁.idem α) (R₂.idem β))).subtype
  · exact (idempotentSummandSubmodule (baseChangeModule D D)
      (cornerIdem (R₁.idem α) (R₂.idem β))).subtype

theorem cellGradingProjEquiv_apply_val [Finite T.V] [Finite T.G] (n : ℤ)
    (E : VertexIdempotents k A) (l : ∀ v, R₁.Idx v → Part1.Vertex) (r : ∀ v, R₂.Idx v → Part1.Vertex)
    (hl : ∀ v (α : R₁.Idx v), (R₁.idem α).val = E.e (l v α))
    (hr : ∀ v (β : R₂.Idx v), (R₂.idem β).val = E.e (r v β))
    (x : (cellRightModule T R₁ R₂).grading n) (i : (cellSpec k R₁ R₂ n l r).Idx) :
    (cellGradingProjEquiv k R₁ R₂ n E l r hl hr x i).1 =
      baseChangeEnvEquiv k (cellPieceTensor k R₁ R₂ i.1 (x.1 i.1)) := by
  rcases i with ⟨⟨v, α, β⟩ | ⟨g, α, β⟩, hi⟩ <;>
    unfold cellGradingProjEquiv cellGradingEquiv cornerEnvEquiv cellPieceTensor <;> rfl

/-- A pure vertex cell lies in degree zero after reduction. -/
theorem cell0_mem_grading_degreeZero (v : T.V) (α : R₁.Idx v) (β : R₂.Idx v) (a b : (D).A) :
    cell0 (R_L := R₁) (R_R := R₂) v α β a b ∈ (cellRightModule T R₁ R₂).grading 0 := by
  intro i
  by_cases hi : i = Sum.inl ⟨v, α, β⟩
  · subst i
    exact cellPiece_mem_grading_shift k R₁ R₂ _ _
  · rw [cell0_apply_ne _ _ _ _ _ hi]
    exact Submodule.zero_mem _

/-- A pure generator cell belongs to the degree of that cell. -/
theorem cell1_mem_grading_degreeZero (g : T.G) (α : R₁.Idx (T.src g)) (β : R₂.Idx (T.tgt g)) (a b : (D).A) :
    cell1 (R_L := R₁) (R_R := R₂) g α β a b ∈ (cellRightModule T R₁ R₂).grading (T.deg g - 1) := by
  intro i
  by_cases hi : i = Sum.inr ⟨g, α, β⟩
  · subst i
    exact cellPiece_mem_grading_shift k R₁ R₂ _ _
  · rw [cell1_apply_ne _ _ _ _ _ hi]
    exact Submodule.zero_mem _

end ProjectiveCells

end GorensteinSymmetry.Part23
