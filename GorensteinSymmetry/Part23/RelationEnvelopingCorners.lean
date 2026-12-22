module

public import GorensteinSymmetry.Part23.RelationVertexCorners
public import GorensteinSymmetry.Part23.OrdinarySubstitution
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.NoncommRing

/-! # Directed corners of the enveloping algebra -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1
open scoped TensorProduct

universe u

variable (k : Type u) [Field k]

abbrev relationEnv := EnvAlg k (RelationH0 k)

/-- The vertex idempotents of the enveloping algebra, indexed by pairs. -/
abbrev relationPairIdem (i : Vertex × Vertex) : relationEnv k :=
  (relationVertexIdempotents k).ePair i.1 i.2

/-- A rank increasing on all nonzero off-diagonal enveloping corners. -/
@[expose] def relationPairRank (i : Vertex × Vertex) : ℕ := (Vertex.idx i.1).val + (16 - (Vertex.idx i.2).val)

private theorem relationVertex_mul_mul_corner (i j : Vertex) (x : RelationH0 k) :
    relationVertex k i * (relationVertex k i * x * relationVertex k j) * relationVertex k j =
      relationVertex k i * x * relationVertex k j := by
  calc
    _ = (relationVertex k i * relationVertex k i) * x * (relationVertex k j * relationVertex k j) := by
      noncomm_ring
    _ = _ := by rw [relationVertex_sq, relationVertex_sq]

private theorem relationPairIdem_tmul (i j : Vertex × Vertex) (x y : RelationH0 k) :
    relationPairIdem k i * (x ⊗ₜ[k] MulOpposite.op y) * relationPairIdem k j =
      (relationVertex k i.1 * x * relationVertex k j.1) ⊗ₜ[k]
        MulOpposite.op (relationVertex k j.2 * y * relationVertex k i.2) := by
  simp only [relationPairIdem, VertexIdempotents.ePair, Algebra.TensorProduct.tmul_mul_tmul,
    ← MulOpposite.op_mul, mul_assoc]
  rfl

/-- A rank can only decrease when the enveloping corner vanishes. -/
theorem relationPairCorner_eq_zero (i j : Vertex × Vertex) (h : ¬ i.1 ≤ j.1 ∨ ¬ j.2 ≤ i.2)
    (z : relationEnv k) : relationPairIdem k i * z * relationPairIdem k j = 0 := by
  refine TensorProduct.inductionOn (motive := fun p : relationEnv k ↦
    relationPairIdem k i * p * relationPairIdem k j = 0) z ?_ ?_
  · intro x y
    change relationPairIdem k i * (x ⊗ₜ[k] MulOpposite.op y.unop) * relationPairIdem k j = 0
    rw [relationPairIdem_tmul]
    rcases h with h | h
    · rw [relationVertexCorner_eq_zero k (lt_of_not_ge h) _ (relationVertex_mul_mul_corner k _ _ _),
        TensorProduct.zero_tmul]
    · rw [relationVertexCorner_eq_zero k (lt_of_not_ge h) _ (relationVertex_mul_mul_corner k _ _ _),
        MulOpposite.op_zero, TensorProduct.tmul_zero]
  · intro x y hx hy
    rw [mul_add, add_mul, hx, hy, add_zero]

/-- Nonzero enveloping corners link distinct pairs only in increasing rank order. -/
theorem relationPairRank_lt_of_corner_ne_zero (i j : Vertex × Vertex) (hij : i ≠ j)
    (z : relationEnv k) (hz : relationPairIdem k i * z * relationPairIdem k j ≠ 0) :
    relationPairRank i < relationPairRank j := by
  have ha : i.1 ≤ j.1 := by by_contra h; exact hz (relationPairCorner_eq_zero k i j (Or.inl h) z)
  have hb : j.2 ≤ i.2 := by by_contra h; exact hz (relationPairCorner_eq_zero k i j (Or.inr h) z)
  have ht : (Vertex.idx i.2).val ≤ 16 := by have := (Vertex.idx i.2).isLt; omega
  have ht' : (Vertex.idx j.2).val ≤ 16 := by have := (Vertex.idx j.2).isLt; omega
  by_cases h₁ : i.1 = j.1
  · have h₂ : j.2 < i.2 := lt_of_le_of_ne hb (fun h ↦ hij (Prod.ext h₁ h.symm))
    rw [Vertex.lt_iff_idx_lt] at h₂
    unfold relationPairRank
    rw [h₁]
    exact Nat.add_lt_add_left (by omega) _
  · have h₁' := Vertex.lt_iff_idx_lt.mp (lt_of_le_of_ne ha h₁)
    have h₂ := Vertex.le_iff_idx_le.mp hb
    unfold relationPairRank
    omega

/-- The diagonal enveloping corner is the span of the pair idempotent. -/
theorem relationPairCorner_eq_smul (i : Vertex × Vertex) (z : relationEnv k) :
    ∃ c : k, relationPairIdem k i * z * relationPairIdem k i = c • relationPairIdem k i := by
  refine TensorProduct.inductionOn (motive := fun p : relationEnv k ↦
    ∃ c : k, relationPairIdem k i * p * relationPairIdem k i = c • relationPairIdem k i) z ?_ ?_
  · intro x y
    obtain ⟨a, ha⟩ := relationVertexCorner_eq_smul k i.1 _ (relationVertex_mul_mul_corner k i.1 i.1 x)
    obtain ⟨b, hb⟩ := relationVertexCorner_eq_smul k i.2 _ (relationVertex_mul_mul_corner k i.2 i.2 y.unop)
    refine ⟨a * b, ?_⟩
    change relationPairIdem k i * (x ⊗ₜ[k] MulOpposite.op y.unop) * relationPairIdem k i = _
    rw [relationPairIdem_tmul, ha, hb, MulOpposite.op_smul]
    exact TensorProduct.smul_tmul_smul a b (relationVertex k i.1) (MulOpposite.op (relationVertex k i.2))
  · rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [mul_add, add_mul, ha, hb, add_smul]⟩

/-- Every enveloping pair idempotent is nonzero. -/
theorem relationPairIdem_ne_zero (i : Vertex × Vertex) : relationPairIdem k i ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k (relationVertex_ne_zero k i.1)
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one k (relationVertex_ne_zero k i.2)
  intro h
  let L := (TensorProduct.lid k k).toLinearMap.comp
    (TensorProduct.map f (g.comp (MulOpposite.opLinearEquiv k).symm.toLinearMap))
  have h' := congrArg L h
  change (TensorProduct.lid k k) (TensorProduct.map f (g.comp (MulOpposite.opLinearEquiv k).symm.toLinearMap)
    (relationVertex k i.1 ⊗ₜ[k] MulOpposite.op (relationVertex k i.2))) = L 0 at h'
  rw [TensorProduct.map_tmul, LinearMap.comp_apply] at h'
  change (TensorProduct.lid k k) (f (relationVertex k i.1) ⊗ₜ[k] g (relationVertex k i.2)) = L 0 at h'
  rw [hf, hg, TensorProduct.lid_tmul, one_smul, map_zero] at h'
  exact one_ne_zero h'

end GorensteinSymmetry.Part23
