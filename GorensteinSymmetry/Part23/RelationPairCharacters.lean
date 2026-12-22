module

public import GorensteinSymmetry.Part23.RelationEnvelopingCorners

/-! # The scalar characters for the enveloping vertex pairs -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

private def relationPairScalar (i : Vertex × Vertex) (x : relationEnv k) : k :=
  (relationPairCorner_eq_smul k i x).choose

private theorem relationPairScalar_eq (i : Vertex × Vertex) (x : relationEnv k) :
    relationPairIdem k i * x * relationPairIdem k i = relationPairScalar k i x • relationPairIdem k i :=
  (relationPairCorner_eq_smul k i x).choose_spec

private theorem relationPairScalar_unique (i : Vertex × Vertex) (x : relationEnv k) (c : k)
    (h : relationPairIdem k i * x * relationPairIdem k i = c • relationPairIdem k i) :
    relationPairScalar k i x = c :=
  smul_left_injective k (relationPairIdem_ne_zero k i) ((relationPairScalar_eq k i x).symm.trans h)

private theorem relationPairIdem_mul_self (i : Vertex × Vertex) :
    relationPairIdem k i * relationPairIdem k i = relationPairIdem k i :=
  (relationVertexIdempotents k).ePair_mul_self i.1 i.2

private theorem relationPairIdem_mul_of_ne {i j : Vertex × Vertex} (h : i ≠ j) :
    relationPairIdem k i * relationPairIdem k j = 0 :=
  (relationVertexIdempotents k).ePair_mul_of_ne (fun ⟨h₁, h₂⟩ ↦ h (Prod.ext h₁ h₂))

private theorem offDiagonal_product_zero {i j : Vertex × Vertex} (h : i ≠ j) (x y : relationEnv k) :
    (relationPairIdem k i * x * relationPairIdem k j) *
      (relationPairIdem k j * y * relationPairIdem k i) = 0 := by
  by_cases hx : relationPairIdem k i * x * relationPairIdem k j = 0
  · rw [hx, zero_mul]
  by_cases hy : relationPairIdem k j * y * relationPairIdem k i = 0
  · rw [hy, mul_zero]
  exact ((relationPairRank_lt_of_corner_ne_zero k i j h x hx).asymm
    (relationPairRank_lt_of_corner_ne_zero k j i h.symm y hy)).elim

private theorem relationPairIdem_sandwich_mul (i : Vertex × Vertex) (x y : relationEnv k) :
    relationPairIdem k i * (x * y) * relationPairIdem k i =
      (relationPairIdem k i * x * relationPairIdem k i) *
        (relationPairIdem k i * y * relationPairIdem k i) := by
  classical
  have hsum : ∑ j : Vertex × Vertex, relationPairIdem k j = 1 := by
    rw [Fintype.sum_prod_type]
    exact (relationVertexIdempotents k).sum_ePair
  calc
    _ = relationPairIdem k i * x * (∑ j : Vertex × Vertex, relationPairIdem k j) * y * relationPairIdem k i := by
      rw [hsum, mul_one]
      noncomm_ring
    _ = ∑ j : Vertex × Vertex, (relationPairIdem k i * x * relationPairIdem k j) *
          (relationPairIdem k j * y * relationPairIdem k i) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      trans (relationPairIdem k i * x) * (relationPairIdem k j * relationPairIdem k j) * y *
        relationPairIdem k i
      · rw [relationPairIdem_mul_self]
      · noncomm_ring
    _ = _ := by
      rw [Finset.sum_eq_single i]
      · intro j _ hj
        exact offDiagonal_product_zero k hj.symm x y
      · simp

/-- The scalar by which an enveloping element acts at a vertex pair. -/
def relationPairCharacter (i : Vertex × Vertex) : relationEnv k →ₐ[k] k where
  toFun := relationPairScalar k i
  map_one' := relationPairScalar_unique k i 1 1 (by rw [mul_one, relationPairIdem_mul_self, one_smul])
  map_zero' := relationPairScalar_unique k i 0 0 (by rw [mul_zero, zero_mul, zero_smul])
  map_add' x y := relationPairScalar_unique k i (x + y) _ (by
    rw [mul_add, add_mul, relationPairScalar_eq, relationPairScalar_eq, add_smul])
  map_mul' x y := relationPairScalar_unique k i (x * y) _ (by
    rw [relationPairIdem_sandwich_mul, relationPairScalar_eq, relationPairScalar_eq,
      smul_mul_assoc, mul_smul_comm, relationPairIdem_mul_self, smul_smul])
  commutes' c := relationPairScalar_unique k i (algebraMap k (relationEnv k) c) c (by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, relationPairIdem_mul_self])

/-- A pair idempotent acts by one on its own character and zero on the others. -/
theorem relationPairCharacter_idem (i j : Vertex × Vertex) :
    relationPairCharacter k i (relationPairIdem k j) = if i = j then 1 else 0 := by
  change relationPairScalar k i (relationPairIdem k j) = _
  by_cases h : i = j
  · subst j
    exact relationPairScalar_unique k i _ _ (by rw [ite_eq_left rfl, relationPairIdem_mul_self,
      relationPairIdem_mul_self, one_smul])
  · exact relationPairScalar_unique k i _ _ (by rw [ite_eq_right h, relationPairIdem_mul_of_ne k h,
      zero_mul, zero_smul])

end GorensteinSymmetry.Part23
