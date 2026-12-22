module

public import GorensteinSymmetry.Part23.ReducedFoxDerivative
public import GorensteinSymmetry.Part23.GammaChainRule
public import GorensteinSymmetry.Part23.ReducedBoundary

/-! # Corner lifts of reduced cells

A reduced cell element supported at a pair of vertex idempotents is the
reduced derivative of an element of the corresponding corner of the path
algebra, and of a corner cycle when it is a cycle in degree minus two. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open DifferentialGradedAlgebra
open scoped TensorProduct

universe u

variable {k : Type u} [Field k] {T : FreeGradedQuiverDGA k}

section Corner

lemma PathAlg.e_mul_mul_e_mem_corner (u v : T.V) (x : PathAlg k T.toFreeGradedQuiver) :
    PathAlg.e (k := k) u * x * PathAlg.e v ∈ PathAlg.corner (k := k) u v := by
  rw [← PathAlg.sum_coeff_smul_ofWord x, Finset.mul_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun w _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc]
  refine Submodule.smul_mem _ _ ?_
  rw [PathAlg.e_mul_ofWord]
  split_ifs with h₁
  · rw [PathAlg.ofWord_mul_e]
    split_ifs with h₂
    · exact PathAlg.single_mem_corner h₁.symm h₂ 1
    · exact Submodule.zero_mem _
  · rw [zero_mul]; exact Submodule.zero_mem _

variable {B₁ B₂ : DifferentialGradedAlgebra.{u, u} k} (R₁ : MatrixRep T B₁) (R₂ : MatrixRep T B₂)

lemma cellDeriv_ofWord_of_ne (u v : T.V) (α : R₁.Idx u) (β : R₂.Idx v) (w : PathWord T.toFreeGradedQuiver)
    (h : ¬ (w.src = u ∧ w.tgt = v)) : cellDeriv R₁ R₂ u v α β (PathAlg.ofWord w) = 0 := by
  simp only [cellDeriv, PathAlg.liftWord_ofWord]
  by_cases hu : w.src = u
  · have hv : ¬ w.tgt = v := fun hv ↦ h ⟨hu, hv⟩
    simp [hu, hv]
  · simp [hu]

lemma cellDeriv_eq_zero_of_mem_corner {u v u' v' : T.V} {x : PathAlg k T.toFreeGradedQuiver}
    (hx : x ∈ PathAlg.corner (k := k) u v) (h : ¬ (u = u' ∧ v = v')) (α : R₁.Idx u') (β : R₂.Idx v') :
    cellDeriv R₁ R₂ u' v' α β x = 0 := by
  rw [← PathAlg.sum_coeff_smul_ofWord x, map_sum]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  have hw' := hx w (Finsupp.mem_support_iff.mp hw)
  rw [map_smul, cellDeriv_ofWord_of_ne R₁ R₂ u' v' α β w (fun h' ↦ h ⟨hw'.1.symm.trans h'.1,
    hw'.2.symm.trans h'.2⟩), smul_zero]

lemma cellDeriv_e_mul_mul_e (u v : T.V) (α : R₁.Idx u) (β : R₂.Idx v) (x : PathAlg k T.toFreeGradedQuiver) :
    cellDeriv R₁ R₂ u v α β (PathAlg.e (k := k) u * x * PathAlg.e v) = cellDeriv R₁ R₂ u v α β x := by
  conv_lhs => rw [← PathAlg.sum_coeff_smul_ofWord x]
  conv_rhs => rw [← PathAlg.sum_coeff_smul_ofWord x]
  rw [Finset.mul_sum, Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul]
  congr 1
  rw [PathAlg.e_mul_ofWord]
  by_cases h₁ : u = w.src
  · rw [ite_eq_left h₁, PathAlg.ofWord_mul_e]
    by_cases h₂ : w.tgt = v
    · rw [ite_eq_left h₂]
    · rw [ite_eq_right h₂, map_zero, cellDeriv_ofWord_of_ne R₁ R₂ u v α β w (fun h ↦ h₂ h.2)]
  · rw [ite_eq_right h₁, zero_mul, map_zero, cellDeriv_ofWord_of_ne R₁ R₂ u v α β w (fun h ↦ h₁ h.1.symm)]

end Corner

section DegreeZero

variable {A : Type u} [Ring A] [Algebra k A]

theorem cellOuterAct_outer {B₁ B₂ : DifferentialGradedAlgebra.{u, u} k}
    {R₁ : MatrixRep T B₁} {R₂ : MatrixRep T B₂} (a a' : B₁.A) (b b' : B₂.A) (x : CellCarrier T R₁ R₂) :
    cellOuterAct k a b (cellOuterAct k a' b' x) = cellOuterAct k (a * a') (b' * b) x := by
  change cellOuterAct k a b (cellLeftSMul a' (cellRightAct k b' x)) = _
  rw [cellOuterAct_left, cellOuterAct_right]

/-- Over degree-zero coefficients the derivative at a pair of copies is
supported at their idempotents. -/
theorem cellDeriv_outer_idem (R₁ R₂ : MatrixRep T (degreeZero k A)) (u w : T.V) (α : R₁.Idx u) (β : R₂.Idx w)
    (x : PathAlg k T.toFreeGradedQuiver) :
    cellOuterAct k (R₁.idem α).val (R₂.idem β).val (cellDeriv R₁ R₂ u w α β x) = cellDeriv R₁ R₂ u w α β x := by
  change cellOuterLinear k (R₁ := R₁) (R₂ := R₂) (R₁.idem α).val (R₂.idem β).val (cellDeriv R₁ R₂ u w α β x) = _
  induction x using PathAlg.induction_word with
  | zero => simp only [map_zero]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | smul c x hx => simp only [map_smul, hx]
  | ofWord W =>
    rcases W with ⟨u', w', p⟩
    simp only [cellDeriv, PathAlg.liftWord_ofWord]
    by_cases hu : u' = u
    · subst hu
      by_cases hw : w' = w
      · subst hw
        simp only [↓reduceDIte]
        rw [cellDerivPath_eq_cuts' k R₁ R₂ p α β, map_list_sum, List.map_map]
        exact congrArg List.sum (List.map_congr_left (fun c _ ↦ evalCellPathCut_outer_idem k R₁ R₂ c α β))
      · simp only [↓reduceDIte, hw, map_zero]
    · simp only [hu, ↓reduceDIte, map_zero]

variable (π : T.toDGA.Hom (degreeZero k A))

open FoxReduction

theorem foxDelta_of_mem_corner {u v : T.V} {x : PathAlg k T.toFreeGradedQuiver}
    (hx : x ∈ PathAlg.corner (k := k) u v) :
    foxDelta π x = cellDeriv (MatrixRep.ofHom T π) (MatrixRep.ofHom T π) u v PUnit.unit PUnit.unit x := by
  classical
  rw [foxDelta_apply, Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · intro v' _ hv'
      exact cellDeriv_eq_zero_of_mem_corner _ _ hx (fun h ↦ hv' h.2.symm) _ _
    · simp
  · intro u' _ hu'
    exact Finset.sum_eq_zero fun v' _ ↦
      cellDeriv_eq_zero_of_mem_corner _ _ hx (fun h ↦ hu' h.1.symm) _ _
  · simp

theorem cellDeriv_eq_outer_foxDelta (u v : T.V) (x : PathAlg k T.toFreeGradedQuiver) :
    cellDeriv (MatrixRep.ofHom T π) (MatrixRep.ofHom T π) u v PUnit.unit PUnit.unit x =
      cellOuterAct k (π.toAlgebraHom (PathAlg.e u)) (π.toAlgebraHom (PathAlg.e v)) (foxDelta π x) := by
  classical
  let D := MatrixRep.ofHom T π
  have hid : ∀ w : T.V, (D.idem (v := w) PUnit.unit).val = π.toAlgebraHom (PathAlg.e w) := fun _ ↦ rfl
  rw [foxDelta_apply]
  change _ = cellOuterLinear k (R₁ := D) (R₂ := D) _ _ (∑ u' : T.V, ∑ v' : T.V,
    cellDeriv D D u' v' PUnit.unit PUnit.unit x)
  rw [map_sum, Finset.sum_eq_single u]
  · rw [map_sum, Finset.sum_eq_single v]
    · rw [← hid, ← hid]
      exact (cellDeriv_outer_idem D D u v PUnit.unit PUnit.unit x).symm
    · intro v' _ hv'
      change cellOuterAct k _ _ (cellDeriv D D u v' PUnit.unit PUnit.unit x) = 0
      have hz : FoxReduction.πA π (PathAlg.e (k := k) v') * FoxReduction.πA π (PathAlg.e v) = 0 := by
        rw [FoxReduction.πA_e_mul_e, ite_eq_right hv']
      rw [← cellDeriv_outer_idem D D u v' PUnit.unit PUnit.unit x, cellOuterAct_outer, hid, hid]
      erw [hz]
      exact (congrArg (cellLeftSMul (R_L := D) (R_R := D) _)
        (FoxReduction.cellCarrier_op_zero_smul (R₁ := D) (R₂ := D) _)).trans
        ((cellCarrierLeftModule T D D).smul_zero _)
    · simp
  · intro u' _ hu'
    rw [map_sum]
    refine Finset.sum_eq_zero fun v' _ ↦ ?_
    change cellOuterAct k _ _ (cellDeriv D D u' v' PUnit.unit PUnit.unit x) = 0
    have hz : FoxReduction.πA π (PathAlg.e (k := k) u) * FoxReduction.πA π (PathAlg.e u') = 0 := by
      rw [FoxReduction.πA_e_mul_e, ite_eq_right (Ne.symm hu')]
    rw [← cellDeriv_outer_idem D D u' v' PUnit.unit PUnit.unit x, cellOuterAct_outer, hid, hid]
    erw [hz]
    exact cellLeftSMul_zero_left _
  · simp

end DegreeZero

section Lifts

variable {A : Type u} [Ring A] [Algebra k A] {π : T.toDGA.Hom (degreeZero k A)}

open FoxReduction

lemma e_mul_mul_e_mem_grading (u v : T.V) {n : ℤ} {z : PathAlg k T.toFreeGradedQuiver}
    (hz : z ∈ PathAlg.grading (k := k) n) :
    PathAlg.e (k := k) u * z * PathAlg.e v ∈ PathAlg.grading (k := k) (Q := T.toFreeGradedQuiver) n := by
  have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded (PathAlg.e_mem_grading_zero (k := k) u) hz)
    (PathAlg.e_mem_grading_zero (k := k) v)
  rwa [zero_add, add_zero] at h

lemma foxDelta_e_mul_mul_e (u v : T.V) (z : PathAlg k T.toFreeGradedQuiver) :
    foxDelta π (PathAlg.e (k := k) u * z * PathAlg.e v) =
      cellOuterAct k (π.toAlgebraHom (PathAlg.e u)) (π.toAlgebraHom (PathAlg.e v)) (foxDelta π z) := by
  rw [foxDelta_of_mem_corner π (PathAlg.e_mul_mul_e_mem_corner u v z), cellDeriv_e_mul_mul_e,
    cellDeriv_eq_outer_foxDelta]

lemma d_e_mul_mul_e (u v : T.V) {n : ℤ} {z : PathAlg k T.toFreeGradedQuiver}
    (hz : z ∈ PathAlg.grading (k := k) n) :
    T.d (PathAlg.e (k := k) u * z * PathAlg.e v) = PathAlg.e (k := k) u * T.d z * PathAlg.e v := by
  have he : ∀ w : T.V, T.d (PathAlg.e (k := k) w) = 0 := fun w ↦ d_of_mem_zero (PathAlg.e_mem_grading_zero w)
  have h₁ : T.d (PathAlg.e (k := k) u * z * PathAlg.e v) =
      T.d (PathAlg.e (k := k) u * z) * PathAlg.e v +
        ((n : ℤ).negOnePow : ℤ) • (PathAlg.e (k := k) u * z * T.d (PathAlg.e v)) := by
    have h := T.toDGA.leibniz n 0 (PathAlg.e (k := k) u * z) (PathAlg.e v)
      (by
        have h' := SetLike.mul_mem_graded (PathAlg.e_mem_grading_zero (k := k) u) hz
        rw [zero_add] at h'
        exact h')
      (PathAlg.e_mem_grading_zero v)
    exact h
  rw [h₁, he, mul_zero, smul_zero, add_zero, d_mul_of_mem_zero (PathAlg.e_mem_grading_zero u) hz]

/-- A reduced cell element with the idempotent support of a vertex pair is
the reduced derivative of a corner element one degree up. -/
theorem exists_corner_foxDelta (hπ : IsH0Quotient π) [Finite T.V] [Finite T.G] {E : VertexIdempotents k A}
    (L : ReducedCellLabels k E (MatrixRep.ofHom T π) (MatrixRep.ofHom T π)) {n : ℤ}
    (hn₀ : n ≠ 0) (hn₁ : n ≠ -1) (u v : T.V)
    {x : CellCarrier T (MatrixRep.ofHom T π) (MatrixRep.ofHom T π)}
    (hx : x ∈ (cellRightModule T (MatrixRep.ofHom T π) (MatrixRep.ofHom T π)).grading n)
    (hxc : cellOuterAct k (π.toAlgebraHom (PathAlg.e u)) (π.toAlgebraHom (PathAlg.e v)) x = x) :
    ∃ c ∈ PathAlg.corner (k := k) u v, c ∈ PathAlg.grading (k := k) (Q := T.toFreeGradedQuiver) (n + 1) ∧
      foxDelta π c = x := by
  obtain ⟨z, hz, hfz⟩ := exists_foxDelta_eq hπ L hn₀ hn₁ hx
  refine ⟨_, PathAlg.e_mul_mul_e_mem_corner u v z, e_mul_mul_e_mem_grading u v hz, ?_⟩
  rw [foxDelta_e_mul_mul_e, hfz, hxc]

/-- A reduced cell cycle in degree minus two with the idempotent support of a
vertex pair is the reduced derivative of a corner cycle. -/
theorem exists_corner_cycle (hπ : IsH0Quotient π) [Finite T.V] [Finite T.G] {E : VertexIdempotents k A}
    (L : ReducedCellLabels k E (MatrixRep.ofHom T π) (MatrixRep.ofHom T π)) (u v : T.V)
    {x : CellCarrier T (MatrixRep.ofHom T π) (MatrixRep.ofHom T π)}
    (hx : x ∈ (cellRightModule T (MatrixRep.ofHom T π) (MatrixRep.ofHom T π)).grading (-2))
    (hxd : cellTotalD (MatrixRep.ofHom T π) (MatrixRep.ofHom T π) x = 0)
    (hxc : cellOuterAct k (π.toAlgebraHom (PathAlg.e u)) (π.toAlgebraHom (PathAlg.e v)) x = x) :
    ∃ c ∈ PathAlg.corner (k := k) u v, c ∈ PathAlg.grading (k := k) (Q := T.toFreeGradedQuiver) (-1) ∧
      T.d c = 0 ∧ foxDelta π c = x := by
  obtain ⟨z₀, hz₀, hfz₀⟩ := exists_foxDelta_eq hπ L (by decide) (by decide) hx
  have hz₀' : z₀ ∈ PathAlg.grading (k := k) (Q := T.toFreeGradedQuiver) (-1) := by simpa using hz₀
  obtain ⟨z, hz, hdz, hfz⟩ := exists_cycle_of_foxDelta hπ hz₀' (by rw [hfz₀]; exact hxd)
  refine ⟨_, PathAlg.e_mul_mul_e_mem_corner u v z, e_mul_mul_e_mem_grading u v hz, ?_, ?_⟩
  · rw [d_e_mul_mul_e u v hz, hdz, mul_zero, zero_mul]
  · rw [foxDelta_e_mul_mul_e, hfz, hfz₀, hxc]

end Lifts

end GorensteinSymmetry.Part23
