module

public import GorensteinSymmetry.Part5.DualBimodule
public import StacksFrontier.Algebra.DifferentialGraded.Endomorphism.BimoduleOfTensor

/-! # The `k`-dual of a right module, as a right module over the opposite algebra

A right dg `A`-module `M` is a left dg `Aᵒᵖ`-module by `a • x = (-1)^{|a||x|} x · a`
(`toLeftOpp`). Its graded `k`-dual `KDual.kDualLeft` is then a right dg `Aᵒᵖ`-module
(`kDualOpp`), with `(ξ · a)(x) = ξ(a • x)`. -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule DifferentialGraded DifferentialGraded.LeftModule
  DifferentialGraded.Bimodule

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k] {A : DifferentialGradedAlgebra.{u, u} k}

lemma ksign_prod (m n : ℤ) :
    koszulQuadraticSign m * koszulQuadraticSign n * koszulQuadraticSign (m + n) =
      (m * n).negOnePow := by
  rw [← koszulQuadraticSign_mul_add, mul_comm, ← mul_assoc, Int.units_mul_self, one_mul]

/-- The left action of `Aᵒᵖ` on a right `A`-module. -/
def toLeftOppAction (M : DifferentialGradedModule.{u, u, u} A) :
    (oppAlgebra A).A →+* Module.End k M.M :=
  conjugatedModuleAction (gradedOppositeRingEquiv k A) (gradedSignTwistEquiv k M.M M.grading)
    (moduleActionRingHom (MulOpposite A.A) M.M)

lemma toLeftOppAction_apply_mem (M : DifferentialGradedModule.{u, u, u} A) {m n : ℤ}
    {a : (oppAlgebra A).A} {x : M.M} (ha : a ∈ (oppAlgebra A).grading m)
    (hx : x ∈ M.grading n) :
    toLeftOppAction M a x =
      (m * n).negOnePow • (MulOpposite.op ((DifferentialGradedAlgebra.opposite k A).equiv a) • x) := by
  have key : toLeftOppAction M a x = gradedSignTwist k M.M M.grading
      (MulOpposite.op ((DifferentialGradedAlgebra.opposite k A).equiv
        (gradedSignTwist k (oppAlgebra A).A (oppAlgebra A).grading a)) •
        gradedSignTwist k M.M M.grading x) := rfl
  have hc : MulOpposite.op ((DifferentialGradedAlgebra.opposite k A).equiv a) • x ∈
      M.grading (n + m) :=
    M.smul_mem n m x _ hx (((DifferentialGradedAlgebra.opposite k A).mem_grading_iff m a).1 ha)
  rw [key, gradedSignTwist_apply_mem k _ _ ha, gradedSignTwist_apply_mem k _ _ hx,
    LinearEquiv.map_smul, MulOpposite.op_smul, smul_assoc,
    ← smul_comm ((koszulQuadraticSign n : ℤ) : k), LinearMap.map_smul, LinearMap.map_smul,
    gradedSignTwist_apply_mem k _ _ hc, smul_smul, smul_smul, Units.smul_def,
    ← Int.cast_smul_eq_zsmul k]
  congr 1
  rw [← Int.cast_mul, ← Int.cast_mul, ← Units.val_mul, ← Units.val_mul]
  congr 2
  rw [add_comm n m, ← ksign_prod m n]

/-- A right `A`-module as a left `Aᵒᵖ`-module. -/
@[implicit_reducible] def toLeftOpp (M : DifferentialGradedModule.{u, u, u} A) :
    LeftModule (oppAlgebra A) := by
  letI : Module (oppAlgebra A).A M.M := Module.compHom M.M (toLeftOppAction M)
  letI : IsScalarTower k (oppAlgebra A).A M.M := IsScalarTower.of_algebraMap_smul fun r x ↦ by
    have h0 : algebraMap k (oppAlgebra A).A r ∈ (oppAlgebra A).grading 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact ((oppAlgebra A).grading 0).smul_mem r SetLike.GradedOne.one_mem
    have he : gradedOppositeRingEquiv k A (algebraMap k _ r) = algebraMap k (MulOpposite A.A) r := by
      change MulOpposite.op ((DifferentialGradedAlgebra.opposite k A).equiv
        (gradedSignTwist k _ (oppAlgebra A).grading (algebraMap k _ r))) = _
      rw [gradedSignTwist_apply_mem k _ _ h0,
        show ((koszulQuadraticSign 0 : ℤ) : k) = 1 by simp [koszulQuadraticSign], one_smul,
        Algebra.algebraMap_eq_smul_one, map_smul, DifferentialGradedAlgebra.Opposite.map_one,
        MulOpposite.op_smul, MulOpposite.op_one, Algebra.algebraMap_eq_smul_one]
    change gradedSignTwist k M.M M.grading
      (gradedOppositeRingEquiv k A (algebraMap k _ r) • gradedSignTwist k M.M M.grading x) = r • x
    rw [he, algebraMap_smul, map_smul, gradedSignTwist_involutive]
  exact
    { M := M.M
      grading := M.grading
      decomposition := M.decomposition
      smul_mem := fun m n a x ha hx ↦ by
        change toLeftOppAction M a x ∈ M.grading (m + n)
        rw [toLeftOppAction_apply_mem M ha hx, Units.smul_def, add_comm]
        exact zsmul_mem (M.smul_mem n m x _ hx
          (((DifferentialGradedAlgebra.opposite k A).mem_grading_iff m a).1 ha)) _
      d := M.d
      d_comp_d := M.d_comp_d
      d_mem := M.d_mem
      leibniz := fun m n a x ha hx ↦ by
        change M.d (toLeftOppAction M a x) = toLeftOppAction M ((oppAlgebra A).d a) x +
          (m.negOnePow : ℤ) • toLeftOppAction M a (M.d x)
        have ha' := ((DifferentialGradedAlgebra.opposite k A).mem_grading_iff m a).1 ha
        rw [toLeftOppAction_apply_mem M ha hx, toLeftOppAction_apply_mem M ha (M.d_mem n x hx),
          toLeftOppAction_apply_mem M ((oppAlgebra A).d_mem m a ha) hx,
          (DifferentialGradedAlgebra.opposite k A).map_d, Units.smul_def, map_zsmul,
          M.leibniz_apply n x hx]
        simp only [Units.smul_def, smul_add, smul_smul]
        rw [add_comm]
        congr 2
        · rw [← Units.val_mul, ← Int.negOnePow_add]
          congr 2
          ring
        · rw [← Units.val_mul, ← Int.negOnePow_add,
            show m + m * (n + 1) = m * n + 2 * m by ring, Int.negOnePow_add,
            Int.negOnePow_two_mul, mul_one] }

/-- The graded `k`-dual of a right `A`-module, as a right `Aᵒᵖ`-module. -/
abbrev kDualOpp (M : DifferentialGradedModule.{u, u, u} A) :
    DifferentialGradedModule.{u, u, u} (oppAlgebra A) :=
  Part5.KDual.kDualLeft k (toLeftOpp M)

/-- A functional of `M` as an element of `kDualOpp M`, given its degree. -/
def mkDual (M : DifferentialGradedModule.{u, u, u} A) {n : ℤ} (l : Module.Dual k M.M)
    (hl : ∀ m, m ≠ -n → ∀ x ∈ M.grading m, l x = 0) : (kDualOpp M).M :=
  ⟨l, Submodule.mem_iSup_of_mem n hl⟩

lemma dualFun_mkDual (M : DifferentialGradedModule.{u, u, u} A) {n : ℤ} (l : Module.Dual k M.M)
    (hl) : Part5.KDual.dualFun (mkDual M (n := n) l hl) = l := rfl

lemma mkDual_mem (M : DifferentialGradedModule.{u, u, u} A) {n : ℤ} (l : Module.Dual k M.M)
    (hl) : mkDual M (n := n) l hl ∈ (kDualOpp M).grading n :=
  Part5.KDual.mem_kDualLeft_grading.2 hl

/-- A homogeneous basis of a finite-dimensional module with its dual basis. -/
structure KBasis (M : DifferentialGradedModule.{u, u, u} A) where
  ι : Type u
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  deg : ι → ℤ
  r : ι → M.M
  r_mem : ∀ i, r i ∈ M.grading (deg i)
  ξ : ι → (kDualOpp M).M
  ξ_mem : ∀ i, ξ i ∈ (kDualOpp M).grading (-deg i)
  ξ_r : ∀ i j, Part5.KDual.dualFun (ξ i) (r j) = if i = j then 1 else 0
  sum_r : ∀ x, ∑ i, Part5.KDual.dualFun (ξ i) x • r i = x

attribute [instance] KBasis.fintype KBasis.decEq

/-- Finite-dimensional modules have homogeneous bases. -/
lemma nonempty_kBasis (M : DifferentialGradedModule.{u, u, u} A) [FiniteDimensional k M.M] :
    Nonempty (KBasis M) := by
  classical
  have hI : DirectSum.IsInternal M.grading := DirectSum.Decomposition.isInternal _
  let v : ∀ n, Module.Basis (Module.Free.ChooseBasisIndex k (M.grading n)) k (M.grading n) :=
    fun n ↦ Module.Free.chooseBasis k (M.grading n)
  let b := hI.collectedBasis v
  haveI : Finite (Σ n, Module.Free.ChooseBasisIndex k (M.grading n)) := Module.Finite.finite_basis b
  haveI := Fintype.ofFinite (Σ n, Module.Free.ChooseBasisIndex k (M.grading n))
  have hcoord : ∀ (i : Σ n, Module.Free.ChooseBasisIndex k (M.grading n)) (m : ℤ),
      m ≠ -(-i.1) → ∀ x ∈ M.grading m, b.coord i x = 0 := by
    intro i m hm x hx
    rw [Module.Basis.coord_apply]
    exact hI.collectedBasis_repr_of_mem_ne v (by simpa using hm) hx
  exact ⟨{
    ι := Σ n, Module.Free.ChooseBasisIndex k (M.grading n)
    deg := fun i ↦ i.1
    r := b
    r_mem := hI.collectedBasis_mem v
    ξ := fun i ↦ mkDual M (n := -i.1) (b.coord i) (hcoord i)
    ξ_mem := fun i ↦ mkDual_mem M _ _
    ξ_r := fun i j ↦ by
      rw [dualFun_mkDual, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      simp only [eq_comm]
    sum_r := fun x ↦ by
      simp only [dualFun_mkDual, Module.Basis.coord_apply]
      exact b.sum_repr x }⟩

end GorensteinSymmetry.Part4
