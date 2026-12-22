module

public import GorensteinSymmetry.Part4.KDualOpp
public import GorensteinSymmetry.Part4.ExteriorTensor
public import GorensteinSymmetry.Part4.FieldKProj

/-! # The coevaluation `T → R^* ⊠ (R ⊗_A T)`

For a finite-dimensional right dg `A`-module `R` with a homogeneous dual basis `(r_i, ξ_i)` and a
dg `(A, A)`-bimodule `T`, given as a right `Aᵒᵖ ⊗ A`-module `Z`,
`coev z = Σ_i (-1)^{|r_i|} ξ_i ⊗ (r_i ⊗ z)` is a map of right `Aᵒᵖ ⊗ A`-modules
`Z → R^* ⊠ (R ⊗_A T)`. -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
open scoped TensorProduct

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k] {A : DifferentialGradedAlgebra.{u, u} k}

/-! ### Dual-basis expansions -/

section Basis

variable {R : DifferentialGradedModule.{u, u, u} A} (E : KBasis R)

/-- The pairing of `ξ_i` with an element. -/
abbrev KBasis.ev (i : E.ι) (x : R.M) : k := Part5.KDual.dualFun (E.ξ i) x

lemma KBasis.ev_eq_zero {i : E.ι} {m : ℤ} {x : R.M} (hx : x ∈ R.grading m) (hm : m ≠ E.deg i) :
    E.ev i x = 0 :=
  Part5.KDual.mem_kDualLeft_grading.1 (E.ξ_mem i) m (by omega) x hx

lemma KBasis.expand {V : Type u} [AddCommGroup V] [Module k V] (G : R.M →ₗ[k] V) (x : R.M) :
    G x = ∑ j, E.ev j x • G (E.r j) := by
  conv_lhs => rw [← E.sum_r x]
  simp only [map_sum, map_smul]

omit E in
lemma dualFun_sum {ι : Type*} (s : Finset ι) (c : ι → k) (η : ι → (kDualOpp R).M) :
    Part5.KDual.dualFun (∑ i ∈ s, c i • η i) = ∑ i ∈ s, c i • Part5.KDual.dualFun (η i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

lemma KBasis.expand_dual (η : (kDualOpp R).M) :
    η = ∑ j, Part5.KDual.dualFun η (E.r j) • E.ξ j := by
  refine Part5.KDual.dualFun_injective (LinearMap.ext fun x ↦ ?_)
  rw [dualFun_sum, LinearMap.sum_apply]
  conv_lhs => rw [← E.sum_r x]
  simp only [map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

lemma KBasis.expand_tmul {V : Type u} [AddCommGroup V] [Module k V] (η : (kDualOpp R).M)
    (v : V) : η ⊗ₜ[k] v = ∑ j, Part5.KDual.dualFun η (E.r j) • (E.ξ j ⊗ₜ[k] v) := by
  conv_lhs => rw [E.expand_dual η]
  rw [TensorProduct.sum_tmul]
  simp only [TensorProduct.smul_tmul']

lemma KBasis.ev_d (i j : E.ι) :
    Part5.KDual.dualFun ((kDualOpp R).d (E.ξ j)) (E.r i) =
      ((E.deg i).negOnePow : ℤ) • E.ev j (R.d (E.r i)) := by
  rw [Part5.KDual.dualFun_d, Part5.KDual.dualD0_apply,
    DifferentialGraded.LeftModule.signedDifferential_apply_mem (toLeftOpp R) (E.r_mem i),
    map_zsmul]
  rfl

/-- **The dual basis is a cycle**: `Σ (-1)^{|r_i|} dξ_i ⊗ G r_i + Σ ξ_i ⊗ G (d r_i) = 0`. -/
lemma KBasis.sum_d {V : Type u} [AddCommGroup V] [Module k V] (G : R.M →ₗ[k] V) :
    ∑ i, ((E.deg i).negOnePow : ℤ) • ((kDualOpp R).d (E.ξ i) ⊗ₜ[k] G (E.r i)) +
      ∑ i, (E.ξ i ⊗ₜ[k] G (R.d (E.r i))) = 0 := by
  have h1 : ∑ i, ((E.deg i).negOnePow : ℤ) • ((kDualOpp R).d (E.ξ i) ⊗ₜ[k] G (E.r i)) =
      ∑ i, ∑ j, (((E.deg j).negOnePow : ℤ) • Part5.KDual.dualFun ((kDualOpp R).d (E.ξ j))
        (E.r i)) • (E.ξ i ⊗ₜ[k] G (E.r j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [E.expand_tmul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_assoc, smul_comm]
  have h2 : ∑ i, (E.ξ i ⊗ₜ[k] G (R.d (E.r i))) =
      ∑ i, ∑ j, E.ev j (R.d (E.r i)) • (E.ξ i ⊗ₜ[k] G (E.r j)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [E.expand G, TensorProduct.tmul_sum]
    simp only [TensorProduct.tmul_smul]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [E.ev_d, ← add_smul]
  by_cases h : E.deg i + 1 = E.deg j
  · have : ((E.deg j).negOnePow : ℤ) * ((E.deg i).negOnePow : ℤ) = -1 := by
      rw [← Units.val_mul, ← Int.negOnePow_add, ← h, show E.deg i + 1 + E.deg i = 2 * E.deg i + 1
        by ring, Int.negOnePow_add, Int.negOnePow_two_mul, Int.negOnePow_one]
      rfl
    rw [smul_smul, this, neg_one_zsmul, neg_add_cancel, zero_smul]
  · rw [E.ev_eq_zero (R.d_mem _ _ (E.r_mem i)) (by omega)]
    simp

omit E in
lemma dualFun_smul (η : (kDualOpp R).M) (a : (oppAlgebra A).A) (x : R.M) :
    Part5.KDual.dualFun (MulOpposite.op a • η) x = Part5.KDual.dualFun η (toLeftOppAction R a x) :=
  rfl

/-- **The dual basis is invariant**:
`Σ (-1)^{|r_i|} ξ_i ⊗ G(r_i a) = Σ (-1)^{|r_i| + p|r_i|} (ξ_i a) ⊗ G r_i` for `a` of degree `p`. -/
lemma KBasis.sum_smul {V : Type u} [AddCommGroup V] [Module k V] (G : R.M →ₗ[k] V) {p : ℤ}
    {a : (oppAlgebra A).A} (ha : a ∈ (oppAlgebra A).grading p) :
    ∑ i, ((E.deg i).negOnePow : ℤ) • (E.ξ i ⊗ₜ[k]
        G (MulOpposite.op ((DifferentialGradedAlgebra.opposite k A).equiv a) • E.r i)) =
      ∑ i, (((E.deg i).negOnePow : ℤ) * ((p * E.deg i).negOnePow : ℤ)) •
        ((MulOpposite.op a • E.ξ i) ⊗ₜ[k] G (E.r i)) := by
  have ha' := ((DifferentialGradedAlgebra.opposite k A).mem_grading_iff p a).1 ha
  have h1 : ∑ i, ((E.deg i).negOnePow : ℤ) • (E.ξ i ⊗ₜ[k]
        G (MulOpposite.op ((DifferentialGradedAlgebra.opposite k A).equiv a) • E.r i)) =
      ∑ i, ∑ j, (((E.deg i).negOnePow : ℤ) • E.ev j
        (MulOpposite.op ((DifferentialGradedAlgebra.opposite k A).equiv a) • E.r i)) •
          (E.ξ i ⊗ₜ[k] G (E.r j)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [E.expand G, TensorProduct.tmul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.tmul_smul, smul_assoc, smul_comm]
  have h2 : ∑ i, (((E.deg i).negOnePow : ℤ) * ((p * E.deg i).negOnePow : ℤ)) •
        ((MulOpposite.op a • E.ξ i) ⊗ₜ[k] G (E.r i)) =
      ∑ i, ∑ j, ((((E.deg j).negOnePow : ℤ) * ((p * E.deg j).negOnePow : ℤ)) •
        Part5.KDual.dualFun (MulOpposite.op a • E.ξ j) (E.r i)) • (E.ξ i ⊗ₜ[k] G (E.r j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [E.expand_tmul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_assoc, smul_comm]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [dualFun_smul, toLeftOppAction_apply_mem R ha (E.r_mem i), Units.smul_def, map_zsmul,
    smul_smul]
  by_cases h : E.deg i + p = E.deg j
  · congr 1
    rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
    congr 1
    rw [Int.negOnePow_eq_iff, ← h,
      show E.deg i - (E.deg i + p + p * (E.deg i + p) + p * E.deg i) = -(p * (p + 1)) - 2 * (p * E.deg i)
        by ring]
    exact ((Int.even_mul_succ_self p).neg).sub (even_two_mul _)
  · have hz : E.ev j (MulOpposite.op ((DifferentialGradedAlgebra.opposite k A).equiv a) •
        E.r i) = 0 := E.ev_eq_zero (R.smul_mem _ _ _ _ (E.r_mem i) ha') (by omega)
    simp only [KBasis.ev] at hz
    simp [hz]

end Basis

/-! ### Pure tensors and the left action -/

section Pure

variable {B : DifferentialGradedAlgebra.{u, u} k}

lemma pure_leftAct (N : Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A) {p q n : ℤ}
    (x : M.grading p) (y : N.rightModule.grading q) (a : A.grading n) :
    ((tensorDGFunctor N).pure M).toLinearMap (MulOpposite.op (a : A.A) • (x : M.M)) y =
      ((tensorDGFunctor N).pure M).toLinearMap x
        (leftActionTotal A B N.rightModule N.leftAction.val a y) := by
  rw [((tensorDGFunctor N).pure M).balance p q n x y a, leftActionTotal_apply,
    totalizeCochain_apply]
  rfl

lemma pure_leftAct' (N : Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A) {p q n : ℤ}
    {x : M.M} (hx : x ∈ M.grading p) {y : N.rightModule.M} (hy : y ∈ N.rightModule.grading q)
    {a : A.A} (ha : a ∈ A.grading n) :
    ((tensorDGFunctor N).pure M).toLinearMap (MulOpposite.op a • x) y =
      ((tensorDGFunctor N).pure M).toLinearMap x
        (leftActionTotal A B N.rightModule N.leftAction.val a y) :=
  pure_leftAct N M ⟨x, hx⟩ ⟨y, hy⟩ ⟨a, ha⟩

end Pure

/-! ### The coevaluation -/

section Coev

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower DifferentialGradedModule.absModDecomposition
  ExtTensor.rmod ExtTensor.isScalarTower

variable {R : DifferentialGradedModule.{u, u, u} A} (E : KBasis R)
  (Z : DifferentialGradedModule.{u, u, u} (tensorAlgebra A A))

variable (R) in
/-- `R ⊗_A T`. -/
abbrev WZ : DifferentialGradedModule.{u, u, u} A := tensorObj' (ofTensorModule A A Z) R

variable (R) in
/-- `R^* ⊠ (R ⊗_A T)`. -/
abbrev YZ : DifferentialGradedModule.{u, u, u} (tensorAlgebra A A) :=
  ExtTensor.extTensor (kDualOpp R) (WZ R Z)

/-- The pure tensor `r ⊗ z`. -/
abbrev pz (r : R.M) : Z.M →ₗ[k] (WZ R Z).M :=
  ((tensorDGFunctor (ofTensorModule A A Z)).pure R).toLinearMap r

/-- The underlying map of the coevaluation. -/
def coevFun : Z.M →ₗ[k] (YZ R Z).M :=
  ∑ i, ((E.deg i).negOnePow : ℤ) •
    ((TensorProduct.mk k (kDualOpp R).M (WZ R Z).M (E.ξ i)) ∘ₗ pz Z (E.r i))

lemma coevFun_apply (z : Z.M) :
    coevFun E Z z = ∑ i, ((E.deg i).negOnePow : ℤ) • (E.ξ i ⊗ₜ[k] pz Z (E.r i) z) := by
  simp [coevFun]

lemma coevFun_mem {n : ℤ} {z : Z.M} (hz : z ∈ Z.grading n) :
    coevFun E Z z ∈ (YZ R Z).grading n := by
  rw [coevFun_apply]
  refine Submodule.sum_mem _ fun i _ ↦ zsmul_mem ?_ _
  have h1 := ((tensorDGFunctor (ofTensorModule A A Z)).pure R).map_grading (E.deg i) n
    ⟨E.r i, E.r_mem i⟩ ⟨z, hz⟩
  have h2 := absModTmul_mem (kDualOpp R) (WZ R Z) (-E.deg i) (E.deg i + n) _ _ (E.ξ_mem i) h1
  rwa [show -E.deg i + (E.deg i + n) = n by ring] at h2

lemma coevFun_d (z : Z.M) :
    (YZ R Z).d (coevFun E Z z) = coevFun E Z (Z.d z) := by
  rw [coevFun_apply, coevFun_apply, map_sum]
  have key : ∀ i, (YZ R Z).d (((E.deg i).negOnePow : ℤ) • (E.ξ i ⊗ₜ[k] pz Z (E.r i) z)) =
      ((E.deg i).negOnePow : ℤ) • ((kDualOpp R).d (E.ξ i) ⊗ₜ[k] pz Z (E.r i) z) +
        (E.ξ i ⊗ₜ[k] pz Z (R.d (E.r i)) z) +
        ((E.deg i).negOnePow : ℤ) • (E.ξ i ⊗ₜ[k] pz Z (E.r i) (Z.d z)) := by
    intro i
    rw [map_zsmul]
    change ((E.deg i).negOnePow : ℤ) • absModDifferential (kDualOpp R) (WZ R Z)
      ((⟨E.ξ i, E.ξ_mem i⟩ : (kDualOpp R).grading (-E.deg i)) ⊗ₜ[k] pz Z (E.r i) z) = _
    rw [absModDifferential_tmul,
      ((tensorDGFunctor (ofTensorModule A A Z)).pure R).map_d (E.deg i) ⟨E.r i, E.r_mem i⟩ z]
    simp only [TensorProduct.tmul_add, TensorProduct.tmul_smul, smul_add, smul_smul,
      Int.negOnePow_neg, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    rfl
  simp only [key, Finset.sum_add_distrib]
  have h : ∑ i, ((E.deg i).negOnePow : ℤ) • ((kDualOpp R).d (E.ξ i) ⊗ₜ[k] pz Z (E.r i) z) +
      ∑ i, (E.ξ i ⊗ₜ[k] pz Z (R.d (E.r i)) z) = 0 :=
    E.sum_d (((tensorDGFunctor (ofTensorModule A A Z)).pure R).toLinearMap.flip z)
  rw [h, zero_add]

lemma coevFun_smul (t : (tensorAlgebra A A).A) (z : Z.M) :
    coevFun E Z (MulOpposite.op t • z) = MulOpposite.op t • coevFun E Z z := by
  induction t using tensorProduct_induction with
  | zero => simp
  | add t t' ht ht' => rw [MulOpposite.op_add, add_smul, add_smul, map_add, ht, ht']
  | hom p q a c ha hc =>
    induction z using DirectSum.Decomposition.inductionOn Z.grading with
    | zero => simp
    | add z z' hz hz' => rw [smul_add, map_add, hz, hz', map_add, smul_add]
    | @homogeneous n z =>
      obtain ⟨z, hz⟩ := z
      have ha' := ((DifferentialGradedAlgebra.opposite k A).mem_grading_iff p a).1 ha
      set ã := (DifferentialGradedAlgebra.opposite k A).equiv a with hã
      -- the action of `a ⊗ c` through the left and right actions of `T`
      have hsplit : MulOpposite.op (show (tensorAlgebra A A).A from
          (a ᵍ⊗ₜ[k] c : (oppAlgebra A).grading ᵍ⊗[k] A.grading)) • z =
          MulOpposite.op (show (tensorAlgebra A A).A from
            ((1 : (oppAlgebra A).A) ᵍ⊗ₜ[k] c : (oppAlgebra A).grading ᵍ⊗[k] A.grading)) •
          (show Z.M from (p * n).negOnePow • leftActionTotal A A (ofTensorModule A A Z).rightModule
            (ofTensorModule A A Z).leftAction.val ã z) := by
        have hl := ofTensorModule_leftAction_apply A A Z (m := p) (p := n) ⟨ã, ha'⟩ ⟨z, hz⟩
        have e1 : (DifferentialGradedAlgebra.opposite k A).equiv.symm ã = a := by
          rw [hã, LinearEquiv.symm_apply_apply]
        rw [e1] at hl
        have hl' : leftActionTotal A A (ofTensorModule A A Z).rightModule
            (ofTensorModule A A Z).leftAction.val ã z = (p * n).negOnePow •
              (MulOpposite.op (show (tensorAlgebra A A).A from
                (a ᵍ⊗ₜ[k] (1 : A.A) : (oppAlgebra A).grading ᵍ⊗[k] A.grading)) • z) := hl
        rw [hl', smul_smul, Int.units_mul_self, one_smul, ← mul_smul, ← MulOpposite.op_mul]
        congr 2
        exact (GradedTensorProduct.tmul_one_mul_one_tmul _ _ a c).symm
      have e2 : ∀ i, pz Z (E.r i) (MulOpposite.op (show (tensorAlgebra A A).A from
            ((1 : (oppAlgebra A).A) ᵍ⊗ₜ[k] c : (oppAlgebra A).grading ᵍ⊗[k] A.grading)) •
          (show Z.M from (p * n).negOnePow • leftActionTotal A A (ofTensorModule A A Z).rightModule
            (ofTensorModule A A Z).leftAction.val ã z)) =
          ((p * n).negOnePow : ℤ) • (MulOpposite.op c •
            pz Z (MulOpposite.op ã • E.r i) z) := by
        intro i
        change pz Z (E.r i) (MulOpposite.op c • (show (ofTensorModule A A Z).rightModule.M from
          (p * n).negOnePow • leftActionTotal A A (ofTensorModule A A Z).rightModule
            (ofTensorModule A A Z).leftAction.val ã z)) = _
        rw [((tensorDGFunctor (ofTensorModule A A Z)).pure R).map_right, Units.smul_def,
          map_zsmul, pure_leftAct' _ R (E.r_mem i) (q := n) hz ha', smul_comm]
      let G : R.M →ₗ[k] (WZ R Z).M :=
        (DistribSMul.toLinearMap k (WZ R Z).M (MulOpposite.op c)) ∘ₗ
          (((tensorDGFunctor (ofTensorModule A A Z)).pure R).toLinearMap.flip z)
      rw [hsplit, coevFun_apply, coevFun_apply, Finset.smul_sum]
      simp only [e2]
      have e3 : ∑ i, ((E.deg i).negOnePow : ℤ) • (E.ξ i ⊗ₜ[k] (((p * n).negOnePow : ℤ) •
            (MulOpposite.op c • pz Z (MulOpposite.op ã • E.r i) z))) =
          ((p * n).negOnePow : ℤ) • ∑ i, ((E.deg i).negOnePow : ℤ) •
            (E.ξ i ⊗ₜ[k] G (MulOpposite.op ã • E.r i)) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [TensorProduct.tmul_smul, smul_comm]
        rfl
      rw [e3, E.sum_smul G ha, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hw := ((tensorDGFunctor (ofTensorModule A A Z)).pure R).map_grading (E.deg i) n
        ⟨E.r i, E.r_mem i⟩ ⟨z, hz⟩
      rw [smul_comm (MulOpposite.op _) ((E.deg i).negOnePow : ℤ),
        ExtTensor.smul_tmul_tmul ha c (E.ξ i) hw, smul_smul, smul_smul]
      congr 1
      rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add,
        ← Int.negOnePow_add, ← Int.negOnePow_add]
      congr 2
      ring

/-- **The coevaluation** `Z → R^* ⊠ (R ⊗_A T)`, `z ↦ Σ_i (-1)^{|r_i|} ξ_i ⊗ (r_i ⊗ z)`. -/
def coev : Z ⟶ YZ R Z where
  toFun := coevFun E Z
  map_smul z t := coevFun_smul E Z t z
  map_grading _ _ hz := coevFun_mem E Z hz
  map_d := LinearMap.ext fun z ↦ (coevFun_d E Z z).symm

lemma coev_apply (z : Z.M) :
    (coev E Z).toFun z = ∑ i, ((E.deg i).negOnePow : ℤ) • (E.ξ i ⊗ₜ[k] pz Z (E.r i) z) :=
  coevFun_apply E Z z

end Coev

end GorensteinSymmetry.Part4
