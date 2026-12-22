module

public import GorensteinSymmetry.Part4.Coev
public import GorensteinSymmetry.Part4.HomBimodule
public import GorensteinSymmetry.Part4.PresPrecomp
public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomPrecompositionQuasiIso

/-! # The map `Ψ_γ : Cᵒᵖ ⊠ R → Hom_B(R^* ⊠ K, V)`

Let `V` be a dg `(C, B)`-bimodule, `R` a right dg `B`-module with a homogeneous dual basis, `K` a
right dg `B`-module and `γ : K → V` a map of right modules. Then
`Ψ_γ (l ⊗ r) (ξ ⊗ κ) = (-1)^{|r|} ξ(r) · l γ(κ)` is a map of right `Cᵒᵖ ⊗ B`-modules
`Cᵒᵖ ⊠ R → Hom_B(R^* ⊠ K, V)` (`psi`). -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
open scoped TensorProduct

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k]

/-! ### Values of elements of `Hom_B(T, V)` -/

section HomVal

variable {A B C : DifferentialGradedAlgebra.{u, u} k} (T : Bimodule A B) (V : Bimodule C B)

lemma leftActionTotal_op_smul' (N : Bimodule A B) (a : A.A) (b : B.A) (y : N.rightModule.M) :
    leftActionTotal A B N.rightModule N.leftAction.val a (MulOpposite.op b • y) =
      MulOpposite.op b • leftActionTotal A B N.rightModule N.leftAction.val a y := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha', smul_add]
  | @homogeneous n a =>
    induction b using DirectSum.Decomposition.inductionOn B.grading with
    | zero => simp
    | add b b' hb hb' => simp only [MulOpposite.op_add, add_smul, map_add, hb, hb']
    | @homogeneous q b =>
      exact leftActionTotal_commutes A B N.rightModule N.leftAction.val N.leftAction.property a b y

/-- The homogeneous map of a homogeneous element of `Hom_B(T, V)`. -/
def hval {n : ℤ} {x : (homBimod T V).rightModule.M} (hx : x ∈ (homBimod T V).rightModule.grading n) :
    T.rightModule.M →ₗ[k] V.rightModule.M :=
  ((homPres T V).homogeneousEquiv n ⟨x, hx⟩).val

variable {T V}

lemma hval_congr {n n' : ℤ} {x x' : (homBimod T V).rightModule.M}
    (hx : x ∈ (homBimod T V).rightModule.grading n) (hx' : x' ∈ (homBimod T V).rightModule.grading n')
    (h : x = x') (hn : n = n') : hval T V hx = hval T V hx' := ((homPres T V).homogeneousEquiv_val_eq_iff hn ⟨x, hx⟩ ⟨x', hx'⟩).2 h

lemma hext {n : ℤ} {x y : (homBimod T V).rightModule.M}
    (hx : x ∈ (homBimod T V).rightModule.grading n) (hy : y ∈ (homBimod T V).rightModule.grading n)
    (h : ∀ z, hval T V hx z = hval T V hy z) : x = y :=
  pres_eq_of_val hx hy h

lemma hval_symm {n : ℤ} (f : HomogeneousMap B T.rightModule V.rightModule n) :
    hval T V (((homPres T V).homogeneousEquiv n).symm f).property = f.val := by
  unfold hval
  rw [Subtype.coe_eta, LinearEquiv.apply_symm_apply]

lemma act_mem {m n : ℤ} {c : C.A} (hc : c ∈ C.grading m) {x : (homBimod T V).rightModule.M}
    (hx : x ∈ (homBimod T V).rightModule.grading n) :
    leftActionTotal C A (homBimod T V).rightModule (homBimod T V).leftAction.val c x ∈
      (homBimod T V).rightModule.grading (n + m) :=
  leftActionTotal_apply_mem C A _ _ ⟨c, hc⟩ ⟨x, hx⟩

lemma hval_act {m n : ℤ} {c : C.A} (hc : c ∈ C.grading m) {x : (homBimod T V).rightModule.M}
    (hx : x ∈ (homBimod T V).rightModule.grading n) (z : T.rightModule.M) :
    hval T V (act_mem hc hx) z =
      leftActionTotal C B V.rightModule V.leftAction.val c (hval T V hx z) := by
  have e1 : leftActionTotal C A (homBimod T V).rightModule (homBimod T V).leftAction.val c x =
      (((homPres T V).homogeneousEquiv (m + n)).symm
        (homogeneousMapComp _ rfl (leftMulHomogeneous V ⟨c, hc⟩)
          ((homPres T V).homogeneousEquiv n ⟨x, hx⟩)) : (homPres T V).module.M) := by
    refine (congrArg (fun f ↦ f x) (leftActionTotal_apply C A
      (homBimod T V).rightModule (homBimod T V).leftAction.val m ⟨c, hc⟩)).trans ?_
    change totalizeCochain _ _ m (homogeneousMapCochain _ _ m (homActH T V ⟨c, hc⟩)) x = _
    rw [totalizeCochain_homogeneousMapCochain]
    exact homPostcompHomogeneousMap_apply _ _ _ _ _ _ m n _ ⟨x, hx⟩
  rw [hval_congr (act_mem hc hx) (((homPres T V).homogeneousEquiv (m + n)).symm _).property e1 (add_comm n m),
    hval_symm]
  rfl

lemma hval_smul {m n : ℤ} {a : A.A} (ha : a ∈ A.grading m) {x : (homBimod T V).rightModule.M}
    (hx : x ∈ (homBimod T V).rightModule.grading n) (z : T.rightModule.M) :
    hval T V ((homBimod T V).rightModule.smul_mem n m x a hx ha) z =
      hval T V hx (leftActionTotal A B T.rightModule T.leftAction.val a z) := by
  induction z using DirectSum.Decomposition.inductionOn T.rightModule.grading with
  | zero => simp
  | add z z' hz hz' => rw [map_add, map_add, map_add, hz, hz']
  | @homogeneous p z =>
    have h := (homPres T V).map_smul n m p ⟨x, hx⟩ ⟨a, ha⟩ z
    refine h.trans ?_
    unfold hval
    congr 1
    rw [leftActionTotal_apply A B T.rightModule T.leftAction.val m ⟨a, ha⟩,
      totalizeCochain_apply]
    rfl

lemma hval_d {n : ℤ} {x : (homBimod T V).rightModule.M}
    (hx : x ∈ (homBimod T V).rightModule.grading n) (z : T.rightModule.M) :
    hval T V ((homBimod T V).rightModule.d_mem n x hx) z =
      V.rightModule.d (hval T V hx z) - (n.negOnePow : ℤ) • hval T V hx (T.rightModule.d z) := by
  have h := (homPres T V).map_d n ⟨x, hx⟩
  have h2 := congrArg (fun f ↦ f.val z) h
  refine h2.trans ?_
  rw [homogeneousMapDifferential_val, LinearMap.sub_apply, LinearMap.smul_apply,
    ← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul]
  rfl

lemma hval_sum {ι : Type*} (s : Finset ι) {n : ℤ} (x : ι → (homBimod T V).rightModule.M)
    (hx : ∀ i, x i ∈ (homBimod T V).rightModule.grading n)
    (h : ∑ i ∈ s, x i ∈ (homBimod T V).rightModule.grading n) (z : T.rightModule.M) :
    hval T V h z = ∑ i ∈ s, hval T V (hx i) z := by
  have e : (⟨∑ i ∈ s, x i, h⟩ : (homPres T V).module.grading n) =
      ∑ i ∈ s, (⟨x i, hx i⟩ : (homPres T V).module.grading n) :=
    Subtype.ext (by rw [Submodule.coe_sum])
  have := congrArg (fun y ↦ ((homPres T V).homogeneousEquiv n y).val z) e
  refine this.trans ?_
  simp only [map_sum, Submodule.coe_sum, LinearMap.sum_apply]
  rfl

lemma hval_smulk (c : k) {n : ℤ} {x : (homBimod T V).rightModule.M}
    (hx : x ∈ (homBimod T V).rightModule.grading n)
    (h : c • x ∈ (homBimod T V).rightModule.grading n) (z : T.rightModule.M) :
    hval T V h z = c • hval T V hx z := by
  have e : (⟨c • x, h⟩ : (homPres T V).module.grading n) =
      c • (⟨x, hx⟩ : (homPres T V).module.grading n) := rfl
  have := congrArg (fun y ↦ ((homPres T V).homogeneousEquiv n y).val z) e
  refine this.trans ?_
  simp only [map_smul]
  rfl

lemma hval_add {n : ℤ} {x y : (homBimod T V).rightModule.M}
    (hx : x ∈ (homBimod T V).rightModule.grading n) (hy : y ∈ (homBimod T V).rightModule.grading n)
    (h : x + y ∈ (homBimod T V).rightModule.grading n) (z : T.rightModule.M) :
    hval T V h z = hval T V hx z + hval T V hy z := by
  have e : (⟨x + y, h⟩ : (homPres T V).module.grading n) =
      (⟨x, hx⟩ : (homPres T V).module.grading n) + ⟨y, hy⟩ := rfl
  have := congrArg (fun w ↦ ((homPres T V).homogeneousEquiv n w).val z) e
  refine this.trans ?_
  simp only [map_add]
  rfl

lemma hval_zsmul (c : ℤ) {n : ℤ} {x : (homBimod T V).rightModule.M}
    (hx : x ∈ (homBimod T V).rightModule.grading n)
    (h : c • x ∈ (homBimod T V).rightModule.grading n) (z : T.rightModule.M) :
    hval T V h z = c • hval T V hx z := by
  have h' : (c : k) • x ∈ (homBimod T V).rightModule.grading n := by
    rwa [Int.cast_smul_eq_zsmul]
  rw [hval_congr h h' (Int.cast_smul_eq_zsmul k c x).symm rfl, hval_smulk _ hx,
    Int.cast_smul_eq_zsmul]

lemma hval_of_eq_zero {n : ℤ} {x : (homBimod T V).rightModule.M}
    (hx : x ∈ (homBimod T V).rightModule.grading n) (h0 : x = 0) (z : T.rightModule.M) :
    hval T V hx z = 0 := by
  rw [hval_congr hx (zero_mem _) h0 rfl]
  have := congrArg (fun y ↦ ((homPres T V).homogeneousEquiv n y).val z)
    (show (⟨0, zero_mem _⟩ : (homPres T V).module.grading n) = 0 from rfl)
  refine this.trans ?_
  simp only [map_zero]
  rfl

end HomVal

/-! ### The right action of the second factor on an exterior tensor -/

section ExtRight

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower DifferentialGradedModule.absModDecomposition
  ExtTensor.rmod ExtTensor.isScalarTower

variable {A C : DifferentialGradedAlgebra.{u, u} k} {M : DifferentialGradedModule.{u, u, u} A}
  {N : DifferentialGradedModule.{u, u, u} C}

lemma ExtTensor.smul_one_tmul (c : C.A) (z : M.M ⊗[k] N.M) :
    MulOpposite.op (show (DifferentialGradedAlgebra.tensorProduct A C).A from
        ((1 : A.A) ᵍ⊗ₜ[k] c : A.grading ᵍ⊗[k] C.grading)) • z =
      (ExtTensor.rmul N c).lTensor M.M z := by
  rw [ExtTensor.smul_def, ExtTensor.fT, GradedTensorProduct.lift_tmul]
  change ExtTensor.actC M N c (ExtTensor.actA M N 1 z) = _
  rw [ExtTensor.actA_one]
  rfl

end ExtRight

/-! ### The generator values `φ_r : R^* ⊠ K → V` -/

section Phi

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower DifferentialGradedModule.absModDecomposition
  ExtTensor.rmod ExtTensor.isScalarTower

variable {B C : DifferentialGradedAlgebra.{u, u} k} (V : Bimodule C B)
  {R : DifferentialGradedModule.{u, u, u} B} {K : DifferentialGradedModule.{u, u, u} B}
  (γ : K ⟶ V.rightModule)

variable (R K) in
/-- `R^* ⊠ K`, a right `Bᵒᵖ ⊗ B`-module. -/
abbrev YK : DifferentialGradedModule.{u, u, u} (tensorAlgebra B B) :=
  ExtTensor.extTensor (kDualOpp R) K

variable (R K) in
/-- `R^* ⊠ K` as a `(B, B)`-bimodule. -/
abbrev TY : Bimodule B B := ofTensorModule B B (YK R K)

/-- Evaluation of functionals at `r`. -/
def evAt (r : R.M) : (kDualOpp R).M →ₗ[k] k where
  toFun ξ := Part5.KDual.dualFun ξ r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma dualFun_eq_zero {p m : ℤ} {ξ : (kDualOpp R).M} (hξ : ξ ∈ (kDualOpp R).grading p) {r : R.M}
    (hr : r ∈ R.grading m) (h : m ≠ -p) : Part5.KDual.dualFun ξ r = 0 :=
  Part5.KDual.mem_kDualLeft_grading.1 hξ m h r hr

/-- `φ_r (ξ ⊗ κ) = ξ(r) γ(κ)`. -/
def phiLin (r : R.M) : (TY R K).rightModule.M →ₗ[k] V.rightModule.M :=
  TensorProduct.lift ((LinearMap.lsmul k V.rightModule.M).compl₁₂ (evAt r) γ.toFun)

lemma phiLin_tmul (r : R.M) (ξ : (kDualOpp R).M) (κ : K.M) :
    phiLin V γ r (ξ ⊗ₜ[k] κ) = Part5.KDual.dualFun ξ r • γ.toFun κ := rfl

lemma TY_smul (b : B.A) (z : (TY R K).rightModule.M) :
    MulOpposite.op b • z = (ExtTensor.rmul K b).lTensor (kDualOpp R).M z :=
  ExtTensor.smul_one_tmul b z

lemma phiLin_mem {m : ℤ} {r : R.M} (hr : r ∈ R.grading m) :
    phiLin V γ r ∈ homogeneousMapSubmodule B (TY R K).rightModule V.rightModule m := by
  refine ⟨fun i x hx ↦ ?_, fun b x ↦ ?_⟩
  · change x ∈ absModGrading (kDualOpp R) K i at hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨p, q, l, n', hl, hn, rfl, rfl⟩ := hz
      rw [phiLin_tmul]
      by_cases h : m = -p
      · subst h
        refine Submodule.smul_mem _ _ ?_
        have := γ.map_grading q n' hn
        convert this using 2
        ring
      · rw [dualFun_eq_zero hl hr h, zero_smul]
        exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  · rw [TY_smul]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]
    | tmul ξ κ =>
      rw [LinearMap.lTensor_tmul, phiLin_tmul, phiLin_tmul, ExtTensor.rmul_apply,
        γ.map_smul, smul_comm]

variable (R K) in
/-- The presentation of `Hom_B(R^* ⊠ K, V)`. -/
abbrev HY : Bimodule C B := homBimod (TY R K) V

/-- `φ_r` as a degree-`m` element of `Hom_B(R^* ⊠ K, V)`. -/
def phiH {m : ℤ} {r : R.M} (hr : r ∈ R.grading m) : (HY V R K).rightModule.M :=
  (((homPres (TY R K) V).homogeneousEquiv m).symm ⟨phiLin V γ r, phiLin_mem V γ hr⟩ :
    (homPres (TY R K) V).module.M)

lemma phiH_mem {m : ℤ} {r : R.M} (hr : r ∈ R.grading m) :
    phiH V γ hr ∈ (HY V R K).rightModule.grading m :=
  (((homPres (TY R K) V).homogeneousEquiv m).symm ⟨phiLin V γ r, phiLin_mem V γ hr⟩).property

lemma hval_phiH {m : ℤ} {r : R.M} (hr : r ∈ R.grading m) :
    hval (TY R K) V (phiH_mem V γ hr) = phiLin V γ r :=
  hval_symm (T := TY R K) (V := V) ⟨phiLin V γ r, phiLin_mem V γ hr⟩

/-! ### `Φ`, the sum of the generator values -/

variable {V γ} (E : KBasis R)

variable (V γ) in
/-- `Φ r = Σ_i ξ_i(r) (-1)^{|r_i|} φ_{r_i}`; on `r` of degree `b` it is `(-1)^b φ_r`. -/
def phiAll : R.M →ₗ[k] (HY V R K).rightModule.M :=
  ∑ i, (Part5.KDual.dualFun (E.ξ i)).smulRight (((E.deg i).negOnePow : ℤ) • phiH V γ (E.r_mem i))

lemma phiAll_apply (r : R.M) :
    phiAll V γ E r = ∑ i, E.ev i r • (((E.deg i).negOnePow : ℤ) • phiH V γ (E.r_mem i)) := by
  simp [phiAll]

lemma phiAll_term_mem {b : ℤ} {r : R.M} (hr : r ∈ R.grading b) (i : E.ι) :
    E.ev i r • (((E.deg i).negOnePow : ℤ) • phiH V γ (E.r_mem i)) ∈
      (HY V R K).rightModule.grading b := by
  by_cases h : b = E.deg i
  · subst h
    exact Submodule.smul_mem _ _ (zsmul_mem (phiH_mem V γ _) _)
  · rw [E.ev_eq_zero hr h, zero_smul]
    exact zero_mem _

lemma phiAll_mem {b : ℤ} {r : R.M} (hr : r ∈ R.grading b) :
    phiAll V γ E r ∈ (HY V R K).rightModule.grading b := by
  rw [phiAll_apply]
  exact Submodule.sum_mem _ fun i _ ↦ phiAll_term_mem E hr i

lemma hval_phiAll {b : ℤ} {r : R.M} (hr : r ∈ R.grading b) (ξ : (kDualOpp R).M) (κ : K.M) :
    hval (TY R K) V (phiAll_mem (V := V) (γ := γ) E hr) (ξ ⊗ₜ[k] κ) =
      (b.negOnePow : ℤ) • (Part5.KDual.dualFun ξ r • γ.toFun κ) := by
  have h1 := hval_sum (T := TY R K) (V := V) Finset.univ _ (phiAll_term_mem (V := V) (γ := γ) E hr)
    (by rw [← phiAll_apply]; exact phiAll_mem E hr) (ξ ⊗ₜ[k] κ)
  rw [hval_congr (phiAll_mem E hr)
    (Submodule.sum_mem _ fun i _ ↦ phiAll_term_mem (V := V) (γ := γ) E hr i)
    (phiAll_apply E r) rfl, h1]
  have h2 : ∀ i, hval (TY R K) V (phiAll_term_mem (V := V) (γ := γ) E hr i) (ξ ⊗ₜ[k] κ) =
      E.ev i r • ((b.negOnePow : ℤ) • (Part5.KDual.dualFun ξ (E.r i) • γ.toFun κ)) := by
    intro i
    by_cases h : b = E.deg i
    · subst h
      rw [hval_smulk _ (zsmul_mem (phiH_mem V γ (E.r_mem i)) _),
        hval_zsmul _ (phiH_mem V γ (E.r_mem i)), hval_phiH, phiLin_tmul]
    · rw [hval_of_eq_zero _ (by rw [E.ev_eq_zero hr h, zero_smul]), E.ev_eq_zero hr h, zero_smul]
  simp only [h2]
  let G : R.M →ₗ[k] V.rightModule.M :=
    (b.negOnePow : ℤ) • (Part5.KDual.dualFun ξ).smulRight (γ.toFun κ)
  exact (E.expand G r).symm

end Phi

/-! ### The map `Ψ_γ` -/

section Psi

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower DifferentialGradedModule.absModDecomposition
  ExtTensor.rmod ExtTensor.isScalarTower

variable {B C : DifferentialGradedAlgebra.{u, u} k} {V : Bimodule C B}
  {R K : DifferentialGradedModule.{u, u, u} B} (γ : K ⟶ V.rightModule) (E : KBasis R)

variable (C R) in
/-- `Cᵒᵖ ⊠ R`. -/
abbrev SR : DifferentialGradedModule.{u, u, u} (tensorAlgebra C B) :=
  ExtTensor.extTensor (regularModule (oppAlgebra C)) R

instance SR.instModule : Module (tensorAlgebra C B).Aᵐᵒᵖ (SR C R).M := (SR C R).rmodule

/-- The underlying map of `Ψ_γ`: `l ⊗ r ↦ l · Φ r`. -/
def psiFun : (SR C R).M →ₗ[k] (HY V R K).rightModule.M :=
  TensorProduct.lift ((leftActionTotal C B (HY V R K).rightModule (HY V R K).leftAction.val).compl₁₂
    (DifferentialGradedAlgebra.opposite k C).equiv.toLinearMap (phiAll V γ E))

lemma psiFun_tmul (l : (oppAlgebra C).A) (r : R.M) :
    psiFun γ E (l ⊗ₜ[k] r) = leftActionTotal C B (HY V R K).rightModule (HY V R K).leftAction.val
      ((DifferentialGradedAlgebra.opposite k C).equiv l) (phiAll V γ E r) := rfl

lemma psiFun_mem {a b : ℤ} {l : (oppAlgebra C).A} (hl : l ∈ (oppAlgebra C).grading a)
    {r : R.M} (hr : r ∈ R.grading b) :
    psiFun γ E (l ⊗ₜ[k] r) ∈ (HY V R K).rightModule.grading (b + a) :=
  act_mem (((DifferentialGradedAlgebra.opposite k C).mem_grading_iff a l).1 hl)
    (phiAll_mem (V := V) (γ := γ) E hr)

lemma hval_psiFun {a b : ℤ} {l : (oppAlgebra C).A} (hl : l ∈ (oppAlgebra C).grading a)
    {r : R.M} (hr : r ∈ R.grading b) (ξ : (kDualOpp R).M) (κ : K.M) :
    hval (TY R K) V (psiFun_mem γ E hl hr) (ξ ⊗ₜ[k] κ) =
      (b.negOnePow : ℤ) • (Part5.KDual.dualFun ξ r • leftActionTotal C B V.rightModule
        V.leftAction.val ((DifferentialGradedAlgebra.opposite k C).equiv l) (γ.toFun κ)) := by
  rw [hval_congr (psiFun_mem γ E hl hr) (act_mem (((DifferentialGradedAlgebra.opposite k C).mem_grading_iff a l).1 hl)
    (phiAll_mem (V := V) (γ := γ) E hr)) (psiFun_tmul γ E l r) rfl,
    hval_act (((DifferentialGradedAlgebra.opposite k C).mem_grading_iff a l).1 hl)
      (phiAll_mem (V := V) (γ := γ) E hr), hval_phiAll E hr, map_zsmul, map_smul]

lemma psiFun_mem' (n : ℤ) (x : (SR C R).M) (hx : x ∈ (SR C R).grading n) :
    psiFun γ E x ∈ (HY V R K).rightModule.grading n := by
  change x ∈ absModGrading (regularModule (oppAlgebra C)) R n at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p, q, l, r, hl, hr, rfl, rfl⟩ := hz
    rw [add_comm]
    exact psiFun_mem γ E hl hr
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Elements of `Hom_B(R^* ⊠ K, V)` agree once their values on homogeneous pure tensors agree. -/
lemma hext_TY {n : ℤ} {x y : (HY V R K).rightModule.M}
    (hx : x ∈ (HY V R K).rightModule.grading n) (hy : y ∈ (HY V R K).rightModule.grading n)
    (h : ∀ (s t : ℤ) (ξ : (kDualOpp R).M) (κ : K.M), ξ ∈ (kDualOpp R).grading s →
      κ ∈ K.grading t → hval (TY R K) V hx (ξ ⊗ₜ[k] κ) = hval (TY R K) V hy (ξ ⊗ₜ[k] κ)) :
    x = y := by
  refine hext hx hy fun z ↦ ?_
  have : hval (TY R K) V hx = hval (TY R K) V hy := by
    refine TensorProduct.ext' fun ξ κ ↦ ?_
    induction ξ using DirectSum.Decomposition.inductionOn (kDualOpp R).grading with
    | zero => simp
    | add ξ ξ' h1 h2 => rw [TensorProduct.add_tmul, map_add, map_add, h1, h2]
    | @homogeneous s ξ =>
      induction κ using DirectSum.Decomposition.inductionOn K.grading with
      | zero => simp
      | add κ κ' h1 h2 => rw [TensorProduct.tmul_add, map_add, map_add, h1, h2]
      | @homogeneous t κ => exact h s t ξ κ ξ.2 κ.2
  rw [this]

lemma TY_leftAct {q s t : ℤ} {c : B.A} (hc : c ∈ B.grading q) {ξ : (kDualOpp R).M}
    (hξ : ξ ∈ (kDualOpp R).grading s) {κ : K.M} (hκ : κ ∈ K.grading t) :
    leftActionTotal B B (TY R K).rightModule (TY R K).leftAction.val c (ξ ⊗ₜ[k] κ) =
      (((q * (s + t)).negOnePow * (q * t).negOnePow : ℤˣ) : ℤ) •
        ((MulOpposite.op ((DifferentialGradedAlgebra.opposite k B).equiv.symm c) • ξ) ⊗ₜ[k] κ) := by
  have hm : ξ ⊗ₜ[k] κ ∈ (ofTensorRightModule B B (YK R K)).grading (s + t) :=
    absModTmul_mem _ _ s t ξ κ hξ hκ
  have h := ofTensorModule_leftAction_apply B B (YK R K) (m := q) (p := s + t) ⟨c, hc⟩ ⟨_, hm⟩
  refine h.trans ?_
  have hc' : (DifferentialGradedAlgebra.opposite k B).equiv.symm c ∈ (oppAlgebra B).grading q :=
    ((DifferentialGradedAlgebra.opposite k B).mem_grading_iff q _).2 (by
      rw [LinearEquiv.apply_symm_apply]; exact hc)
  change _ • (MulOpposite.op (show (tensorAlgebra B B).A from
    ((DifferentialGradedAlgebra.opposite k B).equiv.symm c ᵍ⊗ₜ[k] (1 : B.A) :
      (oppAlgebra B).grading ᵍ⊗[k] B.grading)) • (ξ ⊗ₜ[k] κ)) = _
  rw [ExtTensor.smul_tmul_tmul hc' 1 ξ hκ, MulOpposite.op_one, one_smul, Units.smul_def,
    smul_smul, Units.val_mul]

lemma psiFun_smul (t : (tensorAlgebra C B).A) (z : (SR C R).M) :
    psiFun γ E (MulOpposite.op t • z) = tensorActionApply C B (HY V R K) t (psiFun γ E z) := by
  induction t using tensorProduct_induction with
  | zero => rw [MulOpposite.op_zero, zero_smul, map_zero, tensorActionApply_zero]
  | add t t' ht ht' =>
    rw [MulOpposite.op_add, add_smul, map_add, ht, ht', tensorActionApply_add]
  | hom p q a c ha hc =>
    induction z using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, tensorActionApply_zero_right]
    | add z z' hz hz' => rw [smul_add, map_add, hz, hz', map_add, tensorActionApply_add_right]
    | tmul l r =>
      induction l using DirectSum.Decomposition.inductionOn (oppAlgebra C).grading with
      | zero => rw [TensorProduct.zero_tmul, smul_zero, map_zero, tensorActionApply_zero_right]
      | add l l' hl hl' =>
        rw [TensorProduct.add_tmul, smul_add, map_add, hl, hl', map_add,
          tensorActionApply_add_right]
      | @homogeneous pl l =>
        induction r using DirectSum.Decomposition.inductionOn R.grading with
        | zero => rw [TensorProduct.tmul_zero, smul_zero, map_zero, tensorActionApply_zero_right]
        | add r r' hr hr' =>
          rw [TensorProduct.tmul_add, smul_add, map_add, hr, hr', map_add,
            tensorActionApply_add_right]
        | @homogeneous qr r =>
          obtain ⟨l, hl⟩ := l
          obtain ⟨r, hr⟩ := r
          dsimp only
          have ha' := ((DifferentialGradedAlgebra.opposite k C).mem_grading_iff p a).1 ha
          have hl' : MulOpposite.op a • l ∈ (oppAlgebra C).grading (pl + p) :=
            (regularModule (oppAlgebra C)).smul_mem pl p l a hl ha
          have hr' : MulOpposite.op c • r ∈ R.grading (qr + q) := R.smul_mem qr q r c hr hc
          have hx0 := psiFun_mem γ E hl hr
          have hx1 := (HY V R K).rightModule.smul_mem (qr + pl) q _ c hx0 hc
          have hx2 := act_mem ha' hx1
          refine (congrArg (psiFun γ E)
            (ExtTensor.smul_tmul_tmul (M := regularModule (oppAlgebra C)) ha c l hr)).trans ?_
          rw [map_zsmul, tensorActionApply_tmul C B (HY V R K) ⟨a, ha⟩ ⟨c, hc⟩ ⟨_, hx0⟩]
          have hL := zsmul_mem (psiFun_mem γ E hl' hr') ((p * qr).negOnePow : ℤ)
          have hR : ((p * (qr + pl)).negOnePow : ℤ) • leftActionTotal C B
              (HY V R K).rightModule (HY V R K).leftAction.val
              ((DifferentialGradedAlgebra.opposite k C).equiv a)
              (MulOpposite.op c • psiFun γ E (l ⊗ₜ[k] r)) ∈
                (HY V R K).rightModule.grading (qr + q + (pl + p)) := by
            have := zsmul_mem hx2 ((p * (qr + pl)).negOnePow : ℤ)
            rwa [show qr + pl + q + p = qr + q + (pl + p) by ring] at this
          rw [Units.smul_def]
          refine hext_TY hL hR fun s t ξ κ hξ hκ ↦ ?_
          rw [hval_zsmul _ (psiFun_mem γ E hl' hr'), hval_psiFun γ E hl' hr',
            hval_congr hR (zsmul_mem hx2 _) rfl (by ring), hval_zsmul _ hx2, hval_act ha' hx1,
            hval_smul hc hx0, TY_leftAct hc hξ hκ, map_zsmul, hval_psiFun γ E hl hr, dualFun_smul,
            toLeftOppAction_apply_mem R (((DifferentialGradedAlgebra.opposite k B).mem_grading_iff
              q _).2 (by rw [LinearEquiv.apply_symm_apply]; exact hc)) hr,
            LinearEquiv.apply_symm_apply]
          have hmul : (DifferentialGradedAlgebra.opposite k C).equiv (MulOpposite.op a • l) =
              (((pl * p).negOnePow : ℤˣ) : ℤ) • ((DifferentialGradedAlgebra.opposite k C).equiv a *
                (DifferentialGradedAlgebra.opposite k C).equiv l) := by
            rw [← Units.smul_def]
            exact (DifferentialGradedAlgebra.opposite k C).map_mul_of_mem pl p l a hl ha
          have hdf : Part5.KDual.dualFun ξ ((q * qr).negOnePow • MulOpposite.op c • r) =
              ((q * qr).negOnePow : ℤ) • Part5.KDual.dualFun ξ (MulOpposite.op c • r) := by
            rw [Units.smul_def, map_zsmul]
          set X := leftActionTotal C B V.rightModule V.leftAction.val
            ((DifferentialGradedAlgebra.opposite k C).equiv a)
          rw [hmul, map_zsmul, LinearMap.smul_apply, leftActionTotal_mul_apply, hdf,
            map_zsmul, map_zsmul, LinearMap.map_smul X, smul_assoc]
          by_cases hs : s = -(qr + q)
          · subst hs
            simp only [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
            rw [smul_comm (Part5.KDual.dualFun ξ (MulOpposite.op c • r))
              (((pl * p).negOnePow : ℤˣ) : ℤ), smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
            congr 2
            rw [Int.negOnePow_eq_iff, show p * qr + (qr + q) + pl * p -
              (p * (qr + pl) + (q * (-(qr + q) + t) + q * t + (qr + q * qr))) =
                q * (q + 1) - 2 * (q * t) by ring]
            exact (Int.even_mul_succ_self q).sub (even_two_mul _)
          · rw [dualFun_eq_zero hξ hr' (by omega)]
            simp

lemma dualFun_d_apply {q : ℤ} {r : R.M} (hr : r ∈ R.grading q) (ξ : (kDualOpp R).M) :
    Part5.KDual.dualFun ((kDualOpp R).d ξ) r = (q.negOnePow : ℤ) • Part5.KDual.dualFun ξ (R.d r) := by
  rw [Part5.KDual.dualFun_d, Part5.KDual.dualD0_apply,
    DifferentialGraded.LeftModule.signedDifferential_apply_mem (toLeftOpp R) hr, map_zsmul]
  rfl

lemma psiFun_d (z : (SR C R).M) :
    psiFun γ E ((SR C R).d z) = (HY V R K).rightModule.d (psiFun γ E z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, map_add]
  | tmul l r =>
    induction l using DirectSum.Decomposition.inductionOn (oppAlgebra C).grading with
    | zero => simp
    | add l l' hl hl' => rw [TensorProduct.add_tmul, map_add, map_add, hl, hl', map_add, map_add]
    | @homogeneous pl l =>
      induction r using DirectSum.Decomposition.inductionOn R.grading with
      | zero => simp
      | add r r' hr hr' => rw [TensorProduct.tmul_add, map_add, map_add, hr, hr', map_add, map_add]
      | @homogeneous qr r =>
        obtain ⟨l, hl⟩ := l
        obtain ⟨r, hr⟩ := r
        dsimp only
        have hdl : (oppAlgebra C).d l ∈ (oppAlgebra C).grading (pl + 1) :=
          (oppAlgebra C).d_mem pl l hl
        have hdr : R.d r ∈ R.grading (qr + 1) := R.d_mem qr r hr
        change psiFun γ E (absModDifferential (regularModule (oppAlgebra C)) R (l ⊗ₜ[k] r)) = _
        rw [absModDifferential_tmul (regularModule (oppAlgebra C)) R pl ⟨l, hl⟩ r, map_add,
          map_zsmul]
        have hx := psiFun_mem γ E hl hr
        have h1 : psiFun γ E ((oppAlgebra C).d l ⊗ₜ[k] r) ∈
            (HY V R K).rightModule.grading (qr + pl + 1) := by
          have := psiFun_mem γ E hdl hr
          rwa [show qr + (pl + 1) = qr + pl + 1 by ring] at this
        have h2 : psiFun γ E (l ⊗ₜ[k] R.d r) ∈ (HY V R K).rightModule.grading (qr + pl + 1) := by
          have := psiFun_mem γ E hl hdr
          rwa [show qr + 1 + pl = qr + pl + 1 by ring] at this
        refine hext_TY (add_mem h1 (zsmul_mem h2 _)) ((HY V R K).rightModule.d_mem _ _ hx)
          fun s t ξ κ hξ hκ ↦ ?_
        rw [hval_add h1 (zsmul_mem h2 _), hval_zsmul _ h2,
          hval_congr h1 (psiFun_mem γ E hdl hr) rfl (by ring), hval_psiFun γ E hdl hr,
          hval_congr h2 (psiFun_mem γ E hl hdr) rfl (by ring), hval_psiFun γ E hl hdr,
          hval_d hx]
        have hl' := ((DifferentialGradedAlgebra.opposite k C).mem_grading_iff pl l).1 hl
        rw [show (TY R K).rightModule.d (ξ ⊗ₜ[k] κ) =
            absModDifferential (kDualOpp R) K (ξ ⊗ₜ[k] κ) from rfl,
          absModDifferential_tmul (kDualOpp R) K s ⟨ξ, hξ⟩ κ, map_add, map_zsmul]
        simp only [hval_psiFun γ E hl hr]
        rw [dualFun_d_apply hr, show γ.toFun (K.d κ) = V.rightModule.d (γ.toFun κ) from
            LinearMap.congr_fun γ.map_d κ, map_zsmul, map_smul,
          leftActionTotal_leibniz C B V.rightModule V.leftAction.val
            ⟨(DifferentialGradedAlgebra.opposite k C).equiv l, hl'⟩,
          (DifferentialGradedAlgebra.opposite k C).map_d]
        dsimp only
        by_cases hs : s = -qr
        · subst hs
          simp only [Int.negOnePow_neg, Int.negOnePow_add, Int.negOnePow_succ, Units.val_mul,
            Units.val_neg, smul_assoc]
          rcases Int.units_eq_one_or qr.negOnePow with h | h <;>
            rcases Int.units_eq_one_or pl.negOnePow with h' | h' <;>
            simp [h, h'] <;> abel
        · rw [dualFun_eq_zero hξ hr (by omega)]
          simp only [Int.negOnePow_add, Int.negOnePow_succ, Units.val_mul, Units.val_neg,
            smul_assoc, zero_smul, smul_zero, zero_add, add_zero]
          rcases Int.units_eq_one_or qr.negOnePow with h | h <;>
            rcases Int.units_eq_one_or pl.negOnePow with h' | h' <;>
            simp [h, h'] <;> abel

/-- **`Ψ_γ : Cᵒᵖ ⊠ R → Hom_B(R^* ⊠ K, V)`**, `Ψ_γ (l ⊗ r) (ξ ⊗ κ) = (-1)^{|r|} ξ(r) l γ(κ)`. -/
def psi : SR C R ⟶ (tensorFunctor C B).obj (HY V R K) where
  toFun := psiFun γ E
  map_smul z t := psiFun_smul γ E t z
  map_grading n x hx := psiFun_mem' γ E n x hx
  map_d := LinearMap.ext fun z ↦ psiFun_d γ E z

lemma psi_apply (z : (SR C R).M) : (psi γ E).toFun z = psiFun γ E z := rfl

end Psi

end GorensteinSymmetry.Part4
