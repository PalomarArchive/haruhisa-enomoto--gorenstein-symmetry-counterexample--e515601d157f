module

public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorPlainIso
public import GorensteinSymmetry.Part4.PsiQI
public import GorensteinSymmetry.Part4.K0Facts
public import GorensteinSymmetry.Part4.FieldResExt
public import GorensteinSymmetry.Part4.FieldTensor

/-! # `π Hom_B(R^* ⊠ K, V) = 0` when `π R = 0`

The bijection `c : Hom_B(K, V) ⊗_k R → Hom_B(R^* ⊠ K, V)` of `PsiQI` is right `B`-linear, `B`
acting on `R` on the left side and through the left action of `R^* ⊠ K` on the right side
(`cHomB`). Hence for any `U`, `Hom_B(R^* ⊠ K, V) ⊗^L U ≅ Hom_B(K, V) ⊗_k (R ⊗_B U)`, which is
acyclic when `R` is K-projective with `R ⊗^L U = 0` (`isZero_π_HY`). -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DifferentialGradedModule DifferentialGraded
  DifferentialGraded.Bimodule
open scoped TensorProduct

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k]

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower DifferentialGradedModule.absModDecomposition
  ExtTensor.rmod ExtTensor.isScalarTower

variable {B C : DifferentialGradedAlgebra.{u, u} k} (V : Bimodule C B)
  {R K : DifferentialGradedModule.{u, u, u} B} (E : KBasis R)

lemma cFun_smul (b : B.A) (z : (HKd V K).rightModule.M ⊗[k] R.M) :
    cFun V E (MulOpposite.op b • z) = MulOpposite.op b • cFun V E z := by
  induction b using DirectSum.Decomposition.inductionOn B.grading with
  | zero => simp
  | add b b' hb hb' => rw [MulOpposite.op_add, add_smul, add_smul, map_add, hb, hb']
  | @homogeneous p b =>
    obtain ⟨b, hb⟩ := b
    dsimp only
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => rw [smul_add, map_add, hz, hz', map_add, smul_add]
    | tmul h r =>
      induction h using DirectSum.Decomposition.inductionOn (HKd V K).rightModule.grading with
      | zero => simp
      | add h h' h1 h2 => rw [TensorProduct.add_tmul, smul_add, map_add, h1, h2, map_add, smul_add]
      | @homogeneous m h =>
        induction r using DirectSum.Decomposition.inductionOn R.grading with
        | zero => simp
        | add r r' h1 h2 =>
          rw [TensorProduct.tmul_add, smul_add, map_add, h1, h2, map_add, smul_add]
        | @homogeneous q r =>
          obtain ⟨h, hh⟩ := h
          obtain ⟨r, hr⟩ := r
          dsimp only
          rw [absMod_smul_tmul]
          have hr' : MulOpposite.op b • r ∈ R.grading (q + p) := R.smul_mem q p r b hr hb
          have hx := cFun_mem V E hh hr
          have hL := cFun_mem V E hh hr'
          have hR := (HY V R K).rightModule.smul_mem (m + q) p _ b hx hb
          have hL' : cFun V E (h ⊗ₜ[k] (MulOpposite.op b • r)) ∈
              (HY V R K).rightModule.grading (m + q + p) := by
            rwa [show m + q + p = m + (q + p) by ring]
          refine hext_TY hL' hR fun s t ξ κ hξ hκ ↦ ?_
          have hb' : (DifferentialGradedAlgebra.opposite k B).equiv.symm b ∈
              (oppAlgebra B).grading p :=
            ((DifferentialGradedAlgebra.opposite k B).mem_grading_iff p _).2 (by
              rw [LinearEquiv.apply_symm_apply]; exact hb)
          rw [hval_congr hL' hL rfl (by ring), hval_cFun V E hh hr', hval_smul hb hx,
            TY_leftAct hb hξ hκ, map_zsmul, hval_cFun V E hh hr, dualFun_smul,
            toLeftOppAction_apply_mem R hb' hr, LinearEquiv.apply_symm_apply]
          by_cases hs : s = -(q + p)
          · subst hs
            rw [Units.smul_def, map_zsmul]
            simp only [smul_smul, ← Units.val_mul, ← Int.negOnePow_add, smul_assoc]
            congr 2
            rw [Int.negOnePow_eq_iff, show q + p - (p * (-(q + p) + t) + p * t + (q + p * q)) =
                p * (p + 1) - 2 * (p * t) by ring]
            exact (Int.even_mul_succ_self p).sub (even_two_mul _)
          · rw [Units.smul_def, map_zsmul, dualFun_eq_zero hξ hr' (by omega)]
            simp

/-- `c` as a map of right dg `B`-modules. -/
def cHomB : absoluteTensorModule (HKd V K).rightModule R ⟶ (HY V R K).rightModule where
  toFun := cFun V E
  map_smul x a := cFun_smul V E a x
  map_grading n x hx := cFun_mem' V E n x hx
  map_d := LinearMap.ext fun x ↦ cFun_d V E x

/-- **`Hom_B(R^* ⊠ K, V) ≅ Hom_B(K, V) ⊗_k R`** as right dg `B`-modules. -/
def cIsoB : absoluteTensorModule (HKd V K).rightModule R ≅ (HY V R K).rightModule :=
  Hom.isoOfBijective (cHomB V E) (cFun_bijective V E)

variable {L : DifferentialGradedAlgebra.{u, u} k} (U : Bimodule B L)

/-- **`π Hom_B(R^* ⊠ K, V) = 0`** for `R` K-projective with `π R = 0`. -/
theorem isZero_π_HY [FiniteDimensional k R.M] (hR : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj R))
    (hπ : IsZero ((derivedTensorFunctor U).obj ((toDerivedCategory' B).obj R))) :
    IsZero ((derivedTensorFunctor U).obj ((toDerivedCategory' B).obj (HY V R K).rightModule)) := by
  obtain ⟨E⟩ := nonempty_kBasis R
  let W := (HKd V K).rightModule
  have hA : (acyclic' B).leftOrthogonal
      ((toHomotopyCategory B).obj (absoluteTensorModule W R)) :=
    ObjectProperty.prop_of_iso _ ((toHomotopyCategory B).mapIso (ndIso R W))
      (kProj_tensor (Nd R) hR (kProj_k0 W))
  have hW : (tensorObj U R).toCochainComplex.Acyclic :=
    (isZero_q_obj_iff_acyclic _).1 (hπ.of_iso (derivedTensorObjIsoPlain U R hR).symm)
  have hZ := (isZero_q_obj_iff_acyclic _).2 (acyclic_absoluteTensorModule W _ hW)
  exact hZ.of_iso ((derivedTensorFunctor U).mapIso
    ((toDerivedCategory' B).mapIso (cIsoB V E).symm) ≪≫ derivedTensorObjIsoPlain U _ hA ≪≫
    (toDerivedCategory' L).mapIso (AbsCompare.iso W U R))

end GorensteinSymmetry.Part4
