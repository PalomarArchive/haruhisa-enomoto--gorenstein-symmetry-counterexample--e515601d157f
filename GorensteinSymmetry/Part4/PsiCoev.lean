module

public import GorensteinSymmetry.Part4.PsiMap
public import GorensteinSymmetry.Part4.StepCylinder
public import GorensteinSymmetry.Part4.WindowKernel
public import GorensteinSymmetry.Part4.QCorner
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorHom

/-! # `Ψ` and the coevaluation

`Ψ_γ` is natural in `γ` (`psi_naturality`), and for a map `ũ : ε Cᵒᵖ ⊠ R → Hom_B(T, V)` the
composite of `Ψ_γ` with precomposition by the coevaluation `T → R^* ⊠ (R ⊗_B T)` is `ũ`, where
`γ : R ⊗_B T → V` is the adjoint of `r ↦ ũ(ε ⊗ r)` (`psi_coev`). -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
open scoped TensorProduct

namespace GorensteinSymmetry.Part4

open Part23 DirectedStructure

universe u

variable {k : Type u} [Field k]

section HomH

variable {A B C : DifferentialGradedAlgebra.{u, u} k} {T₁ T₂ : Bimodule A B} (V : Bimodule C B)

lemma hval_homHMap (f : T₁ ⟶ T₂) {n : ℤ} {x : (homBimod T₂ V).rightModule.M}
    (hx : x ∈ (homBimod T₂ V).rightModule.grading n)
    (hy : (homHMap V f).rightHom.toFun x ∈ (homBimod T₁ V).rightModule.grading n)
    (z : T₁.rightModule.M) :
    hval T₁ V hy z = hval T₂ V hx (f.rightHom.toFun z) :=
  gPrecompLinearMap_val' f.toGradedHom (homPres T₂ V) (homPres T₁ V) n x hx hy z

end HomH

section Natural

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower DifferentialGradedModule.absModDecomposition
  ExtTensor.rmod ExtTensor.isScalarTower

variable {B C : DifferentialGradedAlgebra.{u, u} k} {V : Bimodule C B}
  {R K W : DifferentialGradedModule.{u, u, u} B} (E : KBasis R)

/-- Values of `Ψ` determine it. -/
lemma psi_ext {N : Bimodule C B} {f g : SR C R ⟶ (tensorFunctor C B).obj N}
    (h : ∀ (a b : ℤ) (l : (oppAlgebra C).A) (r : R.M), l ∈ (oppAlgebra C).grading a →
      r ∈ R.grading b → f.toFun (l ⊗ₜ[k] r) = g.toFun (l ⊗ₜ[k] r)) : f = g := by
  refine Hom.ext (TensorProduct.ext' fun l r ↦ ?_)
  induction l using DirectSum.Decomposition.inductionOn (oppAlgebra C).grading with
  | zero => simp
  | add l l' h1 h2 => rw [TensorProduct.add_tmul, map_add, map_add, h1, h2]
  | @homogeneous a l =>
    induction r using DirectSum.Decomposition.inductionOn R.grading with
    | zero => simp
    | add r r' h1 h2 => rw [TensorProduct.tmul_add, map_add, map_add, h1, h2]
    | @homogeneous b r => exact h a b l r l.2 r.2

/-- **Naturality of `Ψ` in `γ`.** -/
theorem psi_naturality (f : W ⟶ K) (γ : K ⟶ V.rightModule) :
    psi γ E ≫ (tensorFunctor C B).map
      (homHMap V (ofTensorHom B B (extMap (𝟙 (kDualOpp R)) f))) = psi (f ≫ γ) E := by
  refine psi_ext fun a b l r hl hr ↦ ?_
  have hx := psiFun_mem γ E hl hr
  have hy := psiFun_mem (f ≫ γ) E hl hr
  have hy' : (homHMap V (ofTensorHom B B (extMap (𝟙 (kDualOpp R)) f))).rightHom.toFun
      (psiFun γ E (l ⊗ₜ[k] r)) ∈ (HY V R W).rightModule.grading (b + a) :=
    (homHMap V _).rightHom.map_grading _ _ hx
  refine hext_TY hy' hy fun s t ξ κ _ _ ↦ ?_
  rw [hval_homHMap V _ hx hy', ofTensorHom_rightHom_toFun]
  change hval (TY R K) V hx ((extMap (𝟙 (kDualOpp R)) f).toFun (ξ ⊗ₜ[k] κ)) = _
  rw [extMap_tmul, hval_psiFun γ E hl hr]
  exact (hval_psiFun (f ≫ γ) E hl hr ξ κ).symm

end Natural

/-! ### The composite with the coevaluation -/

section CoevPsi

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower DifferentialGradedModule.absModDecomposition
  ExtTensor.rmod ExtTensor.isScalarTower

variable {B C : DifferentialGradedAlgebra.{u, u} k} (V : Bimodule C B)
  {R : DifferentialGradedModule.{u, u, u} B} (E : KBasis R)
  (Z : DifferentialGradedModule.{u, u, u} (tensorAlgebra B B)) (ε : DGIdem (oppAlgebra C))

variable (R) in
/-- `ε Cᵒᵖ ⊠ R`. -/
abbrev SRe : DifferentialGradedModule.{u, u, u} (tensorAlgebra C B) :=
  ExtTensor.extTensor (idemObj ε) R

instance SRe.instModule : Module (tensorAlgebra C B).Aᵐᵒᵖ (SRe R ε).M := (SRe R ε).rmodule

/-- `Hom_B(T, V)` for the bimodule `T` of `Z`. -/
abbrev HZ : Bimodule C B := homBimod (ofTensorModule B B Z) V

/-- The generator `ε` of `ε Cᵒᵖ`. -/
def eGen : (idemObj ε).M := ⟨ε.val, (mem_idemObj_iff ε _).2 ε.idem⟩

lemma eGen_mem : eGen ε ∈ (idemObj ε).grading 0 := ε.mem_zero

/-- The inclusion `ε Cᵒᵖ → Cᵒᵖ`. -/
abbrev iota : idemObj ε ⟶ regularModule (oppAlgebra C) := (𝟙 _ - idemLmul ε).kernelι

variable {V Z ε}

/-- `r ↦ ũ(ε ⊗ r)`. -/
def phiOf (u : SRe R ε ⟶ (tensorFunctor C B).obj (HZ V Z)) :
    R ⟶ (homPresentation (ofTensorModule B B Z) V.rightModule).module where
  toFun := u.toFun ∘ₗ TensorProduct.mk k (idemObj ε).M R.M (eGen ε)
  map_smul r b := by
    have h1 : (eGen ε ⊗ₜ[k] (MulOpposite.op b • r) : (SRe R ε).M) =
        MulOpposite.op (show (tensorAlgebra C B).A from
          ((1 : (oppAlgebra C).A) ᵍ⊗ₜ[k] b : (oppAlgebra C).grading ᵍ⊗[k] B.grading)) •
          (eGen ε ⊗ₜ[k] r) := by
      rw [ExtTensor.smul_one_tmul (M := idemObj ε) b (eGen ε ⊗ₜ[k] r), LinearMap.lTensor_tmul]
      rfl
    change u.toFun (eGen ε ⊗ₜ[k] (MulOpposite.op b • r)) =
      (MulOpposite.op b • (show (HZ V Z).rightModule.M from u.toFun (eGen ε ⊗ₜ[k] r)))
    rw [h1, u.map_smul]
    exact tensorActionApply_includeRight C B (HZ V Z) b _
  map_grading n r hr := by
    have := absModTmul_mem (idemObj ε) R 0 n _ _ (eGen_mem ε) hr
    rw [zero_add] at this
    exact u.map_grading n _ this
  map_d := by
    refine LinearMap.ext fun r ↦ ?_
    change u.toFun (eGen ε ⊗ₜ[k] R.d r) = (HZ V Z).rightModule.d (u.toFun (eGen ε ⊗ₜ[k] r))
    have h := LinearMap.congr_fun u.map_d (eGen ε ⊗ₜ[k] r)
    refine Eq.trans ?_ h
    change _ = u.toFun (absModDifferential (idemObj ε) R (eGen ε ⊗ₜ[k] r))
    rw [show eGen ε = ((⟨eGen ε, eGen_mem ε⟩ : (idemObj ε).grading 0) : (idemObj ε).M) from rfl,
      absModDifferential_tmul (idemObj ε) R 0 ⟨eGen ε, eGen_mem ε⟩ r]
    have hd : (idemObj ε).d (eGen ε) = 0 := Subtype.ext ε.d_eq_zero
    simp [hd]

lemma phiOf_apply (u : SRe R ε ⟶ (tensorFunctor C B).obj (HZ V Z)) (r : R.M) :
    (phiOf u).toFun r = u.toFun (eGen ε ⊗ₜ[k] r) := rfl

/-- `γ : R ⊗_B T → V`, the adjoint of `phiOf u`. -/
def gammaOf (u : SRe R ε ⟶ (tensorFunctor C B).obj (HZ V Z)) : WZ R Z ⟶ V.rightModule :=
  (tensorHomEquiv (ofTensorModule B B Z) R V.rightModule).symm (phiOf u)

lemma gammaOf_pure (u : SRe R ε ⟶ (tensorFunctor C B).obj (HZ V Z)) {p : ℤ} {r : R.M}
    (hr : r ∈ R.grading p) (t : (ofTensorModule B B Z).rightModule.M) :
    (gammaOf u).toFun (pz Z r t) =
      hval (ofTensorModule B B Z) V ((phiOf u).map_grading p r hr) t :=
  tensorHomEquiv_symm_pure (ofTensorModule B B Z) R (phiOf u) p ⟨r, hr⟩ t

lemma iota_mem {p : ℤ} {x : (idemObj ε).M} (hx : x ∈ (idemObj ε).grading p) :
    (iota ε).toFun x ∈ (oppAlgebra C).grading p :=
  (iota ε).map_grading p x hx

/-- `ũ(x ⊗ r) = x · ũ(ε ⊗ r)`. -/
lemma u_tmul (u : SRe R ε ⟶ (tensorFunctor C B).obj (HZ V Z)) {p q : ℤ} {x : (idemObj ε).M}
    (hx : x ∈ (idemObj ε).grading p) {r : R.M} (hr : r ∈ R.grading q) :
    u.toFun (x ⊗ₜ[k] r) = leftActionTotal C B (HZ V Z).rightModule (HZ V Z).leftAction.val
      ((DifferentialGradedAlgebra.opposite k C).equiv ((iota ε).toFun x))
      (u.toFun (eGen ε ⊗ₜ[k] r)) := by
  have hι := iota_mem hx
  have hex : MulOpposite.op ((iota ε).toFun x) • eGen ε = x := by
    refine Subtype.ext ?_
    change ε.val * (iota ε).toFun x = (iota ε).toFun x
    exact (mem_idemObj_iff ε _).1 x.2
  have h1 := ExtTensor.smul_tmul_tmul (M := idemObj ε) hι (1 : B.A) (eGen ε) hr
  rw [hex, MulOpposite.op_one, one_smul] at h1
  have h2 : (x ⊗ₜ[k] r : (SRe R ε).M) = ((p * q).negOnePow : ℤ) •
      MulOpposite.op (show (tensorAlgebra C B).A from
        ((iota ε).toFun x ᵍ⊗ₜ[k] (1 : B.A) : (oppAlgebra C).grading ᵍ⊗[k] B.grading)) •
        (eGen ε ⊗ₜ[k] r) := by
    rw [h1, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  have hm : u.toFun (eGen ε ⊗ₜ[k] r) ∈ (HZ V Z).rightModule.grading q := (phiOf u).map_grading q r hr
  rw [h2, map_zsmul, u.map_smul]
  have h3 := tensorActionApply_tmul C B (HZ V Z) ⟨_, hι⟩
    ⟨(1 : B.A), SetLike.GradedOne.one_mem⟩ ⟨_, hm⟩
  have h4 : (MulOpposite.op (1 : B.A) •
      (show (HZ V Z).rightModule.M from u.toFun (eGen ε ⊗ₜ[k] r))) =
        u.toFun (eGen ε ⊗ₜ[k] r) := by rw [MulOpposite.op_one, one_smul]
  dsimp only at h3
  rw [h4] at h3
  refine (congrArg (fun y ↦ ((p * q).negOnePow : ℤ) • y) h3).trans ?_
  change ((p * q).negOnePow : ℤ) • ((p * q).negOnePow • (show (HZ V Z).rightModule.M from
    leftActionTotal C B (HZ V Z).rightModule (HZ V Z).leftAction.val
      ((DifferentialGradedAlgebra.opposite k C).equiv ((iota ε).toFun x))
      (u.toFun (eGen ε ⊗ₜ[k] r)))) = _
  rw [Units.smul_def, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

/-- **`Ψ_γ` followed by precomposition with the coevaluation is `ũ`.** -/
theorem psi_coev (u : SRe R ε ⟶ (tensorFunctor C B).obj (HZ V Z)) :
    extMap (iota ε) (𝟙 R) ≫ psi (gammaOf u) E ≫
      (tensorFunctor C B).map (homHMap V (ofTensorHom B B (coev E Z))) = u := by
  refine Hom.ext (TensorProduct.ext' fun x r ↦ ?_)
  induction x using DirectSum.Decomposition.inductionOn (idemObj ε).grading with
  | zero => simp
  | add x x' h1 h2 => rw [TensorProduct.add_tmul, map_add, map_add, h1, h2]
  | @homogeneous p x =>
    induction r using DirectSum.Decomposition.inductionOn R.grading with
    | zero => simp
    | add r r' h1 h2 => rw [TensorProduct.tmul_add, map_add, map_add, h1, h2]
    | @homogeneous q r =>
      obtain ⟨x, hx⟩ := x
      obtain ⟨r, hr⟩ := r
      dsimp only
      have hι := iota_mem hx
      have hψ := psiFun_mem (gammaOf u) E hι hr
      have hL : (homHMap V (ofTensorHom B B (coev E Z))).rightHom.toFun
          (psiFun (gammaOf u) E ((iota ε).toFun x ⊗ₜ[k] r)) ∈ (HZ V Z).rightModule.grading (q + p) :=
        (homHMap V _).rightHom.map_grading _ _ hψ
      have hm : u.toFun (eGen ε ⊗ₜ[k] r) ∈ (HZ V Z).rightModule.grading q :=
        (phiOf u).map_grading q r hr
      have hR := act_mem (((DifferentialGradedAlgebra.opposite k C).mem_grading_iff p _).1 hι) hm
      change (homHMap V (ofTensorHom B B (coev E Z))).rightHom.toFun
        (psiFun (gammaOf u) E ((iota ε).toFun x ⊗ₜ[k] (𝟙 R : R ⟶ R).toFun r)) = _
      rw [u_tmul u hx hr]
      refine hext hL hR fun t ↦ ?_
      refine (hval_homHMap V (ofTensorHom B B (coev E Z)) hψ hL t).trans ?_
      have hc := ((DifferentialGradedAlgebra.opposite k C).mem_grading_iff p _).1 hι
      rw [ofTensorHom_rightHom_toFun, coev_apply, map_sum, hval_act hc hm]
      refine Eq.trans ?_ (congrArg (leftActionTotal C B V.rightModule V.leftAction.val
        ((DifferentialGradedAlgebra.opposite k C).equiv ((iota ε).toFun x)))
        (gammaOf_pure u hr t))
      simp only [map_zsmul]
      let G : R.M →ₗ[k] V.rightModule.M :=
        leftActionTotal C B V.rightModule V.leftAction.val
          ((DifferentialGradedAlgebra.opposite k C).equiv ((iota ε).toFun x)) ∘ₗ
          (gammaOf u).toFun ∘ₗ (((tensorDGFunctor (ofTensorModule B B Z)).pure R).toLinearMap.flip t)
      refine Eq.trans ?_ (E.expand G r).symm
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hval_psiFun (gammaOf u) E hι hr]
      by_cases h : q = E.deg i
      · subst h
        rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
        rfl
      · have h0 : E.ev i r = 0 := E.ev_eq_zero hr h
        simp only [KBasis.ev] at h0
        simp [h0]

end CoevPsi

end GorensteinSymmetry.Part4
