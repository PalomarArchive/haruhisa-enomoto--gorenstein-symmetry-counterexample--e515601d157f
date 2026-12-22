module

public import GorensteinSymmetry.Part4.QFactorStrict
public import GorensteinSymmetry.Part4.VertexTensor

/-! # `γ(ũ)` lands in `e_v V`

For `ũ : e_v Lᵒᵖ ⊠ R → Hom_B(T, V)` the adjoint `γ = gammaOf ũ : R ⊗_B T → V` is fixed by left
multiplication with `e_v`, so it factors as `ũ₀ ≫ Φ(ι) ≫ σ₀` with
`ũ₀ : R ⊗_B T → Φ(e_v L)` (`u0_beta`). -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
open scoped TensorProduct

namespace GorensteinSymmetry.Part4

open Part23 Window DirectedStructure

universe u

variable {k : Type u} [Field k] {D : RelationBlockData k}

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower DifferentialGradedModule.absModDecomposition
  ExtTensor.rmod ExtTensor.isScalarTower

variable {v : D.L.V} {R : DifferentialGradedModule.{u, u, u} (dga D.L.toDGA)}
  {Z : DifferentialGradedModule.{u, u, u} (tensorAlgebra (dga D.L.toDGA) (dga D.L.toDGA))}

/-- **`γ` is fixed by `e_v`.** -/
theorem gammaOf_act
    (u : SRe R (epsV D v) ⟶ (tensorFunctor D.L.toDGA (dga D.L.toDGA)).obj (HZ (Vb D) Z)) :
    gammaOf u ≫ rowsMap ((DGMatrixSubst.vtx D.L).act D.S_L.P_T v) = gammaOf u := by
  refine tensorObj_hom_ext' _ R _ _ fun r t ↦ ?_
  change (rowsMap ((DGMatrixSubst.vtx D.L).act D.S_L.P_T v)).toFun ((gammaOf u).toFun
    (pz Z r t)) = (gammaOf u).toFun (pz Z r t)
  induction r using DirectSum.Decomposition.inductionOn R.grading with
  | zero =>
    simp only [pz, map_zero, LinearMap.zero_apply]
    exact map_zero _
  | add r r' h1 h2 =>
    simp only [pz] at h1 h2 ⊢
    rw [map_add, LinearMap.add_apply, map_add]
    refine (map_add _ _ _).trans ?_
    rw [h1, h2]
    rfl
  | @homogeneous p r =>
    obtain ⟨r, hr⟩ := r
    funext h
    change ((DGMatrixSubst.vtx D.L).act D.S_L.P_T v).toFun ((gammaOf u).toFun (pz Z r t) h) =
      (gammaOf u).toFun (pz Z r t) h
    erw [Idems.act_apply]
    rw [← latN_rowsBim D.S_L.P_T]
    refine congrFun ?_ h
    have hm := (phiOf u).map_grading p r hr
    have hι := iota_mem (eGen_mem (epsV D v))
    have hc := ((DifferentialGradedAlgebra.opposite k D.L.toDGA).mem_grading_iff 0 _).1 hι
    have he : (DGMatrixSubst.vtx D.L).e v = (DifferentialGradedAlgebra.opposite k D.L.toDGA).equiv
        ((iota (epsV D v)).toFun (eGen (epsV D v))) :=
      (LinearEquiv.apply_symm_apply _ _).symm
    rw [he, gammaOf_pure u hr t]
    change leftActionTotal D.L.toDGA _ (Vb D).rightModule (Vb D).leftAction.val _ _ = _
    rw [← hval_act hc hm]
    exact DFunLike.congr_fun (hval_congr (act_mem hc hm) hm (u_tmul u (eGen_mem (epsV D v)) hr).symm (add_zero p)) t

/-- `ũ₀ : R ⊗_B T → Φ(e_v L)`. -/
def u0 (u : SRe R (epsV D v) ⟶ (tensorFunctor D.L.toDGA (dga D.L.toDGA)).obj (HZ (Vb D) Z)) :
    WZ R Z ⟶ Phi D ((DGMatrixSubst.vtx D.L).proj v) :=
  gammaOf u ≫ rowsMap (Idems.tensorRegIso D.S_L.P_T).inv ≫
    PhiMap D (fixRetr ((DGMatrixSubst.vtx D.L).leftMul_idem v))

/-- **`ũ₀ ≫ Φ(ι) ≫ σ₀ = γ`.** -/
theorem u0_comp
    (u : SRe R (epsV D v) ⟶ (tensorFunctor D.L.toDGA (dga D.L.toDGA)).obj (HZ (Vb D) Z)) :
    u0 u ≫ PhiMap D (𝟙 _ - (DGMatrixSubst.vtx D.L).leftMul v).kernelι ≫
      rowsMap (Idems.tensorRegIso D.S_L.P_T).hom = gammaOf u := by
  conv_rhs => rw [← gammaOf_act u]
  simp only [u0, Category.assoc]
  congr 1
  have h1 : rowsMap (Idems.tensorRegIso D.S_L.P_T).inv ≫
      PhiMap D (fixRetr ((DGMatrixSubst.vtx D.L).leftMul_idem v)) ≫
      PhiMap D (𝟙 _ - (DGMatrixSubst.vtx D.L).leftMul v).kernelι ≫
      rowsMap (Idems.tensorRegIso D.S_L.P_T).hom =
      rowsMap ((Idems.tensorRegIso D.S_L.P_T).inv ≫
        (tensorCompFunctor D.S_L.P_T).map (fixRetr ((DGMatrixSubst.vtx D.L).leftMul_idem v)) ≫
        (tensorCompFunctor D.S_L.P_T).map (𝟙 _ - (DGMatrixSubst.vtx D.L).leftMul v).kernelι ≫
        (Idems.tensorRegIso D.S_L.P_T).hom) :=
    Hom.ext (LinearMap.ext fun x ↦ funext fun h ↦ rfl)
  refine (Category.assoc _ _ _).trans (h1.trans ?_)
  erw [← Functor.map_comp_assoc, Idems.fixRetr_kernelι]
  rfl

end GorensteinSymmetry.Part4
