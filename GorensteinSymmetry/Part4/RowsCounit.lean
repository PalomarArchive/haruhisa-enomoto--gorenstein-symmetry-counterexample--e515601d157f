module

public import GorensteinSymmetry.Part4.RowsAdjoint
public import GorensteinSymmetry.Part4.TensorKProj

/-! # The rows counit `rows(M) ⊗_B U → M`

`rho M : rows(M) ⊗_B U → M`, `r ⊗ u ↦ Σ_h u_h r_h`, is the tensor–Hom adjoint of
`rows(M) ≅ Hom_L(U, M)`. For a bimodule map `s : K → rows(M)`, the adjoint of
`(s ⊗ U) ≫ rho M` is `s` (`adjK_comp_rho`). Hence `(s ⊗ U) ≫ rho M` is a quasi-isomorphism when
`s` is and `K` is K-projective on the right (`quasiIso_comp_rho`). -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule

namespace GorensteinSymmetry.Part4

open Part23 WinCmp

universe u

variable {k : Type u} [Field k] {L C : DifferentialGradedAlgebra.{u, u} k}

/-- The tensor–Hom adjoint of `g ≫ (rows(M) ≅ Hom_L(U, M))` on a pure tensor. -/
lemma rows_symm_pure {K : DifferentialGradedModule.{u, u, u} (Window.dga L)}
    {M : DifferentialGradedModule.{u, u, u} L} (g : K ⟶ rowsMod M) (x : K.M)
    (u : (colsB L).rightModule.M) :
    ((tensorHomEquiv (colsB L) K M).symm (g ≫ rowsCmp M)).toFun
        ((tensorPure (colsB L) K).toLinearMap x u) =
      ∑ h, MulOpposite.op (cv u h) • g.toFun x h := by
  let f : (tensorObj (colsB L) K).M →ₗ[k] M.M :=
    ((tensorHomEquiv (colsB L) K M).symm (g ≫ rowsCmp M)).toFun
  change f ((tensorPure (colsB L) K).toLinearMap x u) = _
  induction x using DirectSum.Decomposition.inductionOn K.grading with
  | zero =>
    rw [map_zero, LinearMap.zero_apply, map_zero, map_zero]
    exact (Finset.sum_eq_zero fun h _ ↦ smul_zero _).symm
  | add x x' hx hx' =>
    rw [map_add, LinearMap.add_apply, map_add, hx, hx', map_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun h _ ↦ (smul_add _ _ _).symm
  | @homogeneous p x =>
    refine (tensorHomEquiv_symm_pure (colsB L) K _ p x u).trans ?_
    have hx' : g.toFun x.1 ∈ (rowsMod M).grading p := g.map_grading p _ x.2
    have e := HomModuleData.compare_homogeneousEquiv (rowsHomDataM M)
      (homModulePresentation _ _ (colsB L).rightModule (colsB L).leftAction M) p ⟨_, hx'⟩
    exact congrArg (fun φ : HomogeneousMap L (colsB L).rightModule M p ↦ φ.val u) e

section Rho

variable (M : Bimodule C L)

/-- The rows counit on right modules. -/
def rhoR : (compTensor (rowsBim M) (colsB L)).rightModule ⟶ M.rightModule :=
  (tensorHomEquiv (colsB L) (rowsMod M.rightModule) M.rightModule).symm (rowsCmp M.rightModule)

lemma rhoR_pure (r : (rowsBim M).rightModule.M) (u : (colsB L).rightModule.M) :
    (rhoR M).toFun (pK (rowsBim M) r u) = ∑ h, MulOpposite.op (cv u h) • r h := by
  have := rows_symm_pure (𝟙 (rowsMod M.rightModule)) r u
  rw [Category.id_comp] at this
  exact this

lemma rhoR_lat (c : C.A) (w : (compTensor (rowsBim M) (colsB L)).rightModule.M) :
    (rhoR M).toFun (latN (compTensor (rowsBim M) (colsB L)) c w) =
      latN M c ((rhoR M).toFun w) := by
  induction c using DirectSum.Decomposition.inductionOn C.grading with
  | zero =>
    rw [show latN (compTensor (rowsBim M) (colsB L)) 0 = 0 from map_zero _,
      show latN M 0 = 0 from map_zero _, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  | add c c' hc hc' =>
    rw [show latN (compTensor (rowsBim M) (colsB L)) (c + c') =
        latN (compTensor (rowsBim M) (colsB L)) c + latN (compTensor (rowsBim M) (colsB L)) c'
        from map_add _ _ _, show latN M (c + c') = latN M c + latN M c' from map_add _ _ _,
      LinearMap.add_apply, LinearMap.add_apply, map_add, hc, hc']
  | @homogeneous n c =>
    revert w
    refine LinearMap.congr_fun (f := (rhoR M).toFun ∘ₗ latN (compTensor (rowsBim M) (colsB L)) c)
      (g := latN M c ∘ₗ (rhoR M).toFun) ?_
    refine tensorObj_linearMap_ext (colsB L) (rowsBim M).rightModule _ _ fun r u ↦ ?_
    have e1 := compTensor_leftActionTotal_tensorPure (rowsBim M) (colsB L) c r u
    refine (congrArg (rhoR M).toFun e1).trans ?_
    refine (rhoR_pure M _ u).trans ?_
    refine Eq.trans ?_ (congrArg (latN M (c : C.A)) (rhoR_pure M r u)).symm
    rw [map_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [latN_op_smul]
    exact congrArg _ (latN_rowsBim M c r h)

/-- **The rows counit `rows(M) ⊗_B U → M`**, a map of `(C, L)`-bimodules. -/
def rho : compTensor (rowsBim M) (colsB L) ⟶ M :=
  homOfLeftActionTotal C L (rhoR M) (fun c w ↦ rhoR_lat M c w)

lemma rho_pure (r : (rowsBim M).rightModule.M) (u : (colsB L).rightModule.M) :
    (rho M).rightHom.toFun (pK (rowsBim M) r u) = ∑ h, MulOpposite.op (cv u h) • r h :=
  rhoR_pure M r u

variable {M} {K : Bimodule C (Window.dga L)}

/-- **The adjoint of `(s ⊗ U) ≫ rho` is `s`.** -/
theorem adjK_comp_rho (s : K ⟶ rowsBim M) : adjK (compTensorLeft s (colsB L) ≫ rho M) = s := by
  refine Bimodule.Hom.ext (DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ funext
    fun h ↦ ?_))
  change (rho M).rightHom.toFun ((compTensorLeft s (colsB L)).rightHom.toFun (pK K x (uc h))) =
    s.rightHom.toFun x h
  have e1 := compTensorLeft_pure s (colsB L) x (uc h)
  have e2 := rho_pure M (s.rightHom.toFun x) (uc h)
  refine (congrArg (rho M).rightHom.toFun e1).trans (e2.trans ?_)
  simp only [cv_uc]
  rw [Finset.sum_eq_single h (fun i _ hi ↦ by rw [if_neg hi, MulOpposite.op_zero, zero_smul])
    (fun hh ↦ absurd (Finset.mem_univ h) hh), if_pos rfl, MulOpposite.op_one, one_smul]

/-- **`(s ⊗ U) ≫ rho` is a quasi-isomorphism** when `s` is one and `K` is K-projective on the
right. -/
theorem quasiIso_comp_rho (hε : IsIso (adjπ L).counit)
    (hK : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj K.rightModule))
    (s : K ⟶ rowsBim M) (hs : QuasiIso ((forgetToCochainComplex _).map s.rightHom)) :
    QuasiIso ((forgetToCochainComplex L).map (compTensorLeft s (colsB L) ≫ rho M).rightHom) := by
  rw [← isIso_π_adjK_iff hε hK, adjK_comp_rho]
  have : IsIso ((toDerivedCategory' (Window.dga L)).map s.rightHom) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ _).2 hs
  infer_instance

end Rho

end GorensteinSymmetry.Part4

end
