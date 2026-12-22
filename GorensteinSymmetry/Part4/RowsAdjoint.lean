module

public import GorensteinSymmetry.Part4.PiCriterion
public import GorensteinSymmetry.Part4.WindowCompare
public import GorensteinSymmetry.Part4.WindowKernel
public import GorensteinSymmetry.DG.TensorComparison

/-! # Maps into rows

For a `(C, B)`-bimodule `K` and a `(C, L)`-bimodule `M`, a bimodule map `c : K ⊗_B U → M` has the
adjoint `adjK c : K → rows(M)`, `x ↦ (c(x ⊗ e_h))_h`. Under `rows(M) ≅ Hom_L(U, M)` it is the
tensor–Hom adjoint of `c`. So, for `K` K-projective on the right, `π(Q(adjK c))` is invertible
exactly when `c` is a quasi-isomorphism (`isIso_π_adjK_iff`). -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule

namespace GorensteinSymmetry.Part4

open Part23 WinCmp

universe u

variable {k : Type u} [Field k] {L C : DifferentialGradedAlgebra.{u, u} k}

section Adj

variable (K : Bimodule C (Window.dga L))

/-- Pure tensors of `K ⊗_B U`. -/
abbrev pK : K.rightModule.M →ₗ[k] (colsB L).rightModule.M →ₗ[k]
    (compTensor K (colsB L)).rightModule.M :=
  (tensorPure (colsB L) K.rightModule).toLinearMap

variable {K}

lemma pK_balance (b : (Window.dga L).A) (x : K.rightModule.M) (u : (colsB L).rightModule.M) :
    pK K (MulOpposite.op b • x) u = pK K x (latN (colsB L) b u) := by
  induction b using DirectSum.Decomposition.inductionOn (Window.dga L).grading with
  | zero =>
    rw [MulOpposite.op_zero, zero_smul, map_zero, LinearMap.zero_apply,
      show latN (colsB L) 0 = 0 from map_zero _, LinearMap.zero_apply, map_zero]
  | add b b' hb hb' =>
    rw [MulOpposite.op_add, add_smul, map_add, LinearMap.add_apply, hb, hb',
      show latN (colsB L) (b + b') = latN (colsB L) b + latN (colsB L) b' from map_add _ _ _,
      LinearMap.add_apply, map_add]
  | @homogeneous n b => exact tensorPure_balance_total (colsB L) K.rightModule b x u

lemma pK_d_uc (x : K.rightModule.M) (h : Fin 3) :
    (compTensor K (colsB L)).rightModule.d (pK K x (uc h)) =
      pK K (K.rightModule.d x) (uc h) := by
  induction x using DirectSum.Decomposition.inductionOn K.rightModule.grading with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x y hx hy => rw [map_add, LinearMap.add_apply, map_add, hx, hy, map_add K.rightModule.d,
      map_add, LinearMap.add_apply]
  | @homogeneous p x =>
    have := (tensorPure (colsB L) K.rightModule).map_d p x (uc h)
    rw [show (colsB L).rightModule.d (uc h) = 0 from unitCol_d h, map_zero, smul_zero,
      add_zero] at this
    exact this

variable {M : Bimodule C L} (c : compTensor K (colsB L) ⟶ M)

/-- The adjoint of `c`, as a linear map. -/
def adjL : K.rightModule.M →ₗ[k] (rowsMod M.rightModule).M :=
  LinearMap.pi fun h ↦ c.rightHom.toFun ∘ₗ (pK K).flip (uc h)

lemma adjL_apply (x : K.rightModule.M) (h : Fin 3) :
    adjL c x h = c.rightHom.toFun (pK K x (uc h)) := rfl

/-- The adjoint of `c`, on right modules. -/
def adjR : K.rightModule ⟶ rowsMod M.rightModule where
  toFun := adjL c
  map_smul x b := funext fun h ↦ by
    rw [rowsMod_smul_apply, adjL_apply, pK_balance, latN_uc, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have e1 : pK K x (MulOpposite.op (Window.mat b i h) • uc i) =
        MulOpposite.op (Window.mat b i h) • pK K x (uc i) :=
      (tensorPure (colsB L) K.rightModule).map_right x (uc i) _
    rw [e1, c.rightHom.map_smul]
    rfl
  map_grading n x hx h := by
    have := (tensorPure (colsB L) K.rightModule).map_grading n 0 ⟨x, hx⟩ ⟨_, unitCol_mem L h⟩
    rw [add_zero] at this
    exact c.rightHom.map_grading n _ this
  map_d := LinearMap.ext fun x ↦ funext fun h ↦ by
    change c.rightHom.toFun (pK K (K.rightModule.d x) (uc h)) =
      M.rightModule.d (c.rightHom.toFun (pK K x (uc h)))
    rw [← pK_d_uc]
    exact LinearMap.congr_fun c.rightHom.map_d _

/-- **The adjoint `K → rows(M)` of `c : K ⊗_B U → M`**, `x ↦ (c(x ⊗ e_h))_h`. -/
def adjK : K ⟶ rowsBim M :=
  homOfLeftActionTotal C (Window.dga L) (adjR c) fun a y ↦ funext fun h ↦ by
    change c.rightHom.toFun (pK K (latN K a y) (uc h)) =
      latN (rowsBim M) a (show (rowsBim M).rightModule.M from adjL c y) h
    rw [latN_rowsBim, adjL_apply]
    induction a using DirectSum.Decomposition.inductionOn C.grading with
    | zero =>
      rw [show latN K 0 = 0 from map_zero _, show latN M 0 = 0 from map_zero _,
        LinearMap.zero_apply, LinearMap.zero_apply, map_zero, LinearMap.zero_apply, map_zero]
    | add a a' ha ha' =>
      rw [show latN K (a + a') = latN K a + latN K a' from map_add _ _ _,
        show latN M (a + a') = latN M a + latN M a' from map_add _ _ _,
        LinearMap.add_apply, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add, ha, ha']
    | @homogeneous n a =>
      have e := compTensor_leftActionTotal_tensorPure K (colsB L) a y (uc h)
      change latN (compTensor K (colsB L)) a (pK K y (uc h)) = pK K (latN K a y) (uc h) at e
      rw [← e]
      exact Hom.map_leftActionTotal' c a _

lemma adjK_apply (x : K.rightModule.M) (h : Fin 3) :
    (adjK c).rightHom.toFun x h = c.rightHom.toFun (pK K x (uc h)) := rfl

/-- `rows(I) ≅ Hom_L(U, I)`. -/
abbrev rowsCmp (I : DifferentialGradedModule.{u, u, u} L) :
    (rowsMod I) ⟶ (homModuleFunctor (Window.dga L) L (colsB L).rightModule
      (colsB L).leftAction).obj I :=
  (HomModuleData.compare (rowsHomDataM I)
    (homModulePresentation _ _ (colsB L).rightModule (colsB L).leftAction I)).hom

/-- `rows(M) ≅ Hom_L(U, M)`, on the rows bimodule. -/
abbrev rowsCmpB (M : Bimodule C L) : (rowsBim M).rightModule ⟶
    (homModuleFunctor (Window.dga L) L (colsB L).rightModule (colsB L).leftAction).obj
      M.rightModule :=
  rowsCmp M.rightModule

/-- **`adjK c` is the tensor–Hom adjoint of `c`.** -/
theorem tensorHomEquiv_symm_adjK :
    (tensorHomEquiv (colsB L) K.rightModule M.rightModule).symm
      ((adjK c).rightHom ≫ rowsCmpB M) = c.rightHom := by
  set F := (tensorHomEquiv (colsB L) K.rightModule M.rightModule).symm
      ((adjK c).rightHom ≫ rowsCmpB M)
  let f : (tensorObj (colsB L) K.rightModule).M →ₗ[k] M.rightModule.M := F.toFun
  let g : (tensorObj (colsB L) K.rightModule).M →ₗ[k] M.rightModule.M := c.rightHom.toFun
  suffices hfg : f = g from DifferentialGradedModule.Hom.ext hfg
  refine tensorObj_linearMap_ext (colsB L) K.rightModule f g fun x y ↦ ?_
  induction x using DirectSum.Decomposition.inductionOn K.rightModule.grading with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => rw [map_add, LinearMap.add_apply, map_add, hx, hx', map_add]
  | @homogeneous p x =>
    refine (tensorHomEquiv_symm_pure (colsB L) K.rightModule _ p x y).trans ?_
    have hx' : (adjK c).rightHom.toFun x.1 ∈ (rowsMod M.rightModule).grading p :=
      (adjK c).rightHom.map_grading p _ x.2
    have e := HomModuleData.compare_homogeneousEquiv (rowsHomDataM M.rightModule)
      (homModulePresentation _ _ (colsB L).rightModule (colsB L).leftAction M.rightModule) p
      ⟨_, hx'⟩
    refine (congrArg (fun φ : HomogeneousMap L (colsB L).rightModule M.rightModule p ↦ φ.val y)
      e).trans ?_
    change ∑ h, MulOpposite.op (cv y h) • c.rightHom.toFun (pK K x.1 (uc h)) =
      c.rightHom.toFun (pK K x.1 y)
    conv_rhs => rw [col_eq y, map_sum, map_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have e1 : pK K x.1 (MulOpposite.op (cv y h) • uc h) =
        MulOpposite.op (cv y h) • pK K x.1 (uc h) :=
      (tensorPure (colsB L) K.rightModule).map_right x.1 (uc h) _
    rw [e1, c.rightHom.map_smul]

end Adj

/-- **The criterion for maps into rows.** For `K` K-projective on the right, `π(Q(adjK c))` is
invertible exactly when `c : K ⊗_B U → M` is a quasi-isomorphism. -/
theorem isIso_π_adjK_iff (hε : IsIso (adjπ L).counit) {K : Bimodule C (Window.dga L)}
    (hK : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj K.rightModule))
    {M : Bimodule C L} (c : compTensor K (colsB L) ⟶ M) :
    IsIso ((derivedTensorFunctor (colsB L)).map ((toDerivedCategory' _).map (adjK c).rightHom)) ↔
      QuasiIso ((forgetToCochainComplex L).map c.rightHom) := by
  have h := isIso_π_map_iff L hε hK ((adjK c).rightHom ≫ rowsCmpB M)
  rw [tensorHomEquiv_symm_adjK] at h
  refine Iff.trans ?_ h
  rw [Functor.map_comp, Functor.map_comp]
  have : IsIso ((derivedTensorFunctor (colsB L)).map ((toDerivedCategory' _).map
      (rowsCmpB M))) := by
    have : IsIso (rowsCmpB M) := (HomModuleData.compare (rowsHomDataM M.rightModule)
        (homModulePresentation _ _ (colsB L).rightModule (colsB L).leftAction M.rightModule)).isIso_hom
    infer_instance
  exact (isIso_comp_right_iff _ _).symm

end GorensteinSymmetry.Part4

end
