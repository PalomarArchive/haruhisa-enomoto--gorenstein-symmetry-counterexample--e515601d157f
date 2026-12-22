module

public import GorensteinSymmetry.Part4.HomExact
public import GorensteinSymmetry.Part4.LeftDual
public import GorensteinSymmetry.Part4.LeftFree
public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomTensorComparison
public import GorensteinSymmetry.DG.InternalHomTensorIso
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedHomLeftOrthogonal
public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomCohomology
public import GorensteinSymmetry.Part4.StateError

/-! # The evaluation map of Stacks 0BZ0 as a map of bimodules

For a `(A, B)`-bimodule `T` with `S = Hom_B(T, B)` and a `(C, B)`-bimodule `N`, the comparison
`c_N : N ⊗_B S → Hom_B(T, N)`, `y ⊗ f ↦ (t ↦ y · f t)`, of Stacks 0BZ0 commutes with the left
action of `C` (`evalBim`). -/

open CategoryTheory DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
open scoped TensorProduct

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k] {A B C : DifferentialGradedAlgebra.{u, u} k}
  (T : Bimodule A B) (N : Bimodule C B)

/-- `c_N` commutes with the left action on homogeneous elements. -/
lemma evalTotal_lat {n q p : ℤ} (c : C.grading n) (y : N.rightModule.grading q)
    (f : (homDualModule T).grading p) :
    evalTotal T N.rightModule (latN N c y) f =
      latN (homBimod T N) c (evalTotal T N.rightModule y f) := by
  let cy : N.rightModule.grading (q + n) :=
    ⟨latN N c y, leftActionTotal_apply_mem C B N.rightModule N.leftAction.val c y⟩
  have hR := lact_homBimod T N (c : C.A) c.2 (evalTotal T N.rightModule y f)
  change evalTotal T N.rightModule (cy : N.rightModule.M) f = _
  rw [show latN (homBimod T N) (c : C.A) = lact (homBimod T N) (c : C.A) from rfl, hR,
    evalTotal_eq_evalGraded, evalTotal_eq_evalGraded]
  have hmem := homActH_mem N T c (evalGraded T y f)
  refine homModule_val_ext T N.rightModule (by ring) (evalGraded T cy f)
    ⟨_, hmem⟩ fun j t ↦ ?_
  rw [homogeneousEquiv_evalGraded, evalPair_apply]
  erw [homActH_val N T c (evalGraded T y f) hmem (t : T.rightModule.M)]
  rw [homogeneousEquiv_evalGraded, evalPair_apply, leftMulHomogeneous_val]
  exact (latN_op_smul N (c : C.A) _ _).symm

/-- `c_N` on right modules. -/
def evalHomB : (compTensor N (homDualBimodule T)).rightModule ⟶ (homBimod T N).rightModule :=
  evalHom T N.rightModule

lemma evalHomB_pure (y : N.rightModule.M) (f : (homDualModule T).M) :
    (evalHomB T N).toFun ((tensorPure (homDualBimodule T) N.rightModule).toLinearMap y f) =
      evalTotal T N.rightModule y f :=
  evalHom_pure T N.rightModule y f

lemma evalTotal_lat' {n : ℤ} (c : C.grading n) (y : N.rightModule.M) (f : (homDualModule T).M) :
    evalTotal T N.rightModule (latN N c y) f =
      latN (homBimod T N) c (evalTotal T N.rightModule y f) := by
  induction y using DirectSum.Decomposition.inductionOn N.rightModule.grading with
  | zero =>
    simp only [map_zero, LinearMap.zero_apply]
    exact (map_zero _).symm
  | add y y' hy hy' =>
    simp only [map_add, LinearMap.add_apply, hy, hy']
    exact (map_add _ _ _).symm
  | @homogeneous q y =>
    induction f using DirectSum.Decomposition.inductionOn (homDualModule T).grading with
    | zero =>
      simp only [map_zero]
      exact (map_zero _).symm
    | add f f' hf hf' =>
      simp only [map_add, hf, hf']
      exact (map_add _ _ _).symm
    | @homogeneous p f => exact evalTotal_lat T N c y f

lemma evalHomB_lat (c : C.A) :
    (evalHomB T N).toFun ∘ₗ latN (compTensor N (homDualBimodule T)) c =
      latN (homBimod T N) c ∘ₗ (evalHomB T N).toFun := by
  induction c using DirectSum.Decomposition.inductionOn C.grading with
  | zero => simp
  | add c c' hc hc' => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hc, hc']
  | @homogeneous n c =>
    refine tensorObj_linearMap_ext (homDualBimodule T) N.rightModule _ _ fun y f ↦ ?_
    change (evalHomB T N).toFun (leftActionTotal C A (compTensor N (homDualBimodule T)).rightModule
        (compTensor N (homDualBimodule T)).leftAction.val c
        ((tensorPure (homDualBimodule T) N.rightModule).toLinearMap y f)) =
      latN (homBimod T N) c ((evalHomB T N).toFun
        ((tensorPure (homDualBimodule T) N.rightModule).toLinearMap y f))
    rw [compTensor_leftActionTotal_tensorPure]
    erw [evalHomB_pure, evalHomB_pure]
    exact evalTotal_lat' T N c y f

/-- **`c_N : N ⊗_B S → Hom_B(T, N)` as a map of `(C, A)`-bimodules.** -/
def evalBim : compTensor N (homDualBimodule T) ⟶ homBimod T N :=
  homOfLeftActionTotal C A (evalHomB T N) (fun c y ↦ LinearMap.congr_fun (evalHomB_lat T N c) y)

lemma evalBim_toFun : (evalBim T N).rightHom.toFun = (evalHom T N.rightModule).toFun := rfl

/-- **Stacks 0BZ0, strictly: `c_M` is a quasi-isomorphism** for `T` K-projective and compact and
`M` K-projective. -/
theorem quasiIso_evalHom
    (hT : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj T.rightModule))
    (hc : IsCompactObject.{u} ((toHomotopyCategory B ⋙ (quasiIsomorphisms' B).Q).obj
      T.rightModule))
    (M : DifferentialGradedModule.{u, u, u} B)
    (hM : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj M)) :
    QuasiIso ((forgetToCochainComplex A).map (evalHom T M)) := by
  haveI hcomp : IsIso (derivedHomData A B T.rightModule T.leftAction).comparison :=
    DerivedHomData.isIso_comparison_of_bijective_q_map A B T.rightModule T.leftAction _
      fun _ => bijective_q_map_of_leftOrthogonal hT _
  haveI := isIso_derivedEvalNatTrans T hc inferInstance
  let X := (toHomotopyCategory B).obj M
  have h1 : IsIso ((evalDerivedAux T).app X) := by
    rw [← derivedEvalNatTrans_app_q]; infer_instance
  haveI := isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal (homDualBimodule T) X hM
  have hfac : (evalDerivedAux T).app X = (derivedTensorFunctorCounit (homDualBimodule T)).app X ≫
      (evalToDerivedCategoryNatTrans T).app X ≫
        (derivedHomData A B T.rightModule T.leftAction).comparison.app X := rfl
  rw [hfac] at h1
  have h2 : IsIso ((evalToDerivedCategoryNatTrans T).app X ≫
      (derivedHomData A B T.rightModule T.leftAction).comparison.app X) :=
    IsIso.of_isIso_comp_left ((derivedTensorFunctorCounit (homDualBimodule T)).app X) _
  have h3 : IsIso ((evalToDerivedCategoryNatTrans T).app X) :=
    IsIso.of_isIso_comp_right _ ((derivedHomData A B T.rightModule T.leftAction).comparison.app X)
  rw [evalToDerivedCategoryNatTrans_app, evalHomotopyNatTrans_app, Functor.map_comp,
    Functor.map_comp] at h3
  have h4 : IsIso ((quasiIsomorphisms' A).Q.map ((toHomotopyCategory A).map
      ((evalModuleNatTrans T).app M)) ≫ (quasiIsomorphisms' A).Q.map
        ((homHomotopyDescent T.rightModule T.leftAction).inv.app M)) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _ ((quasiIsomorphisms' A).Q.map
      ((tensorCompFunctor_quotient (homDualBimodule T)).inv.app M)) _ _ h3
  have h5 : IsIso ((quasiIsomorphisms' A).Q.map ((toHomotopyCategory A).map
      ((evalModuleNatTrans T).app M))) :=
    IsIso.of_isIso_comp_right _ ((quasiIsomorphisms' A).Q.map
      ((homHomotopyDescent T.rightModule T.leftAction).inv.app M))
  exact (isIso_q_map_toHomotopyCategory_map_iff A _).1 h5

/-! ### Postcomposition -/

section Post

variable {T} {M M' : Bimodule C B} (h : M ⟶ M')

/-- `Hom_B(T, h)` on right modules. -/
def homPostR : (homBimod T M).rightModule ⟶ (homBimod T M').rightModule :=
  (homModuleFunctor A B T.rightModule T.leftAction).map h.rightHom

lemma homPostR_lat_graded {n q : ℤ} (c : C.grading n) (φ : (homMod T M).grading q) :
    (homPostR h).toFun (latN (homBimod T M) c (φ : (homMod T M).M)) =
      latN (homBimod T M') c ((homPostR h).toFun (φ : (homMod T M).M)) := by
  rw [show latN (homBimod T M) (c : C.A) = lact (homBimod T M) (c : C.A) from rfl,
    show latN (homBimod T M') (c : C.A) = lact (homBimod T M') (c : C.A) from rfl]
  erw [lact_homBimod T M (c : C.A) c.2, lact_homBimod T M' (c : C.A) c.2]
  have hm := homActH_mem M T c φ
  let φ' : (homMod T M').grading q :=
    ((homModuleFunctor A B T.rightModule T.leftAction).map h.rightHom).gradedMap q φ
  have hm' := homActH_mem M' T c φ'
  refine homModule_val_ext T M'.rightModule rfl
    (((homModuleFunctor A B T.rightModule T.leftAction).map h.rightHom).gradedMap (n + q)
      ⟨_, hm⟩) ⟨_, hm'⟩ fun j t ↦ ?_
  erw [homModuleFunctor_map_homogeneousEquiv_apply A B T.rightModule T.leftAction h.rightHom
    (n + q) ⟨_, hm⟩ t, homActH_val M T c φ hm (t : T.rightModule.M),
    homActH_val M' T c φ' hm' (t : T.rightModule.M)]
  rw [leftMulHomogeneous_val, leftMulHomogeneous_val]
  erw [homModuleFunctor_map_homogeneousEquiv_apply A B T.rightModule T.leftAction h.rightHom q φ t]
  exact Hom.map_leftActionTotal' h (c : C.A) _

lemma homPostR_lat (c : C.A) :
    (homPostR h).toFun ∘ₗ latN (homBimod T M) c = latN (homBimod T M') c ∘ₗ (homPostR h).toFun := by
  induction c using DirectSum.Decomposition.inductionOn C.grading with
  | zero => simp
  | add c c' hc hc' => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hc, hc']
  | @homogeneous n c =>
    refine LinearMap.ext fun φ ↦ ?_
    induction φ using DirectSum.Decomposition.inductionOn (homMod T M).grading with
    | zero =>
      exact (map_zero ((homPostR h).toFun ∘ₗ latN (homBimod T M) c)).trans
        (map_zero (latN (homBimod T M') c ∘ₗ (homPostR h).toFun)).symm
    | add φ φ' hφ hφ' =>
      have e1 := map_add ((homPostR h).toFun ∘ₗ latN (homBimod T M) c) φ φ'
      have e2 := map_add (latN (homBimod T M') c ∘ₗ (homPostR h).toFun) φ φ'
      exact e1.trans ((congrArg₂ (· + ·) hφ hφ').trans e2.symm)
    | @homogeneous q φ => exact homPostR_lat_graded h c φ

/-- **`Hom_B(T, h) : Hom_B(T, M) → Hom_B(T, M')`** as a map of `(C, A)`-bimodules. -/
def homPost : homBimod T M ⟶ homBimod T M' :=
  homOfLeftActionTotal C A (homPostR h) (fun c y ↦ LinearMap.congr_fun (homPostR_lat h c) y)

/-- `Hom_B(T, -)` preserves quasi-isomorphisms for `T` K-projective. -/
theorem quasiIso_homPost
    (hT : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj T.rightModule))
    (hh : QuasiIso ((forgetToCochainComplex B).map h.rightHom)) :
    QuasiIso ((forgetToCochainComplex A).map (homPost (T := T) h).rightHom) := by
  have hq : IsIso ((toDerivedCategory' B).map h.rightHom) :=
    (isIso_q_map_toHomotopyCategory_map_iff B _).2 hh
  have h2 : IsIso ((toDerivedCategory' B ⋙
      (derivedHomData A B T.rightModule T.leftAction).functor).map h.rightHom) := by
    change IsIso ((derivedHomData A B T.rightModule T.leftAction).functor.map
      ((toDerivedCategory' B).map h.rightHom))
    infer_instance
  have h3 := (NatIso.isIso_map_iff (homRHomIso T hT) h.rightHom).2 h2
  exact (isIso_q_map_toHomotopyCategory_map_iff A _).1 h3

end Post

end GorensteinSymmetry.Part4

end
