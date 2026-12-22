module

public import GorensteinSymmetry.Part4.EvPairing
public import GorensteinSymmetry.Part4.TensorKProj
public import GorensteinSymmetry.Part4.WindowResolution
public import GorensteinSymmetry.Part4.BaseState

/-! # The pairing `P_T ⊗ P^∨ → T` as a bimodule map

`ev S : P_T ⊗_T P^∨ → T`, `p ⊗ y ↦ Σ_{v,α} p_{vα} y_{vα}`, is a map of `(T, T)`-bimodules: it is
the counit of `(- ⊗ P^∨) ⊣ matrixSubst` at `T`. For a quasi-isomorphism `q : N → P_T` of
bimodules with `N` K-projective on the right, `(q ⊗ P^∨) ≫ ev` is a quasi-isomorphism
(`quasiIso_comp_ev`). -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded
  DifferentialGraded.Bimodule

namespace GorensteinSymmetry.Part4

open Part23

universe u

variable {k : Type u} [Field k] {T : FreeGradedQuiverDGA k} (S : DGMatrixSubst T)

/-- The identity `T → T|_{id}` of right modules. -/
def regToR : regularModule T.toDGA ⟶ (regularRight T.toDGA.idHom).rightModule where
  toFun := LinearMap.id
  map_smul _ _ := rfl
  map_grading _ _ h := h
  map_d := rfl

lemma latN_P_T (a : T.toDGA.A) (p : S.P_T.rightModule.M) (v : T.V) (α : CopyIdx T S.mult v) :
    ((show RepCarrier S.toMatrixRep from latN S.P_T a p) v α).1 =
      a * ((show RepCarrier S.toMatrixRep from p) v α).1 := by
  unfold latN DGMatrixSubst.P_T repBimodule
  erw [leftActionTotal_mk]
  rfl

/-- The pairing on right modules. -/
def evR : (compTensor S.P_T S.P_T_dual).rightModule ⟶ (regularRight T.toDGA.idHom).rightModule :=
  (tensorCompFunctor S.P_T_dual).map S.matrixSubstRegularIso.inv ≫
    S.tensorDualAdjMatrixSubst.counit.app (regularModule T.toDGA) ≫ regToR

lemma evR_pure (p : S.P_T.rightModule.M) (y : S.P_T_dual.rightModule.M) :
    (evR S).toFun ((tensorPure S.P_T_dual S.P_T.rightModule).toLinearMap p y) =
      ∑ v : T.V, ∑ α : CopyIdx T S.mult v,
        ((show RepCarrier S.toMatrixRep from p) v α).1 *
          ((show DGMatrixSubst.DualCarrier S from y) v α).1 := by
  change (S.tensorDualAdjMatrixSubst.counit.app (regularModule T.toDGA)).toFun
    (((tensorCompFunctor S.P_T_dual).map S.matrixSubstRegularIso.inv).toFun
      (((tensorDGFunctor S.P_T_dual).pure S.P_T.rightModule).toLinearMap p y)) = _
  rw [tensorCompFunctor_map_pure']
  exact (DGMatrixSubst.tensorDualAdjMatrixSubst_counit_pure S (regularModule T.toDGA)
    (S.matrixSubstRegularIso.inv.toFun p) y).trans rfl

lemma evR_lat (a : T.toDGA.A) (w : (compTensor S.P_T S.P_T_dual).rightModule.M) :
    (evR S).toFun (latN (compTensor S.P_T S.P_T_dual) a w) =
      latN (regularRight T.toDGA.idHom) a ((evR S).toFun w) := by
  induction a using DirectSum.Decomposition.inductionOn T.toDGA.grading with
  | zero =>
    rw [show latN (compTensor S.P_T S.P_T_dual) 0 = 0 from map_zero _,
      show latN (regularRight T.toDGA.idHom) 0 = 0 from map_zero _, LinearMap.zero_apply,
      LinearMap.zero_apply, map_zero]
  | add a a' ha ha' =>
    rw [show latN (compTensor S.P_T S.P_T_dual) (a + a') =
        latN (compTensor S.P_T S.P_T_dual) a + latN (compTensor S.P_T S.P_T_dual) a'
        from map_add _ _ _,
      show latN (regularRight T.toDGA.idHom) (a + a') =
        latN (regularRight T.toDGA.idHom) a + latN (regularRight T.toDGA.idHom) a'
        from map_add _ _ _, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, ha']
  | @homogeneous n a =>
    revert w
    refine LinearMap.congr_fun (f := (evR S).toFun ∘ₗ latN (compTensor S.P_T S.P_T_dual) a)
      (g := latN (regularRight T.toDGA.idHom) a ∘ₗ (evR S).toFun) ?_
    refine tensorObj_linearMap_ext S.P_T_dual S.P_T.rightModule _ _ fun p y ↦ ?_
    have e1 := compTensor_leftActionTotal_tensorPure S.P_T S.P_T_dual a p y
    refine (congrArg (evR S).toFun e1).trans ?_
    refine (evR_pure S _ y).trans ?_
    refine Eq.trans ?_ (congrArg (latN (regularRight T.toDGA.idHom) (a : T.toDGA.A))
      (evR_pure S p y)).symm
    refine Eq.trans ?_ (leftActionTotal_regularRight _ _).symm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [latN_P_T, mul_assoc]

/-- **The pairing `P_T ⊗_T P^∨ → T`**, a map of `(T, T)`-bimodules. -/
def ev : compTensor S.P_T S.P_T_dual ⟶ regularRight T.toDGA.idHom :=
  homOfLeftActionTotal T.toDGA T.toDGA (evR S) (fun a w ↦ evR_lat S a w)

lemma counit_P_T_app (X : DifferentialGradedModule.{u, u, u} T.toDGA) :
    S.tensorDualAdjP_T.counit.app X =
      (tensorCompFunctor S.P_T_dual).map ((S.tensorP_TIsoComp X).hom) ≫
        S.tensorDualAdjMatrixSubst.counit.app X := by
  have h := Adjunction.homEquiv_ofNatIsoRight_symm_apply S.tensorDualAdjMatrixSubst
    S.tensorP_TIso.symm (X := (tensorCompFunctor S.P_T).obj X) (Y := X) (𝟙 _)
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.id_comp] at h
  exact h

/-- **`(q ⊗ P^∨) ≫ ev` is a quasi-isomorphism** for a quasi-isomorphism `q : N → P_T` with `N`
K-projective on the right, when the derived counit of `S` is invertible. -/
theorem quasiIso_comp_ev (hε : IsIso S.derivedAdj.counit) {N : Bimodule T.toDGA T.toDGA}
    (hN : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj N.rightModule))
    (q : N ⟶ S.P_T) (hq : QuasiIso ((forgetToCochainComplex _).map q.rightHom)) :
    QuasiIso ((forgetToCochainComplex _).map (compTensorLeft q S.P_T_dual ≫ ev S).rightHom) := by
  let f : N.rightModule ⟶ (tensorCompFunctor S.P_T).obj (regularModule T.toDGA) :=
    q.rightHom ≫ S.matrixSubstRegularIso.inv ≫ (S.tensorP_TIsoComp _).inv
  have hf : QuasiIso ((forgetToCochainComplex _).map f) := by
    simp only [f, Functor.map_comp]
    infer_instance
  have h1 := quasiIso_adjoint_of_kProj S hε hN f hf
  have heq : (compTensorLeft q S.P_T_dual ≫ ev S).rightHom =
      ((tensorCompFunctor S.P_T_dual).map f ≫ S.tensorDualAdjP_T.counit.app _) ≫ regToR := by
    rw [counit_P_T_app]
    simp only [f, Functor.map_comp, Category.assoc]
    rw [← Functor.map_comp_assoc (tensorCompFunctor S.P_T_dual) (S.tensorP_TIsoComp _).inv,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  have h2 : QuasiIso ((forgetToCochainComplex _).map (regToR (T := T))) :=
    quasiIso_of_bijective (M := regularRight T.toDGA.idHom) (N := regularRight T.toDGA.idHom)
      (𝟙 _) Function.bijective_id
  have h3 : QuasiIso ((forgetToCochainComplex T.toDGA).map
      (((tensorCompFunctor S.P_T_dual).map f ≫ S.tensorDualAdjP_T.counit.app _) ≫ regToR)) := by
    rw [Functor.map_comp (forgetToCochainComplex T.toDGA)]
    infer_instance
  rw [heq]
  exact h3

end GorensteinSymmetry.Part4

end
