module

public import GorensteinSymmetry.Part23.MatrixSubstitution
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorCounitDevissage

/-! # The counit of `(- ⊗ P^∨) ⊣ (- ⊗ P_T)` on K-projective sources

Let `S` be a matrix substitution whose derived counit is invertible. For `N` K-projective and a
quasi-isomorphism `f : N → X ⊗ P_T`, the adjoint `N ⊗ P^∨ → X` of `f` is a
quasi-isomorphism (`quasiIso_adjoint_of_kProj`). -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule

namespace GorensteinSymmetry.Part4

open Part23

universe u

variable {k : Type u} [Field k] {T : FreeGradedQuiverDGA k}

/-- **The adjoint of a quasi-isomorphism out of a K-projective module is a quasi-isomorphism**,
when the derived counit of `S` is invertible. -/
theorem quasiIso_adjoint_of_kProj (S : DGMatrixSubst T) (hε : IsIso S.derivedAdj.counit)
    {N X : DifferentialGradedModule.{u, u, u} T.toDGA}
    (hN : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj N))
    (f : N ⟶ (tensorCompFunctor S.P_T).obj X) (hf : QuasiIso ((forgetToCochainComplex _).map f)) :
    QuasiIso ((forgetToCochainComplex _).map
      ((tensorCompFunctor S.P_T_dual).map f ≫ S.tensorDualAdjP_T.counit.app X)) := by
  let W := quasiIsomorphisms' T.toDGA
  let L := W.Q
  let Q := toHomotopyCategory T.toDGA
  let F := tensorHomotopyFunctor S.P_T
  let G := tensorHomotopyFunctor S.P_T_dual
  let F' := derivedTensorFunctor S.P_T
  let G' := derivedTensorFunctor S.P_T_dual
  let eF : L ⋙ F' ≅ F ⋙ L :=
    derivedTensorIsoOfPreservesQuasiIso S.P_T S.tensorPreservesQuasiIso_P_T
  let α : L ⋙ G' ⟶ G ⋙ L := derivedTensorFunctorCounit S.P_T_dual
  let eG := tensorCompFunctor_quotient S.P_T_dual
  let eFq := tensorCompFunctor_quotient S.P_T
  have hfac : G'.map (eF.inv.app (Q.obj X)) ≫ S.derivedAdj.counit.app (L.obj (Q.obj X)) =
      α.app (F.obj (Q.obj X)) ≫ L.map (S.homotopyAdj.counit.app (Q.obj X)) := by
    have : F'.IsRightDerivedFunctor eF.inv W :=
      Functor.isRightDerivedFunctor_of_inverts W F' eF
    have : G'.IsLeftAdjoint :=
      (derivedTensorFunctor_adj_derivedHomFunctor S.P_T_dual).isLeftAdjoint
    exact S.homotopyAdj.derivedε_fac_app W α eF.inv (Q.obj X)
  let g : Q.obj N ⟶ F.obj (Q.obj X) := Q.map f ≫ eFq.hom.app X
  -- `Q t = eG_N ≫ G g ≫ counit`.
  have hQt : Q.map ((tensorCompFunctor S.P_T_dual).map f ≫ S.tensorDualAdjP_T.counit.app X) =
      eG.hom.app N ≫ G.map g ≫ S.homotopyAdj.counit.app (Q.obj X) := by
    rw [S.homotopyAdj_counit_app X, Functor.map_comp]
    have hn : Q.map ((tensorCompFunctor S.P_T_dual).map f) ≫
        eG.hom.app ((tensorCompFunctor S.P_T).obj X) = eG.hom.app N ≫ G.map (Q.map f) :=
      eG.hom.naturality f
    simp only [g, Functor.map_comp, Category.assoc]
    rw [← Functor.map_comp_assoc G (eFq.hom.app X), Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← reassoc_of% hn]
    erw [Iso.hom_inv_id_app_assoc]
    rfl
  have hg : IsIso (L.map g) := by
    simp only [g, Functor.map_comp]
    have : IsIso (L.map (Q.map f)) := (isIso_q_map_toHomotopyCategory_map_iff _ f).2 hf
    infer_instance
  have hα : IsIso (α.app (Q.obj N)) :=
    isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal S.P_T_dual _ hN
  have hnat := α.naturality g
  simp only [Functor.comp_map] at hnat
  have key : α.app (Q.obj N) ≫ L.map (G.map g ≫ S.homotopyAdj.counit.app (Q.obj X)) =
      G'.map (L.map g) ≫ G'.map (eF.inv.app (Q.obj X)) ≫
        S.derivedAdj.counit.app (L.obj (Q.obj X)) := by
    rw [hfac, Functor.map_comp, ← Category.assoc, ← hnat, Category.assoc]
  have h2 : IsIso (L.map (G.map g ≫ S.homotopyAdj.counit.app (Q.obj X))) := by
    have : IsIso (α.app (Q.obj N) ≫ L.map (G.map g ≫ S.homotopyAdj.counit.app (Q.obj X))) := by
      rw [key]; infer_instance
    exact IsIso.of_isIso_comp_left (α.app (Q.obj N)) _
  rw [← isIso_q_map_toHomotopyCategory_map_iff]
  change IsIso (L.map (Q.map _))
  rw [hQt, Functor.map_comp]
  infer_instance

end GorensteinSymmetry.Part4

end
