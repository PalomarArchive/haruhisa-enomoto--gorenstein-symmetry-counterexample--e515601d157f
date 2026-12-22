module

public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomBimodule

/-! # The Hom bimodule `Hom_B(T, M)`

For a dg `(A, B)`-bimodule `T` and a dg `(C, B)`-bimodule `M`, the internal Hom
`Hom^•_B(T, M)` is a right dg `A`-module (Stacks 0FQR). It is also a left dg `C`-module: a
homogeneous `c ∈ C` acts by postcomposition with left multiplication by `c` on `M`, which is the
image of a homogeneous endomorphism of `M` under the dg functor `Hom^•_B(T, -)`. This
generalizes Stacks `homDualBimodule`, which is the case `M = B`. -/

@[expose] public noncomputable section

open CategoryTheory CochainComplex.HomComplex DifferentialGradedModule

namespace DifferentialGraded.Bimodule

universe u

variable {R : Type u} [CommRing R] {A B C : DifferentialGradedAlgebra.{u, u} R}

/-- The chosen presentation of `Hom^•_B(T, M)` as a right dg `A`-module. -/
abbrev homPres (T : Bimodule A B) (M : Bimodule C B) :
    HomModuleData A B T.rightModule M.rightModule T.leftAction :=
  homModulePresentation A B T.rightModule T.leftAction M.rightModule

/-- `Hom^•_B(T, M)` as a right dg `A`-module. -/
abbrev homMod (T : Bimodule A B) (M : Bimodule C B) : DifferentialGradedModule.{u, u, u} A :=
  (homPres T M).module

/-- The dg functor `Hom^•_B(T, -)` on a homogeneous endomorphism of `M`. -/
def homMap (T : Bimodule A B) (M : Bimodule C B) {n : ℤ}
    (f : (dgCategory B).Hom M.rightModule M.rightModule n) :
    HomogeneousMap A (homMod T M) (homMod T M) n :=
  (homDGFunctorData A B T.rightModule T.leftAction).functor.map f

theorem homMap_add (T : Bimodule A B) (M : Bimodule C B) {n : ℤ}
    (f g : (dgCategory B).Hom M.rightModule M.rightModule n) :
    homMap T M (f + g) = homMap T M f + homMap T M g :=
  (homDGFunctorData A B T.rightModule T.leftAction).functor.map_add f g

theorem homMap_smul (T : Bimodule A B) (M : Bimodule C B) {n : ℤ} (r : R)
    (f : (dgCategory B).Hom M.rightModule M.rightModule n) :
    homMap T M (r • f) = r • homMap T M f :=
  (homDGFunctorData A B T.rightModule T.leftAction).functor.map_smul r f

theorem homMap_id (T : Bimodule A B) (M : Bimodule C B) :
    homMap T M ((dgCategory B).id M.rightModule) = (dgCategory A).id (homMod T M) :=
  (homDGFunctorData A B T.rightModule T.leftAction).functor.map_id M.rightModule

theorem homMap_comp (T : Bimodule A B) (M : Bimodule C B) {m n l : ℤ} (h : m + n = l)
    (g : (dgCategory B).Hom M.rightModule M.rightModule m)
    (f : (dgCategory B).Hom M.rightModule M.rightModule n) :
    homMap T M ((dgCategory B).comp h g f) =
      (dgCategory A).comp h (homMap T M g) (homMap T M f) :=
  (homDGFunctorData A B T.rightModule T.leftAction).functor.map_comp h g f

theorem homMap_d (T : Bimodule A B) (M : Bimodule C B) {n : ℤ}
    (f : (dgCategory B).Hom M.rightModule M.rightModule n) :
    homMap T M ((dgCategory B).d f) = (dgCategory A).d (homMap T M f) :=
  (homDGFunctorData A B T.rightModule T.leftAction).functor.map_d f

/-- The action of a homogeneous `c ∈ C` on `Hom^•_B(T, M)`. -/
def homActH (T : Bimodule A B) (M : Bimodule C B) {n : ℤ} (c : C.grading n) :
    HomogeneousMap A (homMod T M) (homMod T M) n :=
  homMap T M (leftMulHomogeneous M c)

/-- The action of `C` on `Hom^•_B(T, M)` as cochains. -/
def homAct (T : Bimodule A B) (M : Bimodule C B) (n : ℤ) :
    C.grading n →ₗ[R] Cochain (homMod T M).toCochainComplex (homMod T M).toCochainComplex n where
  toFun c := homogeneousMapCochain A (homMod T M) n (homActH T M c)
  map_add' c c' := by
    rw [homActH, homActH, homActH, leftMulHomogeneous_add, homMap_add,
      homogeneousMapCochain_add]
  map_smul' r c := by
    rw [RingHom.id_apply, homActH, homActH, leftMulHomogeneous_smul, homMap_smul,
      homogeneousMapCochain_smul]

theorem homAct_apply (T : Bimodule A B) (M : Bimodule C B) (n : ℤ) (c : C.grading n) :
    homAct T M n c = homogeneousMapCochain A (homMod T M) n (homActH T M c) := rfl

/-- The left dg `C`-action on `Hom^•_B(T, M)`. -/
def homLeftAction (T : Bimodule A B) (M : Bimodule C B) :
    C.LeftAction (homMod T M).toCochainComplex where
  action := homAct T M
  map_one := by
    rw [homAct_apply, homActH, leftMulHomogeneous_one, homMap_id, homogeneousMapCochain_id]
  map_mul n m c c' := by
    rw [homAct_apply, homAct_apply, homAct_apply, homActH, homActH, homActH,
      leftMulHomogeneous_mul, homMap_comp, homogeneousMapCochain_comp]
  map_d n c := by
    rw [homAct_apply, homAct_apply, homActH, homActH, leftMulHomogeneous_d, homMap_d,
      homogeneousMapCochain_differential]

/-- **`Hom^•_B(T, M)` as a dg `(C, A)`-bimodule.** -/
def homBimod (T : Bimodule A B) (M : Bimodule C B) : Bimodule C A where
  rightModule := homMod T M
  leftAction :=
    ⟨homLeftAction T M, fun n c =>
      ⟨homActH T M c, fun p x =>
        homogeneousMapCochain_v' A (homMod T M) n _ p (p + n) rfl x⟩⟩

end DifferentialGraded.Bimodule
