module

public import GorensteinSymmetry.Part4.FieldKProj
public import GorensteinSymmetry.Part4.OpBimodule
public import StacksFrontier.Algebra.DifferentialGraded.Module.Bijective

/-! # Restriction to the left factor preserves K-projectivity, over a field

The graded swap `X ⊗ Y ≅ Y ⊗ X` carries the left inclusion of `X` to the right inclusion, so
`X ⊗ Y` restricted to `X` is `Y ⊗ X` restricted to `X`, which is K-projective
(`kProj_tensorRes`). Hence restriction from `X ⊗ Y` to `X` preserves K-projectivity
(`kProj_restrictLeft`). -/

open CategoryTheory DifferentialGradedModule DifferentialGradedAlgebra
open scoped TensorProduct

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k]

/-- K-projectivity is invariant under isomorphism. -/
lemma kProj_of_iso {S : DifferentialGradedAlgebra.{u, u} k}
    {M N : DifferentialGradedModule.{u, u, u} S} (e : M ≅ N)
    (hN : (acyclic' S).leftOrthogonal ((toHomotopyCategory S).obj N)) :
    (acyclic' S).leftOrthogonal ((toHomotopyCategory S).obj M) := by
  intro Z g hZ
  have h := hN ((toHomotopyCategory S).map e.inv ≫ g) hZ
  calc g = (toHomotopyCategory S).map e.hom ≫ ((toHomotopyCategory S).map e.inv ≫ g) := by
        rw [← Category.assoc, ← Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id,
          Category.id_comp]
    _ = 0 := by rw [h, Limits.comp_zero]

namespace KProjLeft

variable (X Y : DifferentialGradedAlgebra.{u, u} k)

/-- The graded swap `X ⊗ Y → Y ⊗ X`. -/
abbrev sw : (tensorProduct X Y).Hom (tensorProduct Y X) := tensorSwap (Hom.idd X) (Hom.idd Y)

lemma sw_inclLeft (a : X.A) :
    (sw X Y).toAlgebraHom ((tensorInclLeft X Y).toAlgebraHom a) =
      (tensorInclRight Y X).toAlgebraHom a := by
  rw [tensorInclLeft_toAlgebraHom, GradedTensorProduct.includeLeft_apply, tensorSwap_tmul]
  change GradedTensorProduct.includeRight Y.grading X.grading a *
    GradedTensorProduct.includeLeft Y.grading X.grading 1 = _
  rw [map_one, mul_one]
  rfl

lemma sw_inclRight (c : Y.A) :
    (sw X Y).toAlgebraHom ((tensorInclRight X Y).toAlgebraHom c) =
      (tensorInclLeft Y X).toAlgebraHom c := by
  rw [tensorInclRight_toAlgebraHom, GradedTensorProduct.includeRight_apply, tensorSwap_tmul]
  change GradedTensorProduct.includeRight Y.grading X.grading 1 *
    GradedTensorProduct.includeLeft Y.grading X.grading c = _
  rw [map_one, one_mul]
  rfl

lemma sw_sw (t : (tensorProduct X Y).A) :
    (sw Y X).toAlgebraHom ((sw X Y).toAlgebraHom t) = t := by
  induction t using tensorProduct_induction with
  | zero => rw [map_zero, map_zero]
  | add t t' h h' => rw [map_add, map_add, h, h']
  | hom p q a c ha hc =>
    rw [tensorSwap_tmul]
    change (sw Y X).toAlgebraHom ((tensorInclRight Y X).toAlgebraHom a *
      (tensorInclLeft Y X).toAlgebraHom c) = _
    rw [map_mul, sw_inclRight, sw_inclLeft, tensorInclLeft_toAlgebraHom,
      tensorInclRight_toAlgebraHom, GradedTensorProduct.includeLeft_apply,
      GradedTensorProduct.includeRight_apply, GradedTensorProduct.tmul_one_mul_one_tmul]

/-- `X ⊗ Y` over `X` is `Y ⊗ X` over `X`. -/
def swHom : DifferentialGradedModule.Hom
    (restrictScalars (tensorInclLeft X Y) (regularModule (tensorProduct X Y)))
    (restrictScalars (tensorInclRight Y X) (regularModule (tensorProduct Y X))) where
  toFun := (sw X Y).toAlgebraHom.toLinearMap
  map_smul t x := by
    change (sw X Y).toAlgebraHom ((show (tensorProduct X Y).A from t) *
        (tensorInclLeft X Y).toAlgebraHom x) =
      (sw X Y).toAlgebraHom t * (tensorInclRight Y X).toAlgebraHom x
    rw [map_mul, sw_inclLeft]
  map_grading n t ht := (sw X Y).map_grading n t ht
  map_d := LinearMap.ext fun t ↦ (sw X Y).map_d t

lemma swHom_bijective : Function.Bijective (swHom X Y).toFun :=
  ⟨Function.LeftInverse.injective (g := (sw Y X).toAlgebraHom) (fun t ↦ sw_sw X Y t),
   Function.RightInverse.surjective (g := (sw Y X).toAlgebraHom) (fun t ↦ sw_sw Y X t)⟩

/-- **`X ⊗ Y` is K-projective as a right `X`-module**, over a field. -/
theorem kProj_tensorResLeft :
    (acyclic' X).leftOrthogonal ((toHomotopyCategory X).obj
      (restrictScalars (tensorInclLeft X Y) (regularModule (tensorProduct X Y)))) :=
  kProj_of_iso (Hom.isoOfBijective (swHom X Y) (swHom_bijective X Y))
    (kProj_tensorRes (X := Y) (Y := X))

end KProjLeft

/-- **Restriction from `X ⊗ Y` to `X` preserves K-projectivity**, over a field. -/
theorem kProj_restrictLeft {X Y : DifferentialGradedAlgebra.{u, u} k}
    {E : DifferentialGradedModule.{u, u, u} (tensorProduct X Y)}
    (hE : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj E)) :
    (acyclic' X).leftOrthogonal
      ((toHomotopyCategory X).obj (restrictScalars (tensorInclLeft X Y) E)) :=
  kProj_restrictOf (KProjLeft.kProj_tensorResLeft X Y) hE

end GorensteinSymmetry.Part4

end
