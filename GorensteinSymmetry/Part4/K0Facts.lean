module

public import GorensteinSymmetry.Part4.DegreeZeroTensor
public import GorensteinSymmetry.Part4.FieldKProj
public import GorensteinSymmetry.Part4.FieldResExt
public import GorensteinSymmetry.Part4.TensorKProj
public import GorensteinSymmetry.Part4.WindowSimples

/-! # Modules over the base field

Over `K0 = k` in degree zero every dg module is K-projective (`kProj_k0`), and finite-dimensional
ones are compact (`isCompactObject_k0`). Consequently `(V ⊠ M)|_B ≅ V ⊗_k M` is K-projective,
and compact for finite-dimensional `V`, when `M` is (`kProj_resExt`, `isCompactObject_resExt`). -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
open scoped TensorProduct

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k]

variable {M Z : DifferentialGradedModule.{u, u, u} (DifferentialGradedAlgebra.degreeZero k k)}

/-- The base field acts through `k`. -/
lemma k0_smul (N : DifferentialGradedModule.{u, u, u} (DifferentialGradedAlgebra.degreeZero k k))
    (a : k) (x : N.M) : N.rmodule.toSMul.smul (MulOpposite.op a) x = a • x := by
  letI := N.rmodule
  letI := N.isScalarTower
  have h : (MulOpposite.op a : MulOpposite k) = a • (MulOpposite.op (1 : k)) := by
    change MulOpposite.op a = MulOpposite.op (a • (1 : k))
    rw [smul_eq_mul, mul_one]
  change (MulOpposite.op a : MulOpposite k) • x = a • x
  rw [h, smul_assoc]
  change a • ((1 : MulOpposite k) • x) = _
  rw [one_smul]

/-- The null-homotopy of a map into an acyclic module over `k`. -/
def k0Homotopy (f : M ⟶ Z) (hZ : Z.toCochainComplex.Acyclic) : Homotopy f 0 :=
  letI := M.rmodule
  letI := Z.rmodule
  { toLinearMap :=
    { toFun := fun x ↦ Contraction.contr hZ (f.toFun x)
      map_add' := fun x y ↦ by simp only [map_add]
      map_smul' := fun a x ↦ by
        change Contraction.contr hZ (f.toFun (M.rmodule.toSMul.smul (MulOpposite.op a.unop) x)) =
          Z.rmodule.toSMul.smul (MulOpposite.op a.unop) (Contraction.contr hZ (f.toFun x))
        rw [k0_smul, k0_smul, map_smul, map_smul] }
    map_grading := fun n x hx ↦ Contraction.contr_mem hZ (f.map_grading n x hx)
    homotopy_eq := fun x ↦ by
      change f.toFun x - (0 : M ⟶ Z).toFun x = Z.d (Contraction.contr hZ (f.toFun x)) +
        Contraction.contr hZ (f.toFun (M.d x))
      rw [show (0 : M ⟶ Z).toFun x = 0 from rfl, sub_zero]
      change f.toFun x = Z.d (Contraction.contr hZ (f.toFun x)) +
        Contraction.contr hZ (f.toFun (M.d x))
      rw [show f.toFun (M.d x) = Z.d (f.toFun x) from LinearMap.congr_fun f.map_d x]
      exact (Contraction.d_contr_add_contr_d hZ _).symm }

variable (M) in
/-- **Every dg module over `k` is K-projective.** -/
theorem kProj_k0 : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj M) := by
  intro Zh g hZ
  obtain ⟨Z⟩ := Zh
  induction g using Quot.inductionOn with
  | _ f =>
    change (toHomotopyCategory _).map f = 0
    exact (CategoryTheory.Quotient.sound (homotopyRel _) ⟨k0Homotopy f hZ⟩).trans
      ((toHomotopyCategory _).map_zero _ _)

/-- The trivial directed structure of `k`. -/
def k0Directed : DirectedStructure (DifferentialGradedAlgebra.degreeZero k k) where
  ι := Unit
  rank _ := 0
  e _ := (1 : k)
  e_mem _ := by
    change (1 : k) ∈ DifferentialGradedAlgebra.degreeZeroGrading k k 0
    rw [DifferentialGradedAlgebra.degreeZeroGrading_zero]; trivial
  d_e _ := rfl
  e_mul_self _ := mul_one _
  e_mul_ne v w h := absurd (Subsingleton.elim v w) h
  sum_e := by simp
  e_ne_zero _ := one_ne_zero
  corner v w _ _ := Or.inl (Subsingleton.elim v w)
  diag _ x := ⟨x, by
    change (1 : k) * x * 1 = x • (1 : k)
    rw [smul_eq_mul, mul_one, one_mul, mul_one]⟩
  findim := inferInstanceAs (FiniteDimensional k k)

/-- **Finite-dimensional dg modules over `k` are compact.** -/
theorem isCompactObject_k0
    (M : DifferentialGradedModule.{u, u, u} (DifferentialGradedAlgebra.degreeZero k k))
    [FiniteDimensional k M.M] : IsCompactObject.{u} ((toDerivedCategory' _).obj M) :=
  k0Directed.isCompactObject_of_finiteDimensional M

/-! ### `(V ⊠ M)|_Y` -/

section ResExt

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower DifferentialGradedModule.absModDecomposition
  ExtTensor.rmod ExtTensor.isScalarTower

variable {X Y : DifferentialGradedAlgebra.{u, u} k} (V : DifferentialGradedModule.{u, u, u} X)
  (M : DifferentialGradedModule.{u, u, u} Y)

/-- `(V ⊠ M)|_Y ≅ V ⊗_k M`, by the identity. -/
def resYHom : restrictScalars (DifferentialGradedAlgebra.tensorIncludeRightHom X Y)
    (ExtTensor.extTensor V M) ⟶ absoluteTensorModule (toK0 V) M where
  toFun := LinearMap.id
  map_smul z b := inclRight_smul V M b z
  map_grading _ _ hz := hz
  map_d := rfl

/-- `(V ⊠ M)|_Y ≅ M ⊗_k V`, as a tensor over `k`. -/
def resYIso : restrictScalars (DifferentialGradedAlgebra.tensorIncludeRightHom X Y)
    (ExtTensor.extTensor V M) ≅ tensorObj (Nd M) (toK0 V) :=
  Hom.isoOfBijective (resYHom V M) Function.bijective_id ≪≫ (ndIso M (toK0 V)).symm

variable {V M}

/-- **`(V ⊠ M)|_Y` is K-projective** when `M` is. -/
theorem kProj_resExt (hM : (acyclic' Y).leftOrthogonal ((toHomotopyCategory Y).obj M)) :
    (acyclic' Y).leftOrthogonal ((toHomotopyCategory Y).obj
      (restrictScalars (DifferentialGradedAlgebra.tensorIncludeRightHom X Y)
        (ExtTensor.extTensor V M))) :=
  ObjectProperty.prop_of_iso _ ((toHomotopyCategory Y).mapIso (resYIso V M)).symm
    (kProj_tensor (Nd M) hM (kProj_k0 (toK0 V)))

/-- **`(V ⊠ M)|_Y` is compact** when `M` is compact and `V` is finite-dimensional. -/
theorem isCompactObject_resExt [FiniteDimensional k V.M]
    (hMc : IsCompactObject.{u} ((toDerivedCategory' Y).obj M)) :
    IsCompactObject.{u} ((toDerivedCategory' Y).obj
      (restrictScalars (DifferentialGradedAlgebra.tensorIncludeRightHom X Y)
        (ExtTensor.extTensor V M))) := by
  have : FiniteDimensional k (toK0 V).M := inferInstanceAs (FiniteDimensional k V.M)
  refine isCompactObject_of_iso ((toDerivedCategory' Y).mapIso (resYIso V M)) ?_
  exact isCompactObject_of_iso
    (derivedTensorIsoOfLeftOrthogonal (Nd M) (toK0 V) (kProj_k0 _) (Iso.refl _)).symm
    (Part5.Triangular.isCompactObject_derivedTensorFunctor _ _ (Nd M) hMc
      (isCompactObject_k0 (toK0 V)))

end ResExt

end GorensteinSymmetry.Part4
