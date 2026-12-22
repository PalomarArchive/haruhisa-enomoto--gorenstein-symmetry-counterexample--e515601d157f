module

public import GorensteinSymmetry.Ordinary.DualRegularDimension
public import GorensteinSymmetry.Ordinary.PerfectProjDim
public import GorensteinSymmetry.Ordinary.DualRegularHom
public import GorensteinSymmetry.Ordinary.DualProjPerfect
public import GorensteinSymmetry.Part5.SerrePairing
public import StacksFrontier.Algebra.DifferentialGraded.Module.EndomorphismDGAToAlgebra
public import StacksFrontier.Algebra.DifferentialGraded.Module.EndomorphismDGAQuasiIso
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedEquivalenceQuasiIso
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorFullyFaithful
public import StacksFrontier.Algebra.DifferentialGraded.Module.DegreeZeroDerivedStructure
public import StacksFrontier.Algebra.DifferentialGraded.Module.DegreeZeroTriangulated
public import StacksFrontier.CategoryTheory.Triangulated.Elementary
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # From a tilting object with Serre witness to a GSC counterexample

Given a differential graded `k`-algebra `C` with `CompactHomFinite k C` and a compact tilting
object `T : derivedCategory' C` (i.e. `Hom(T, T[i]) = 0` for `i ≠ 0`) whose thick subcategory
`𝒰 = thickObj k T` is closed under left Serre partners and admits a compact witness `Z` with
`Z ∈ ⊥𝒰` and `Z ∉ 𝒰^⊥`, this file constructs:

1. A universe-small finite-dimensional `k`-algebra `A : Type u` with `A ≃ₐ[k] End T`, and its
   opposite `R := Aᵐᵒᵖ`.
2. A fully faithful, additive, `k`-linear, shift-commuting, triangulated functor
   `Φ : DerivedCategory (ModuleCat.{u} R) ⥤ derivedCategory' C` sending `regularObj R` to `T`
   and restricting to an equivalence `thickRegular R ≃ thickObj k T`.
3. The infinite-side obstruction `∀ n, ¬ HasProjectiveDimensionLE (ModuleCat.of R (DualRegLeft k R)) n`.
4. The finite-side witness `P ∈ thickRegular R` representing `DualRegRight k R` in degree `0`
   (which feeds directly into `DualProjPerfect` to yield `HasCounterexample k`). -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open GorensteinSymmetry.Ordinary

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] HasDerivedCategory.standard

namespace GorensteinSymmetry.Part5

universe u

section SmallEnd

variable (k : Type u) [Field k] {C : DifferentialGradedAlgebra.{u, u} k}
  (T : derivedCategory' C) [FiniteDimensional k (End T)]

/-- A `Type u` copy of the finite-dimensional `k`-algebra `End T`, obtained by transporting
operations along a finite `k`-basis of `End T`. -/
structure SmallEnd where
  val : Fin (Module.finrank k (End T)) → k

namespace SmallEnd

variable {k T}

/-- The `k`-linear equivalence between `SmallEnd k T` and `End T`. -/
def toEndEquiv : (Fin (Module.finrank k (End T)) → k) ≃ₗ[k] End T :=
  (Module.finBasis k (End T)).equivFun.symm

def toEnd (x : SmallEnd k T) : End T := toEndEquiv x.val
def ofEnd (f : End T) : SmallEnd k T := ⟨toEndEquiv.symm f⟩

@[simp] lemma toEnd_ofEnd (f : End T) : toEnd (ofEnd f) = f :=
  toEndEquiv.apply_symm_apply f

@[simp] lemma ofEnd_toEnd (x : SmallEnd k T) : ofEnd (toEnd x) = x := by
  cases x
  simp [ofEnd, toEnd]

lemma toEnd_injective : Function.Injective (toEnd (k := k) (T := T)) := fun x y h ↦ by
  have := congrArg ofEnd h
  simpa using this

@[ext] lemma ext {x y : SmallEnd k T} (h : toEnd x = toEnd y) : x = y :=
  toEnd_injective h

instance : Zero (SmallEnd k T) := ⟨ofEnd 0⟩
instance : One (SmallEnd k T) := ⟨ofEnd 1⟩
instance : Add (SmallEnd k T) := ⟨fun x y ↦ ofEnd (toEnd x + toEnd y)⟩
instance : Neg (SmallEnd k T) := ⟨fun x ↦ ofEnd (-toEnd x)⟩
instance : Sub (SmallEnd k T) := ⟨fun x y ↦ ofEnd (toEnd x - toEnd y)⟩
instance : Mul (SmallEnd k T) := ⟨fun x y ↦ ofEnd (toEnd x * toEnd y)⟩
instance : SMul k (SmallEnd k T) := ⟨fun c x ↦ ofEnd (c • toEnd x)⟩
instance : SMul ℕ (SmallEnd k T) := ⟨fun n x ↦ ofEnd (n • toEnd x)⟩
instance : SMul ℤ (SmallEnd k T) := ⟨fun n x ↦ ofEnd (n • toEnd x)⟩
instance : NatCast (SmallEnd k T) := ⟨fun n ↦ ofEnd (n : End T)⟩
instance : IntCast (SmallEnd k T) := ⟨fun n ↦ ofEnd (n : End T)⟩
instance : Pow (SmallEnd k T) ℕ := ⟨fun x n ↦ ofEnd (toEnd x ^ n)⟩

@[simp] lemma toEnd_zero : toEnd (0 : SmallEnd k T) = 0 := toEnd_ofEnd 0
@[simp] lemma toEnd_one : toEnd (1 : SmallEnd k T) = 1 := toEnd_ofEnd 1
@[simp] lemma toEnd_add (x y : SmallEnd k T) : toEnd (x + y) = toEnd x + toEnd y := toEnd_ofEnd _
@[simp] lemma toEnd_neg (x : SmallEnd k T) : toEnd (-x) = -toEnd x := toEnd_ofEnd _
@[simp] lemma toEnd_sub (x y : SmallEnd k T) : toEnd (x - y) = toEnd x - toEnd y := toEnd_ofEnd _
@[simp] lemma toEnd_mul (x y : SmallEnd k T) : toEnd (x * y) = toEnd x * toEnd y := toEnd_ofEnd _
@[simp] lemma toEnd_smul (c : k) (x : SmallEnd k T) : toEnd (c • x) = c • toEnd x := toEnd_ofEnd _
@[simp] lemma toEnd_nsmul (n : ℕ) (x : SmallEnd k T) : toEnd (n • x) = n • toEnd x := toEnd_ofEnd _
@[simp] lemma toEnd_zsmul (n : ℤ) (x : SmallEnd k T) : toEnd (n • x) = n • toEnd x := toEnd_ofEnd _
@[simp] lemma toEnd_natCast (n : ℕ) : toEnd (n : SmallEnd k T) = (n : End T) := toEnd_ofEnd _
@[simp] lemma toEnd_intCast (n : ℤ) : toEnd (n : SmallEnd k T) = (n : End T) := toEnd_ofEnd _
@[simp] lemma toEnd_pow (x : SmallEnd k T) (n : ℕ) : toEnd (x ^ n) = toEnd x ^ n := toEnd_ofEnd _

instance : Ring (SmallEnd k T) where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  add_comm _ _ := by ext; simp [add_comm]
  neg_add_cancel _ := by ext; simp
  sub_eq_add_neg _ _ := by ext; simp [sub_eq_add_neg]
  nsmul := (· • ·)
  nsmul_zero _ := by ext; simp
  nsmul_succ _ _ := by ext; simp [add_smul]
  zsmul := (· • ·)
  zsmul_zero' _ := by ext; simp
  zsmul_succ' _ _ := by ext; simp [add_smul]
  zsmul_neg' _ _ := by ext; simp [add_smul, neg_add_rev, add_comm]
  left_distrib _ _ _ := by ext; simp [mul_add]
  right_distrib _ _ _ := by ext; simp [add_mul]
  zero_mul _ := by ext; simp
  mul_zero _ := by ext; simp
  mul_assoc _ _ _ := by ext; simp [mul_assoc]
  one_mul _ := by ext; simp
  mul_one _ := by ext; simp
  natCast_zero := by ext; simp
  natCast_succ _ := by ext; simp
  intCast_ofNat _ := by ext; simp
  intCast_negSucc _ := by ext; simp
  npow n x := x ^ n
  npow_zero _ := by ext; simp
  npow_succ _ _ := by ext; simp [pow_succ]

instance : Algebra k (SmallEnd k T) where
  algebraMap :=
    { toFun := fun c ↦ ofEnd (algebraMap k (End T) c)
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp }
  commutes' c x := by
    apply toEnd_injective
    simp only [toEnd_mul, toEnd_ofEnd, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    exact Algebra.commutes (R := k) (A := End T) c (toEnd x)
  smul_def' c x := by
    apply toEnd_injective
    simp only [toEnd_smul, toEnd_mul, toEnd_ofEnd, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    exact Algebra.smul_def (R := k) (A := End T) c (toEnd x)

/-- The `k`-algebra isomorphism `SmallEnd k T ≃ₐ[k] End T`. -/
def algEquiv : SmallEnd k T ≃ₐ[k] End T where
  toFun := toEnd
  invFun := ofEnd
  left_inv := ofEnd_toEnd
  right_inv := toEnd_ofEnd
  map_mul' := toEnd_mul
  map_add' := toEnd_add
  map_smul' := toEnd_smul

instance : FiniteDimensional k (SmallEnd k T) :=
  LinearEquiv.finiteDimensional (algEquiv (k := k) (T := T)).toLinearEquiv.symm

end SmallEnd

end SmallEnd

section FullyFaithfulTilting

variable {k : Type u} [Field k]

attribute [local instance] degreeZeroComponentModule

/-- The complex of homogeneous components of the regular module of `degreeZero k A`, read over
`Aᵐᵒᵖ`, is isomorphic to the regular left `Aᵐᵒᵖ`-module placed in degree `0`. -/
def degreeZeroComplexRegularIso (A : Type u) [Ring A] [Algebra k A] :
    degreeZeroComplex (R := k) (S := A) (A := Aᵐᵒᵖ) (regularModule (degreeZero k A)) ≅
      (HomologicalComplex.single (ModuleCat.{u} Aᵐᵒᵖ) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) := by
  letI : Module Aᵐᵒᵖ ((regularModule (degreeZero k A)).grading 0) :=
    degreeZeroComponentModule (R := k) (S := A) (A := Aᵐᵒᵖ) (regularModule (degreeZero k A)) 0
  let e0 : (degreeZeroComplex (R := k) (S := A) (A := Aᵐᵒᵖ)
      (regularModule (degreeZero k A))).X 0 ≅ ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ :=
    LinearEquiv.toModuleIso
      { toFun := fun x ↦ MulOpposite.op (x : A)
        invFun := fun y ↦ ⟨y.unop, by simp [regularModule, degreeZero, degreeZeroGrading]⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun r x ↦ by
          change MulOpposite.op ((x : A) * (oppositeEquiv k A Aᵐᵒᵖ r).unop) =
            r * MulOpposite.op (x : A)
          have hr : (oppositeEquiv k A Aᵐᵒᵖ r).unop = r.unop := rfl
          rw [hr, MulOpposite.op_mul, MulOpposite.op_unop] }
  refine HomologicalComplex.Hom.isoOfComponents (fun n ↦ ?_) (fun i j hij ↦ ?_)
  · by_cases hn : n = 0
    · subst hn
      exact e0 ≪≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ)).symm
    · have hzero₁ : IsZero ((degreeZeroComplex (R := k) (S := A) (A := Aᵐᵒᵖ)
          (regularModule (degreeZero k A))).X n) := by
        have : Subsingleton ((degreeZeroComplex (R := k) (S := A) (A := Aᵐᵒᵖ)
            (regularModule (degreeZero k A))).X n) := by
          refine ⟨fun x y ↦ ?_⟩
          change (regularModule (degreeZero k A)).grading n at x y
          apply Subtype.ext
          have hx : (x : A) ∈ degreeZeroGrading k A n := x.property
          have hy : (y : A) ∈ degreeZeroGrading k A n := y.property
          rw [degreeZeroGrading_eq_bot k A hn] at hx hy
          exact hx.trans hy.symm
        exact ModuleCat.isZero_of_subsingleton _
      have hzero₂ : IsZero (((HomologicalComplex.single (ModuleCat.{u} Aᵐᵒᵖ)
          (ComplexShape.up ℤ) 0).obj (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ)).X n) :=
        HomologicalComplex.isZero_single_obj_X _ _ _ _ hn
      exact hzero₁.isoZero ≪≫ hzero₂.isoZero.symm
  · have hd₁ : (degreeZeroComplex (R := k) (S := A) (A := Aᵐᵒᵖ)
        (regularModule (degreeZero k A))).d i j = 0 := by
      have hji : i + 1 = j := hij
      subst hji
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (regularModule (degreeZero k A)).grading i at x
      apply Subtype.ext
      simp only [degreeZeroComplex, CochainComplex.of_d]
      rfl
    simp [hd₁]

/-- Under `degreeZeroDerivedEquivalence`, the regular module of `degreeZero k A` corresponds to
`regularObj Aᵐᵒᵖ`. -/
def degreeZeroDerivedEquivalenceRegularIso (A : Type u) [Ring A] [Algebra k A] :
    (degreeZeroDerivedEquivalence (R := k) (S := A) (A := Aᵐᵒᵖ)).functor.obj
        ((toHomotopyCategory (degreeZero k A) ⋙ (quasiIsomorphisms' (degreeZero k A)).Q).obj
          (regularModule (degreeZero k A))) ≅
      regularObj Aᵐᵒᵖ :=
  (degreeZeroDerivedComponentIso (R := k) (S := A) (A := Aᵐᵒᵖ)).app _ ≪≫
    DerivedCategory.Q.mapIso (degreeZeroComplexRegularIso (k := k) A)

private instance instAdditiveDerivedExtensionFunctor
    {X Y : DifferentialGradedAlgebra.{u, u} k} (φ : X.Hom Y)
    (hφ : ∀ n : ℤ, Function.Bijective (φ.cohomologyMap n)) :
    (derivedExtensionEquivalence φ hφ).functor.Additive :=
  inferInstanceAs (derivedTensorFunctor (regular φ)).Additive

private instance instLinearDerivedExtensionFunctor
    {X Y : DifferentialGradedAlgebra.{u, u} k} (φ : X.Hom Y)
    (hφ : ∀ n : ℤ, Function.Bijective (φ.cohomologyMap n)) :
    (derivedExtensionEquivalence φ hφ).functor.Linear k :=
  derivedTensorFunctor_linear (regular φ)

private instance instCommShiftDerivedExtensionFunctor
    {X Y : DifferentialGradedAlgebra.{u, u} k} (φ : X.Hom Y)
    (hφ : ∀ n : ℤ, Function.Bijective (φ.cohomologyMap n)) :
    (derivedExtensionEquivalence φ hφ).functor.CommShift ℤ :=
  inferInstanceAs ((derivedTensorFunctor (regular φ)).CommShift ℤ)

private instance instIsTriangulatedDerivedExtensionFunctor
    {X Y : DifferentialGradedAlgebra.{u, u} k} (φ : X.Hom Y)
    (hφ : ∀ n : ℤ, Function.Bijective (φ.cohomologyMap n)) :
    (derivedExtensionEquivalence φ hφ).functor.IsTriangulated :=
  inferInstanceAs (derivedTensorFunctor (regular φ)).IsTriangulated

private instance instCommShiftDerivedExtensionInverse
    {X Y : DifferentialGradedAlgebra.{u, u} k} (φ : X.Hom Y)
    (hφ : ∀ n : ℤ, Function.Bijective (φ.cohomologyMap n)) :
    (derivedExtensionEquivalence φ hφ).inverse.CommShift ℤ :=
  (derivedExtensionEquivalence φ hφ).commShiftInverse ℤ

private instance instCommShiftDerivedExtension
    {X Y : DifferentialGradedAlgebra.{u, u} k} (φ : X.Hom Y)
    (hφ : ∀ n : ℤ, Function.Bijective (φ.cohomologyMap n)) :
    (derivedExtensionEquivalence φ hφ).CommShift ℤ :=
  (derivedExtensionEquivalence φ hφ).commShift_of_functor ℤ

private instance instIsTriangulatedDerivedExtensionInverse
    {X Y : DifferentialGradedAlgebra.{u, u} k} (φ : X.Hom Y)
    (hφ : ∀ n : ℤ, Function.Bijective (φ.cohomologyMap n)) :
    (derivedExtensionEquivalence φ hφ).inverse.IsTriangulated :=
  (Equivalence.IsTriangulated.mk' (derivedExtensionEquivalence φ hφ)
    inferInstance).rightAdjoint_isTriangulated

/-- Adapting [Stacks, Tag 09S8] without weak generation: using [Stacks, Tag 09R9] instead of
Tag 09S7 yields a fully faithful, additive, `k`-linear, shift-commuting, triangulated functor
`D(Aᵐᵒᵖ) ⥤ D(C)` sending `regularObj Aᵐᵒᵖ` to `T`. -/
theorem exists_fullyFaithful_of_tilting_object
    {C : DifferentialGradedAlgebra.{u, u} k}
    (A : Type u) [Ring A] [Algebra k A]
    (T : derivedCategory' C) (hcompact : IsCompactObject.{u} T)
    (hvan : ∀ i : ℤ, i ≠ 0 → ∀ f : T ⟶ T⟦i⟧, f = 0)
    (hend : Nonempty (A ≃ₐ[k] End T)) :
    ∃ (Φ : DerivedCategory (ModuleCat.{u} Aᵐᵒᵖ) ⥤ derivedCategory' C)
      (_ : Φ.Additive) (_ : Φ.Linear k) (hs : Φ.CommShift ℤ),
      letI := hs
      Φ.IsTriangulated ∧ Nonempty Φ.FullyFaithful ∧
        Nonempty (Φ.obj (regularObj Aᵐᵒᵖ) ≅ T) := by
  let DA := degreeZero k A
  have hDA : ∀ i : ℤ, i ≠ 0 → DA.grading i = ⊥ := fun i hi ↦ degreeZeroGrading_eq_bot k A hi
  obtain ⟨Q, hQ, ⟨eQ⟩⟩ := exists_propertyPFiltration_model C T
  have hvanish : ∀ n : ℤ, n ≠ 0 →
      ∀ f : (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj Q ⟶
        (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj (Q.shift n), f = 0 := fun n hn f ↦
    (Iso.homCongr eQ (shiftCompare Q n ≪≫
      (CategoryTheory.shiftFunctor (derivedCategory' C) n).mapIso eQ)).injective
      ((hvan n hn _).trans (hvan n hn _).symm)
  obtain ⟨ea⟩ := hend
  obtain ⟨θ, hθ⟩ := exists_hom_nonpositiveEndomorphismDGA_to_concentrated DA C hDA Q hQ hvanish
    (ea.trans (Iso.endAlgEquiv (R := k) eQ.symm))
  obtain ⟨ψ, hψ⟩ := exists_hom_nonpositiveEndomorphismDGA_bijective_cohomologyMap C Q hQ
    (fun n hn ↦ hvanish n hn.ne')
  have hcompQ : IsCompactObject.{u} ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj
      (endomorphism C Q).rightModule) := isCompactObject_of_iso eQ hcompact
  let hffTensor : (derivedTensorFunctor (endomorphism C Q)).FullyFaithful :=
    derivedTensorFunctor_fullyFaithful (endomorphism C Q)
      (bijective_cohomologyEndomorphismComparison_endomorphism C Q hQ)
  obtain ⟨hsEA, htriEA⟩ :=
    degreeZeroDerivedEquivalence_functor_exact (R := k) (S := A) (A := Aᵐᵒᵖ)
  let EA := degreeZeroDerivedEquivalence (R := k) (S := A) (A := Aᵐᵒᵖ)
  let : EA.functor.CommShift ℤ := hsEA
  have htriEA' : EA.functor.IsTriangulated := htriEA
  let : EA.inverse.CommShift ℤ := EA.commShiftInverse ℤ
  have : EA.CommShift ℤ := EA.commShift_of_functor ℤ
  have : EA.IsTriangulated := Equivalence.IsTriangulated.mk' EA htriEA'
  have : EA.inverse.IsTriangulated :=
    (Equivalence.IsTriangulated.mk' EA htriEA').rightAdjoint_isTriangulated
  let Ψ : derivedCategory' DA ⥤ derivedCategory' C :=
    (derivedExtensionEquivalence θ hθ).inverse ⋙
      (derivedExtensionEquivalence ψ hψ).functor ⋙ derivedTensorFunctor (endomorphism C Q)
  let Φ : DerivedCategory (ModuleCat.{u} Aᵐᵒᵖ) ⥤ derivedCategory' C := EA.inverse ⋙ Ψ
  have : (derivedTensorFunctor (endomorphism C Q)).Linear k :=
    derivedTensorFunctor_linear (endomorphism C Q)
  have : Φ.Additive := inferInstance
  have : Φ.Linear k := inferInstance
  let hsΦ : Φ.CommShift ℤ := inferInstance
  have htriΦ : Φ.IsTriangulated := inferInstance
  have hffΦ : Φ.FullyFaithful :=
    EA.fullyFaithfulInverse.comp ((derivedExtensionEquivalence θ hθ).fullyFaithfulInverse.comp
      ((derivedExtensionEquivalence ψ hψ).fullyFaithfulFunctor.comp hffTensor))
  have key : ∀ {X Y : DifferentialGradedAlgebra.{u, u} k} (N : DifferentialGraded.Bimodule X Y),
      (derivedTensorFunctor N).obj ((toHomotopyCategory X ⋙ (quasiIsomorphisms' X).Q).obj
        (regularModule X)) ≅
      (toHomotopyCategory Y ⋙ (quasiIsomorphisms' Y).Q).obj N.rightModule :=
    fun N ↦ derivedTensorIsoOfLeftOrthogonal N (regularModule _)
      (leftOrthogonal_acyclic_toHomotopyCategory_regularModule _) (tensorRegularIso N).val
  let rth := key (regular θ)
  let rps := key (regular ψ)
  let rQ := key (endomorphism C Q)
  let rthinv : (derivedExtensionEquivalence θ hθ).inverse.obj
      ((toHomotopyCategory DA ⋙ (quasiIsomorphisms' DA).Q).obj (regularModule DA)) ≅
      (toHomotopyCategory _ ⋙ (quasiIsomorphisms' _).Q).obj (regularModule _) :=
    (derivedExtensionEquivalence θ hθ).inverse.mapIso rth.symm ≪≫
      ((derivedExtensionEquivalence θ hθ).unitIso.app _).symm
  let eΨ : Ψ.obj ((toHomotopyCategory DA ⋙ (quasiIsomorphisms' DA).Q).obj
      (regularModule DA)) ≅ T :=
    ((derivedExtensionEquivalence ψ hψ).functor ⋙
        derivedTensorFunctor (endomorphism C Q)).mapIso rthinv ≪≫
      (derivedTensorFunctor (endomorphism C Q)).mapIso rps ≪≫ rQ ≪≫ eQ
  let eEAinv : EA.inverse.obj (regularObj Aᵐᵒᵖ) ≅
      (toHomotopyCategory DA ⋙ (quasiIsomorphisms' DA).Q).obj (regularModule DA) :=
    EA.inverse.mapIso (degreeZeroDerivedEquivalenceRegularIso (k := k) A).symm ≪≫
      (EA.unitIso.app _).symm
  let eΦ : Φ.obj (regularObj Aᵐᵒᵖ) ≅ T := Ψ.mapIso eEAinv ≪≫ eΨ
  exact ⟨Φ, inferInstance, inferInstance, hsΦ, htriΦ, ⟨hffΦ⟩, ⟨eΦ⟩⟩

/-- `DerivedCategory (ModuleCat.{u} R)` is idempotent complete (transferred from
`derivedCategory' (degreeZero k Rᵐᵒᵖ)` which has arbitrary coproducts). -/
lemma isIdempotentComplete_derivedCategory_moduleCat (R : Type u) [Ring R] [Algebra k R] :
    IsIdempotentComplete (DerivedCategory (ModuleCat.{u} R)) := by
  let : IsOppositeAlgebra k Rᵐᵒᵖ R := ⟨AlgEquiv.refl⟩
  let E := degreeZeroDerivedEquivalence (R := k) (S := Rᵐᵒᵖ) (A := R)
  have : HasColimitsOfShape (Discrete (ULift.{u} ℕ)) (derivedCategory' (degreeZero k Rᵐᵒᵖ)) :=
    inferInstance
  have : HasCoproductsOfShape ℕ (derivedCategory' (degreeZero k Rᵐᵒᵖ)) :=
    hasColimitsOfShape_of_equivalence
      (Discrete.equivalence (Equiv.ulift : ULift.{u} ℕ ≃ ℕ))
  have hIC : IsIdempotentComplete (derivedCategory' (degreeZero k Rᵐᵒᵖ)) :=
    (Pretriangulated.isIdempotentComplete_of_hasCountableProducts_or_coproducts _).2
  refine ⟨fun X p hp ↦ ?_⟩
  have hp' : E.inverse.map p ≫ E.inverse.map p = E.inverse.map p := by
    rw [← E.inverse.map_comp, hp]
  obtain ⟨Y, iY, rY, hir, hri⟩ := hIC.idempotents_split (E.inverse.obj X) (E.inverse.map p) hp'
  refine ⟨E.functor.obj Y, E.functor.map iY ≫ E.counitIso.hom.app X,
    E.counitIso.inv.app X ≫ E.functor.map rY, ?_, ?_⟩
  · simp [Category.assoc, ← E.functor.map_comp, hir]
  · rw [Category.assoc, ← Category.assoc (E.functor.map rY), ← E.functor.map_comp, hri]
    simp [Category.assoc]

/-- A fully faithful triangulated functor `Φ : D(R) ⥤ D(C)` with `Φ(R) ≅ T` sends `thickRegular R`
into `thickObj k T`. -/
lemma mem_thickObj_of_mem_thickRegular {R : Type u} [Ring R]
    {C : DifferentialGradedAlgebra.{u, u} k}
    (Φ : DerivedCategory (ModuleCat.{u} R) ⥤ derivedCategory' C)
    [Φ.Additive] [Φ.CommShift ℤ] [Φ.IsTriangulated]
    {T : derivedCategory' C} (eT : Φ.obj (regularObj R) ≅ T)
    {X : DerivedCategory (ModuleCat.{u} R)} (hX : thickRegular R X) :
    thickObj k T (Φ.obj X) := by
  let P : ObjectProperty (DerivedCategory (ModuleCat.{u} R)) :=
    fun Y ↦ thickObj k T (Φ.obj Y)
  have : P.IsClosedUnderIsomorphisms :=
    ⟨fun e hY ↦ (thickObj k T).prop_of_iso (Φ.mapIso e) hY⟩
  have : P.IsStableUnderRetracts :=
    ⟨fun r hY ↦ ObjectProperty.IsStableUnderRetracts.of_retract (P := thickObj k T) (r.map Φ) hY⟩
  have : P.IsStableUnderShift ℤ :=
    ⟨fun a ↦ ⟨fun Y hY ↦
      (thickObj k T).prop_of_iso ((Φ.commShiftIso a).symm.app Y)
        (ObjectProperty.le_shift (thickObj k T) a (Φ.obj Y) hY)⟩⟩
  have : P.IsTriangulatedClosed₂ :=
    ⟨fun Tr hTr h₁ h₃ ↦ ObjectProperty.le_isoClosure _ _
      ((thickObj k T).ext_of_isTriangulatedClosed₂ _ (Φ.map_distinguished Tr hTr) h₁ h₃)⟩
  have : P.Nonempty := ⟨regularObj R, (thickObj k T).prop_of_iso eT.symm
    (ObjectProperty.le_triangEnvelope _ _ ⟨()⟩)⟩
  have : P.IsTriangulated := {}
  have hle : thickRegular R ≤ P :=
    (ObjectProperty.triangEnvelope_le_iff _).mpr <| by
      rintro Y ⟨⟨⟩⟩
      exact (thickObj k T).prop_of_iso eT.symm (ObjectProperty.le_triangEnvelope _ _ ⟨()⟩)
  exact hle X hX

/-- Conversely, every object in `thickObj k T` is isomorphic to `Φ.obj X` for some
`X ∈ thickRegular R`. -/
lemma exists_mem_thickRegular_iso_of_mem_thickObj {R : Type u} [Ring R] [Algebra k R]
    {C : DifferentialGradedAlgebra.{u, u} k}
    (Φ : DerivedCategory (ModuleCat.{u} R) ⥤ derivedCategory' C)
    [Φ.Additive] [Φ.CommShift ℤ] [Φ.IsTriangulated] (hff : Φ.FullyFaithful)
    {T : derivedCategory' C} (eT : Φ.obj (regularObj R) ≅ T)
    {Y : derivedCategory' C} (hY : thickObj k T Y) :
    ∃ X : DerivedCategory (ModuleCat.{u} R), thickRegular R X ∧ Nonempty (Φ.obj X ≅ Y) := by
  have : Φ.Full := hff.full
  have : Φ.Faithful := hff.faithful
  have : IsIdempotentComplete (DerivedCategory (ModuleCat.{u} R)) :=
    isIdempotentComplete_derivedCategory_moduleCat (k := k) R
  let Q : ObjectProperty (derivedCategory' C) :=
    fun Z ↦ ∃ X : DerivedCategory (ModuleCat.{u} R), thickRegular R X ∧ Nonempty (Φ.obj X ≅ Z)
  have : Q.IsClosedUnderIsomorphisms :=
    ⟨fun e ⟨X, hX, ⟨eX⟩⟩ ↦ ⟨X, hX, ⟨eX ≪≫ e⟩⟩⟩
  have : Q.IsStableUnderRetracts := by
    refine ⟨fun {Z₁ Z₂} r ⟨X, hX, ⟨eX⟩⟩ ↦ ?_⟩
    let pC : Φ.obj X ⟶ Φ.obj X := eX.hom ≫ r.r ≫ r.i ≫ eX.inv
    have hpC : pC ≫ pC = pC := by
      dsimp only [pC]
      simp [Category.assoc, reassoc_of% r.retract]
    let pR : X ⟶ X := hff.preimage pC
    have hpR : pR ≫ pR = pR := hff.map_injective (by simp [pR, hpC])
    obtain ⟨W, iW, rW, hir, hri⟩ := IsIdempotentComplete.idempotents_split X pR hpR
    have hretW : Retract W X := ⟨iW, rW, hir⟩
    have hW : thickRegular R W := ObjectProperty.IsStableUnderRetracts.of_retract hretW hX
    let isoWZ : Φ.obj W ≅ Z₁ :=
      { hom := Φ.map iW ≫ eX.hom ≫ r.r
        inv := r.i ≫ eX.inv ≫ Φ.map rW
        hom_inv_id := by
          have : Φ.map iW ≫ (eX.hom ≫ r.r ≫ r.i ≫ eX.inv) ≫ Φ.map rW = 𝟙 (Φ.obj W) := by
            have hp : eX.hom ≫ r.r ≫ r.i ≫ eX.inv = Φ.map pR := (hff.map_preimage pC).symm
            rw [hp, ← Φ.map_comp, ← Φ.map_comp, ← hri]
            rw [Category.assoc, reassoc_of% hir, hir, Φ.map_id]
          simpa [Category.assoc] using this
        inv_hom_id := by
          have : r.i ≫ eX.inv ≫ (Φ.map rW ≫ Φ.map iW) ≫ eX.hom ≫ r.r = 𝟙 Z₁ := by
            rw [← Φ.map_comp, hri, hff.map_preimage]
            dsimp only [pC]
            simp [Category.assoc]
          simpa [Category.assoc] using this }
    exact ⟨W, hW, ⟨isoWZ⟩⟩
  have : Q.IsStableUnderShift ℤ := by
    refine ⟨fun a ↦ ⟨fun Z ⟨X, hX, ⟨eX⟩⟩ ↦ ?_⟩⟩
    exact ⟨X⟦a⟧, ObjectProperty.le_shift (thickRegular R) a X hX,
      ⟨(Φ.commShiftIso a).app X ≪≫ (CategoryTheory.shiftFunctor _ a).mapIso eX⟩⟩
  have hClosed₃ : ∀ (Tr : Triangle (derivedCategory' C)), Tr ∈ distTriang (derivedCategory' C) →
      Q Tr.obj₁ → Q Tr.obj₂ → Q Tr.obj₃ := by
    rintro Tr hTr ⟨X₁, hX₁, ⟨e₁⟩⟩ ⟨X₂, hX₂, ⟨e₂⟩⟩
    let fR : X₁ ⟶ X₂ := hff.preimage (e₁.hom ≫ Tr.mor₁ ≫ e₂.inv)
    obtain ⟨X₃, gR, hR, hdistR⟩ := Pretriangulated.distinguished_cocone_triangle fR
    have hX₃ : thickRegular R X₃ :=
      (thickRegular R).ext_of_isTriangulatedClosed₃ _ hdistR hX₁ hX₂
    have hdistC := Φ.map_distinguished _ hdistR
    have hcomm : (Φ.mapTriangle.obj (Triangle.mk fR gR hR)).mor₁ ≫ e₂.hom = e₁.hom ≫ Tr.mor₁ := by
      change Φ.map fR ≫ e₂.hom = e₁.hom ≫ Tr.mor₁
      simp [fR, hff.map_preimage]
    obtain ⟨e₃, he₃⟩ := Pretriangulated.complete_distinguished_triangle_morphism
      (Φ.mapTriangle.obj (Triangle.mk fR gR hR)) Tr hdistC hTr e₁.hom e₂.hom hcomm
    let tHom : Φ.mapTriangle.obj (Triangle.mk fR gR hR) ⟶ Tr :=
      Triangle.homMk _ _ e₁.hom e₂.hom e₃ hcomm he₃.1 he₃.2
    have : IsIso tHom.hom₁ := inferInstanceAs (IsIso e₁.hom)
    have : IsIso tHom.hom₂ := inferInstanceAs (IsIso e₂.hom)
    have : IsIso e₃ := Pretriangulated.isIso₃_of_isIso₁₂ tHom hdistC hTr inferInstance inferInstance
    exact ⟨X₃, hX₃, ⟨asIso e₃⟩⟩
  have : Q.IsTriangulatedClosed₂ := by
    refine ⟨fun Tr hTr h₁ h₃ ↦ ObjectProperty.le_isoClosure _ _ ?_⟩
    have hrot := rot_of_distTriang Tr hTr
    have hrot2 := rot_of_distTriang _ hrot
    have h1' : Q (Tr.obj₁⟦(1 : ℤ)⟧) := ObjectProperty.le_shift Q 1 Tr.obj₁ h₁
    have h2' : Q (Tr.obj₂⟦(1 : ℤ)⟧) := hClosed₃ _ hrot2 h₃ h1'
    have h2'' : Q ((Tr.obj₂⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧) := ObjectProperty.le_shift Q (-1) _ h2'
    exact Q.prop_of_iso ((shiftFunctorCompIsoId (derivedCategory' C) 1 (-1) (by omega)).app Tr.obj₂)
      h2''
  have : Q.Nonempty := ⟨T, regularObj R, ObjectProperty.le_triangEnvelope _ _ ⟨()⟩, ⟨eT⟩⟩
  have : Q.IsTriangulated := {}
  have hle : thickObj k T ≤ Q :=
    (ObjectProperty.triangEnvelope_le_iff _).mpr <| by
      rintro Z ⟨⟨⟩⟩
      exact ⟨regularObj R, ObjectProperty.le_triangEnvelope _ _ ⟨()⟩, ⟨eT⟩⟩
  exact hle Y hY

end FullyFaithfulTilting

section CounterexampleSides

variable {k : Type u} [Field k]

/-- **Infinite side:** if `T` is a compact tilting object with `Φ : D(R) ⥤ D(C)` sending
`regularObj R ↦ T`, `𝒰 = thickObj k T` is left-Serre closed, and `Z` is a compact witness with
`Z ∈ ⊥𝒰` and `Z ∉ 𝒰^⊥`, then `DualRegLeft k R` has infinite projective dimension. -/
theorem not_hasProjectiveDimensionLE_dualRegLeft_of_serre_witness
    {C : DifferentialGradedAlgebra.{u, u} k}
    (hfin : CompactHomFinite k C)
    {R : Type u} [Ring R] [Algebra k R] [FiniteDimensional k R]
    (Φ : DerivedCategory (ModuleCat.{u} R) ⥤ derivedCategory' C)
    [Φ.Additive] [Φ.Linear k] [Φ.CommShift ℤ] [Φ.IsTriangulated] (hff : Φ.FullyFaithful)
    {T : derivedCategory' C} (hT : IsCompactObject.{u} T) (eT : Φ.obj (regularObj R) ≅ T)
    (hΛ : ∀ W : derivedCategory' C, thickObj k T W →
      ∃ ΛW : derivedCategory' C, thickObj k T ΛW ∧ Nonempty (LeftSerrePairing k W ΛW))
    (Z : derivedCategory' C) (hZcomp : IsCompactObject.{u} Z)
    (hZleft : ∀ W : derivedCategory' C, thickObj k T W → Subsingleton (Z ⟶ W))
    (hZnotRight : ¬ ∀ i : ℤ, Subsingleton (T⟦i⟧ ⟶ Z)) :
    ∀ n : ℕ, ¬ HasProjectiveDimensionLE (ModuleCat.of R (DualRegLeft k R)) n := by
  intro n hpd
  let X_D : DerivedCategory (ModuleCat.{u} R) :=
    (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R (DualRegLeft k R))
  have hXD : thickRegular R X_D :=
    mem_thickRegular_of_hasProjectiveDimensionLE (k := k) n (DualRegLeft k R)
  let S_T : derivedCategory' C := Φ.obj X_D
  have hST : thickObj k T S_T := mem_thickObj_of_mem_thickRegular Φ eT hXD
  obtain ⟨ΛS, hΛS, ⟨pS⟩⟩ := hΛ S_T hST
  -- Canonical natural `k`-linear equivalence `(ΛS ⟶ Φ X) ≃ₗ[k] (T ⟶ Φ X)` for `X ∈ thickRegular R`.
  let equivAt (X : DerivedCategory (ModuleCat.{u} R)) (hX : thickRegular R X) :
      (ΛS ⟶ Φ.obj X) ≃ₗ[k] (T ⟶ Φ.obj X) :=
    have hΦX : IsCompactObject.{u} (Φ.obj X) :=
      isCompactObject_of_mem_thickObj k hT (mem_thickObj_of_mem_thickRegular Φ eT hX)
    have : FiniteDimensional k (T ⟶ Φ.obj X) := hfin T (Φ.obj X) hT hΦX
    let eWS : (Φ.obj X ⟶ S_T) ≃ₗ[k] (X ⟶ X_D) :=
      { toFun := fun g ↦ hff.preimage g
        invFun := fun g ↦ Φ.map g
        left_inv := fun g ↦ hff.map_preimage g
        right_inv := fun g ↦ hff.preimage_map g
        map_add' := fun _ _ ↦ hff.map_injective (by simp)
        map_smul' := fun _ _ ↦ hff.map_injective (by simp) }
    let eTX : (regularObj R ⟶ X) ≃ₗ[k] (T ⟶ Φ.obj X) :=
      { toFun := fun h ↦ eT.inv ≫ Φ.map h
        invFun := fun h ↦ hff.preimage (eT.hom ≫ h)
        left_inv := fun h ↦ hff.map_injective (by simp)
        right_inv := fun h ↦ by simp
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
    let eDual : (Φ.obj X ⟶ S_T) ≃ₗ[k] Module.Dual k (T ⟶ Φ.obj X) :=
      eWS.trans ((derivedHomDualRegLeftEquiv (k := k) (S := R) X).trans eTX.symm.dualMap)
    (pS.equiv (Φ.obj X) hΦX).trans
      (eDual.symm.dualMap.trans (Module.evalEquiv k (T ⟶ Φ.obj X)).symm)
  -- Evaluation formula for `equivAt`:
  have hequivAt_eval : ∀ (X : DerivedCategory (ModuleCat.{u} R)) (hX : thickRegular R X)
      (f : ΛS ⟶ Φ.obj X) (g : X ⟶ X_D),
      let hΦX := isCompactObject_of_mem_thickObj k hT (mem_thickObj_of_mem_thickRegular Φ eT hX)
      derivedHomDualRegLeftEquiv (k := k) (S := R) X g (hff.preimage (eT.hom ≫ equivAt X hX f)) =
        pS.equiv (Φ.obj X) hΦX f (Φ.map g) := by
    intro X hX f g
    have hΦX : IsCompactObject.{u} (Φ.obj X) :=
      isCompactObject_of_mem_thickObj k hT (mem_thickObj_of_mem_thickRegular Φ eT hX)
    have : FiniteDimensional k (T ⟶ Φ.obj X) := hfin T (Φ.obj X) hT hΦX
    let eWS : (Φ.obj X ⟶ S_T) ≃ₗ[k] (X ⟶ X_D) :=
      { toFun := fun g ↦ hff.preimage g
        invFun := fun g ↦ Φ.map g
        left_inv := fun g ↦ hff.map_preimage g
        right_inv := fun g ↦ hff.preimage_map g
        map_add' := fun _ _ ↦ hff.map_injective (by simp)
        map_smul' := fun _ _ ↦ hff.map_injective (by simp) }
    let eTX : (regularObj R ⟶ X) ≃ₗ[k] (T ⟶ Φ.obj X) :=
      { toFun := fun h ↦ eT.inv ≫ Φ.map h
        invFun := fun h ↦ hff.preimage (eT.hom ≫ h)
        left_inv := fun h ↦ hff.map_injective (by simp)
        right_inv := fun h ↦ by simp
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
    let eDual : (Φ.obj X ⟶ S_T) ≃ₗ[k] Module.Dual k (T ⟶ Φ.obj X) :=
      eWS.trans ((derivedHomDualRegLeftEquiv (k := k) (S := R) X).trans eTX.symm.dualMap)
    have h1 := congrArg (fun ξ : Module.Dual k (Module.Dual k (T ⟶ Φ.obj X)) ↦ ξ (eDual (Φ.map g)))
      ((Module.evalEquiv k (T ⟶ Φ.obj X)).apply_symm_apply
        (eDual.symm.dualMap (pS.equiv (Φ.obj X) hΦX f)))
    have hLHS : (Module.evalEquiv k (T ⟶ Φ.obj X)) (equivAt X hX f) (eDual (Φ.map g)) =
        derivedHomDualRegLeftEquiv (k := k) (S := R) X g
          (hff.preimage (eT.hom ≫ equivAt X hX f)) := by
      change derivedHomDualRegLeftEquiv (k := k) (S := R) X (hff.preimage (Φ.map g))
        (hff.preimage (eT.hom ≫ equivAt X hX f)) = _
      rw [hff.preimage_map]
    have hRHS : (eDual.symm.dualMap (pS.equiv (Φ.obj X) hΦX f)) (eDual (Φ.map g)) =
        pS.equiv (Φ.obj X) hΦX f (Φ.map g) := by
      change pS.equiv (Φ.obj X) hΦX f (eDual.symm (eDual (Φ.map g))) = _
      rw [LinearEquiv.symm_apply_apply]
    exact hLHS.symm.trans (h1.trans hRHS)
  -- Naturality of `equivAt`:
  have hequivAt_nat : ∀ {X₁ X₂ : DerivedCategory (ModuleCat.{u} R)}
      (h₁ : thickRegular R X₁) (h₂ : thickRegular R X₂)
      (u : X₁ ⟶ X₂) (f : ΛS ⟶ Φ.obj X₁),
      equivAt X₂ h₂ (f ≫ Φ.map u) = equivAt X₁ h₁ f ≫ Φ.map u := by
    intro X₁ X₂ h₁ h₂ u f
    have hΦ₁ : IsCompactObject.{u} (Φ.obj X₁) :=
      isCompactObject_of_mem_thickObj k hT (mem_thickObj_of_mem_thickRegular Φ eT h₁)
    have hΦ₂ : IsCompactObject.{u} (Φ.obj X₂) :=
      isCompactObject_of_mem_thickObj k hT (mem_thickObj_of_mem_thickRegular Φ eT h₂)
    have : FiniteDimensional k (T ⟶ Φ.obj X₂) := hfin T (Φ.obj X₂) hT hΦ₂
    have hpre : hff.preimage (eT.hom ≫ equivAt X₂ h₂ (f ≫ Φ.map u)) =
        hff.preimage (eT.hom ≫ (equivAt X₁ h₁ f ≫ Φ.map u)) := by
      have : FiniteDimensional k (regularObj R ⟶ X₂) := by
        let eTX : (regularObj R ⟶ X₂) ≃ₗ[k] (T ⟶ Φ.obj X₂) :=
          { toFun := fun h ↦ eT.inv ≫ Φ.map h
            invFun := fun h ↦ hff.preimage (eT.hom ≫ h)
            left_inv := fun h ↦ hff.map_injective (by simp)
            right_inv := fun h ↦ by simp
            map_add' := fun _ _ ↦ by simp
            map_smul' := fun _ _ ↦ by simp }
        exact LinearEquiv.finiteDimensional eTX.symm
      apply (Module.evalEquiv k (regularObj R ⟶ X₂)).injective
      ext φ
      obtain ⟨g, rfl⟩ := (derivedHomDualRegLeftEquiv (k := k) (S := R) X₂).surjective φ
      change derivedHomDualRegLeftEquiv (k := k) (S := R) X₂ g
          (hff.preimage (eT.hom ≫ equivAt X₂ h₂ (f ≫ Φ.map u))) =
        derivedHomDualRegLeftEquiv (k := k) (S := R) X₂ g
          (hff.preimage (eT.hom ≫ (equivAt X₁ h₁ f ≫ Φ.map u)))
      rw [hequivAt_eval X₂ h₂ (f ≫ Φ.map u) g]
      rw [pS.naturality hΦ₁ hΦ₂ (Φ.map u) f (Φ.map g)]
      rw [← Φ.map_comp, ← hequivAt_eval X₁ h₁ f (u ≫ g)]
      rw [derivedHomDualRegLeftEquiv_naturality (k := k) (S := R) u g]
      congr 1
      apply hff.map_injective
      simp [Category.assoc]
    have hmap := congrArg Φ.map hpre
    rw [hff.map_preimage, hff.map_preimage] at hmap
    exact (cancel_epi eT.hom).mp hmap
  -- Construct `ΛS ≅ T` via Yoneda at `X_Λ` (with `Φ X_Λ ≅ ΛS`) and `regularObj R`:
  obtain ⟨X_Λ, hXΛ, ⟨eXΛ⟩⟩ := exists_mem_thickRegular_iso_of_mem_thickObj (k := k) Φ hff eT hΛS
  have hReg : thickRegular R (regularObj R) := ObjectProperty.le_triangEnvelope _ _ ⟨()⟩
  let φ : ΛS ⟶ T := (equivAt (regularObj R) hReg).symm eT.inv ≫ eT.hom
  let ψ : T ⟶ ΛS := equivAt X_Λ hXΛ eXΛ.inv ≫ eXΛ.hom
  have eΛS : ΛS ≅ T :=
    { hom := φ
      inv := ψ
      hom_inv_id := by
        let f₀ : ΛS ⟶ Φ.obj (regularObj R) := (equivAt (regularObj R) hReg).symm eT.inv
        let uR : regularObj R ⟶ X_Λ := hff.preimage (eT.hom ≫ ψ ≫ eXΛ.inv)
        have hnat := hequivAt_nat hReg hXΛ uR f₀
        have hf₀ : equivAt (regularObj R) hReg f₀ = eT.inv :=
          LinearEquiv.apply_symm_apply _ _
        rw [hf₀, hff.map_preimage] at hnat
        have hEq : equivAt X_Λ hXΛ (f₀ ≫ eT.hom ≫ ψ ≫ eXΛ.inv) = equivAt X_Λ hXΛ eXΛ.inv := by
          simpa [ψ, Category.assoc] using hnat
        have hinj := (equivAt X_Λ hXΛ).injective hEq
        have hcomp : φ ≫ ψ ≫ eXΛ.inv = eXΛ.inv := by simpa [φ, Category.assoc] using hinj
        have := congrArg (· ≫ eXΛ.hom) hcomp
        simpa [Category.assoc] using this
      inv_hom_id := by
        let uR : X_Λ ⟶ regularObj R := hff.preimage (eXΛ.hom ≫ φ ≫ eT.inv)
        have hnat := hequivAt_nat hXΛ hReg uR eXΛ.inv
        rw [hff.map_preimage] at hnat
        have hLHS : eXΛ.inv ≫ eXΛ.hom ≫ φ ≫ eT.inv = (equivAt (regularObj R) hReg).symm eT.inv := by
          simp [φ, Category.assoc]
        rw [hLHS, LinearEquiv.apply_symm_apply] at hnat
        have := congrArg (· ≫ eT.hom) hnat
        simpa [ψ, Category.assoc] using this.symm }
  -- Contradict `hZnotRight` using `ΛS ≅ T` and `hZleft`:
  apply hZnotRight
  intro i
  refine subsingleton_of_forall_eq 0 fun f ↦ ?_
  by_contra hf
  let f' : T ⟶ Z⟦-i⟧ := (shiftEquiv (derivedCategory' C) i).toAdjunction.homEquiv T Z f
  have hf' : f' ≠ 0 := by
    intro h0
    apply hf
    have h0' := congrArg ((shiftEquiv (derivedCategory' C) i).toAdjunction.homEquiv T Z).symm h0
    have hsym0 : ((shiftEquiv (derivedCategory' C) i).toAdjunction.homEquiv T Z).symm 0 = 0 := by
      change (0 : T ⟶ Z⟦-i⟧)⟦i⟧' ≫ (shiftEquiv (derivedCategory' C) i).counit.app Z = 0
      simp
    rw [Equiv.symm_apply_apply, hsym0] at h0'
    exact h0'
  have hcomp_ne : eΛS.hom ≫ f' ≠ 0 := fun h0 ↦ hf' ((cancel_epi eΛS.hom).mp (by simpa using h0))
  have hZicomp : IsCompactObject.{u} (Z⟦-i⟧) := isCompactObject_shift (n := -i) hZcomp
  have hdual_ne : pS.equiv (Z⟦-i⟧) hZicomp (eΛS.hom ≫ f') ≠ 0 := fun h0 ↦
    hcomp_ne ((pS.equiv (Z⟦-i⟧) hZicomp).injective (by simpa using h0))
  have hsub : Subsingleton (Z⟦-i⟧ ⟶ S_T) := by
    have hSTi : thickObj k T (S_T⟦i⟧) := ObjectProperty.le_shift (thickObj k T) i S_T hST
    have : Subsingleton (Z ⟶ (shiftEquiv (derivedCategory' C) i).symm.inverse.obj S_T) :=
      hZleft (S_T⟦i⟧) hSTi
    exact ((shiftEquiv (derivedCategory' C) i).symm.toAdjunction.homEquiv Z S_T).subsingleton
  apply hdual_ne
  ext g
  have hg0 : g = 0 := Subsingleton.elim g 0
  rw [hg0, map_zero]
  rfl

/-- Right multiplication by `r : R` as a left `R`-module endomorphism of `R`. -/
def rightMulEndLeft (R : Type u) [Ring R] (r : R) : ModuleCat.of R R ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom
    { toFun := fun x ↦ x * r
      map_add' := fun x y ↦ add_mul x y r
      map_smul' := fun a x ↦ by simp [mul_assoc] }

/-- **Finite-side preparation:** given a compact tilting object `T` with `Φ : D(R) ⥤ D(C)` sending
`regularObj R ↦ T` and `ΛT ∈ thickObj k T` pairing with `T`, produces `P ∈ thickRegular R`
satisfying all hypotheses of `DualProjPerfect`. -/
theorem exists_perfect_dualRegRight_of_tilting_serre
    {C : DifferentialGradedAlgebra.{u, u} k}
    {R : Type u} [Ring R] [Algebra k R] [FiniteDimensional k R]
    (Φ : DerivedCategory (ModuleCat.{u} R) ⥤ derivedCategory' C)
    [Φ.Additive] [Φ.Linear k] [Φ.CommShift ℤ] [Φ.IsTriangulated] (hff : Φ.FullyFaithful)
    {T : derivedCategory' C} (hT : IsCompactObject.{u} T) (eT : Φ.obj (regularObj R) ≅ T)
    (hvan : ∀ i : ℤ, i ≠ 0 → ∀ f : T ⟶ T⟦i⟧, f = 0)
    (ΛT : derivedCategory' C) (hΛT : thickObj k T ΛT) (pT : LeftSerrePairing k T ΛT) :
    ∃ (P : DerivedCategory (ModuleCat.{u} R)),
      thickRegular R P ∧
      (∀ i : ℤ, i ≠ 0 → Subsingleton (P ⟶ (regularObj R)⟦i⟧)) ∧
      ∃ (e : (P ⟶ regularObj R) ≃ₗ[k] DualRegRight k R),
        ∀ (r : R) (f : P ⟶ regularObj R),
          e (f ≫ (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map (rightMulEndLeft R r)) =
            MulOpposite.op r • e f := by
  obtain ⟨P, hP, ⟨eP⟩⟩ := exists_mem_thickRegular_iso_of_mem_thickObj (k := k) Φ hff eT hΛT
  refine ⟨P, hP, ?_, ?_⟩
  · intro i hi
    have hTi : IsCompactObject.{u} (T⟦i⟧) := isCompactObject_shift (n := i) hT
    have hsub1 : Subsingleton (T⟦i⟧ ⟶ T) := by
      refine subsingleton_of_forall_eq 0 fun g ↦ ?_
      let g' : T ⟶ T⟦-i⟧ := (shiftEquiv (derivedCategory' C) i).toAdjunction.homEquiv T T g
      have hg' : g' = 0 := hvan (-i) (neg_ne_zero.mpr hi) g'
      have h1 := congrArg ((shiftEquiv (derivedCategory' C) i).toAdjunction.homEquiv T T).symm hg'
      have hleft : ((shiftEquiv (derivedCategory' C) i).toAdjunction.homEquiv T T).symm g' = g :=
        Equiv.symm_apply_apply _ g
      have hsym0 : ((shiftEquiv (derivedCategory' C) i).toAdjunction.homEquiv T T).symm 0 = 0 := by
        change (0 : T ⟶ T⟦-i⟧)⟦i⟧' ≫ (shiftEquiv (derivedCategory' C) i).counit.app T = 0
        simp
      exact hleft.symm.trans (h1.trans hsym0)
    have hsub2 : Subsingleton (Module.Dual k (T⟦i⟧ ⟶ T)) :=
      ⟨fun φ₁ φ₂ ↦ LinearMap.ext fun g ↦ by rw [Subsingleton.elim g 0, map_zero, map_zero]⟩
    have hsub3 : Subsingleton (ΛT ⟶ T⟦i⟧) := (pT.equiv (T⟦i⟧) hTi).toEquiv.subsingleton
    let eShift : Φ.obj ((regularObj R)⟦i⟧) ≅ T⟦i⟧ :=
      (Φ.commShiftIso i).app (regularObj R) ≪≫
        (CategoryTheory.shiftFunctor (derivedCategory' C) i).mapIso eT
    let eHom : (P ⟶ (regularObj R)⟦i⟧) ≃ (ΛT ⟶ T⟦i⟧) :=
      { toFun := fun f ↦ eP.inv ≫ Φ.map f ≫ eShift.hom
        invFun := fun f ↦ hff.preimage (eP.hom ≫ f ≫ eShift.inv)
        left_inv := fun f ↦ hff.map_injective (by simp)
        right_inv := fun f ↦ by simp }
    exact eHom.subsingleton
  · let ePR : (P ⟶ regularObj R) ≃ₗ[k] (ΛT ⟶ T) :=
      { toFun := fun f ↦ eP.inv ≫ Φ.map f ≫ eT.hom
        invFun := fun f ↦ hff.preimage (eP.hom ≫ f ≫ eT.inv)
        left_inv := fun f ↦ hff.map_injective (by simp)
        right_inv := fun f ↦ by simp
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
    let eRR_T : (regularObj R ⟶ regularObj R) ≃ₗ[k] (T ⟶ T) :=
      { toFun := fun g ↦ eT.inv ≫ Φ.map g ≫ eT.hom
        invFun := fun g ↦ hff.preimage (eT.hom ≫ g ≫ eT.inv)
        left_inv := fun g ↦ hff.map_injective (by simp)
        right_inv := fun g ↦ by simp
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
    let hffSingle : (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).FullyFaithful :=
      Functor.FullyFaithful.ofFullyFaithful _
    let eR_D : R ≃ₗ[k] (regularObj R ⟶ regularObj R) :=
      { toFun := fun x ↦ (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map (rightMulEndLeft R x)
        invFun := fun g ↦ (hffSingle.preimage g).hom 1
        left_inv := fun x ↦ by
          dsimp only
          rw [hffSingle.preimage_map]
          simp [rightMulEndLeft]
        right_inv := fun g ↦ by
          dsimp only
          have hmod : rightMulEndLeft R ((hffSingle.preimage g).hom 1) = hffSingle.preimage g := by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro x
            change x * (hffSingle.preimage g).hom 1 = (hffSingle.preimage g).hom x
            have := (hffSingle.preimage g).hom.map_smul x (1 : R)
            simpa [smul_eq_mul] using this.symm
          rw [hmod, hffSingle.map_preimage]
        map_add' := fun x y ↦ by
          have hadd : rightMulEndLeft R (x + y) = rightMulEndLeft R x + rightMulEndLeft R y := by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro z
            exact mul_add z x y
          rw [hadd, (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map_add]
        map_smul' := fun c x ↦ by
          change (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map
              (rightMulEndLeft R (c • x)) =
            c • (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map (rightMulEndLeft R x)
          have hlin := (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map_smul c
            (rightMulEndLeft R x)
          rw [← hlin]
          congr 1
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro z
          change z * (c • x) = algebraMap k R c * (z * x)
          rw [Algebra.smul_def, ← mul_assoc, ← Algebra.commutes, mul_assoc] }
    let eR_T : R ≃ₗ[k] (T ⟶ T) := eR_D.trans eRR_T
    let eDual : (P ⟶ regularObj R) ≃ₗ[k] DualRegRight k R :=
      ((ePR.trans (pT.equiv T hT)).trans eR_T.dualMap).trans DualMod.toDualEquiv.symm
    refine ⟨eDual, fun r f ↦ ?_⟩
    apply DualMod.ext
    ext x
    change pT.equiv T hT
        (eP.inv ≫ Φ.map (f ≫ (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map
          (rightMulEndLeft R r)) ≫ eT.hom)
        (eT.inv ≫ Φ.map ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map
          (rightMulEndLeft R x)) ≫ eT.hom) =
      pT.equiv T hT
        (eP.inv ≫ Φ.map f ≫ eT.hom)
        (eT.inv ≫ Φ.map ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map
          (rightMulEndLeft R (r * x))) ≫ eT.hom)
    let u : T ⟶ T := eT.inv ≫ Φ.map ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map
      (rightMulEndLeft R r)) ≫ eT.hom
    have hLHS : eP.inv ≫ Φ.map (f ≫ (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map
        (rightMulEndLeft R r)) ≫ eT.hom = (eP.inv ≫ Φ.map f ≫ eT.hom) ≫ u := by
      simp [u, Φ.map_comp, Category.assoc]
    have hmul : rightMulEndLeft R r ≫ rightMulEndLeft R x = rightMulEndLeft R (r * x) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      change (z * r) * x = z * (r * x)
      exact mul_assoc z r x
    have hRHS : u ≫ (eT.inv ≫ Φ.map ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map
        (rightMulEndLeft R x)) ≫ eT.hom) =
      eT.inv ≫ Φ.map ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map
        (rightMulEndLeft R (r * x))) ≫ eT.hom := by
      simp [u, ← hmul, Φ.map_comp, Category.assoc]
    rw [hLHS, pT.naturality hT hT u, hRHS]

/-- **Main Part 5 tilting-to-counterexample theorem.**
Given a dg `k`-algebra `C` with `CompactHomFinite k C`, a compact tilting object `T : D(C)`
whose thick subcategory `𝒰 = thickObj k T` is closed under left Serre partners, and a compact
witness `Z` with `Z ∈ ⊥𝒰` and `Z ∉ 𝒰^⊥`, the finite-dimensional `k`-algebra `(End_{D(C)} T)ᵐᵒᵖ`
refutes the Gorenstein Symmetry Conjecture (`HasCounterexample k`). -/
theorem hasCounterexample_of_tilting_with_serre_witness
    {C : DifferentialGradedAlgebra.{u, u} k}
    (hfin : CompactHomFinite k C)
    (T : derivedCategory' C) (hT : IsCompactObject.{u} T)
    (hvan : ∀ i : ℤ, i ≠ 0 → ∀ f : T ⟶ T⟦i⟧, f = 0)
    (hΛ : ∀ W : derivedCategory' C, thickObj k T W →
      ∃ ΛW : derivedCategory' C, thickObj k T ΛW ∧ Nonempty (LeftSerrePairing k W ΛW))
    (Z : derivedCategory' C) (hZcomp : IsCompactObject.{u} Z)
    (hZleft : ∀ W : derivedCategory' C, thickObj k T W → Subsingleton (Z ⟶ W))
    (hZnotRight : ¬ ∀ i : ℤ, Subsingleton (T⟦i⟧ ⟶ Z)) :
    HasCounterexample k := by
  have : FiniteDimensional k (T ⟶ T) := hfin T T hT hT
  have : FiniteDimensional k (End T) :=
    LinearEquiv.finiteDimensional
      ({ toFun := End.of
         invFun := End.asHom
         left_inv := fun _ ↦ rfl
         right_inv := fun _ ↦ rfl
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : (T ⟶ T) ≃ₗ[k] End T)
  let A : Type u := SmallEnd k T
  let R : Type u := Aᵐᵒᵖ
  obtain ⟨Φ, hAdd, hLin, hShift, hTri, ⟨hff⟩, ⟨eT⟩⟩ :=
    exists_fullyFaithful_of_tilting_object (k := k) (C := C) A T hT hvan
      ⟨SmallEnd.algEquiv (k := k) (T := T)⟩
  have := hAdd
  have := hLin
  let := hShift
  have := hTri
  have hTmem : thickObj k T T := ObjectProperty.le_triangEnvelope _ _ ⟨()⟩
  obtain ⟨ΛT, hΛT, ⟨pT⟩⟩ := hΛ T hTmem
  obtain ⟨P, hP, hPvan, eP, heP⟩ :=
    exists_perfect_dualRegRight_of_tilting_serre (k := k) (R := R) Φ hff hT eT hvan ΛT hΛT pT
  have hfinSide : ∃ n : ℕ, HasProjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (DualRegRight k R)) n :=
    exists_hasProjectiveDimensionLE_dualRegRight_of_mem_thickRegular (k := k) (S := R)
      P hP hPvan eP (fun r f ↦ heP r f)
  have hinfSide : ∀ n : ℕ, ¬ HasProjectiveDimensionLE (ModuleCat.of R (DualRegLeft k R)) n :=
    not_hasProjectiveDimensionLE_dualRegLeft_of_serre_witness (k := k) hfin (R := R)
      Φ hff hT eT hΛ Z hZcomp hZleft hZnotRight
  exact hasCounterexample_of_dualRegular_projDim (k := k) R hfinSide hinfSide

end CounterexampleSides

end GorensteinSymmetry.Part5
