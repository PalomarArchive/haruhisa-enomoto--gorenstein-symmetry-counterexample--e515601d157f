module

public import GorensteinSymmetry.Part4.QObjHom

/-! # Corners of `Lᵒᵖ ⊠ -`

For a closed idempotent `e` of degree `0` of `Lᵒᵖ`, left multiplication by `e ⊗ 1` is an
endomorphism of the regular bimodule of `B → Lᵒᵖ ⊗ B`, so it gives a natural idempotent
`ε_e` of `extLeft = Lᵒᵖ ⊠ -`. On modules, `ε_e` is left multiplication by `e` on the first
factor of `Lᵒᵖ ⊠ M`. This file sets up the strict side: exterior tensor products of maps, the
comparison `M ⊗_B (Lᵒᵖ ⊗ B) ≅ Lᵒᵖ ⊠ M` on maps, and `Lᵒᵖ ⊠ ε B ≅ ψ(ε) (Lᵒᵖ ⊗ B)`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
open scoped TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

open Part23 Window

universe u

variable {k : Type u} [Field k]

/-! ### Exterior tensor products of maps -/

section ExtMap

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower DifferentialGradedModule.absModDecomposition
  ExtTensor.rmod ExtTensor.isScalarTower

variable {A C : DifferentialGradedAlgebra.{u, u} k}
  {V V' : DifferentialGradedModule.{u, u, u} A} {M M' : DifferentialGradedModule.{u, u, u} C}

lemma extMap_smul (g : V ⟶ V') (f : M ⟶ M') (t : (DifferentialGradedAlgebra.tensorProduct A C).A)
    (z : V.M ⊗[k] M.M) :
    TensorProduct.map g.toFun f.toFun (MulOpposite.op t • z) =
      MulOpposite.op t • TensorProduct.map g.toFun f.toFun z := by
  induction t using DirectSum.Decomposition.inductionOn
      (DifferentialGradedAlgebra.tensorProduct A C).grading with
  | zero => simp
  | add t t' ht ht' => rw [MulOpposite.op_add, add_smul, add_smul, map_add, ht, ht']
  | @homogeneous m t =>
    obtain ⟨t, htm⟩ := t
    change t ∈ DifferentialGradedAlgebra.tensorProductGrading A C m at htm
    induction htm using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨p, q, a, c, ha, hc, rfl, rfl⟩ := ht
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' => rw [smul_add, map_add, hz, hz', map_add, smul_add]
      | tmul l n =>
        induction n using DirectSum.Decomposition.inductionOn M.grading with
        | zero => simp
        | add n n' hn hn' =>
          rw [TensorProduct.tmul_add, smul_add, map_add, hn, hn', map_add, smul_add]
        | @homogeneous r n =>
          rw [ExtTensor.smul_tmul_tmul ha c l n.2, map_zsmul, TensorProduct.map_tmul,
            TensorProduct.map_tmul, ExtTensor.smul_tmul_tmul ha c (g.toFun l)
              (f.map_grading r n n.2), g.map_smul, f.map_smul]
    | zero => simp
    | add t t' _ _ ht ht' => rw [MulOpposite.op_add, add_smul, add_smul, map_add, ht, ht']
    | smul r t _ ht =>
      rw [ExtTensor.rsmul_smul, map_smul, ht, ExtTensor.rsmul_smul]

lemma extMap_d (g : V ⟶ V') (f : M ⟶ M') :
    TensorProduct.map g.toFun f.toFun ∘ₗ absModDifferential V M =
      absModDifferential V' M' ∘ₗ TensorProduct.map g.toFun f.toFun := by
  apply TensorProduct.ext'
  intro l n
  induction l using DirectSum.Decomposition.inductionOn V.grading with
  | zero => simp
  | add l l' hl hl' =>
    simp only [LinearMap.comp_apply] at hl hl' ⊢
    rw [TensorProduct.add_tmul, map_add, map_add, hl, hl', map_add, map_add]
  | @homogeneous p l =>
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul]
    rw [absModDifferential_tmul V M p l n,
      absModDifferential_tmul V' M' p ⟨g.toFun l, g.map_grading p l l.2⟩ (f.toFun n)]
    simp only [map_add, map_zsmul, TensorProduct.map_tmul]
    rw [show g.toFun (V.d l) = V'.d (g.toFun l) from LinearMap.congr_fun g.map_d l,
      show f.toFun (M.d n) = M'.d (f.toFun n) from LinearMap.congr_fun f.map_d n]

/-- `g ⊠ f : V ⊠ M ⟶ V' ⊠ M'`. -/
def extMap (g : V ⟶ V') (f : M ⟶ M') : ExtTensor.extTensor V M ⟶ ExtTensor.extTensor V' M' where
  toFun := TensorProduct.map g.toFun f.toFun
  map_smul z t := extMap_smul g f t z
  map_grading n z hz := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨p, q, l, n', hl, hn, rfl, rfl⟩ := hz
      rw [TensorProduct.map_tmul]
      exact absModTmul_mem V' M' p q _ _ (g.map_grading p l hl) (f.map_grading q n' hn)
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
  map_d := extMap_d g f

lemma extMap_tmul (g : V ⟶ V') (f : M ⟶ M') (l : V.M) (n : M.M) :
    (extMap g f).toFun (l ⊗ₜ n) = g.toFun l ⊗ₜ f.toFun n := rfl

end ExtMap

/-! ### The comparison on maps -/

section Compare

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower DifferentialGradedModule.absModDecomposition
  ExtTensor.rmod ExtTensor.isScalarTower

open DifferentialGradedAlgebra

variable {X Y : DifferentialGradedAlgebra.{u, u} k}

/-- Left multiplication by `e ⊗ 1` on the regular bimodule of `Y → X ⊗ Y`. -/
def cornerEnd (e : X.A) (he : e ∈ X.grading 0) (hd : X.d e = 0) :
    regular (tensorInclRight X Y) ⟶ regular (tensorInclRight X Y) where
  rightHom := lmul ((tensorInclLeft X Y).toAlgebraHom e)
    ((tensorInclLeft X Y).map_grading 0 e he)
    (by rw [← (tensorInclLeft X Y).map_d, hd, map_zero])
  map_left n p a x := by
    refine (congrArg (lmul _ _ _).toFun
      (regularBimoduleStructure_action (tensorInclRight X Y) n p a x)).trans
      (Eq.trans ?_ (regularBimoduleStructure_action (tensorInclRight X Y) n p a _).symm)
    show (tensorInclLeft X Y).toAlgebraHom e * ((tensorInclRight X Y).toAlgebraHom (a : Y.A) *
        (show (tensorProduct X Y).A from x.1)) = (tensorInclRight X Y).toAlgebraHom (a : Y.A) *
        ((tensorInclLeft X Y).toAlgebraHom e * (show (tensorProduct X Y).A from x.1))
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    rw [tensorInclRight_toAlgebraHom, GradedTensorProduct.includeRight_apply]
    change (GradedTensorProduct.includeLeft X.grading Y.grading) e * _ = _
    rw [GradedTensorProduct.includeLeft_apply, GradedTensorProduct.tmul_one_mul_one_tmul]
    have := GradedTensorProduct.tmul_coe_mul_zero_coe_tmul X.grading Y.grading (1 : X.A)
      (⟨a, a.2⟩ : Y.grading n) (⟨e, he⟩ : X.grading 0) (1 : Y.A)
    rw [one_mul, mul_one] at this
    exact this.symm

lemma theta_natural {M M' : DifferentialGradedModule.{u, u, u} Y} (f : M ⟶ M') :
    ExtCompare.theta (X := X) M ≫ extMap (𝟙 _) f =
      (tensorCompFunctor (regular (tensorInclRight X Y))).map f ≫ ExtCompare.theta M' := by
  refine tensorObj_hom_ext' _ M _ _ fun x y ↦ ?_
  change (extMap (𝟙 _) f).toFun ((ExtCompare.theta M).toFun _) =
    (ExtCompare.theta M').toFun (((tensorCompFunctor _).map f).toFun _)
  rw [tensorCompFunctor_map_pure']
  erw [ExtCompare.theta_pure', ExtCompare.theta_pure']
  exact (extMap (𝟙 _) f).map_smul _ _

lemma theta_corner (M : DifferentialGradedModule.{u, u, u} Y) (e : X.A) (he : e ∈ X.grading 0)
    (hd : X.d e = 0) :
    ExtCompare.theta (X := X) M ≫ extMap (lmul e he hd) (𝟙 M) =
      tensorHomOfBimoduleHom (cornerEnd (Y := Y) e he hd) M ≫ ExtCompare.theta M := by
  refine tensorObj_hom_ext' _ M _ _ fun x y ↦ ?_
  change (extMap (lmul e he hd) (𝟙 M)).toFun ((ExtCompare.theta M).toFun _) =
    (ExtCompare.theta M).toFun ((tensorHomOfBimoduleHom (cornerEnd (Y := Y) e he hd) M).toFun _)
  rw [tensorHomOfBimoduleHom_pure]
  erw [ExtCompare.theta_pure', ExtCompare.theta_pure']
  erw [(extMap (lmul e he hd) (𝟙 M)).map_smul]
  change _ = MulOpposite.op ((tensorInclLeft X Y).toAlgebraHom e *
    (show (tensorProduct X Y).A from y)) • ExtCompare.tm M x
  rw [MulOpposite.op_mul, mul_smul]
  congr 1
  change (e * 1 : X.A) ⊗ₜ[k] x = _
  show _ = MulOpposite.op (show (tensorProduct X Y).A from
    (e ᵍ⊗ₜ[k] (1 : Y.A) : X.grading ᵍ⊗[k] Y.grading)) • _
  rw [mul_one]
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero => rw [TensorProduct.tmul_zero, ExtCompare.tm, TensorProduct.tmul_zero, smul_zero]
  | add x x' hx hx' =>
    rw [TensorProduct.tmul_add, hx, hx', ExtCompare.tm, ExtCompare.tm, ExtCompare.tm,
      TensorProduct.tmul_add, smul_add]
  | @homogeneous r x =>
    rw [ExtCompare.smul_tm M he 1 x.2, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul,
      MulOpposite.op_one, one_smul]

end Compare

/-! ### `X ⊠ ε Y ≅ ψ(ε) (X ⊗ Y)` -/

section IdemExt

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower DifferentialGradedModule.absModDecomposition
  ExtTensor.rmod ExtTensor.isScalarTower

open DifferentialGradedAlgebra

variable {X Y : DifferentialGradedAlgebra.{u, u} k} (ε : DGIdem Y)

/-- `l ⊗ p ↦ l ⊗ p` into `X ⊗ Y`. -/
def idemExt₀ : X.A ⊗[k] (idemObj ε).M →ₗ[k] (tensorProduct X Y).A :=
  (GradedTensorProduct.of k X.grading Y.grading).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id
      { toFun := fun p ↦ (p.1 : Y.A), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

lemma idemExt₀_tmul (l : X.A) (p : (idemObj ε).M) :
    idemExt₀ ε (l ⊗ₜ p) = (show (tensorProduct X Y).A from
      (l ᵍ⊗ₜ[k] (p.1 : Y.A) : X.grading ᵍ⊗[k] Y.grading)) := rfl

lemma mem_idemExt₀ (z : X.A ⊗[k] (idemObj ε).M) :
    (ε.map (tensorInclRight X Y)).val * idemExt₀ ε z = idemExt₀ ε z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, mul_zero]
  | add z z' hz hz' => rw [map_add, mul_add, hz, hz']
  | tmul l p =>
    induction l using DirectSum.Decomposition.inductionOn X.grading with
    | zero => rw [TensorProduct.zero_tmul, map_zero, mul_zero]
    | add l l' hl hl' => rw [TensorProduct.add_tmul, map_add, mul_add, hl, hl']
    | @homogeneous i l =>
      rw [idemExt₀_tmul]
      change (GradedTensorProduct.includeRight X.grading Y.grading ε.val) * _ = _
      rw [GradedTensorProduct.includeRight_apply]
      have h := GradedTensorProduct.tmul_zero_coe_mul_coe_tmul X.grading Y.grading (1 : X.A)
        (⟨ε.val, ε.mem_zero⟩ : Y.grading 0) l (p.1 : Y.A)
      rw [one_mul, (mem_idemObj_iff ε p.1).1 p.2] at h
      exact h


lemma negOnePow_smul_eq_units {V : Type*} [AddCommGroup V] (n : ℤ) (x : V) :
    ((n.negOnePow : ℤ) • x) = ((-1 : ℤˣ) ^ n) • x := by
  rw [Units.smul_def, Int.negOnePow_def]

lemma idemExt₀_smul (t : (tensorProduct X Y).A) (z : X.A ⊗[k] (idemObj ε).M) :
    idemExt₀ ε (MulOpposite.op t • z : (ExtTensor.extTensor (regularModule X) (idemObj ε)).M) =
      idemExt₀ ε z * t := by
  induction t using DirectSum.Decomposition.inductionOn (tensorProduct X Y).grading with
  | zero => simp
  | add t t' ht ht' => rw [MulOpposite.op_add, add_smul, map_add, ht, ht', mul_add]
  | @homogeneous m t =>
    obtain ⟨t, htm⟩ := t
    show idemExt₀ ε (MulOpposite.op t • z :
      (ExtTensor.extTensor (regularModule X) (idemObj ε)).M) = idemExt₀ ε z * t
    change t ∈ tensorProductGrading X Y m at htm
    induction htm using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨p, q, a, c, ha, hc, rfl, rfl⟩ := ht
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' => rw [smul_add, map_add, hz, hz', map_add, add_mul]
      | tmul l n =>
        induction n using DirectSum.Decomposition.inductionOn (idemObj ε).grading with
        | zero => simp
        | add n n' hn hn' =>
          rw [TensorProduct.tmul_add, smul_add, map_add, hn, hn', map_add, add_mul]
        | @homogeneous r n =>
          rw [ExtTensor.smul_tmul_tmul (M := regularModule X) (N := idemObj ε) ha c l n.2, map_zsmul,
            idemExt₀_tmul, idemExt₀_tmul]
          have h := GradedTensorProduct.tmul_coe_mul_coe_tmul X.grading Y.grading l
            (⟨(n : (idemObj ε).M).1, n.2⟩ : Y.grading r) (⟨a, ha⟩ : X.grading p) c
          refine Eq.trans ?_ h.symm
          rw [negOnePow_smul_eq_units, mul_comm r p]
          rfl
    | zero => simp
    | add t t' _ _ ht ht' => rw [MulOpposite.op_add, add_smul, map_add, ht, ht', mul_add]
    | smul r t _ ht =>
      rw [ExtTensor.rsmul_smul (M := regularModule X) (N := idemObj ε), map_smul, ht,
        mul_smul_comm]

/-- `X ⊠ ε Y ⟶ ψ(ε) (X ⊗ Y)`. -/
def idemExt : ExtTensor.extTensor (regularModule X) (idemObj ε) ⟶
    idemObj (ε.map (tensorInclRight X Y)) where
  toFun :=
    { toFun := fun z ↦ ⟨idemExt₀ ε z, (mem_idemObj_iff _ _).2 (mem_idemExt₀ ε z)⟩
      map_add' := fun z z' ↦ Subtype.ext (map_add _ z z')
      map_smul' := fun r z ↦ Subtype.ext (map_smul _ r z) }
  map_smul z t := Subtype.ext (idemExt₀_smul ε t z)
  map_grading n z hz := by
    change idemExt₀ ε z ∈ (tensorProduct X Y).grading n
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨p, q, l, n', hl, hn, rfl, rfl⟩ := hz
      exact tmul_mem_grading X Y p q l _ hl hn
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
  map_d := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change idemExt₀ ε (absModDifferential (regularModule X) (idemObj ε) z) =
      (tensorProduct X Y).d (idemExt₀ ε z)
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, map_add]
    | tmul l n =>
      induction l using DirectSum.Decomposition.inductionOn X.grading with
      | zero => simp
      | add l l' hl hl' =>
        rw [TensorProduct.add_tmul, map_add, map_add, hl, hl', map_add, map_add]
      | @homogeneous i l =>
        rw [absModDifferential_tmul (regularModule X) (idemObj ε) i l n, map_add, map_zsmul,
          idemExt₀_tmul, idemExt₀_tmul, idemExt₀_tmul]
        exact (tensorProductDifferential_tmul X Y i l (n.1 : Y.A)).symm


lemma idemGen_mem : idemGen ε ∈ (idemObj ε).grading 0 := ε.mem_zero

/-- The generator `1 ⊗ ε` of `X ⊠ ε Y`. -/
abbrev extGen : (ExtTensor.extTensor (regularModule X) (idemObj ε)).M :=
  (1 : X.A) ⊗ₜ[k] idemGen ε

lemma extGen_mem : extGen (X := X) ε ∈ (ExtTensor.extTensor (regularModule X) (idemObj ε)).grading 0 := by
  have h := absModTmul_mem (regularModule X) (idemObj ε) 0 0 (1 : X.A) (idemGen ε)
    SetLike.GradedOne.one_mem (idemGen_mem ε)
  rwa [zero_add] at h

lemma d_extGen : (ExtTensor.extTensor (regularModule X) (idemObj ε)).d (extGen (X := X) ε) = 0 := by
  change absModDifferential (regularModule X) (idemObj ε) ((1 : X.A) ⊗ₜ[k] idemGen ε) = 0
  rw [absModDifferential_tmul (regularModule X) (idemObj ε) 0 ⟨1, SetLike.GradedOne.one_mem⟩]
  change X.d 1 ⊗ₜ[k] _ + _ • ((1 : X.A) ⊗ₜ[k] (idemObj ε).d (idemGen ε)) = 0
  rw [DifferentialGradedAlgebra.d_one_eq_zero, d_idemGen, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, smul_zero, add_zero]

lemma extGen_fix : MulOpposite.op (ε.map (tensorInclRight X Y)).val • extGen (X := X) ε =
    extGen ε := by
  change MulOpposite.op (show (tensorProduct X Y).A from
    ((1 : X.A) ᵍ⊗ₜ[k] ε.val : X.grading ᵍ⊗[k] Y.grading)) • ((1 : X.A) ⊗ₜ[k] idemGen ε) = _
  rw [ExtTensor.smul_tmul_tmul (M := regularModule X) (N := idemObj ε)
    SetLike.GradedOne.one_mem ε.val (1 : X.A) (idemGen_mem ε), zero_mul, Int.negOnePow_zero,
    Units.val_one, one_smul, show MulOpposite.op ε.val • idemGen ε = idemGen ε from
      idemGen_smul ε (idemGen ε), MulOpposite.op_one, one_smul]

/-- `ψ(ε) (X ⊗ Y) ⟶ X ⊠ ε Y`, `p ↦ (1 ⊗ ε) p`. -/
def idemExtInv : idemObj (ε.map (tensorInclRight X Y)) ⟶
    ExtTensor.extTensor (regularModule X) (idemObj ε) :=
  idemHom (ε.map (tensorInclRight X Y)) (extGen ε) (extGen_mem ε) (d_extGen ε)

lemma idemExt_extGen : ((idemExt ε).toFun (extGen (X := X) ε)).1 =
    (ε.map (tensorInclRight X Y)).val := rfl

/-- **`X ⊠ ε Y ≅ ψ(ε) (X ⊗ Y)`.** -/
def idemExtIso : ExtTensor.extTensor (regularModule X) (idemObj ε) ≅
    idemObj (ε.map (tensorInclRight X Y)) where
  hom := idemExt ε
  inv := idemExtInv ε
  hom_inv_id := by
    refine Hom.ext (LinearMap.ext fun z ↦ ?_)
    change (idemExtInv ε).toFun ((idemExt ε).toFun z) = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => rw [map_add, map_add, hz, hz']
    | tmul l p =>
      induction l using DirectSum.Decomposition.inductionOn X.grading with
      | zero => simp
      | add l l' hl hl' => rw [TensorProduct.add_tmul, map_add, map_add, hl, hl']
      | @homogeneous i l =>
        change MulOpposite.op (show (tensorProduct X Y).A from
          ((l : X.A) ᵍ⊗ₜ[k] (p.1 : Y.A) : X.grading ᵍ⊗[k] Y.grading)) •
            ((1 : X.A) ⊗ₜ[k] idemGen ε) = _
        rw [ExtTensor.smul_tmul_tmul (M := regularModule X) (N := idemObj ε) l.2 p.1 (1 : X.A)
          (idemGen_mem ε), mul_zero, Int.negOnePow_zero, Units.val_one, one_smul, idemGen_smul]
        congr 1
        exact (MulOpposite.smul_eq_mul_unop _ _).trans (one_mul _)
  inv_hom_id := by
    refine Hom.ext (LinearMap.ext fun p ↦ ?_)
    change (idemExt ε).toFun (MulOpposite.op p.1 • extGen ε) = p
    rw [(idemExt ε).map_smul]
    apply Subtype.ext
    change (ε.map (tensorInclRight X Y)).val * p.1 = p.1
    exact (mem_idemObj_iff _ p.1).1 p.2

end IdemExt

/-! ### The derived side -/

section Transport

open DifferentialGradedAlgebra

section Aux

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)

lemma aux_nat {P : D} {A B A' B' T Z : C} {a : P ⟶ F.obj A} {x : A ⟶ A'} {y : A' ⟶ B'}
    {z : B' ⟶ Z} {u : A ⟶ B} {v : B ⟶ T} {t : B ⟶ B'} {w : T ⟶ Z}
    (h : x ≫ y = u ≫ t) (h' : t ≫ z = v ≫ w) :
    a ≫ F.map x ≫ F.map y ≫ F.map z = (a ≫ F.map u ≫ F.map v) ≫ F.map w := by
  simp only [Category.assoc, ← F.map_comp]
  rw [reassoc_of% h, h']

lemma aux_corner {P : D} {A B T : C} {a : P ⟶ F.obj A} {i : A ⟶ B} {m : B ⟶ B} {h : B ⟶ A}
    {th : B ⟶ T} {w : T ⟶ T} (hi : h ≫ i = 𝟙 B) (hm : m ≫ th = th ≫ w) :
    a ≫ F.map (i ≫ m ≫ h) ≫ F.map i ≫ F.map th = (a ≫ F.map i ≫ F.map th) ≫ F.map w := by
  simp only [Category.assoc, ← F.map_comp]
  rw [reassoc_of% hi, hm]

end Aux

variable {X Y : DifferentialGradedAlgebra.{u, u} k}

/-- `(- ⊗^L (X ⊗ Y))(M) ≅ X ⊠ M` for every module `M`. -/
def extIso (M : DifferentialGradedModule.{u, u, u} Y) :
    (derivedTensorFunctor (regular (tensorInclRight X Y))).obj ((toDerivedCategory' Y).obj M) ≅
      (toDerivedCategory' (tensorProduct X Y)).obj (ExtTensor.extTensor (regularModule X) M) :=
  extObjIso M ≪≫ (toDerivedCategory' _).mapIso (ExtCompare.iso M)

lemma extIso_hom (M : DifferentialGradedModule.{u, u, u} Y) :
    (extIso (X := X) M).hom =
      (derivedTensorFunctorCounit (regular (tensorInclRight X Y))).app
          ((toHomotopyCategory Y).obj M) ≫
        (quasiIsomorphisms' _).Q.map
          ((tensorCompFunctor_quotient (regular (tensorInclRight X Y))).inv.app M) ≫
        (quasiIsomorphisms' _).Q.map ((toHomotopyCategory _).map (ExtCompare.theta M)) := by
  dsimp only [extIso, extObjIso, Iso.trans_hom, asIso_hom, Iso.symm_hom, Functor.mapIso_inv,
    Functor.mapIso_hom]
  exact Category.assoc _ _ _

lemma extIso_natural {M M' : DifferentialGradedModule.{u, u, u} Y} (f : M ⟶ M') :
    (derivedTensorFunctor (regular (tensorInclRight X Y))).map ((toDerivedCategory' Y).map f) ≫
        (extIso M').hom =
      (extIso M).hom ≫ (toDerivedCategory' _).map (extMap (𝟙 (regularModule X)) f) := by
  have h1 := (derivedTensorFunctorCounit (regular (tensorInclRight X Y))).naturality
    ((toHomotopyCategory Y).map f)
  have h2 := (tensorCompFunctor_quotient (regular (tensorInclRight X Y))).inv.naturality f
  have h3 : (toHomotopyCategory _).map ((tensorCompFunctor (regular (tensorInclRight X Y))).map f) ≫
      (toHomotopyCategory _).map (ExtCompare.theta M') =
      (toHomotopyCategory _).map (ExtCompare.theta (X := X) M) ≫
        (toHomotopyCategory _).map (extMap (𝟙 (regularModule X)) f) := by
    exact (Functor.map_comp _ _ _).symm.trans
      ((congrArg _ (theta_natural (X := X) f).symm).trans (Functor.map_comp _ _ _))
  simp only [Functor.comp_map] at h1 h2
  rw [extIso_hom, extIso_hom]
  erw [reassoc_of% h1]
  exact aux_nat _ h2 h3

lemma extIso_corner (M : DifferentialGradedModule.{u, u, u} Y) (e : X.A) (he : e ∈ X.grading 0)
    (hd : X.d e = 0) :
    (derivedTensorNatTrans (cornerEnd (Y := Y) e he hd)).app ((toDerivedCategory' Y).obj M) ≫
        (extIso M).hom =
      (extIso M).hom ≫ (toDerivedCategory' _).map (extMap (lmul e he hd) (𝟙 M)) := by
  have h1 := derivedTensorNatTrans_app_comp_counit (cornerEnd (Y := Y) e he hd)
    ((toHomotopyCategory Y).obj M)
  rw [ordinaryTensorNatTrans_app, tensorHomotopyNatTrans_app] at h1
  have h3 : (toHomotopyCategory _).map (tensorHomOfBimoduleHom (cornerEnd (Y := Y) e he hd) M) ≫
      (toHomotopyCategory _).map (ExtCompare.theta M) =
      (toHomotopyCategory _).map (ExtCompare.theta (X := X) M) ≫
        (toHomotopyCategory _).map (extMap (lmul e he hd) (𝟙 M)) := by
    exact (Functor.map_comp _ _ _).symm.trans
      ((congrArg _ (theta_corner (X := X) M e he hd).symm).trans (Functor.map_comp _ _ _))
  rw [extIso_hom]
  erw [reassoc_of% h1]
  exact aux_corner _ ((tensorCompFunctor_quotient (regular (tensorInclRight X Y))).hom_inv_id_app M) h3

end Transport

end GorensteinSymmetry.Part4
