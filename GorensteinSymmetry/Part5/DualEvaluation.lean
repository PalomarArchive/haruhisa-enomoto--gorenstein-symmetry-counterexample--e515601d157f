module

public import GorensteinSymmetry.Part5.DualComplex

/-! # Evaluation maps for the dual of a dg module -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule
open scoped DirectSum ZeroObject TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part5

universe u

namespace DualPairing

attribute [local instance] DifferentialGraded.tensorRawAddCommGroup
attribute [local instance 2000] DifferentialGraded.tensorRawAddCommMonoid
attribute [local instance] KDual.dualModule KDual.dualIsScalarTower

variable {k : Type u} [Field k]
variable {C : DifferentialGradedAlgebra.{u, u} k}

/-! ### `homComplex P W`, `kH0HomComplexEquiv`, and `homDualLeft P` -/

/-- The Hom cochain complex `Hom^•_C(P, W)` of `k`-vector spaces. -/
abbrev homComplex (P W : DifferentialGradedModule C) : CochainComplex (ModuleCat.{u} k) ℤ :=
  CochainComplex.of (fun n ↦ ModuleCat.of k (HomogeneousMap C P W n))
    (fun _ ↦ ModuleCat.ofHom
      { toFun := homogeneousMapDifferential C
        map_add' := (dgCategory C).d_add
        map_smul' := (dgCategory C).d_smul })
    (fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun f ↦ (dgCategory C).d_d f))

theorem homComplex_d_apply (P W : DifferentialGradedModule C) (n : ℤ)
    (f : HomogeneousMap C P W n) :
    ((homComplex P W).d n (n + 1)).hom f = homogeneousMapDifferential C f := by
  change (CochainComplex.of.d (fun m ↦ ModuleCat.of k (HomogeneousMap C P W m))
    (fun _ ↦ ModuleCat.ofHom
      { toFun := homogeneousMapDifferential C
        map_add' := (dgCategory C).d_add
        map_smul' := (dgCategory C).d_smul }) n (n + 1)).hom f = homogeneousMapDifferential C f
  rw [CochainComplex.of_d]
  rfl

theorem homComplex_d_neg_one_apply (P W : DifferentialGradedModule C)
    (f : HomogeneousMap C P W (-1)) :
    ((homComplex P W).d (-1) 0).hom f = homogeneousMapDifferential C f :=
  homComplex_d_apply P W (-1) f

/-- Postcomposition on `homComplex`. -/
def homComplexMapRight (P : DifferentialGradedModule C) {W₁ W₂ : DifferentialGradedModule C}
    (u : W₁ ⟶ W₂) : homComplex P W₁ ⟶ homComplex P W₂ :=
  CochainComplex.ofHom (fun _ ↦ ModuleCat.ofHom
    { toFun := fun f ↦
        ⟨u.toFun.comp f.val, fun i x hx ↦ u.map_grading _ _ (f.property.1 i x hx),
          fun a x ↦ by simp [f.property.2 a x, u.map_smul]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext; simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext; simp) })
    (fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun f ↦ Subtype.ext (LinearMap.ext fun x ↦ by
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [homComplex_d_apply P W₁ n f, homComplex_d_apply P W₂ n]
      simp only [homogeneousMapDifferential_val, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, map_sub, map_smul]
      have hud : u.toFun (W₁.d (f.val x)) = W₂.d (u.toFun (f.val x)) :=
        LinearMap.congr_fun u.map_d (f.val x)
      rw [hud])))

/-- Precomposition on `homComplex`. -/
def homComplexMapLeft {P₁ P₂ : DifferentialGradedModule C} (φ : P₁ ⟶ P₂)
    (W : DifferentialGradedModule C) : homComplex P₂ W ⟶ homComplex P₁ W :=
  CochainComplex.ofHom (fun _ ↦ ModuleCat.ofHom
    { toFun := fun f ↦
        ⟨f.val.comp φ.toFun, fun i x hx ↦ f.property.1 i _ (φ.map_grading i x hx),
          fun a x ↦ by simp [φ.map_smul, f.property.2 a]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext; rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext; rfl) })
    (fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun f ↦ Subtype.ext (LinearMap.ext fun x ↦ by
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [homComplex_d_apply P₂ W n f, homComplex_d_apply P₁ W n]
      simp only [homogeneousMapDifferential_val, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.smul_apply]
      have hφd : φ.toFun (P₁.d x) = P₂.d (φ.toFun x) := LinearMap.congr_fun φ.map_d x
      rw [hφd])))

/-- `kH0 (homComplex P W) ≃ₗ[k] Hom_{K(C)}(P, W)`. -/
def kH0HomComplexEquiv (P W : DifferentialGradedModule C) :
    kH0 (homComplex P W) ≃ₗ[k] ((toHomotopyCategory C).obj P ⟶ (toHomotopyCategory C).obj W) := by
  let zToHom : kZ0 (homComplex P W) →ₗ[k] (P ⟶ W) :=
    { toFun := fun z ↦
        let f0 : HomogeneousMap C P W 0 := z.val
        { toFun := f0.val
          map_smul := fun x a ↦ f0.property.2 a x
          map_grading := fun n x hx ↦ by simpa using f0.property.1 n x hx
          map_d := LinearMap.ext fun x ↦ by
            have hz : homogeneousMapDifferential C f0 = 0 := by
              rw [← homComplex_d_apply P W 0 f0]
              exact LinearMap.mem_ker.mp z.property
            have hzx := congrArg (fun g : HomogeneousMap C P W 1 ↦ g.val x) hz
            simp only [homogeneousMapDifferential_val, LinearMap.sub_apply, LinearMap.comp_apply,
              DifferentialGraded.gradedSign_zero, one_smul, Submodule.coe_zero,
              LinearMap.zero_apply, sub_eq_zero] at hzx
            exact hzx.symm }
      map_add' := fun _ _ ↦ Hom.ext (LinearMap.ext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Hom.ext (LinearMap.ext fun _ ↦ rfl) }
  let toHomot : kH0 (homComplex P W) →ₗ[k]
      ((toHomotopyCategory C).obj P ⟶ (toHomotopyCategory C).obj W) :=
    Submodule.liftQ (kB0 _) (((toHomotopyCategory C).mapLinearMap (R := k)).comp zToHom) (by
      rintro z ⟨h, hh⟩
      let h' : HomogeneousMap C P W (-1) := h
      let f0 : HomogeneousMap C P W 0 := z.val
      change (toHomotopyCategory C).map (zToHom z) = 0
      refine (CategoryTheory.Quotient.functor_map_eq_iff (homotopyRel C) (zToHom z) 0).mpr ⟨{
        toLinearMap :=
          { toFun := h'.val
            map_add' := h'.val.map_add
            map_smul' := fun a x ↦ by
              have := h'.property.2 a.unop x
              simpa using this }
        map_grading := fun n x hx ↦ by simpa [sub_eq_add_neg] using h'.property.1 n x hx
        homotopy_eq := fun x ↦ by
          rw [Hom.hom_zero_toFun, LinearMap.zero_apply, sub_zero]
          have h1 : (homogeneousMapDifferential C h').val x = f0.val x := by
            have hh' : homogeneousMapDifferential C h' = f0 := by
              rw [← homComplex_d_neg_one_apply P W h']
              exact congrArg Subtype.val hh
            exact congrArg (fun g : HomogeneousMap C P W 0 ↦ g.val x) hh'
          have hsign : DifferentialGraded.gradedSign k (-1) = -1 := by
            simp [DifferentialGraded.gradedSign]
          simp only [homogeneousMapDifferential_val, hsign, neg_smul, one_smul,
            sub_neg_eq_add] at h1
          exact h1.symm }⟩)
  refine LinearEquiv.ofBijective toHomot ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | _ z =>
      have hhom : Homotopic (zToHom z) 0 :=
        (CategoryTheory.Quotient.functor_map_eq_iff (homotopyRel C) (zToHom z) 0).mp hx
      obtain ⟨H⟩ := hhom
      rw [Submodule.Quotient.mk_eq_zero]
      let h : HomogeneousMap C P W (-1) :=
        ⟨{ toFun := H.toLinearMap
           map_add' := H.toLinearMap.map_add
           map_smul' := fun r y ↦ by
             rw [← IsScalarTower.algebraMap_smul C.Aᵐᵒᵖ r y, map_smul,
               IsScalarTower.algebraMap_smul]
             rfl },
          fun i y hy ↦ by simpa [sub_eq_add_neg] using H.map_grading i y hy,
          fun a y ↦ H.toLinearMap.map_smul (MulOpposite.op a) y⟩
      refine ⟨h, Subtype.ext ?_⟩
      change ((homComplex P W).d (-1) 0).hom h = z.val
      rw [homComplex_d_neg_one_apply P W h]
      apply Subtype.ext
      apply LinearMap.ext
      intro y
      have hsign : DifferentialGraded.gradedSign k (-1) = -1 := by
        simp [DifferentialGraded.gradedSign]
      simp only [homogeneousMapDifferential_val, hsign, neg_smul, one_smul, sub_neg_eq_add]
      have heq := H.homotopy_eq y
      rw [Hom.hom_zero_toFun, LinearMap.zero_apply, sub_zero] at heq
      exact heq.symm
  · intro f
    obtain ⟨φ, rfl⟩ : ∃ φ : P ⟶ W, (toHomotopyCategory C).map φ = f :=
      ⟨(toHomotopyCategory C).preimage f, (toHomotopyCategory C).map_preimage f⟩
    let f0 : HomogeneousMap C P W 0 :=
      ⟨φ.toFun, fun i x hx ↦ by simpa using φ.map_grading i x hx, fun a x ↦ φ.map_smul x a⟩
    let z : kZ0 (homComplex P W) :=
      ⟨f0, by
        change ((homComplex P W).d 0 (0 + 1)).hom f0 = 0
        rw [homComplex_d_apply P W 0 f0]
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        simp only [homogeneousMapDifferential_val, LinearMap.sub_apply, LinearMap.comp_apply,
          DifferentialGraded.gradedSign_zero, one_smul, Submodule.coe_zero, LinearMap.zero_apply,
          sub_eq_zero]
        exact (LinearMap.congr_fun φ.map_d x).symm⟩
    exact ⟨(kB0 _).mkQ z, rfl⟩

theorem kH0HomComplexEquiv_naturality_right (P : DifferentialGradedModule C)
    {W₁ W₂ : DifferentialGradedModule C} (u : W₁ ⟶ W₂) (z : kH0 (homComplex P W₁)) :
    kH0HomComplexEquiv P W₂ (kH0Map (homComplexMapRight P u) z) =
      kH0HomComplexEquiv P W₁ z ≫ (toHomotopyCategory C).map u := by
  induction z using Submodule.Quotient.induction_on with
  | _ z =>
    change (toHomotopyCategory C).map _ = (toHomotopyCategory C).map _ ≫ (toHomotopyCategory C).map u
    rw [← (toHomotopyCategory C).map_comp]
    rfl

theorem kH0HomComplexEquiv_naturality_left {P₁ P₂ : DifferentialGradedModule C} (φ : P₁ ⟶ P₂)
    (W : DifferentialGradedModule C) (z : kH0 (homComplex P₂ W)) :
    kH0HomComplexEquiv P₁ W (kH0Map (homComplexMapLeft φ W) z) =
      (toHomotopyCategory C).map φ ≫ kH0HomComplexEquiv P₂ W z := by
  induction z using Submodule.Quotient.induction_on with
  | _ z =>
    change (toHomotopyCategory C).map _ = (toHomotopyCategory C).map φ ≫ (toHomotopyCategory C).map _
    rw [← (toHomotopyCategory C).map_comp]
    rfl

/-! #### The left dg `C`-module `homDualLeft P = Hom^•_C(P, C)` -/

/-- Left multiplication by `a : C.A` on `P.M →ₗ[k] C.A`: `(a · f)(x) = a * f(x)`. -/
def homLeftSMul (P : DifferentialGradedModule C) (a : C.A) (f : P.M →ₗ[k] C.A) :
    P.M →ₗ[k] C.A where
  toFun x := a * f x
  map_add' x y := by rw [map_add, mul_add]
  map_smul' r x := by rw [map_smul, mul_smul_comm, RingHom.id_apply]

/-- The graded carrier `⨆ n, Hom^n_C(P, C)` as a `k`-submodule of `P.M →ₗ[k] C.A`. -/
def homDualCarrier (P : DifferentialGradedModule C) : Submodule k (P.M →ₗ[k] C.A) :=
  ⨆ n, homogeneousMapSubmodule C P (regularModule C) n

theorem homDualPiece_iSupIndep (P : DifferentialGradedModule C) :
    iSupIndep (homogeneousMapSubmodule C P (regularModule C)) := by
  rw [iSupIndep_def]
  intro n
  rw [Submodule.disjoint_def]
  intro f hfn hfne
  apply LinearMap.ext
  intro x
  induction x using DirectSum.Decomposition.inductionOn P.grading with
  | zero => exact map_zero f
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add, h₁, h₂, LinearMap.zero_apply, LinearMap.zero_apply, add_zero]
    rfl
  | @homogeneous i x =>
    have h1 : f x.val ∈ C.grading (i + n) := hfn.1 i x.val x.property
    have h2 : f x.val ∈ ⨆ m, ⨆ (_ : m ≠ i + n), C.grading m := by
      have haux : ∀ g ∈ ⨆ m, ⨆ (_ : m ≠ n), homogeneousMapSubmodule C P (regularModule C) m,
          g x.val ∈ ⨆ m, ⨆ (_ : m ≠ i + n), C.grading m := by
        intro g hg
        induction hg using Submodule.iSup_induction' with
        | mem m z hz =>
          by_cases hmn : m = n
          · rw [hmn] at hz
            simp only [ne_eq, not_true_eq_false, iSup_false, Submodule.mem_bot] at hz
            rw [hz]; exact Submodule.zero_mem _
          · rw [iSup_pos hmn] at hz
            exact Submodule.mem_iSup_of_mem (i + m)
              (Submodule.mem_iSup_of_mem (by omega) (hz.1 i x.val x.property))
        | zero => exact Submodule.zero_mem _
        | add g₁ g₂ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
      exact haux f hfne
    have hind := (DirectSum.Decomposition.isInternal C.grading).submodule_iSupIndep
    rw [iSupIndep_def] at hind
    exact (Submodule.disjoint_def.mp (hind (i + n))) (f x.val) h1 h2

theorem homLeftSMul_mem_piece (P : DifferentialGradedModule C) {m n : ℤ} {a : C.A}
    (ha : a ∈ C.grading m) {f : P.M →ₗ[k] C.A}
    (hf : f ∈ homogeneousMapSubmodule C P (regularModule C) n) :
    homLeftSMul P a f ∈ homogeneousMapSubmodule C P (regularModule C) (m + n) := by
  refine ⟨fun i x hx ↦ ?_, fun c x ↦ ?_⟩
  · change a * f x ∈ C.grading (i + (m + n))
    have h := SetLike.mul_mem_graded ha (hf.1 i x hx)
    simpa only [show m + (i + n) = i + (m + n) by omega] using h
  · change a * f (MulOpposite.op c • x) = a * f x * c
    rw [hf.2 c x]
    change a * (f x * c) = a * f x * c
    exact (mul_assoc a (f x) c).symm

theorem homLeftSMul_mem_carrier (P : DifferentialGradedModule C) (a : C.A) {f : P.M →ₗ[k] C.A}
    (hf : f ∈ homDualCarrier P) : homLeftSMul P a f ∈ homDualCarrier P := by
  induction a using DirectSum.Decomposition.inductionOn C.grading with
  | zero =>
    have : homLeftSMul P (0 : C.A) f = 0 := LinearMap.ext fun _ ↦ zero_mul _
    rw [this]; exact Submodule.zero_mem _
  | add a₁ a₂ h₁ h₂ =>
    have : homLeftSMul P (a₁ + a₂) f = homLeftSMul P a₁ f + homLeftSMul P a₂ f :=
      LinearMap.ext fun _ ↦ add_mul _ _ _
    rw [this]; exact Submodule.add_mem _ h₁ h₂
  | @homogeneous m a =>
    induction hf using Submodule.iSup_induction' with
    | mem n z hz =>
      exact Submodule.mem_iSup_of_mem (m + n) (homLeftSMul_mem_piece P a.property hz)
    | zero =>
      have : homLeftSMul P (a : C.A) 0 = 0 := LinearMap.ext fun _ ↦ mul_zero _
      rw [this]; exact Submodule.zero_mem _
    | add z₁ z₂ _ _ h₁ h₂ =>
      have : homLeftSMul P (a : C.A) (z₁ + z₂) = homLeftSMul P a z₁ + homLeftSMul P a z₂ :=
        LinearMap.ext fun _ ↦ mul_add _ _ _
      rw [this]; exact Submodule.add_mem _ h₁ h₂

/-- Left `C`-module structure on `↥(homDualCarrier P)`. -/
@[instance_reducible]
def homDualCarrierModule (P : DifferentialGradedModule C) : Module C.A ↥(homDualCarrier P) where
  smul a f := ⟨homLeftSMul P a f.val, homLeftSMul_mem_carrier P a f.property⟩
  one_smul f := Subtype.ext (LinearMap.ext fun x ↦ one_mul (f.val x))
  mul_smul a b f := Subtype.ext (LinearMap.ext fun x ↦ mul_assoc a b (f.val x))
  smul_zero _ := Subtype.ext (LinearMap.ext fun _ ↦ mul_zero _)
  smul_add _ _ _ := Subtype.ext (LinearMap.ext fun _ ↦ mul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (LinearMap.ext fun _ ↦ add_mul _ _ _)
  zero_smul _ := Subtype.ext (LinearMap.ext fun _ ↦ zero_mul _)

/-- Global differential on `P.M →ₗ[k] C.A`: `d(f) = C.d ∘ f + parity_C ∘ f ∘ P.d ∘ parity_P`. -/
def homDualD0 (P : DifferentialGradedModule C) : (P.M →ₗ[k] C.A) →ₗ[k] (P.M →ₗ[k] C.A) where
  toFun f := C.d.comp f + (DirectSum.parity C.grading).comp (f.comp (P.d.comp (DirectSum.parity P.grading)))
  map_add' f g := LinearMap.ext fun x ↦ by simp [map_add]; abel
  map_smul' r f := LinearMap.ext fun x ↦ by simp [map_smul, smul_add]

theorem homDualD0_eq_homogeneousMapDifferential (P : DifferentialGradedModule C) {n : ℤ}
    (f : HomogeneousMap C P (regularModule C) n) :
    homDualD0 P f.val = (homogeneousMapDifferential C f).val := by
  apply LinearMap.ext
  intro x
  induction x using DirectSum.Decomposition.inductionOn P.grading with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | @homogeneous i x =>
    simp only [homDualD0, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      LinearMap.comp_apply, homogeneousMapDifferential_val, LinearMap.sub_apply,
      LinearMap.smul_apply]
    rw [DirectSum.parity_apply_of_mem P.grading x.property, map_zsmul, map_zsmul, map_zsmul,
      DirectSum.parity_apply_of_mem C.grading (f.property.1 (i + 1) _ (P.d_mem i x.val x.property)),
      smul_smul]
    have hsign : (i.negOnePow : ℤ) * ((i + 1 + n).negOnePow : ℤ) = -(n.negOnePow : ℤ) := by
      have : i.negOnePow * (i + 1 + n).negOnePow = -n.negOnePow := by
        rw [show i + 1 + n = (i + n) + 1 by omega, Int.negOnePow_succ, mul_neg,
          Int.negOnePow_add, ← mul_assoc, Int.units_mul_self, one_mul]
      exact_mod_cast congrArg Units.val this
    rw [hsign, neg_smul, sub_eq_add_neg, ← Int.cast_smul_eq_zsmul k,
      DifferentialGraded.intCast_negOnePow]

theorem homDualD0_mem_piece (P : DifferentialGradedModule C) {n : ℤ} {f : P.M →ₗ[k] C.A}
    (hf : f ∈ homogeneousMapSubmodule C P (regularModule C) n) :
    homDualD0 P f ∈ homogeneousMapSubmodule C P (regularModule C) (n + 1) := by
  let f' : HomogeneousMap C P (regularModule C) n := ⟨f, hf⟩
  rw [homDualD0_eq_homogeneousMapDifferential P f']
  exact (homogeneousMapDifferential C f').property

theorem homDualD0_mem_carrier (P : DifferentialGradedModule C) {f : P.M →ₗ[k] C.A}
    (hf : f ∈ homDualCarrier P) : homDualD0 P f ∈ homDualCarrier P := by
  induction hf using Submodule.iSup_induction' with
  | mem n z hz => exact Submodule.mem_iSup_of_mem (n + 1) (homDualD0_mem_piece P hz)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add z₁ z₂ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂

theorem homDualD0_comp_self_of_mem (P : DifferentialGradedModule C) {f : P.M →ₗ[k] C.A}
    (hf : f ∈ homDualCarrier P) : homDualD0 P (homDualD0 P f) = 0 := by
  induction hf using Submodule.iSup_induction' with
  | mem n z hz =>
    rw [homDualD0_eq_homogeneousMapDifferential P ⟨z, hz⟩,
      homDualD0_eq_homogeneousMapDifferential P (homogeneousMapDifferential C ⟨z, hz⟩)]
    exact congrArg Subtype.val ((dgCategory C).d_d (⟨z, hz⟩ : HomogeneousMap C P (regularModule C) n))
  | zero => simp
  | add z₁ z₂ _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]

theorem homDualD0_leftSMul (P : DifferentialGradedModule C) {m : ℤ} {a : C.A}
    (ha : a ∈ C.grading m) (f : P.M →ₗ[k] C.A) :
    homDualD0 P (homLeftSMul P a f) =
      homLeftSMul P (C.d a) f + (m.negOnePow : ℤ) • homLeftSMul P a (homDualD0 P f) := by
  apply LinearMap.ext
  intro x
  simp only [homDualD0, homLeftSMul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.smul_apply]
  have hleib : C.d (a * f x) = C.d a * f x + (m.negOnePow : ℤ) • (a * C.d (f x)) := by
    have hf : ∀ y : C.A, C.d (a * y) = C.d a * y + (m.negOnePow : ℤ) • (a * C.d y) := by
      intro y
      induction y using DirectSum.Decomposition.inductionOn C.grading with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂, smul_add]; abel
      | @homogeneous q y => exact C.leibniz m q a y.val ha y.property
    exact hf (f x)
  rw [hleib, KDual.parity_mul, DirectSum.parity_apply_of_mem C.grading ha, smul_mul_assoc,
    mul_add, smul_add]
  abel

/-- The left differential graded `C`-module `P^∨ = Hom^•_C(P, C)`. -/
def homDualLeft (P : DifferentialGradedModule C) : DifferentialGraded.LeftModule C :=
  letI : Module C.A ↥(homDualCarrier P) := homDualCarrierModule P
  { M := ↥(homDualCarrier P)
    addCommGroup := inferInstance
    module := inferInstance
    amodule := homDualCarrierModule P
    isScalarTower := IsScalarTower.of_algebraMap_smul fun r f ↦ Subtype.ext (LinearMap.ext fun x ↦ by
      change algebraMap k C.A r * f.val x = r • f.val x
      rw [Algebra.smul_def])
    grading := Submodule.inducedGrading (homogeneousMapSubmodule C P (regularModule C))
      (homDualCarrier P)
    decomposition := Submodule.inducedGrading.decompositionOfEqISup
      (homogeneousMapSubmodule C P (regularModule C)) (homDualPiece_iSupIndep P)
      (homDualCarrier P) rfl
    smul_mem := fun _ _ _ _ ha hf ↦ Submodule.mem_inducedGrading.mpr
      (homLeftSMul_mem_piece P ha (Submodule.mem_inducedGrading.mp hf))
    d := LinearMap.restrict (homDualD0 P) (p := homDualCarrier P) (q := homDualCarrier P)
      (fun _ hf ↦ homDualD0_mem_carrier P hf)
    d_comp_d := LinearMap.ext fun f ↦ Subtype.ext (homDualD0_comp_self_of_mem P f.property)
    d_mem := fun _ _ hf ↦ Submodule.mem_inducedGrading.mpr
      (homDualD0_mem_piece P (Submodule.mem_inducedGrading.mp hf))
    leibniz := fun _ _ _ _ ha _ ↦ Subtype.ext (homDualD0_leftSMul P ha _) }

/-- Read an element of `homDualLeft P` as a `k`-linear map `P.M →ₗ[k] C.A`. -/
def homDualLeftVal {P : DifferentialGradedModule C} (f : (homDualLeft P).M) : P.M →ₗ[k] C.A :=
  f.val

/-- Identification of the degree-`n` piece of `homDualLeft P` with `HomogeneousMap C P C n`. -/
def homDualLeftGradingEquiv (P : DifferentialGradedModule C) (n : ℤ) :
    (homDualLeft P).grading n ≃ₗ[k] HomogeneousMap C P (regularModule C) n where
  toFun f := ⟨f.val.val, Submodule.mem_inducedGrading.mp f.property⟩
  invFun f := ⟨⟨f.val, Submodule.mem_iSup_of_mem n f.property⟩,
    Submodule.mem_inducedGrading.mpr f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Contravariant functoriality of `homDualLeft` on morphisms of right dg `C`-modules. -/
def homDualLeftMap {P₁ P₂ : DifferentialGradedModule C} (φ : P₁ ⟶ P₂) :
    homDualLeft P₂ ⟶ homDualLeft P₁ where
  toFun :=
    { toFun := fun f ↦ ⟨f.val.comp φ.toFun, by
        have hcomp : ∀ g ∈ homDualCarrier P₂, g.comp φ.toFun ∈ homDualCarrier P₁ := by
          intro g hg
          induction hg using Submodule.iSup_induction' with
          | mem n z hz =>
            exact Submodule.mem_iSup_of_mem n
              ⟨fun i x hx ↦ hz.1 i _ (φ.map_grading i x hx),
               fun a x ↦ by simp [φ.map_smul, hz.2 a]⟩
          | zero => exact Submodule.zero_mem _
          | add z₁ z₂ _ _ h₁ h₂ =>
            change z₁.comp φ.toFun + z₂.comp φ.toFun ∈ homDualCarrier P₁
            exact Submodule.add_mem _ h₁ h₂
        exact hcomp f.val f.property⟩
      map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl) }
  map_smul := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  map_grading := fun n f hf ↦ Submodule.mem_inducedGrading.mpr
    ⟨fun i x hx ↦ (Submodule.mem_inducedGrading.mp hf).1 i _ (φ.map_grading i x hx),
     fun a x ↦ by
       change f.val (φ.toFun (MulOpposite.op a • x)) = f.val (φ.toFun x) * a
       rw [φ.map_smul]
       exact (Submodule.mem_inducedGrading.mp hf).2 a (φ.toFun x)⟩
  map_d := LinearMap.ext fun f ↦ Subtype.ext (LinearMap.ext fun x ↦ by
    change (homDualD0 P₂ f.val) (φ.toFun x) = (homDualD0 P₁ (f.val.comp φ.toFun)) x
    simp only [homDualD0, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      LinearMap.comp_apply]
    have hpar : ∀ y : P₁.M, φ.toFun (DirectSum.parity P₁.grading y) =
        DirectSum.parity P₂.grading (φ.toFun y) := by
      intro y
      induction y using DirectSum.Decomposition.inductionOn P₁.grading with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | @homogeneous i y =>
        rw [DirectSum.parity_apply_of_mem P₁.grading y.property, map_zsmul,
          DirectSum.parity_apply_of_mem P₂.grading (φ.map_grading i y.val y.property)]
    have hφd := LinearMap.congr_fun φ.map_d (DirectSum.parity P₁.grading x)
    simp only [LinearMap.comp_apply] at hφd
    rw [← hpar x, ← hφd])

/-! ### Evaluation maps `evalHomComplex`, `evalDualHom`, and finite-cell bijectivity -/

/-- Every element of `homDualCarrier P` is right `C`-linear. -/
theorem homDualCarrier_map_smul {P : DifferentialGradedModule C} {f : P.M →ₗ[k] C.A}
    (hf : f ∈ homDualCarrier P) (a : C.A) (x : P.M) :
    f (MulOpposite.op a • x) = f x * a := by
  induction hf using Submodule.iSup_induction' with
  | mem _ z hz => exact hz.2 a x
  | zero => simp
  | add z₁ z₂ _ _ h₁ h₂ =>
    change z₁ (MulOpposite.op a • x) + z₂ (MulOpposite.op a • x) = (z₁ x + z₂ x) * a
    rw [h₁, h₂, add_mul]

/-- The left action of `C` on `dualBimodule k C` evaluated as a functional on `C`. -/
theorem dualBimodule_leftAction_apply {n q : ℤ} (a : C.grading n)
    (lam : (dualBimodule k C).rightModule.grading q) (y : C.A) :
    KDual.dualFun ((show (dualBimodule k C).rightModule.grading (q + n) from
      ((dualBimodule k C).leftAction.val.action n a).v q (q + n) (by omega) lam) :
      (dualBimodule k C).rightModule.M) y =
      KDual.dualFun lam.val (y * DirectSum.parity C.grading a.val) := by
  have h := DifferentialGraded.LeftModule.leftAction_apply C (KDual.dualLeftModule k C)
    _ (Iso.refl _) n q a lam
  exact congrArg (fun z : (dualBimodule k C).rightModule.M ↦ KDual.dualFun z y)
    (congrArg Subtype.val h)

/-- Helper: the degree-`n` homogeneous map `P ⟶ W` associated to `w ∈ W^p` and `f ∈ (P^∨)^q`. -/
def evalHomComplexElem (P W : DifferentialGradedModule C) {p q n : ℤ} (h : p + q = n)
    (w : W.grading p) (f : (homDualLeft P).grading q) : HomogeneousMap C P W n :=
  ⟨{ toFun := fun x ↦ MulOpposite.op (f.val.val x) • w.val
     map_add' := fun x₁ x₂ ↦ by rw [map_add, MulOpposite.op_add, add_smul]
     map_smul' := fun r x ↦ by
       simp only [map_smul, RingHom.id_apply]
       have hsm : r • f.val.val x = f.val.val x * algebraMap k C.A r := by
         rw [Algebra.smul_def, Algebra.commutes]
       rw [hsm, MulOpposite.op_mul, mul_smul]
       change algebraMap k C.Aᵐᵒᵖ r • (MulOpposite.op (f.val.val x) • w.val) = _
       rw [IsScalarTower.algebraMap_smul C.Aᵐᵒᵖ] },
   fun i x hx ↦ by
     change MulOpposite.op (f.val.val x) • w.val ∈ W.grading (i + n)
     have hfx : f.val.val x ∈ C.grading (i + q) :=
       (Submodule.mem_inducedGrading.mp f.property).1 i x hx
     have hm := W.smul_mem p (i + q) w.val (f.val.val x) w.property hfx
     simpa only [show p + (i + q) = i + n by omega] using hm,
   fun a x ↦ by
     change MulOpposite.op (f.val.val (MulOpposite.op a • x)) • w.val =
       MulOpposite.op a • (MulOpposite.op (f.val.val x) • w.val)
     rw [(Submodule.mem_inducedGrading.mp f.property).2 a x]
     change MulOpposite.op (f.val.val x * a) • w.val =
       MulOpposite.op a • (MulOpposite.op (f.val.val x) • w.val)
     rw [MulOpposite.op_mul, mul_smul]⟩

@[simp] theorem evalHomComplexElem_apply (P W : DifferentialGradedModule C) {p q n : ℤ}
    (h : p + q = n) (w : W.grading p) (f : (homDualLeft P).grading q) (x : P.M) :
    (evalHomComplexElem P W h w f).val x = MulOpposite.op (f.val.val x) • w.val := rfl

/-- The canonical cochain map `evalHomComplex P W : W ⊗_C P^∨ ⟶ Hom^•_C(P, W)`. -/
def evalHomComplexBilinear (P W : DifferentialGradedModule C) :
    DifferentialGraded.BalancedBilinear W (homDualLeft P) (homComplex P W) where
  map p q n h :=
    { toFun := fun w ↦
        { toFun := fun f ↦ evalHomComplexElem P W h w f
          map_add' := fun f₁ f₂ ↦ Subtype.ext (LinearMap.ext fun x ↦ by
            simp only [evalHomComplexElem_apply, Submodule.coe_add, LinearMap.add_apply]
            change MulOpposite.op (f₁.val.val x + f₂.val.val x) • w.val =
              MulOpposite.op (f₁.val.val x) • w.val + MulOpposite.op (f₂.val.val x) • w.val
            rw [MulOpposite.op_add, add_smul])
          map_smul' := fun r f ↦ Subtype.ext (LinearMap.ext fun x ↦ by
            simp only [evalHomComplexElem_apply, Submodule.coe_smul_of_tower, LinearMap.smul_apply,
              RingHom.id_apply]
            change MulOpposite.op (r • f.val.val x) • w.val =
              r • (MulOpposite.op (f.val.val x) • w.val)
            have hsm : r • f.val.val x = f.val.val x * algebraMap k C.A r := by
              rw [Algebra.smul_def, Algebra.commutes]
            rw [hsm, MulOpposite.op_mul, mul_smul]
            change algebraMap k C.Aᵐᵒᵖ r • (MulOpposite.op (f.val.val x) • w.val) = _
            rw [IsScalarTower.algebraMap_smul C.Aᵐᵒᵖ]) }
      map_add' := fun w₁ w₂ ↦ LinearMap.ext fun f ↦ Subtype.ext (LinearMap.ext fun x ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, evalHomComplexElem_apply,
          Submodule.coe_add, LinearMap.add_apply]
        rw [smul_add])
      map_smul' := fun r w ↦ LinearMap.ext fun f ↦ Subtype.ext (LinearMap.ext fun x ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, evalHomComplexElem_apply,
          Submodule.coe_smul_of_tower, LinearMap.smul_apply, RingHom.id_apply]
        rw [smul_comm]) }
  balance p i q n _ _ w a f := Subtype.ext (LinearMap.ext fun x ↦ by
    change MulOpposite.op (f.val.val x) • (MulOpposite.op (a : C.A) • w.val) =
      MulOpposite.op (a.val * f.val.val x) • w.val
    rw [MulOpposite.op_mul, mul_smul])
  map_d p q n hpq w f := Subtype.ext (LinearMap.ext fun x ↦ by
    let g0 : HomogeneousMap C P W n := evalHomComplexElem P W hpq w f
    change (((homComplex P W).d n (n + 1)).hom g0).val x =
      (evalHomComplexElem P W (n := n + 1) (by omega) ⟨W.d w.val, W.d_mem p w.val w.property⟩ f +
        (p.negOnePow : ℤ) • evalHomComplexElem P W (n := n + 1) (by omega) w
          ⟨(homDualLeft P).d f.val, (homDualLeft P).d_mem q f.val f.property⟩).val x
    rw [homComplex_d_apply P W n g0]
    induction x using DirectSum.Decomposition.inductionOn P.grading with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | @homogeneous r x =>
      have hfx : f.val.val x.val ∈ C.grading (r + q) :=
        (Submodule.mem_inducedGrading.mp f.property).1 r x.val x.property
      have hleib := W.leibniz p (r + q) w.val (f.val.val x.val) w.property hfx
      have hdf : ((homDualLeft P).d f.val).val =
          (homogeneousMapDifferential C (homDualLeftGradingEquiv P q f)).val :=
        homDualD0_eq_homogeneousMapDifferential P (homDualLeftGradingEquiv P q f)
      have hdfx : ((homDualLeft P).d f.val).val x.val =
          C.d (f.val.val x.val) - DifferentialGraded.gradedSign k q • f.val.val (P.d x.val) := by
        rw [hdf]
        rfl
      change W.d (MulOpposite.op (f.val.val x.val) • w.val) -
          DifferentialGraded.gradedSign k n • (MulOpposite.op (f.val.val (P.d x.val)) • w.val) =
        MulOpposite.op (f.val.val x.val) • W.d w.val +
          (p.negOnePow : ℤ) • (MulOpposite.op (((homDualLeft P).d f.val).val x.val) • w.val)
      rw [hleib, hdfx, MulOpposite.op_sub, sub_smul, smul_sub]
      have hsign : (p.negOnePow : ℤ) •
          (MulOpposite.op (DifferentialGraded.gradedSign k q • f.val.val (P.d x.val)) • w.val) =
          DifferentialGraded.gradedSign k n • (MulOpposite.op (f.val.val (P.d x.val)) • w.val) := by
        have h1 : MulOpposite.op (DifferentialGraded.gradedSign k q • f.val.val (P.d x.val)) • w.val =
            DifferentialGraded.gradedSign k q • (MulOpposite.op (f.val.val (P.d x.val)) • w.val) := by
          have hsm : DifferentialGraded.gradedSign k q • f.val.val (P.d x.val) =
              f.val.val (P.d x.val) * algebraMap k C.A (DifferentialGraded.gradedSign k q) := by
            rw [Algebra.smul_def, Algebra.commutes]
          rw [hsm, MulOpposite.op_mul, mul_smul]
          change algebraMap k C.Aᵐᵒᵖ (DifferentialGraded.gradedSign k q) •
              (MulOpposite.op (f.val.val (P.d x.val)) • w.val) = _
          rw [IsScalarTower.algebraMap_smul C.Aᵐᵒᵖ]
        rw [h1, ← Int.cast_smul_eq_zsmul k, DifferentialGraded.intCast_negOnePow, smul_smul,
          ← DifferentialGraded.gradedSign_add, hpq]
      rw [hsign, add_sub_assoc])

/-- The canonical cochain map `W ⊗_C P^∨ ⟶ Hom^•_C(P, W)`. -/
def evalHomComplex (P W : DifferentialGradedModule C) :
    DifferentialGraded.tensorComplex W (homDualLeft P) ⟶ homComplex P W :=
  DifferentialGraded.tensorDesc W (homDualLeft P) (homComplex P W) (evalHomComplexBilinear P W)

theorem evalHomComplex_tmul (P W : DifferentialGradedModule C) (p q n : ℤ) (hpq : p + q = n)
    (w : W.grading p) (f : (homDualLeft P).grading q) (x : P.M) :
    (((evalHomComplex P W).f n).hom
      ((DifferentialGraded.tensorTmul W (homDualLeft P)).map p q n hpq w f)).val x =
      MulOpposite.op (f.val.val x) • w.val := by
  have h := DifferentialGraded.tensorDesc_apply W (homDualLeft P) (homComplex P W)
    (evalHomComplexBilinear P W) p q n hpq w f
  exact (congrArg (fun g : HomogeneousMap C P W n ↦ g.val x) h).trans
    (evalHomComplexElem_apply P W hpq w f x)

theorem evalHomComplex_naturality_right (P : DifferentialGradedModule C)
    {W₁ W₂ : DifferentialGradedModule C} (u : W₁ ⟶ W₂) :
    tensorComplexMapLeft u (homDualLeft P) ≫ evalHomComplex P W₂ =
      evalHomComplex P W₁ ≫ homComplexMapRight P u := by
  refine DifferentialGraded.tensorComplex_hom_ext W₁ (homDualLeft P) fun p q n hpq w f ↦ ?_
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (((evalHomComplex P W₂).f n).hom
      (((tensorComplexMapLeft u (homDualLeft P)).f n).hom
        ((DifferentialGraded.tensorTmul W₁ (homDualLeft P)).map p q n hpq w f))).val x =
    u.toFun ((((evalHomComplex P W₁).f n).hom
      ((DifferentialGraded.tensorTmul W₁ (homDualLeft P)).map p q n hpq w f)).val x)
  rw [tensorComplexMapLeft_tmul, evalHomComplex_tmul, evalHomComplex_tmul, u.map_smul]
  rfl

theorem evalHomComplex_naturality_left {P₁ P₂ : DifferentialGradedModule C} (φ : P₁ ⟶ P₂)
    (W : DifferentialGradedModule C) :
    tensorComplexMapRight W (homDualLeftMap φ) ≫ evalHomComplex P₁ W =
      evalHomComplex P₂ W ≫ homComplexMapLeft φ W := by
  refine DifferentialGraded.tensorComplex_hom_ext W (homDualLeft P₂) fun p q n hpq w f ↦ ?_
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (((evalHomComplex P₁ W).f n).hom
      (((tensorComplexMapRight W (homDualLeftMap φ)).f n).hom
        ((DifferentialGraded.tensorTmul W (homDualLeft P₂)).map p q n hpq w f))).val x =
    ((((evalHomComplex P₂ W).f n).hom
      ((DifferentialGraded.tensorTmul W (homDualLeft P₂)).map p q n hpq w f)).val (φ.toFun x))
  rw [tensorComplexMapRight_tmul, evalHomComplex_tmul, evalHomComplex_tmul]
  rfl

/-- Balanced bilinear map `P × DC → kDualLeft (homDualLeft P)` sending
`(x, λ) ↦ (f ↦ λ(f(parity x)))`. -/
def evalDualHomFun (P : DifferentialGradedModule C) (x : P.M)
    (lam : (dualBimodule k C).rightModule.M) : Module.Dual k (homDualLeft P).M where
  toFun f := KDual.dualFun lam (f.val (DirectSum.parity P.grading x))
  map_add' f₁ f₂ := by
    change KDual.dualFun lam (f₁.val _ + f₂.val _) = _
    rw [map_add]
  map_smul' r f := by
    change KDual.dualFun lam (r • f.val _) = r • _
    rw [map_smul]

theorem evalDualHomFun_mem_dualPiece (P : DifferentialGradedModule C) {p q : ℤ} {x : P.M}
    (hx : x ∈ P.grading p) {lam : (dualBimodule k C).rightModule.M}
    (hlam : lam ∈ (dualBimodule k C).rightModule.grading q) :
    evalDualHomFun P x lam ∈ KDual.dualPiece (homDualLeft P) (p + q) := by
  intro m hm f hf
  change KDual.dualFun lam (f.val (DirectSum.parity P.grading x)) = 0
  rw [DirectSum.parity_apply_of_mem P.grading hx, map_zsmul, map_zsmul]
  have hfx : f.val x ∈ C.grading (p + m) := (Submodule.mem_inducedGrading.mp hf).1 p x hx
  have h0 : KDual.dualFun lam (f.val x) = 0 :=
    (KDual.mem_kDualLeft_grading.mp hlam) (p + m) (by omega) (f.val x) hfx
  rw [h0, smul_zero]

theorem evalDualHomFun_mem_dualCarrier (P : DifferentialGradedModule C) (x : P.M)
    (lam : (dualBimodule k C).rightModule.M) :
    evalDualHomFun P x lam ∈ KDual.dualCarrier (homDualLeft P) := by
  induction x using DirectSum.Decomposition.inductionOn P.grading with
  | zero =>
    have : evalDualHomFun P 0 lam = 0 := LinearMap.ext fun _ ↦ by
      simp [evalDualHomFun]
    rw [this]; exact Submodule.zero_mem _
  | add x₁ x₂ h₁ h₂ =>
    have : evalDualHomFun P (x₁ + x₂) lam = evalDualHomFun P x₁ lam + evalDualHomFun P x₂ lam :=
      LinearMap.ext fun _ ↦ by simp [evalDualHomFun]
    rw [this]; exact Submodule.add_mem _ h₁ h₂
  | @homogeneous p x =>
    induction lam using DirectSum.Decomposition.inductionOn (dualBimodule k C).rightModule.grading with
    | zero =>
      have : evalDualHomFun P x.val 0 = 0 := LinearMap.ext fun _ ↦ rfl
      rw [this]; exact Submodule.zero_mem _
    | add l₁ l₂ h₁ h₂ =>
      have : evalDualHomFun P x.val (l₁ + l₂) =
          evalDualHomFun P x.val l₁ + evalDualHomFun P x.val l₂ :=
        LinearMap.ext fun _ ↦ rfl
      rw [this]; exact Submodule.add_mem _ h₁ h₂
    | @homogeneous q lam =>
      exact Submodule.mem_iSup_of_mem (p + q)
        (evalDualHomFun_mem_dualPiece P x.property lam.property)

def evalDualHomBilinear (P : DifferentialGradedModule C) :
    DifferentialGraded.Bimodule.BalancedBilinearMap P (dualBimodule k C)
      (KDual.kDualLeft k (homDualLeft P)) where
  toLinearMap :=
    { toFun := fun x ↦
        { toFun := fun lam ↦ ⟨evalDualHomFun P x lam, evalDualHomFun_mem_dualCarrier P x lam⟩
          map_add' := fun _ _ ↦ KDual.dualFun_injective (LinearMap.ext fun _ ↦ rfl)
          map_smul' := fun _ _ ↦ KDual.dualFun_injective (LinearMap.ext fun _ ↦ rfl) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun l ↦ KDual.dualFun_injective (LinearMap.ext fun f ↦ by
        change KDual.dualFun l (f.val (DirectSum.parity P.grading (x₁ + x₂))) = _
        simp [map_add]; rfl)
      map_smul' := fun r x ↦ LinearMap.ext fun l ↦ KDual.dualFun_injective (LinearMap.ext fun f ↦ by
        change KDual.dualFun l (f.val (DirectSum.parity P.grading (r • x))) =
          r • KDual.dualFun l (f.val (DirectSum.parity P.grading x))
        simp [map_smul]) }
  map_grading p q x lam :=
    KDual.mem_kDualLeft_grading.mpr (evalDualHomFun_mem_dualPiece P x.property lam.property)
  map_d p x lam := KDual.dualFun_injective (LinearMap.ext fun f ↦ by
    induction f using DirectSum.Decomposition.inductionOn (homDualLeft P).grading with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | @homogeneous r f =>
      let z0 : (KDual.kDualLeft k (homDualLeft P)).M :=
        ⟨evalDualHomFun P x.val lam, evalDualHomFun_mem_dualCarrier P x.val lam⟩
      let z1 : (KDual.kDualLeft k (homDualLeft P)).M :=
        ⟨evalDualHomFun P (P.d x.val) lam, evalDualHomFun_mem_dualCarrier P (P.d x.val) lam⟩
      let z2 : (KDual.kDualLeft k (homDualLeft P)).M :=
        ⟨evalDualHomFun P x.val ((dualBimodule k C).rightModule.d lam),
          evalDualHomFun_mem_dualCarrier P x.val ((dualBimodule k C).rightModule.d lam)⟩
      change KDual.dualFun ((KDual.kDualLeft k (homDualLeft P)).d z0) f.val =
        KDual.dualFun z1 f.val + (p.negOnePow : ℤ) • KDual.dualFun z2 f.val
      rw [KDual.dualFun_d, KDual.dualD0_apply,
        DifferentialGraded.LeftModule.signedDifferential_apply_mem (homDualLeft P) f.property,
        map_zsmul]
      let lam' : (KDual.kDualLeft k (DifferentialGraded.LeftModule.regular C)).M := lam
      change (r.negOnePow : ℤ) • KDual.dualFun lam'
          (((homDualLeft P).d f.val).val (DirectSum.parity P.grading x.val)) =
        KDual.dualFun lam' (f.val.val (DirectSum.parity P.grading (P.d x.val))) +
        (p.negOnePow : ℤ) • KDual.dualFun ((KDual.kDualLeft k (DifferentialGraded.LeftModule.regular C)).d lam')
          (f.val.val (DirectSum.parity P.grading x.val))
      rw [DirectSum.parity_apply_of_mem P.grading x.property,
        DirectSum.parity_apply_of_mem P.grading (P.d_mem p x.val x.property),
        map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
        KDual.dualFun_d, KDual.dualD0_apply, map_zsmul,
        DifferentialGraded.LeftModule.signedDifferential_apply_mem
          (DifferentialGraded.LeftModule.regular C)
          ((Submodule.mem_inducedGrading.mp f.property).1 p x.val x.property),
        map_zsmul, map_zsmul]
      have hdf : ((homDualLeft P).d f.val).val x.val =
          C.d (f.val.val x.val) - DifferentialGraded.gradedSign k r • f.val.val (P.d x.val) := by
        change (homDualD0 P (homDualLeftGradingEquiv P r f).val) x.val = _
        rw [homDualD0_eq_homogeneousMapDifferential P (homDualLeftGradingEquiv P r f)]
        rfl
      rw [hdf, map_sub, map_smul, smul_sub, smul_sub]
      change (r.negOnePow : ℤ) • ((p.negOnePow : ℤ) • KDual.dualFun lam' (C.d (f.val.val x.val))) -
          (r.negOnePow : ℤ) • ((p.negOnePow : ℤ) •
            (DifferentialGraded.gradedSign k r • KDual.dualFun lam' (f.val.val (P.d x.val)))) =
        ((p + 1).negOnePow : ℤ) • KDual.dualFun lam' (f.val.val (P.d x.val)) +
        (p.negOnePow : ℤ) • ((p.negOnePow : ℤ) •
          (((p + r).negOnePow : ℤ) • KDual.dualFun lam' (C.d (f.val.val x.val))))
      have ht1 : (r.negOnePow : ℤ) • ((p.negOnePow : ℤ) • KDual.dualFun lam' (C.d (f.val.val x.val))) =
          (p.negOnePow : ℤ) • ((p.negOnePow : ℤ) •
            (((p + r).negOnePow : ℤ) • KDual.dualFun lam' (C.d (f.val.val x.val)))) := by
        rw [smul_smul, smul_smul, smul_smul]
        congr 1
        have h : r.negOnePow * p.negOnePow = p.negOnePow * p.negOnePow * (p + r).negOnePow := by
          rw [Int.units_mul_self, one_mul, Int.negOnePow_add, mul_comm]
        exact_mod_cast congrArg Units.val h
      have ht2 : -((r.negOnePow : ℤ) • ((p.negOnePow : ℤ) •
            (DifferentialGraded.gradedSign k r • KDual.dualFun lam' (f.val.val (P.d x.val))))) =
          ((p + 1).negOnePow : ℤ) • KDual.dualFun lam' (f.val.val (P.d x.val)) := by
        rw [← Int.cast_smul_eq_zsmul k, ← Int.cast_smul_eq_zsmul k, ← Int.cast_smul_eq_zsmul k,
          ← DifferentialGraded.intCast_negOnePow, smul_smul, smul_smul, ← neg_smul]
        congr 1
        have h : -(r.negOnePow * p.negOnePow * r.negOnePow) = (p + 1).negOnePow := by
          rw [mul_comm r.negOnePow p.negOnePow, mul_assoc, Int.units_mul_self, mul_one,
            Int.negOnePow_succ]
        have h' : (-((r.negOnePow : ℤ) * (p.negOnePow : ℤ) * (r.negOnePow : ℤ)) : ℤ) =
            ((p + 1).negOnePow : ℤ) := by
          exact_mod_cast congrArg Units.val h
        simpa only [Int.cast_neg, Int.cast_mul] using congrArg (Int.cast (R := k)) h'
      rw [sub_eq_add_neg, ht1, ht2, add_comm])
  balance p q n x lam a := KDual.dualFun_injective (LinearMap.ext fun f ↦ by
    change KDual.dualFun lam.val (f.val (DirectSum.parity P.grading (MulOpposite.op a.val • x.val))) =
      KDual.dualFun ((show (dualBimodule k C).rightModule.grading (q + n) from
        ((dualBimodule k C).leftAction.val.action n a).v q (q + n) (by omega) lam) :
        (dualBimodule k C).rightModule.M) (f.val (DirectSum.parity P.grading x.val))
    rw [dualBimodule_leftAction_apply,
      DirectSum.parity_apply_of_mem P.grading (P.smul_mem p n x.val a.val x.property a.property),
      DirectSum.parity_apply_of_mem P.grading x.property,
      DirectSum.parity_apply_of_mem C.grading a.property,
      map_zsmul, map_zsmul, homDualCarrier_map_smul f.property,
      map_zsmul, smul_mul_assoc, mul_smul_comm, map_zsmul, map_zsmul, smul_smul]
    have hsign : ((p + n).negOnePow : ℤ) = (p.negOnePow : ℤ) * (n.negOnePow : ℤ) := by
      exact_mod_cast congrArg Units.val (Int.negOnePow_add p n)
    rw [hsign, mul_comm])
  map_right x lam b := KDual.dualFun_injective (LinearMap.ext fun f ↦ by
    let lam' : (KDual.kDualLeft k (DifferentialGraded.LeftModule.regular C)).M := lam
    let z : (KDual.kDualLeft k (homDualLeft P)).M :=
      ⟨evalDualHomFun P x lam, evalDualHomFun_mem_dualCarrier P x lam⟩
    change KDual.dualFun (MulOpposite.op b • lam') (f.val (DirectSum.parity P.grading x)) =
      KDual.dualFun (MulOpposite.op b • z) f
    rw [KDual.dualFun_op_smul, KDual.dualFun_op_smul]
    rfl)

/-- The canonical morphism `P ⊗_C DC ⟶ kDualLeft k (homDualLeft P)` of right dg `C`-modules. -/
def evalDualHom (P : DifferentialGradedModule C) :
    DifferentialGraded.Bimodule.tensorObj' (dualBimodule k C) P ⟶
      KDual.kDualLeft k (homDualLeft P) :=
  ((DifferentialGraded.Bimodule.tensorDGFunctor (dualBimodule k C)).universal P
    (KDual.kDualLeft k (homDualLeft P)) (evalDualHomBilinear P)).choose

theorem evalDualHom_pure (P : DifferentialGradedModule C) (x : P.M)
    (lam : (dualBimodule k C).rightModule.M) (f : (homDualLeft P).M) :
    KDual.dualFun ((evalDualHom P).toFun
      (((DifferentialGraded.Bimodule.tensorDGFunctor (dualBimodule k C)).pure P).toLinearMap x lam))
      f = KDual.dualFun lam (f.val (DirectSum.parity P.grading x)) := by
  unfold evalDualHom
  have h := ((DifferentialGraded.Bimodule.tensorDGFunctor (dualBimodule k C)).universal P
    (KDual.kDualLeft k (homDualLeft P)) (evalDualHomBilinear P)).choose_spec.1 x lam
  exact (congrArg (fun z : (KDual.kDualLeft k (homDualLeft P)).M ↦ KDual.dualFun z f) h).trans rfl

theorem evalDualHom_naturality {P₁ P₂ : DifferentialGradedModule C} (φ : P₁ ⟶ P₂) :
    (DifferentialGraded.Bimodule.tensorCompFunctor (dualBimodule k C)).map φ ≫ evalDualHom P₂ =
      evalDualHom P₁ ≫ kDualLeftMap (homDualLeftMap φ) := by
  refine DifferentialGraded.Bimodule.tensorObj_hom_ext' (dualBimodule k C) P₁ _ _ fun x lam ↦ ?_
  apply KDual.dualFun_injective
  apply LinearMap.ext
  intro f
  change KDual.dualFun ((evalDualHom P₂).toFun
      (((DifferentialGraded.Bimodule.tensorCompFunctor (dualBimodule k C)).map φ).toFun
        (((DifferentialGraded.Bimodule.tensorDGFunctor (dualBimodule k C)).pure P₁).toLinearMap x lam)))
      f =
    KDual.dualFun ((kDualLeftMap (homDualLeftMap φ)).toFun ((evalDualHom P₁).toFun
      (((DifferentialGraded.Bimodule.tensorDGFunctor (dualBimodule k C)).pure P₁).toLinearMap x lam))) f
  rw [DifferentialGraded.Bimodule.tensorCompFunctor_map_pure', evalDualHom_pure,
    dualFun_kDualLeftMap, evalDualHom_pure]
  have hpar : ∀ y : P₁.M, DirectSum.parity P₂.grading (φ.toFun y) =
      φ.toFun (DirectSum.parity P₁.grading y) := by
    intro y
    induction y using DirectSum.Decomposition.inductionOn P₁.grading with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | @homogeneous i y =>
      rw [DirectSum.parity_apply_of_mem P₁.grading y.property, map_zsmul,
        DirectSum.parity_apply_of_mem P₂.grading (φ.map_grading i y.val y.property)]
  rw [hpar x]
  rfl

end DualPairing

end GorensteinSymmetry.Part5
