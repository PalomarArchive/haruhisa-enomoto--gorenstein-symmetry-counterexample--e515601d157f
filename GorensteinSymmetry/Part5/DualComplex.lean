module

public import GorensteinSymmetry.Part5.DualModule

/-! # Maps to a graded dual and duality on degree-zero cohomology -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule
open scoped DirectSum ZeroObject TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part5

universe u

/-! ### Concrete degree-zero cohomology `kH0` and its `k`-dual -/

namespace DualPairing

attribute [local instance] DifferentialGraded.tensorRawAddCommGroup
attribute [local instance 2000] DifferentialGraded.tensorRawAddCommMonoid
attribute [local instance] KDual.dualModule KDual.dualIsScalarTower

variable {k : Type u} [Field k]

/-- Degree-zero cocycles of a cochain complex of `k`-vector spaces. -/
def kZ0 (X : CochainComplex (ModuleCat.{u} k) ℤ) : Submodule k (X.X 0) :=
  LinearMap.ker (X.d 0 1).hom

/-- Degree-zero coboundaries inside `kZ0 X`. -/
def kB0 (X : CochainComplex (ModuleCat.{u} k) ℤ) : Submodule k (kZ0 X) :=
  LinearMap.range <| (X.d (-1) 0).hom.codRestrict (kZ0 X) fun x ↦ by
    change (X.d 0 1).hom ((X.d (-1) 0).hom x) = 0
    have h : ((X.d (-1) 0 ≫ X.d 0 1).hom) x = (0 : X.X (-1) ⟶ X.X 1).hom x :=
      congrArg (fun g : X.X (-1) ⟶ X.X 1 ↦ g.hom x) (X.d_comp_d (-1) 0 1)
    exact h

/-- Concrete degree-zero cohomology `Z^0(X) / B^0(X)` as a `k`-vector space. -/
abbrev kH0 (X : CochainComplex (ModuleCat.{u} k) ℤ) : Type u :=
  (kZ0 X) ⧸ (kB0 X)

/-- Functoriality of `kH0` on cochain maps. -/
def kH0Map {X Y : CochainComplex (ModuleCat.{u} k) ℤ} (f : X ⟶ Y) :
    kH0 X →ₗ[k] kH0 Y :=
  Submodule.mapQ (kB0 X) (kB0 Y)
    (((f.f 0).hom.comp (kZ0 X).subtype).codRestrict (kZ0 Y) fun z ↦ by
      change (Y.d 0 1).hom ((f.f 0).hom z.val) = 0
      have hc : (Y.d 0 1).hom ((f.f 0).hom z.val) = (f.f 1).hom ((X.d 0 1).hom z.val) :=
        congrArg (fun g : X.X 0 ⟶ Y.X 1 ↦ g.hom z.val) (f.comm 0 1)
      rw [hc, LinearMap.mem_ker.mp z.property, map_zero])
    (by
      rintro z ⟨x, hx⟩
      refine ⟨(f.f (-1)).hom x, Subtype.ext ?_⟩
      change (Y.d (-1) 0).hom ((f.f (-1)).hom x) = (f.f 0).hom z.val
      have hx' : (X.d (-1) 0).hom x = z.val := congrArg Subtype.val hx
      have hc : (Y.d (-1) 0).hom ((f.f (-1)).hom x) = (f.f 0).hom ((X.d (-1) 0).hom x) :=
        congrArg (fun g : X.X (-1) ⟶ Y.X 0 ↦ g.hom x) (f.comm (-1) 0)
      rw [hc, hx'])

@[simp] theorem kH0Map_mkQ {X Y : CochainComplex (ModuleCat.{u} k) ℤ} (f : X ⟶ Y) (z : kZ0 X) :
    kH0Map f ((kB0 X).mkQ z) =
      (kB0 Y).mkQ ⟨(f.f 0).hom z.val, by
        change (Y.d 0 1).hom ((f.f 0).hom z.val) = 0
        have hc : (Y.d 0 1).hom ((f.f 0).hom z.val) = (f.f 1).hom ((X.d 0 1).hom z.val) :=
          congrArg (fun g : X.X 0 ⟶ Y.X 1 ↦ g.hom z.val) (f.comm 0 1)
        rw [hc, LinearMap.mem_ker.mp z.property, map_zero]⟩ := rfl

theorem kH0Map_id (X : CochainComplex (ModuleCat.{u} k) ℤ) :
    kH0Map (𝟙 X) = LinearMap.id := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun z ↦ ?_)
  change kH0Map (𝟙 X) ((kB0 X).mkQ z) = (kB0 X).mkQ z
  rw [kH0Map_mkQ]
  rfl

theorem kH0Map_comp {X Y Z : CochainComplex (ModuleCat.{u} k) ℤ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    kH0Map (f ≫ g) = (kH0Map g).comp (kH0Map f) := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun z ↦ ?_)
  change kH0Map (f ≫ g) ((kB0 X).mkQ z) = kH0Map g (kH0Map f ((kB0 X).mkQ z))
  rw [kH0Map_mkQ, kH0Map_mkQ, kH0Map_mkQ]
  rfl

/-- A degreewise bijective cochain map induces a `k`-linear equivalence on `kH0`. -/
def kH0EquivOfBijective {X Y : CochainComplex (ModuleCat.{u} k) ℤ} (f : X ⟶ Y)
    (hf : ∀ n : ℤ, Function.Bijective (f.f n).hom) :
    kH0 X ≃ₗ[k] kH0 Y := by
  have hIso : ∀ n : ℤ, IsIso (f.f n) := fun n ↦
    (ConcreteCategory.isIso_iff_bijective (f.f n)).mpr (hf n)
  let e : X ≅ Y := HomologicalComplex.Hom.isoOfComponents (fun n ↦ asIso (f.f n)) (fun i j _ ↦ by
    simp)
  have he : e.hom = f := by ext n : 2; rfl
  refine LinearEquiv.ofLinearMap (kH0Map f) (kH0Map e.inv) ?_ ?_
  · rw [← kH0Map_comp, ← he, e.inv_hom_id, kH0Map_id]
  · rw [← kH0Map_comp, ← he, e.hom_inv_id, kH0Map_id]

@[simp] theorem kH0EquivOfBijective_apply {X Y : CochainComplex (ModuleCat.{u} k) ℤ} (f : X ⟶ Y)
    (hf : ∀ n : ℤ, Function.Bijective (f.f n).hom) (z : kH0 X) :
    kH0EquivOfBijective f hf z = kH0Map f z := rfl

/-- Over a field `k`, a linear functional `f : V →ₗ[k] k` vanishing on `ker g` factors through
`g : V →ₗ[k] W`. -/
theorem exists_factor_through_of_ker_le {V W : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (g : V →ₗ[k] W) (f : V →ₗ[k] k)
    (h : LinearMap.ker g ≤ LinearMap.ker f) :
    ∃ η : W →ₗ[k] k, f = η.comp g := by
  let fBar : (V ⧸ LinearMap.ker g) →ₗ[k] k := Submodule.liftQ (LinearMap.ker g) f h
  let fRange : LinearMap.range g →ₗ[k] k := fBar.comp g.quotKerEquivRange.symm.toLinearMap
  obtain ⟨η, hη⟩ := LinearMap.exists_extend fRange
  refine ⟨η, LinearMap.ext fun v ↦ ?_⟩
  have h1 := LinearMap.congr_fun hη ⟨g v, v, rfl⟩
  simp only [LinearMap.comp_apply, Submodule.coe_subtype] at h1
  rw [LinearMap.comp_apply, h1]
  change f v = fBar (g.quotKerEquivRange.symm ⟨g v, v, rfl⟩)
  have h2 : g.quotKerEquivRange.symm ⟨g v, v, rfl⟩ = (LinearMap.ker g).mkQ v := by
    apply g.quotKerEquivRange.injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [h2]
  rfl

/-- Over a field `k`, every functional `α : Dual_k (kH0 X)` extends to a linear functional on
`X.X 0` vanishing on `im(X.d (-1) 0)`. -/
theorem dualKH0_exists_lift (X : CochainComplex (ModuleCat.{u} k) ℤ)
    (α : Module.Dual k (kH0 X)) :
    ∃ f : X.X 0 →ₗ[k] k, f.comp (X.d (-1) 0).hom = 0 ∧
      ∀ z : kZ0 X, α ((kB0 X).mkQ z) = f z.val := by
  obtain ⟨f, hf⟩ := LinearMap.exists_extend (α.comp (kB0 X).mkQ)
  refine ⟨f, LinearMap.ext fun x ↦ ?_, fun z ↦ (LinearMap.congr_fun hf z).symm⟩
  have hz : (X.d (-1) 0).hom x ∈ kZ0 X := by
    change (X.d 0 1).hom ((X.d (-1) 0).hom x) = 0
    exact congrArg (fun g : X.X (-1) ⟶ X.X 1 ↦ g.hom x) (X.d_comp_d (-1) 0 1)
  have h1 := LinearMap.congr_fun hf ⟨(X.d (-1) 0).hom x, hz⟩
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.zero_apply] at h1 ⊢
  rw [h1]
  have hmem : (⟨(X.d (-1) 0).hom x, hz⟩ : kZ0 X) ∈ kB0 X := ⟨x, rfl⟩
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (kB0 X)).mpr hmem, map_zero]

/-! ### `Hom_{K(C)}(W, kDualLeft k M) ≃ₗ[k] Dual_k (kH0 (tensorComplex W M))` -/

variable {C : DifferentialGradedAlgebra.{u, u} k}

/-- Lift a degree-`n` `C`-balanced family of `k`-bilinear maps to a `k`-linear map out of
`DifferentialGraded.tensorDeg W M n`. -/
def tensorDegLift (W : DifferentialGradedModule C) (M : DifferentialGraded.LeftModule C) (n : ℤ)
    {Q : Type u} [AddCommGroup Q] [Module k Q]
    (b : ∀ p q : ℤ, p + q = n → W.grading p →ₗ[k] M.grading q →ₗ[k] Q)
    (hbal : ∀ (p i q : ℤ) (h₁ : p + i + q = n) (h₂ : p + (i + q) = n)
      (x : W.grading p) (a : C.grading i) (y : M.grading q),
      b (p + i) q h₁ (DifferentialGraded.gradedRightSmul W p i x a) y =
        b p (i + q) h₂ x (DifferentialGraded.gradedLeftSmul M i q a y)) :
    DifferentialGraded.tensorDeg W M n →ₗ[k] Q :=
  let raw : DifferentialGraded.tensorRaw W M n →ₗ[k] Q :=
    DirectSum.toModule k ℤ _ fun i ↦ TensorProduct.lift (b i (n - i) (by omega))
  have hraw : ∀ (p q : ℤ) (h : p + q = n) (x : W.grading p) (y : M.grading q),
      raw (DifferentialGraded.tensorMk W M n p q h x y) = b p q h x y := by
    intro p q h x y
    have hq : q = n - p := by omega
    subst hq
    change DirectSum.toModule k ℤ _ (fun i ↦ TensorProduct.lift (b i (n - i) (by omega)))
      (DirectSum.lof k ℤ (fun i ↦ W.grading i ⊗[k] M.grading (n - i)) p
        (x ⊗ₜ[k] DifferentialGraded.gradingCast M.grading rfl y)) = _
    rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]
    rfl
  Submodule.liftQ _ raw (by
    rw [DifferentialGraded.tensorRel, Submodule.span_le]
    rintro z ⟨p, i, q, h, x, a, y, rfl⟩
    change raw (DifferentialGraded.tensorRelator W M p i q n h x a y) = 0
    simp only [DifferentialGraded.tensorRelator]
    rw [map_sub, hraw, hraw, sub_eq_zero]
    exact hbal p i q (by omega) (by omega) x a y)

theorem tensorDegLift_tmul (W : DifferentialGradedModule C) (M : DifferentialGraded.LeftModule C)
    (n : ℤ) {Q : Type u} [AddCommGroup Q] [Module k Q]
    (b : ∀ p q : ℤ, p + q = n → W.grading p →ₗ[k] M.grading q →ₗ[k] Q)
    (hbal : ∀ (p i q : ℤ) (h₁ : p + i + q = n) (h₂ : p + (i + q) = n)
      (x : W.grading p) (a : C.grading i) (y : M.grading q),
      b (p + i) q h₁ (DifferentialGraded.gradedRightSmul W p i x a) y =
        b p (i + q) h₂ x (DifferentialGraded.gradedLeftSmul M i q a y))
    (p q : ℤ) (h : p + q = n) (x : W.grading p) (y : M.grading q) :
    tensorDegLift W M n b hbal ((DifferentialGraded.tensorTmul W M).map p q n h x y) =
      b p q h x y := by
  have hq : q = n - p := by omega
  subst hq
  change DirectSum.toModule k ℤ _ (fun i ↦ TensorProduct.lift (b i (n - i) (by omega)))
    (DirectSum.lof k ℤ (fun i ↦ W.grading i ⊗[k] M.grading (n - i)) p
      (x ⊗ₜ[k] DifferentialGraded.gradingCast M.grading rfl y)) = _
  rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]
  rfl

/-- Functoriality of `DifferentialGraded.tensorComplex` in the left (right-module) variable. -/
def tensorComplexMapLeft {W₁ W₂ : DifferentialGradedModule C} (u : W₁ ⟶ W₂)
    (M : DifferentialGraded.LeftModule C) :
    DifferentialGraded.tensorComplex W₁ M ⟶ DifferentialGraded.tensorComplex W₂ M :=
  DifferentialGraded.tensorDesc W₁ M (DifferentialGraded.tensorComplex W₂ M)
    { map := fun p q n h ↦
        ((DifferentialGraded.tensorTmul W₂ M).map p q n h).comp (u.gradedMap p)
      balance := fun p i q n h₁ h₂ x a y ↦ by
        change ((DifferentialGraded.tensorTmul W₂ M).map (p + i) q n h₁)
            (u.gradedMap (p + i) ⟨MulOpposite.op (a : C.A) • (x : W₁.M), _⟩) y = _
        have hu : u.gradedMap (p + i) ⟨MulOpposite.op (a : C.A) • (x : W₁.M),
              W₁.smul_mem p i x a x.property a.property⟩ =
            ⟨MulOpposite.op (a : C.A) • (u.gradedMap p x : W₂.M),
              W₂.smul_mem p i _ a (u.gradedMap p x).property a.property⟩ :=
          Subtype.ext (u.map_smul x a)
        rw [hu]
        exact (DifferentialGraded.tensorTmul W₂ M).balance p i q n h₁ h₂ (u.gradedMap p x) a y
      map_d := fun p q n h x y ↦ by
        change (DifferentialGraded.tensorComplex W₂ M).d n (n + 1)
            (((DifferentialGraded.tensorTmul W₂ M).map p q n h) (u.gradedMap p x) y) = _
        rw [(DifferentialGraded.tensorTmul W₂ M).map_d p q n h (u.gradedMap p x) y]
        have hd : (⟨W₂.d (u.gradedMap p x : W₂.M),
              W₂.d_mem p _ (u.gradedMap p x).property⟩ : W₂.grading (p + 1)) =
            u.gradedMap (p + 1) ⟨W₁.d x, W₁.d_mem p x x.property⟩ :=
          Subtype.ext (LinearMap.congr_fun u.map_d x).symm
        rw [hd]
        rfl }

theorem tensorComplexMapLeft_tmul {W₁ W₂ : DifferentialGradedModule C} (u : W₁ ⟶ W₂)
    (M : DifferentialGraded.LeftModule C) (p q n : ℤ) (h : p + q = n)
    (x : W₁.grading p) (y : M.grading q) :
    ((tensorComplexMapLeft u M).f n).hom ((DifferentialGraded.tensorTmul W₁ M).map p q n h x y) =
      (DifferentialGraded.tensorTmul W₂ M).map p q n h (u.gradedMap p x) y :=
  DifferentialGraded.tensorDesc_apply W₁ M _ _ p q n h x y

/-- Functoriality of `DifferentialGraded.tensorComplex` in the right (left-module) variable. -/
def tensorComplexMapRight (W : DifferentialGradedModule C)
    {M₁ M₂ : DifferentialGraded.LeftModule C} (v : M₁ ⟶ M₂) :
    DifferentialGraded.tensorComplex W M₁ ⟶ DifferentialGraded.tensorComplex W M₂ :=
  DifferentialGraded.tensorDesc W M₁ (DifferentialGraded.tensorComplex W M₂)
    { map := fun p q n h ↦
        ((DifferentialGraded.tensorTmul W M₂).map p q n h).compl₂
          (DifferentialGraded.LeftModule.Hom.gradedMap v q)
      balance := fun p i q n h₁ h₂ x a y ↦ by
        change ((DifferentialGraded.tensorTmul W M₂).map (p + i) q n h₁) _
            (DifferentialGraded.LeftModule.Hom.gradedMap v q y) = _
        rw [(DifferentialGraded.tensorTmul W M₂).balance p i q n h₁ h₂ x a
          (DifferentialGraded.LeftModule.Hom.gradedMap v q y)]
        have hv : (⟨(a : C.A) • (DifferentialGraded.LeftModule.Hom.gradedMap v q y : M₂.M),
              M₂.smul_mem i q a _ a.property
                (DifferentialGraded.LeftModule.Hom.gradedMap v q y).property⟩ :
                M₂.grading (i + q)) =
            DifferentialGraded.LeftModule.Hom.gradedMap v (i + q)
              ⟨(a : C.A) • (y : M₁.M), M₁.smul_mem i q a y a.property y.property⟩ :=
          Subtype.ext (v.map_smul a y).symm
        rw [hv]
        rfl
      map_d := fun p q n h x y ↦ by
        change (DifferentialGraded.tensorComplex W M₂).d n (n + 1)
            (((DifferentialGraded.tensorTmul W M₂).map p q n h) x
              (DifferentialGraded.LeftModule.Hom.gradedMap v q y)) = _
        rw [(DifferentialGraded.tensorTmul W M₂).map_d p q n h x
          (DifferentialGraded.LeftModule.Hom.gradedMap v q y)]
        have hd : (⟨M₂.d (DifferentialGraded.LeftModule.Hom.gradedMap v q y : M₂.M),
              M₂.d_mem q _ (DifferentialGraded.LeftModule.Hom.gradedMap v q y).property⟩ :
                M₂.grading (q + 1)) =
            DifferentialGraded.LeftModule.Hom.gradedMap v (q + 1)
              ⟨M₁.d y, M₁.d_mem q y y.property⟩ :=
          Subtype.ext (LinearMap.congr_fun v.map_d y).symm
        rw [hd]
        rfl }

theorem tensorComplexMapRight_tmul (W : DifferentialGradedModule C)
    {M₁ M₂ : DifferentialGraded.LeftModule C} (v : M₁ ⟶ M₂) (p q n : ℤ) (h : p + q = n)
    (x : W.grading p) (y : M₁.grading q) :
    ((tensorComplexMapRight W v).f n).hom ((DifferentialGraded.tensorTmul W M₁).map p q n h x y) =
      (DifferentialGraded.tensorTmul W M₂).map p q n h x
        (DifferentialGraded.LeftModule.Hom.gradedMap v q y) :=
  DifferentialGraded.tensorDesc_apply W M₁ _ _ p q n h x y

/-- Contravariant functoriality of `kDualLeft` on morphisms of left dg modules. -/
def kDualLeftMap {M₁ M₂ : DifferentialGraded.LeftModule C} (v : M₁ ⟶ M₂) :
    KDual.kDualLeft k M₂ ⟶ KDual.kDualLeft k M₁ where
  toFun := LinearMap.restrict v.toFun.dualMap
    (p := (KDual.dualSub M₂).restrictScalars k) (q := (KDual.dualSub M₁).restrictScalars k)
    (fun _ hl ↦ KDual.map_mem_dualCarrier v.toFun.dualMap.toAddMonoidHom
      (fun n _ hz ↦ Submodule.mem_iSup_of_mem n fun m hm x hx ↦ hz m hm _ (v.map_grading m x hx)) hl)
  map_smul x a := KDual.dualFun_injective (LinearMap.ext fun y ↦ by
    change KDual.dualFun x ((a : C.A) • v.toFun y) = KDual.dualFun x (v.toFun ((a : C.A) • y))
    rw [v.map_smul])
  map_grading _ _ hx := KDual.mem_kDualLeft_grading.mpr fun m hm y hy ↦
    (KDual.mem_kDualLeft_grading.mp hx) m hm _ (v.map_grading m y hy)
  map_d := LinearMap.ext fun x ↦ KDual.dualFun_injective (LinearMap.ext fun y ↦ by
    change KDual.dualFun x (DifferentialGraded.LeftModule.signedDifferential M₂ (v.toFun y)) =
      KDual.dualFun x (v.toFun (DifferentialGraded.LeftModule.signedDifferential M₁ y))
    rw [DifferentialGraded.LeftModule.signedDifferential_comm v y])

@[simp] theorem dualFun_kDualLeftMap {M₁ M₂ : DifferentialGraded.LeftModule C} (v : M₁ ⟶ M₂)
    (x : (KDual.kDualLeft k M₂).M) (y : M₁.M) :
    KDual.dualFun ((kDualLeftMap v).toFun x) y = KDual.dualFun x (v.toFun y) := rfl

/-- Pair a right-linear map into the graded dual with a tensor of total degree d. -/
def tensorFunctional (W : DifferentialGradedModule C) (M : DifferentialGraded.LeftModule C)
    (d : ℤ) (u : W.M →ₗ[k] (KDual.kDualLeft k M).M)
    (hu : ∀ x (a : C.A), u (MulOpposite.op a • x) = MulOpposite.op a • u x) :
    ((DifferentialGraded.tensorComplex W M).X d) →ₗ[k] k :=
  tensorDegLift W M d
    (fun p q _ ↦
      { toFun := fun w ↦
          { toFun := fun y ↦ KDual.dualFun (u w.val) y.val
            map_add' := fun _ _ ↦ map_add _ _ _
            map_smul' := fun _ _ ↦ map_smul _ _ _ }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp })
    (fun p i q _ _ x a y ↦ by
      change KDual.dualFun (u (MulOpposite.op (a : C.A) • x.val)) y.val =
        KDual.dualFun (u x.val) ((a : C.A) • y.val)
      rw [hu, KDual.dualFun_op_smul, KDual.dualSMul_apply]
      rfl)

/-- The tensor differential transposes to the graded commutator. The cases
n = -1 and n = 0 give the chain map and homotopy equations respectively. -/
private theorem transpose_d (W : DifferentialGradedModule C) (M : DifferentialGraded.LeftModule C)
    (n d : ℤ) (hnd : n + 1 = d)
    (f : ((DifferentialGraded.tensorComplex W M).X d) →ₗ[k] k)
    (u : W.M → (KDual.kDualLeft k M).M)
    (hu : ∀ p q (h : p + q = d) (x : W.grading p) (y : M.grading q),
      f ((DifferentialGraded.tensorTmul W M).map p q d h x y) = KDual.dualFun (u x.val) y.val)
    (p q : ℤ) (h : p + q = n) (x : W.grading p) (y : M.grading q) :
    f (((DifferentialGraded.tensorComplex W M).d n d).hom
      ((DifferentialGraded.tensorTmul W M).map p q n h x y)) =
      KDual.dualFun (u (W.d x.val)) y.val +
        (n.negOnePow : ℤ) • KDual.dualFun ((KDual.kDualLeft k M).d (u x.val)) y.val := by
  subst d
  rw [(DifferentialGraded.tensorTmul W M).map_d, map_add, map_zsmul, hu, hu,
    KDual.dualFun_d, KDual.dualD0_apply,
    DifferentialGraded.LeftModule.signedDifferential_apply_mem M y.property, map_zsmul, smul_smul,
    ← Units.val_mul, ← h, Int.negOnePow_add, mul_assoc, Int.units_mul_self, mul_one]

/-- Send a dg morphism `φ : W ⟶ kDualLeft k M` to a linear functional on
`(tensorComplex W M).X 0`. -/
def homKDualToDeg0Fun (W : DifferentialGradedModule C) (M : DifferentialGraded.LeftModule C)
    (φ : W ⟶ KDual.kDualLeft k M) : ((DifferentialGraded.tensorComplex W M).X 0) →ₗ[k] k :=
  tensorFunctional W M 0 φ.toFun φ.map_smul

theorem homKDualToDeg0Fun_tmul (W : DifferentialGradedModule C)
    (M : DifferentialGraded.LeftModule C) (φ : W ⟶ KDual.kDualLeft k M) (p q : ℤ)
    (h : p + q = 0) (x : W.grading p) (y : M.grading q) :
    homKDualToDeg0Fun W M φ ((DifferentialGraded.tensorTmul W M).map p q 0 h x y) =
      KDual.dualFun (φ.toFun x.val) y.val := by
  unfold homKDualToDeg0Fun tensorFunctional
  erw [tensorDegLift_tmul]
  rfl

/-- Send a dg morphism `φ : W ⟶ kDualLeft k M` to a linear functional on
`(tensorComplex W M).X 0`, `k`-linearly. -/
def homKDualToDeg0 (W : DifferentialGradedModule C) (M : DifferentialGraded.LeftModule C) :
    (W ⟶ KDual.kDualLeft k M) →ₗ[k] (((DifferentialGraded.tensorComplex W M).X 0) →ₗ[k] k) where
  toFun := homKDualToDeg0Fun W M
  map_add' φ₁ φ₂ := DifferentialGraded.tensorDeg_linearMap_ext W M fun p q hpq x y ↦ by
    change homKDualToDeg0Fun W M (φ₁ + φ₂) ((DifferentialGraded.tensorTmul W M).map p q 0 hpq x y) =
      homKDualToDeg0Fun W M φ₁ ((DifferentialGraded.tensorTmul W M).map p q 0 hpq x y) +
      homKDualToDeg0Fun W M φ₂ ((DifferentialGraded.tensorTmul W M).map p q 0 hpq x y)
    rw [homKDualToDeg0Fun_tmul, homKDualToDeg0Fun_tmul, homKDualToDeg0Fun_tmul]
    rfl
  map_smul' r φ := DifferentialGraded.tensorDeg_linearMap_ext W M fun p q hpq x y ↦ by
    change homKDualToDeg0Fun W M (r • φ) ((DifferentialGraded.tensorTmul W M).map p q 0 hpq x y) =
      r • homKDualToDeg0Fun W M φ ((DifferentialGraded.tensorTmul W M).map p q 0 hpq x y)
    rw [homKDualToDeg0Fun_tmul, homKDualToDeg0Fun_tmul]
    rfl

theorem homKDualToDeg0_tmul (W : DifferentialGradedModule C) (M : DifferentialGraded.LeftModule C)
    (φ : W ⟶ KDual.kDualLeft k M) (p q : ℤ) (h : p + q = 0)
    (x : W.grading p) (y : M.grading q) :
    homKDualToDeg0 W M φ ((DifferentialGraded.tensorTmul W M).map p q 0 h x y) =
      KDual.dualFun (φ.toFun x.val) y.val :=
  homKDualToDeg0Fun_tmul W M φ p q h x y

theorem homKDualToDeg0_comp_d (W : DifferentialGradedModule C) (M : DifferentialGraded.LeftModule C)
    (φ : W ⟶ KDual.kDualLeft k M) :
    (homKDualToDeg0 W M φ).comp ((DifferentialGraded.tensorComplex W M).d (-1) 0).hom = 0 := by
  refine DifferentialGraded.tensorDeg_linearMap_ext W M fun p q hpq x y ↦ ?_
  change homKDualToDeg0 W M φ ((DifferentialGraded.tensorComplex W M).d (-1) 0
    ((DifferentialGraded.tensorTmul W M).map p q (-1) hpq x y)) = 0
  rw [transpose_d W M (-1) 0 (by decide) _ φ.toFun (homKDualToDeg0_tmul W M φ),
    show φ.toFun (W.d x.val) = _ from LinearMap.congr_fun φ.map_d x.val]
  simp

/-- The linear map `(W ⟶ kDualLeft k M) →ₗ[k] Dual_k (kH0 (tensorComplex W M))`. -/
def homKDualToDualKH0 (W : DifferentialGradedModule C) (M : DifferentialGraded.LeftModule C) :
    (W ⟶ KDual.kDualLeft k M) →ₗ[k] Module.Dual k (kH0 (DifferentialGraded.tensorComplex W M)) where
  toFun φ := Submodule.liftQ (kB0 _) ((homKDualToDeg0 W M φ).comp (kZ0 _).subtype) (by
    rintro z ⟨x, hx⟩
    change homKDualToDeg0 W M φ z.val = 0
    have hx' : ((DifferentialGraded.tensorComplex W M).d (-1) 0).hom x = z.val :=
      congrArg Subtype.val hx
    rw [← hx']
    exact LinearMap.congr_fun (homKDualToDeg0_comp_d W M φ) x)
  map_add' _ _ := Submodule.linearMap_qext _ (LinearMap.ext fun z ↦ by
    change homKDualToDeg0 W M _ z.val = homKDualToDeg0 W M _ z.val + homKDualToDeg0 W M _ z.val
    rw [map_add]; rfl)
  map_smul' r _ := Submodule.linearMap_qext _ (LinearMap.ext fun z ↦ by
    change homKDualToDeg0 W M _ z.val = r • homKDualToDeg0 W M _ z.val
    rw [map_smul]; rfl)

@[simp] theorem homKDualToDualKH0_mkQ (W : DifferentialGradedModule C)
    (M : DifferentialGraded.LeftModule C) (φ : W ⟶ KDual.kDualLeft k M)
    (z : kZ0 (DifferentialGraded.tensorComplex W M)) :
    homKDualToDualKH0 W M φ ((kB0 _).mkQ z) = homKDualToDeg0 W M φ z.val := rfl

/-- Helper: the `k`-linear map `W.M →ₗ[k] (kDualLeft k M).M` built from a degree-`d` functional
on `(tensorComplex W M).X d`. -/
def degToDualLinear (W : DifferentialGradedModule C) (M : DifferentialGraded.LeftModule C) (d : ℤ)
    (f : ((DifferentialGraded.tensorComplex W M).X d) →ₗ[k] k) :
    W.M →ₗ[k] (KDual.kDualLeft k M).M :=
  (DirectSum.toModule k ℤ (KDual.kDualLeft k M).M fun p ↦
    ((KDual.kDualLeft k M).grading (p - d)).subtype.comp
      ((KDual.dualGradingEquiv M (p - d)).symm.toLinearMap.comp
        ({ toFun := fun w ↦
            f.comp (((DifferentialGraded.tensorTmul W M).map p (-(p - d)) d (by omega)) w)
           map_add' := fun w₁ w₂ ↦ LinearMap.ext fun y ↦ by
             simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
           map_smul' := fun r w ↦ LinearMap.ext fun y ↦ by
             simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply] } :
          W.grading p →ₗ[k] Module.Dual k (M.grading (-(p - d)))))).comp
    (DirectSum.decomposeLinearEquiv W.grading).toLinearMap

theorem degToDualLinear_apply (W : DifferentialGradedModule C) (M : DifferentialGraded.LeftModule C)
    (d : ℤ) (f : ((DifferentialGraded.tensorComplex W M).X d) →ₗ[k] k) (p : ℤ) (w : W.grading p) :
    degToDualLinear W M d f w.val = ((KDual.dualGradingEquiv M (p - d)).symm
      (f.comp (((DifferentialGraded.tensorTmul W M).map p (-(p - d)) d (by omega)) w)) :
      (KDual.kDualLeft k M).M) := by
  simp only [degToDualLinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe,
    ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
  rfl

theorem degToDualLinear_mem (W : DifferentialGradedModule C) (M : DifferentialGraded.LeftModule C)
    (d : ℤ) (f : ((DifferentialGraded.tensorComplex W M).X d) →ₗ[k] k) (p : ℤ) (w : W.M)
    (hw : w ∈ W.grading p) :
    degToDualLinear W M d f w ∈ (KDual.kDualLeft k M).grading (p - d) := by
  rw [degToDualLinear_apply W M d f p ⟨w, hw⟩]
  exact Subtype.property _

theorem degToDualLinear_eval (W : DifferentialGradedModule C) (M : DifferentialGraded.LeftModule C)
    (d : ℤ) (f : ((DifferentialGraded.tensorComplex W M).X d) →ₗ[k] k) (p : ℤ) (w : W.grading p)
    (y : M.grading (-(p - d))) :
    KDual.dualFun (degToDualLinear W M d f w.val) y.val =
      f ((DifferentialGraded.tensorTmul W M).map p (-(p - d)) d (by omega) w y) := by
  rw [degToDualLinear_apply W M d f p w]
  exact LinearMap.congr_fun ((KDual.dualGradingEquiv M (p - d)).apply_symm_apply
    (f.comp (((DifferentialGraded.tensorTmul W M).map p (-(p - d)) d (by omega)) w))) y

private lemma transpose_eval (W : DifferentialGradedModule C) (M : DifferentialGraded.LeftModule C)
    (d : ℤ) (f : ((DifferentialGraded.tensorComplex W M).X d) →ₗ[k] k)
    (p q : ℤ) (h : p + q = d) (x : W.grading p) (y : M.grading q) :
    f ((DifferentialGraded.tensorTmul W M).map p q d h x y) =
      KDual.dualFun (degToDualLinear W M d f x.val) y.val := by
  obtain rfl : q = -(p - d) := by omega
  exact (degToDualLinear_eval W M d f p x y).symm

theorem degToDualLinear_smul (W : DifferentialGradedModule C) (M : DifferentialGraded.LeftModule C)
    (d : ℤ) (f : ((DifferentialGraded.tensorComplex W M).X d) →ₗ[k] k) (x : W.M) (a : C.A) :
    degToDualLinear W M d f (MulOpposite.op a • x) =
      MulOpposite.op a • degToDualLinear W M d f x := by
  induction x using DirectSum.Decomposition.inductionOn W.grading with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
  | @homogeneous p x =>
    induction a using DirectSum.Decomposition.inductionOn C.grading with
    | zero => simp
    | add a₁ a₂ h₁ h₂ => simp only [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
    | @homogeneous m a =>
      have hmemL : degToDualLinear W M d f (MulOpposite.op (a : C.A) • x.val) ∈
          (KDual.kDualLeft k M).grading (p + m - d) :=
        degToDualLinear_mem W M d f (p + m) _ (W.smul_mem p m x.val a.val x.property a.property)
      have hmemR : MulOpposite.op (a : C.A) • degToDualLinear W M d f x.val ∈
          (KDual.kDualLeft k M).grading (p + m - d) := by
        have := (KDual.kDualLeft k M).smul_mem (p - d) m _ a.val
          (degToDualLinear_mem W M d f p x.val x.property) a.property
        rwa [show p - d + m = p + m - d by omega] at this
      have hEq := (KDual.dualGradingEquiv M (p + m - d)).injective (a₁ := ⟨_, hmemL⟩)
        (a₂ := ⟨_, hmemR⟩) (LinearMap.ext fun y ↦ by
        change KDual.dualFun (degToDualLinear W M d f (MulOpposite.op (a : C.A) • x.val)) y.val =
          KDual.dualFun (MulOpposite.op (a : C.A) • degToDualLinear W M d f x.val) y.val
        rw [degToDualLinear_eval W M d f (p + m)
            ⟨_, W.smul_mem p m x.val a.val x.property a.property⟩ y,
          KDual.dualFun_op_smul, KDual.dualSMul_apply]
        exact congrArg f ((DifferentialGraded.tensorTmul W M).balance p m (-(p + m - d)) d
          (by omega) (by omega) x a y) |>.trans
            (transpose_eval W M d f _ _ _ x ⟨_, M.smul_mem _ _ _ _ a.property y.property⟩))
      exact congrArg Subtype.val hEq

/-- Build a dg morphism `W ⟶ kDualLeft k M` from a functional `f : (tensorComplex W M).X 0 →ₗ[k] k`
vanishing on `im(d (-1) 0)`. -/
def deg0ToHomKDual (W : DifferentialGradedModule C) (M : DifferentialGraded.LeftModule C)
    (f : ((DifferentialGraded.tensorComplex W M).X 0) →ₗ[k] k)
    (hf : f.comp ((DifferentialGraded.tensorComplex W M).d (-1) 0).hom = 0) :
    W ⟶ KDual.kDualLeft k M where
  toFun := degToDualLinear W M 0 f
  map_grading p w hw := by simpa using degToDualLinear_mem W M 0 f p w hw
  map_smul := degToDualLinear_smul W M 0 f
  map_d := DirectSum.decompose_lhom_ext W.grading fun p ↦ LinearMap.ext fun x ↦ by
    change degToDualLinear W M 0 f (W.d x.val) =
      (KDual.kDualLeft k M).d (degToDualLinear W M 0 f x.val)
    have hmemL : degToDualLinear W M 0 f (W.d x.val) ∈ (KDual.kDualLeft k M).grading (p + 1) := by
      simpa using degToDualLinear_mem W M 0 f (p + 1) _ (W.d_mem p x.val x.property)
    have hmemR : (KDual.kDualLeft k M).d (degToDualLinear W M 0 f x.val) ∈
        (KDual.kDualLeft k M).grading (p + 1) :=
      (KDual.kDualLeft k M).d_mem p _ (by simpa using degToDualLinear_mem W M 0 f p x.val x.property)
    have hEq := (KDual.dualGradingEquiv M (p + 1)).injective (a₁ := ⟨_, hmemL⟩) (a₂ := ⟨_, hmemR⟩)
      (LinearMap.ext fun y ↦ by
      change KDual.dualFun (degToDualLinear W M 0 f (W.d x.val)) y.val =
        KDual.dualFun ((KDual.kDualLeft k M).d (degToDualLinear W M 0 f x.val)) y.val
      have h := transpose_d W M (-1) 0 (by decide) f _ (transpose_eval W M 0 f)
        p (-(p + 1)) (by omega) x y
      rw [← LinearMap.comp_apply, hf, LinearMap.zero_apply] at h
      simpa [← sub_eq_add_neg, sub_eq_zero] using h.symm)
    exact congrArg Subtype.val hEq

theorem homKDualToDeg0_deg0ToHomKDual (W : DifferentialGradedModule C)
    (M : DifferentialGraded.LeftModule C)
    (f : ((DifferentialGraded.tensorComplex W M).X 0) →ₗ[k] k)
    (hf : f.comp ((DifferentialGraded.tensorComplex W M).d (-1) 0).hom = 0) :
    homKDualToDeg0 W M (deg0ToHomKDual W M f hf) = f := by
  refine DifferentialGraded.tensorDeg_linearMap_ext W M fun p q hpq x y ↦ ?_
  change homKDualToDeg0 W M (deg0ToHomKDual W M f hf)
      ((DifferentialGraded.tensorTmul W M).map p q 0 hpq x y) =
    f ((DifferentialGraded.tensorTmul W M).map p q 0 hpq x y)
  rw [homKDualToDeg0_tmul]
  exact (transpose_eval W M 0 f p q hpq x y).symm

theorem homKDualToDualKH0_surjective (W : DifferentialGradedModule C)
    (M : DifferentialGraded.LeftModule C) :
    Function.Surjective (homKDualToDualKH0 W M) := by
  intro α
  obtain ⟨f, hf, hα⟩ := dualKH0_exists_lift (DifferentialGraded.tensorComplex W M) α
  refine ⟨deg0ToHomKDual W M f hf, Submodule.linearMap_qext _ (LinearMap.ext fun z ↦ ?_)⟩
  change homKDualToDeg0 W M (deg0ToHomKDual W M f hf) z.val = α ((kB0 _).mkQ z)
  rw [homKDualToDeg0_deg0ToHomKDual, hα]

/-- A morphism `φ : W ⟶ kDualLeft k M` is null-homotopic iff it induces `0` on `kH0 (W ⊗_C M)`. -/
theorem homKDualToDualKH0_eq_zero_iff_homotopic (W : DifferentialGradedModule C)
    (M : DifferentialGraded.LeftModule C) (φ : W ⟶ KDual.kDualLeft k M) :
    homKDualToDualKH0 W M φ = 0 ↔ Homotopic φ 0 := by
  constructor
  · intro hφ0
    have hker : LinearMap.ker ((DifferentialGraded.tensorComplex W M).d 0 1).hom ≤
        LinearMap.ker (homKDualToDeg0 W M φ) := by
      intro z hz
      have h1 := LinearMap.congr_fun hφ0 ((kB0 _).mkQ ⟨z, hz⟩)
      exact h1
    obtain ⟨η, hη⟩ := exists_factor_through_of_ker_le
      ((DifferentialGraded.tensorComplex W M).d 0 1).hom (homKDualToDeg0 W M φ) hker
    let hLin := degToDualLinear W M 1 η
    refine ⟨{
      toLinearMap :=
        { toFun := hLin
          map_add' := hLin.map_add
          map_smul' := fun a x ↦ by
            have := degToDualLinear_smul W M 1 η x a.unop
            simpa using this }
      map_grading := degToDualLinear_mem W M 1 η
      homotopy_eq := fun x ↦ by
        rw [Hom.hom_zero_toFun, LinearMap.zero_apply, sub_zero]
        induction x using DirectSum.Decomposition.inductionOn W.grading with
        | zero => simp
        | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
        | @homogeneous p x =>
          have hmemL := φ.map_grading p x.val x.property
          have hmemR1 : (KDual.kDualLeft k M).d (hLin x.val) ∈ (KDual.kDualLeft k M).grading p := by
            have := (KDual.kDualLeft k M).d_mem (p - 1) _
              (degToDualLinear_mem W M 1 η p x.val x.property)
            rwa [show p - 1 + 1 = p by omega] at this
          have hmemR2 : hLin (W.d x.val) ∈ (KDual.kDualLeft k M).grading p := by
            have := degToDualLinear_mem W M 1 η (p + 1) _ (W.d_mem p x.val x.property)
            rwa [show p + 1 - 1 = p by omega] at this
          have hEq := (KDual.dualGradingEquiv M p).injective (a₁ := ⟨_, hmemL⟩)
            (a₂ := ⟨_, Submodule.add_mem _ hmemR1 hmemR2⟩) (LinearMap.ext fun y ↦ by
            change KDual.dualFun (φ.toFun x.val) y.val =
              KDual.dualFun ((KDual.kDualLeft k M).d (hLin x.val) + hLin (W.d x.val)) y.val
            have heq := LinearMap.congr_fun hη
              ((DifferentialGraded.tensorTmul W M).map p (-p) 0 (add_neg_cancel p) x y)
            rw [homKDualToDeg0_tmul, LinearMap.comp_apply] at heq
            rw [heq, transpose_d W M 0 1 rfl η _ (transpose_eval W M 1 η)]
            simp only [Int.negOnePow_zero, Units.val_one, one_smul, KDual.dualFun_add,
              LinearMap.add_apply, hLin, add_comm])
          exact congrArg Subtype.val hEq }⟩
  · rintro ⟨h⟩
    let u := h.toLinearMap.restrictScalars k
    have hu : ∀ x (a : C.A), u (MulOpposite.op a • x) = MulOpposite.op a • u x :=
      fun x a ↦ map_smul h.toLinearMap (MulOpposite.op a) x
    let η := tensorFunctional W M 1 u hu
    have hfac : homKDualToDeg0 W M φ =
        η.comp ((DifferentialGraded.tensorComplex W M).d 0 1).hom := by
      refine DifferentialGraded.tensorDeg_linearMap_ext W M fun p q hpq x y ↦ ?_
      change homKDualToDeg0 W M φ ((DifferentialGraded.tensorTmul W M).map p q 0 hpq x y) =
        η (((DifferentialGraded.tensorComplex W M).d 0 1).hom
          ((DifferentialGraded.tensorTmul W M).map p q 0 hpq x y))
      rw [homKDualToDeg0_tmul]
      rw [transpose_d W M 0 1 rfl η u (tensorDegLift_tmul W M 1 _ _)]
      have heq := h.homotopy_eq x.val
      rw [Hom.hom_zero_toFun, LinearMap.zero_apply, sub_zero] at heq
      rw [heq, KDual.dualFun_add, LinearMap.add_apply, Int.negOnePow_zero, Units.val_one, one_smul, add_comm]
      rfl
    refine Submodule.linearMap_qext _ (LinearMap.ext fun z ↦ ?_)
    change homKDualToDeg0 W M φ z.val = 0
    rw [hfac, LinearMap.comp_apply, LinearMap.mem_ker.mp z.property, map_zero]

/-- **Hom-Tensor-Dual equivalence on `HomotopyCategory C`**:
`Hom_{K(C)}(W, kDualLeft k M) ≃ₗ[k] Dual_k (kH0 (tensorComplex W M))`. -/
def homotopyHomKDualEquiv (W : DifferentialGradedModule C) (M : DifferentialGraded.LeftModule C) :
    ((toHomotopyCategory C).obj W ⟶ (toHomotopyCategory C).obj (KDual.kDualLeft k M)) ≃ₗ[k]
      Module.Dual k (kH0 (DifferentialGraded.tensorComplex W M)) := by
  let toLin : ((toHomotopyCategory C).obj W ⟶ (toHomotopyCategory C).obj (KDual.kDualLeft k M)) →ₗ[k]
      Module.Dual k (kH0 (DifferentialGraded.tensorComplex W M)) :=
    { toFun := Quot.lift (homKDualToDualKH0 W M) fun φ ψ h ↦ by
        have hhom : Homotopic φ ψ :=
          (CategoryTheory.Quotient.functor_map_eq_iff (homotopyRel C) φ ψ).mp (Quot.sound h)
        have hdiff : homKDualToDualKH0 W M (φ - ψ) = 0 :=
          (homKDualToDualKH0_eq_zero_iff_homotopic W M (φ - ψ)).mpr (by
            obtain ⟨H⟩ := hhom
            refine ⟨{
              toLinearMap := H.toLinearMap
              map_grading := H.map_grading
              homotopy_eq := fun x ↦ by
                change (φ - ψ).toFun x - (0 : ((toHomotopyCategory C).obj W).as ⟶
                    ((toHomotopyCategory C).obj (KDual.kDualLeft k M)).as).toFun x = _
                rw [Hom.hom_zero_toFun, LinearMap.zero_apply, sub_zero, Hom.hom_sub_toFun,
                  LinearMap.sub_apply]
                exact H.homotopy_eq x }⟩)
        rw [map_sub, sub_eq_zero] at hdiff
        exact hdiff
      map_add' := fun f g ↦ by
        induction f using Quot.inductionOn with
        | _ φ =>
          induction g using Quot.inductionOn with
          | _ ψ => exact map_add (homKDualToDualKH0 W M) φ ψ
      map_smul' := fun r f ↦ by
        induction f using Quot.inductionOn with
        | _ φ => exact map_smul (homKDualToDualKH0 W M) r φ }
  refine LinearEquiv.ofBijective toLin ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro f hf
    induction f using Quot.inductionOn with
    | _ φ =>
      have hhom : Homotopic φ 0 := (homKDualToDualKH0_eq_zero_iff_homotopic W M φ).mp hf
      exact (CategoryTheory.Quotient.functor_map_eq_iff (homotopyRel C) φ 0).mpr hhom
  · intro α
    obtain ⟨φ, hφ⟩ := homKDualToDualKH0_surjective W M α
    exact ⟨(toHomotopyCategory C).map φ, hφ⟩

@[simp] theorem homotopyHomKDualEquiv_map (W : DifferentialGradedModule C)
    (M : DifferentialGraded.LeftModule C) (φ : W ⟶ KDual.kDualLeft k M) :
    homotopyHomKDualEquiv W M ((toHomotopyCategory C).map φ) = homKDualToDualKH0 W M φ := rfl

theorem homotopyHomKDualEquiv_naturality_left {W₁ W₂ : DifferentialGradedModule C} (u : W₁ ⟶ W₂)
    (M : DifferentialGraded.LeftModule C)
    (f : (toHomotopyCategory C).obj W₂ ⟶ (toHomotopyCategory C).obj (KDual.kDualLeft k M))
    (z : kH0 (DifferentialGraded.tensorComplex W₁ M)) :
    homotopyHomKDualEquiv W₁ M ((toHomotopyCategory C).map u ≫ f) z =
      homotopyHomKDualEquiv W₂ M f (kH0Map (tensorComplexMapLeft u M) z) := by
  obtain ⟨φ, rfl⟩ : ∃ φ : W₂ ⟶ KDual.kDualLeft k M, (toHomotopyCategory C).map φ = f :=
    ⟨(toHomotopyCategory C).preimage f, (toHomotopyCategory C).map_preimage f⟩
  induction z using Submodule.Quotient.induction_on with
  | _ z =>
    rw [← (toHomotopyCategory C).map_comp]
    change homKDualToDeg0 W₁ M (u ≫ φ) z.val =
      homKDualToDeg0 W₂ M φ (((tensorComplexMapLeft u M).f 0).hom z.val)
    have h : homKDualToDeg0 W₁ M (u ≫ φ) =
        (homKDualToDeg0 W₂ M φ).comp ((tensorComplexMapLeft u M).f 0).hom := by
      refine DifferentialGraded.tensorDeg_linearMap_ext W₁ M fun p q hpq x y ↦ ?_
      change homKDualToDeg0 W₁ M (u ≫ φ) ((DifferentialGraded.tensorTmul W₁ M).map p q 0 hpq x y) =
        homKDualToDeg0 W₂ M φ (((tensorComplexMapLeft u M).f 0).hom
          ((DifferentialGraded.tensorTmul W₁ M).map p q 0 hpq x y))
      rw [homKDualToDeg0_tmul, tensorComplexMapLeft_tmul, homKDualToDeg0_tmul]
      rfl
    exact LinearMap.congr_fun h z.val

theorem homotopyHomKDualEquiv_naturality_right (W : DifferentialGradedModule C)
    {M₁ M₂ : DifferentialGraded.LeftModule C} (v : M₁ ⟶ M₂)
    (f : (toHomotopyCategory C).obj W ⟶ (toHomotopyCategory C).obj (KDual.kDualLeft k M₂))
    (z : kH0 (DifferentialGraded.tensorComplex W M₁)) :
    homotopyHomKDualEquiv W M₁ (f ≫ (toHomotopyCategory C).map (kDualLeftMap v)) z =
      homotopyHomKDualEquiv W M₂ f (kH0Map (tensorComplexMapRight W v) z) := by
  obtain ⟨φ, rfl⟩ : ∃ φ : W ⟶ KDual.kDualLeft k M₂, (toHomotopyCategory C).map φ = f :=
    ⟨(toHomotopyCategory C).preimage f, (toHomotopyCategory C).map_preimage f⟩
  induction z using Submodule.Quotient.induction_on with
  | _ z =>
    rw [← (toHomotopyCategory C).map_comp]
    change homKDualToDeg0 W M₁ (φ ≫ kDualLeftMap v) z.val =
      homKDualToDeg0 W M₂ φ (((tensorComplexMapRight W v).f 0).hom z.val)
    have h : homKDualToDeg0 W M₁ (φ ≫ kDualLeftMap v) =
        (homKDualToDeg0 W M₂ φ).comp ((tensorComplexMapRight W v).f 0).hom := by
      refine DifferentialGraded.tensorDeg_linearMap_ext W M₁ fun p q hpq x y ↦ ?_
      change homKDualToDeg0 W M₁ (φ ≫ kDualLeftMap v)
          ((DifferentialGraded.tensorTmul W M₁).map p q 0 hpq x y) =
        homKDualToDeg0 W M₂ φ (((tensorComplexMapRight W v).f 0).hom
          ((DifferentialGraded.tensorTmul W M₁).map p q 0 hpq x y))
      rw [homKDualToDeg0_tmul, tensorComplexMapRight_tmul, homKDualToDeg0_tmul]
      rfl
    exact LinearMap.congr_fun h z.val

end DualPairing

end GorensteinSymmetry.Part5
