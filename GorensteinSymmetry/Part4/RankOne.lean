module

public import GorensteinSymmetry.DG.Grading
public import GorensteinSymmetry.Part4.LeftDualMap
public import StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleHom
public import StacksFrontier.Algebra.DifferentialGraded.Module.Bijective

/-! # Left modules of rank one have the duality property

Let `M` be an `(A, C)`-bimodule with a cocycle `v` of degree `m` such that `a ↦ a v` is a
bijection `A → M`. Then `Λ M` is free of rank one on the functional `φ_v` with `φ_v(a v) = ±a`,
so `Λ M ≅ A[m]` is K-projective, and `ε_M` is bijective. -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule DifferentialGradedAlgebra

namespace DifferentialGraded.Bimodule

universe u

variable {R : Type u} [CommRing R] {A C : DifferentialGradedAlgebra.{u, u} R}

/-! ### Graded linear maps -/

section Graded

variable {V W : Type u} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {𝒱 : ℤ → Submodule R V} {𝒲 : ℤ → Submodule R W} [DirectSum.Decomposition 𝒱]
  [DirectSum.Decomposition 𝒲]

omit [DirectSum.Decomposition 𝒲] in
theorem eq_zero_of_decompose {x : V} (h : ∀ j, (DirectSum.decompose 𝒱 x j : V) = 0) : x = 0 := by
  apply (DirectSum.decompose 𝒱).injective
  ext j : 1
  rw [DirectSum.decompose_zero]
  exact Subtype.ext (h j)

theorem injective_of_graded {m : ℤ} (f : V →ₗ[R] W) (hf : ∀ i x, x ∈ 𝒱 i → f x ∈ 𝒲 (i + m))
    (h : ∀ i x, x ∈ 𝒱 i → f x = 0 → x = 0) : Function.Injective f := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine eq_zero_of_decompose (𝒱 := 𝒱) fun j => h j _ (DirectSum.decompose 𝒱 x j).2 ?_
  rw [← decompose_map f hf, hx, DirectSum.decompose_zero, DirectSum.zero_apply,
    Submodule.coe_zero]

theorem mem_of_graded {m : ℤ} (f : V →ₗ[R] W) (hf : ∀ i x, x ∈ 𝒱 i → f x ∈ 𝒲 (i + m))
    (hinj : Function.Injective f) {p : ℤ} {x : V} (hx : f x ∈ 𝒲 p) : x ∈ 𝒱 (p - m) := by
  have h : x - DirectSum.decompose 𝒱 x (p - m) = 0 := by
    refine eq_zero_of_decompose (𝒱 := 𝒱) fun j => ?_
    rw [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
      DirectSum.decompose_coe]
    by_cases hj : j = p - m
    · rw [hj, DirectSum.of_eq_same, sub_self]
    · rw [DirectSum.of_eq_of_ne _ _ _ hj, Submodule.coe_zero, sub_zero]
      refine hinj ?_
      rw [map_zero, ← decompose_map f hf, DirectSum.decompose_of_mem_ne _ hx (by omega)]
  rw [sub_eq_zero.mp h]
  exact (DirectSum.decompose 𝒱 x (p - m)).2

theorem surjective_of_graded (f : V →ₗ[R] W) (h : ∀ p y, y ∈ 𝒲 p → ∃ x, f x = y) :
    Function.Surjective f := by
  intro y
  induction y using DirectSum.Decomposition.inductionOn 𝒲 with
  | zero => exact ⟨0, map_zero f⟩
  | add y z hy hz =>
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨b, rfl⟩ := hz
    exact ⟨a + b, map_add f a b⟩
  | @homogeneous p y => exact h p y y.2

/-- Multiplication by `(-1)^{m i}` in degree `i`. -/
def gsign (𝒱 : ℤ → Submodule R V) [DirectSum.Decomposition 𝒱] (m : ℤ) : V →ₗ[R] V :=
  (DirectSum.toModule R ℤ V fun i => ((m * i).negOnePow : ℤ) • (𝒱 i).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒱).toLinearMap

omit [DirectSum.Decomposition 𝒲] in
theorem gsign_of_mem (m : ℤ) {i : ℤ} {x : V} (hx : x ∈ 𝒱 i) :
    gsign 𝒱 m x = (m * i).negOnePow • x := by
  rw [gsign, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hx,
    ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  rfl

end Graded

/-! ### The total left action -/

theorem lact_mul (M : Bimodule A C) (a b : A.A) (x : M.rightModule.M) :
    lact M (a * b) x = lact M a (lact M b x) :=
  congrArg (fun f : Module.End R M.rightModule.M => f x)
    (map_mul (leftActionAlgHom A C M.rightModule M.leftAction.val) a b)

theorem lact_one (M : Bimodule A C) (x : M.rightModule.M) : lact M 1 x = x := by
  rw [lact, leftActionTotal_one]; rfl

theorem lact_mem (M : Bimodule A C) {n p : ℤ} {a : A.A} (ha : a ∈ A.grading n)
    {x : M.rightModule.M} (hx : x ∈ M.rightModule.grading p) :
    lact M a x ∈ M.rightModule.grading (p + n) :=
  leftActionTotal_apply_mem A C _ _ ⟨a, ha⟩ ⟨x, hx⟩

theorem lact_d (M : Bimodule A C) {n : ℤ} {a : A.A} (ha : a ∈ A.grading n) (x : M.rightModule.M) :
    M.rightModule.d (lact M a x) =
      lact M (A.d a) x + (n.negOnePow : ℤ) • lact M a (M.rightModule.d x) :=
  leftActionTotal_leibniz A C _ _ ⟨a, ha⟩ x

/-! ### Rank one -/

section RankOne

variable (M : Bimodule A C) {m : ℤ} (v : M.rightModule.M)

/-- `a ↦ a v`. -/
def genL : A.A →ₗ[R] M.rightModule.M := (leftActionTotal A C M.rightModule M.leftAction.val).flip v

theorem genL_apply (a : A.A) : genL M v a = lact M a v := rfl

variable {M v} (hv : v ∈ M.rightModule.grading m) (hb : Function.Bijective (genL M v))

include hv in
theorem genL_mem {i : ℤ} {a : A.A} (ha : a ∈ A.grading i) : genL M v a ∈ M.rightModule.grading (i + m) := by
  rw [add_comm]; exact lact_mem M ha hv

/-- The inverse of `a ↦ a v`. -/
def genE : A.A ≃ₗ[R] M.rightModule.M := LinearEquiv.ofBijective (genL M v) hb

include hv in
theorem genE_symm_mem {p : ℤ} {x : M.rightModule.M} (hx : x ∈ M.rightModule.grading p) :
    (genE hb).symm x ∈ A.grading (p - m) := by
  refine mem_of_graded (𝒲 := M.rightModule.grading) (genL M v) (fun i a ha => genL_mem hv ha)
    hb.1 ?_
  have : genL M v ((genE hb).symm x) = x := (genE hb).apply_symm_apply x
  rw [this]; exact hx

theorem genE_symm_genL (a : A.A) : (genE hb).symm (genL M v a) = a :=
  (genE hb).symm_apply_apply a

/-- The values of `φ_v`, in `Aᵒᵖ`. -/
def phiF (m : ℤ) : M.rightModule.M →ₗ[R] (oppAlgebra A).A :=
  (opposite R A).equiv.symm.toLinearMap ∘ₗ gsign A.grading m ∘ₗ (genE hb).symm.toLinearMap

theorem phiF_genL {i : ℤ} {a : A.A} (ha : a ∈ A.grading i) :
    phiF hb m (genL M v a) = (opposite R A).equiv.symm ((m * i).negOnePow • a) := by
  simp only [phiF, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, genE_symm_genL, gsign_of_mem m ha]

include hv in
theorem phiF_mem {p : ℤ} {x : M.rightModule.M} (hx : x ∈ M.rightModule.grading p) :
    phiF hb m x ∈ (oppAlgebra A).grading (p + -m) := by
  have h := genE_symm_mem hv hb hx
  rw [phiF, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    (opposite R A).mem_grading_iff, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    gsign_of_mem m h, ← sub_eq_add_neg]
  exact Submodule.smul_of_tower_mem _ _ h

include hv in
theorem phiF_rlin (a : (oppAlgebra A).A) (x : M.rightModule.M) :
    phiF hb m (MulOpposite.op a • (show (opBim M).rightModule.M from x)) = phiF hb m x * a := by
  obtain ⟨c, rfl⟩ := hb.2 x
  induction a using DirectSum.Decomposition.inductionOn (oppAlgebra A).grading with
  | zero => simp
  | add a b ha hb' => rw [MulOpposite.op_add, add_smul, map_add, ha, hb', mul_add]
  | @homogeneous j a =>
    induction c using DirectSum.Decomposition.inductionOn A.grading with
    | zero =>
      simp only [map_zero, smul_zero, zero_mul]
    | add c c' hc hc' =>
      rw [map_add, smul_add, map_add, hc, hc', map_add, add_mul]
    | @homogeneous i c =>
      have hx := genL_mem hv c.2
      have ha' : (opposite R A).equiv a ∈ A.grading j := by
        rw [← (opposite R A).mem_grading_iff]; exact a.2
      rw [opBim_rsmul M _ hx _ a.2, map_zsmul_unit]
      rw [show lact M ((opposite R A).equiv a) (genL M v c) =
        genL M v ((opposite R A).equiv a * c) from (lact_mul M _ _ v).symm,
        phiF_genL hb (SetLike.mul_mem_graded ha' c.2), phiF_genL hb c.2]
      apply (opposite R A).equiv.injective
      have hmem : (opposite R A).equiv.symm ((m * i).negOnePow • (c : A.A)) ∈
          (oppAlgebra A).grading i := by
        rw [(opposite R A).mem_grading_iff, LinearEquiv.apply_symm_apply]
        exact Submodule.smul_of_tower_mem _ _ c.2
      rw [(opposite R A).map_mul_of_mem i j _ _ hmem a.2, map_zsmul_unit,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, smul_smul,
        mul_smul_comm, smul_smul]
      rw [← Int.negOnePow_add, ← Int.negOnePow_add]
      exact negOnePow_smul_congr ⟨j * m, by ring⟩ _

/-- **The functional `φ_v`**, with `φ_v (a v) = ±a`. -/
def phiV : (lMod M).grading (-m) :=
  ((lPres M).homogeneousEquiv (-m)).symm ⟨phiF hb m, fun _ _ hx => phiF_mem hv hb hx,
    fun a x => phiF_rlin hv hb a x⟩

theorem lv_phiV : lv M (phiV hv hb) = phiF hb m := by
  simp only [lv, phiV, LinearEquiv.apply_symm_apply]

theorem lev_phiV {i : ℤ} {a : A.A} (ha : a ∈ A.grading i) :
    lev M (phiV hv hb) (genL M v a) = (m * i).negOnePow • a := by
  rw [lev_apply, lv_phiV, phiF_genL hb ha, LinearEquiv.apply_symm_apply]

theorem lev_phiV_v : lev M (phiV hv hb) v = 1 := by
  have h := lev_phiV hv hb (SetLike.GradedOne.one_mem (A := A.grading))
  rw [genL_apply, lact_one, mul_zero, Int.negOnePow_zero, one_smul] at h
  exact h

theorem lev_zero' {q : ℤ} (h : (0 : (lMod M).M) ∈ (lMod M).grading q) (x : M.rightModule.M) :
    lev M ⟨0, h⟩ x = 0 := by
  rw [show (⟨0, h⟩ : (lMod M).grading q) = 0 from rfl, lev_apply, lv, map_zero]
  exact (opposite R A).equiv.map_zero

variable (hdv : M.rightModule.d v = 0)

include hdv in
theorem genL_d {i : ℤ} {a : A.A} (ha : a ∈ A.grading i) :
    M.rightModule.d (genL M v a) = genL M v (A.d a) := by
  rw [genL_apply, lact_d M ha, hdv, map_zero, smul_zero, add_zero]; rfl

include hdv in
theorem d_phiV : (lMod M).d ((phiV hv hb : (lMod M).grading (-m)) : (lMod M).M) = 0 := by
  have hd := (lMod M).d_mem (-m) _ (phiV hv hb).2
  refine pres_eq_of_val (H := lPres M) hd (Submodule.zero_mem _) fun z => ?_
  change lv M ⟨_, hd⟩ z = lv M ⟨0, Submodule.zero_mem _⟩ z
  apply (opposite R A).equiv.injective
  rw [← lev_apply, ← lev_apply, lev_zero', lev_d, sub_eq_zero]
  obtain ⟨c, rfl⟩ := hb.2 z
  induction c using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, map_add, map_add, hc, hc', map_add, smul_add]
  | @homogeneous i c =>
    rw [genL_d hdv c.2, lev_phiV hv hb c.2, lev_phiV hv hb (A.d_mem i _ c.2), map_zsmul_unit,
      smul_smul, ← Int.negOnePow_add]
    exact negOnePow_smul_congr ⟨0, by ring⟩ _

/-- `φ_v` in the carrier of `Λ M`. -/
def phiD : (lDual M).rightModule.M := (phiV hv hb : (lMod M).grading (-m)).1

theorem phiD_mem : phiD hv hb ∈ (lDual M).rightModule.grading (-m) := (phiV hv hb).2

/-- `a ↦ a φ_v`. -/
def psiL : A.A →ₗ[R] (lDual M).rightModule.M where
  toFun a := MulOpposite.op a • phiD hv hb
  map_add' a b := by rw [MulOpposite.op_add, add_smul]
  map_smul' r a := by rw [MulOpposite.op_smul, smul_assoc]; rfl

theorem psiL_mem {i : ℤ} {a : A.A} (ha : a ∈ A.grading i) :
    psiL hv hb a ∈ (lDual M).rightModule.grading (i + -m) := by
  have h := (lDual M).rightModule.smul_mem (-m) i _ a (phiD_mem hv hb) ha
  rwa [add_comm] at h

include hdv in
/-- **`Λ M` is free on `φ_v`**: the map `A[m] → Λ M`, `a ↦ a φ_v`. -/
def psiR : shift (regularModule A) m ⟶ (lDual M).rightModule where
  toFun := psiL hv hb
  map_smul a b := by
    change MulOpposite.op ((show A.A from a) * b) • phiD hv hb =
      MulOpposite.op b • MulOpposite.op (show A.A from a) • phiD hv hb
    rw [MulOpposite.op_mul, mul_smul]
  map_grading n a ha := by
    have h := psiL_mem hv hb ha
    rwa [show n + m + -m = n by ring] at h
  map_d := LinearMap.ext fun a => by
    change psiL hv hb (m.negOnePow • A.d (show A.A from a)) =
      (lDual M).rightModule.d (psiL hv hb (show A.A from a))
    have hφ : (lMod M).d ((phiV hv hb : (lMod M).grading (-m)) : (lMod M).M) = 0 :=
      d_phiV hv hb hdv
    rw [map_zsmul_unit]
    change _ = (lDual M).rightModule.d (MulOpposite.op (show A.A from a) • phiD hv hb)
    rw [leibniz_apply (lDual M).rightModule (-m) (phiD hv hb) (phiD_mem hv hb) (show A.A from a)]
    have hφ' : (lDual M).rightModule.d (phiD hv hb) = 0 := hφ
    rw [hφ', smul_zero, zero_add, Int.negOnePow_neg]
    rfl

theorem psiL_mem' {i : ℤ} {a : A.A} (ha : a ∈ A.grading i) :
    psiL hv hb a ∈ (lMod M).grading (-m + i) := by
  have := psiL_mem hv hb ha; rwa [add_comm] at this

theorem lev_psiL {i : ℤ} {a : A.A} (ha : a ∈ A.grading i) {p : ℤ} {x : M.rightModule.M}
    (hx : x ∈ M.rightModule.grading p) :
    lev M ⟨psiL hv hb a, psiL_mem' hv hb ha⟩ x = (i * p).negOnePow • (lev M (phiV hv hb) x * a) :=
  lev_rsmul M (phiV hv hb) ha _ hx

theorem psiL_injective : Function.Injective (psiL hv hb) := by
  refine injective_of_graded (𝒱 := A.grading) (𝒲 := (lDual M).rightModule.grading) _
    (fun i a ha => psiL_mem hv hb ha) fun i a ha h0 => ?_
  have h := lev_psiL hv hb ha hv
  have hz : (⟨psiL hv hb a, psiL_mem' hv hb ha⟩ :
      (lMod M).grading (-m + i)) = ⟨0, Submodule.zero_mem _⟩ := Subtype.ext h0
  rw [hz, lev_zero', lev_phiV_v, one_mul] at h
  have := congrArg (fun y => (i * m).negOnePow • y) h
  simp only [smul_zero, smul_smul, ← Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _),
    one_smul] at this
  exact this.symm

theorem psiL_surjective : Function.Surjective (psiL hv hb) := by
  refine surjective_of_graded (𝒲 := (lDual M).rightModule.grading) _ fun q φ hφ => ?_
  set φ' : (lMod M).grading q := ⟨show (lMod M).M from φ, hφ⟩
  have hb' : lev M φ' v ∈ A.grading (m + q) := lev_mem M φ' hv
  refine ⟨(m * (q + 1)).negOnePow • lev M φ' v, ?_⟩
  have hmem : psiL hv hb ((m * (q + 1)).negOnePow • lev M φ' v) ∈ (lMod M).grading q := by
    have := psiL_mem hv hb (Submodule.smul_of_tower_mem _ (m * (q + 1)).negOnePow hb')
    rwa [show m + q + -m = q by ring] at this
  refine pres_eq_of_val (H := lPres M) hmem hφ fun z => ?_
  change lv M ⟨_, hmem⟩ z = lv M φ' z
  apply (opposite R A).equiv.injective
  rw [← lev_apply, ← lev_apply]
  have hmem' := psiL_mem' hv hb hb'
  have e1 : ∀ (y : (lMod M).M) (hy : y ∈ (lMod M).grading q),
      y = (m * (q + 1)).negOnePow • (show (lMod M).M from psiL hv hb (lev M φ' v)) → ∀ z,
        lev M ⟨y, hy⟩ z = (m * (q + 1)).negOnePow • lev M ⟨_, hmem'⟩ z := by
    rintro y hy rfl z
    have hy' : (m * (q + 1)).negOnePow • (show (lMod M).M from psiL hv hb (lev M φ' v)) ∈
        (lMod M).grading (-m + (m + q)) := by
      rw [show -m + (m + q) = q by ring]; exact hy
    have h1 : lv M ⟨_, hy⟩ = lv M ⟨_, hy'⟩ := lv_congr M (by ring) _ hy hy'
    have h2 := lv_zsmul M (m * (q + 1)).negOnePow _ hmem' hy'
    show (opposite R A).equiv (lv M ⟨_, hy⟩ z) =
      (m * (q + 1)).negOnePow • (opposite R A).equiv (lv M ⟨_, hmem'⟩ z)
    refine (congrArg (fun f => (opposite R A).equiv (f z)) (h1.trans h2)).trans ?_
    rw [LinearMap.smul_apply, map_zsmul_unit]
  rw [e1 _ hmem (map_zsmul_unit _ _ _)]
  obtain ⟨c, rfl⟩ := hb.2 z
  induction c using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, map_add, smul_add, hc, hc']
  | @homogeneous i c =>
    rw [lev_psiL hv hb hb' (genL_mem hv c.2), lev_phiV hv hb c.2, genL_apply,
      lev_lact M _ hv c.2, smul_mul_assoc, smul_smul, smul_smul, ← Int.negOnePow_add,
      ← Int.negOnePow_add]
    obtain ⟨r, hr⟩ := Int.even_mul_succ_self m
    exact negOnePow_smul_congr ⟨m * q + m * i + r, by linear_combination hr⟩ _

include hv hb hdv in
theorem kProj_rankOne :
    (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj (lDual M).rightModule) := by
  have : IsIso (psiR hv hb hdv) :=
    isIso_of_bijective _ ⟨psiL_injective hv hb, psiL_surjective hv hb⟩
  exact leftOrthogonal_acyclic_of_iso A (asIso (psiR hv hb hdv))
    (leftOrthogonal_acyclic_toHomotopyCategory_shift_regularModule A m)

include hv hb in
theorem epsL_injective_rankOne : Function.Injective (epsL M) := by
  refine injective_of_graded (m := 0) (𝒱 := M.rightModule.grading)
    (𝒲 := (ddPres M).module.grading) _
    (fun i x hx => by rw [add_zero]; exact epsL_mem M hx) fun p x hx h0 => ?_
  have h := epsL_val M hx (epsL_mem M hx) _ (phiV hv hb).2
  have hz : (⟨epsL M x, epsL_mem M hx⟩ : (ddPres M).module.grading p) = 0 := Subtype.ext h0
  rw [hz, map_zero] at h
  have h' : (p * -m).negOnePow • lev M (phiV hv hb) x = 0 := h.symm
  have hc := genE_symm_mem hv hb hx
  have hxc : x = genL M v ((genE hb).symm x) := ((genE hb).apply_symm_apply x).symm
  rw [hxc, lev_phiV hv hb hc, smul_smul] at h'
  have hc0 : (genE hb).symm x = 0 := by
    have := congrArg (fun y => ((p * -m).negOnePow * (m * (p - m)).negOnePow)⁻¹ • y) h'
    simpa only [smul_zero, inv_smul_smul] using this
  rw [hxc, hc0, map_zero]

include hv hb in
theorem epsL_surjective_rankOne : Function.Surjective (epsL M) := by
  refine surjective_of_graded (𝒲 := (ddPres M).module.grading) _ fun p y hy => ?_
  have hc : ((ddPres M).homogeneousEquiv p ⟨y, hy⟩).val (phiD hv hb) ∈ A.grading (-m + p) :=
    ((ddPres M).homogeneousEquiv p ⟨y, hy⟩).property.1 (-m) _ (phiD_mem hv hb)
  set c := ((ddPres M).homogeneousEquiv p ⟨y, hy⟩).val (phiD hv hb)
  have hsc : m.negOnePow • c ∈ A.grading (-m + p) := Submodule.smul_of_tower_mem _ _ hc
  have hx : genL M v (m.negOnePow • c) ∈ M.rightModule.grading p := by
    have := genL_mem hv hsc; rwa [show -m + p + m = p by ring] at this
  refine ⟨genL M v (m.negOnePow • c), ?_⟩
  refine pres_eq_of_val (H := ddPres M) (epsL_mem M hx) hy fun z => ?_
  obtain ⟨a, rfl⟩ := psiL_surjective hv hb z
  change ((ddPres M).homogeneousEquiv p ⟨_, epsL_mem M hx⟩).val
      (MulOpposite.op a • phiD hv hb) =
    ((ddPres M).homogeneousEquiv p ⟨y, hy⟩).val (MulOpposite.op a • phiD hv hb)
  rw [((ddPres M).homogeneousEquiv p ⟨_, epsL_mem M hx⟩).property.2 a,
    ((ddPres M).homogeneousEquiv p ⟨y, hy⟩).property.2 a]
  congr 1
  have e := epsL_val M hx (epsL_mem M hx) _ (phiV hv hb).2
  refine e.trans ?_
  change (p * -m).negOnePow • lev M (phiV hv hb) (genL M v (m.negOnePow • c)) = c
  rw [lev_phiV hv hb hsc, smul_smul, smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add,
    Int.negOnePow_even _ ?_, one_smul]
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self m
  exact ⟨m - r, by linear_combination (-1 : ℤ) * hr⟩

include hv hb hdv in
/-- **Rank one modules have the duality property.** -/
theorem good_rankOne : Good M :=
  ⟨kProj_rankOne hv hb hdv, epsL_injective_rankOne hv hb, epsL_surjective_rankOne hv hb⟩

end RankOne

end DifferentialGraded.Bimodule
