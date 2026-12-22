module

public import GorensteinSymmetry.Part4.OpBimodule
public import GorensteinSymmetry.Part4.HomExact

/-! # The left dual of a bimodule

For a dg `(A, B)`-bimodule `M`, the left dual `Λ M = Hom_A(M, A)` (left `A`-linear maps) is a
dg `(B, A)`-bimodule. It is built as `Hom_{Aᵒᵖ}(Mᵒᵖ, Aᵒᵖ)` read back through opposite bimodules.
A homogeneous element `φ` of degree `q` has a value map `ev φ : M → A` with
`ev φ (a x) = (-1)^{q |a|} a (ev φ x)`. The evaluation `ε x = (φ ↦ (-1)^{|x| |φ|} ev φ x)` is a
bimodule map `M → Hom_A(Λ M, A)`. -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule DifferentialGradedAlgebra
open scoped TensorProduct

namespace DifferentialGraded.Bimodule

universe u

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra.{u, u} R}

/-- Sign arithmetic: `(-1)^a (-1)^b = (-1)^c` when `a + b - c` is even. -/
theorem negOnePow_mul_eq' {a b c : ℤ} (h : Even (a + b - c)) :
    a.negOnePow * b.negOnePow = c.negOnePow := by
  rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
  exact h

/-- The presentation of `Hom_{Aᵒᵖ}(Mᵒᵖ, Aᵒᵖ)`. -/
abbrev lPres (M : Bimodule A B) :=
  homPres (opBim M) (regularBimodule (oppAlgebra A))

/-- The module `Hom_{Aᵒᵖ}(Mᵒᵖ, Aᵒᵖ)` underlying the left dual. -/
abbrev lMod (M : Bimodule A B) : DifferentialGradedModule.{u, u, u} (oppAlgebra B) :=
  homMod (opBim M) (regularBimodule (oppAlgebra A))

/-- **The left dual** `Λ M = Hom_A(M, A)`, a `(B, A)`-bimodule. -/
abbrev lDual (M : Bimodule A B) : Bimodule B A :=
  unopBim (homBimod (opBim M) (regularBimodule (oppAlgebra A)))

/-- The homogeneous map `Mᵒᵖ → Aᵒᵖ` of a homogeneous element of the left dual. -/
def lv (M : Bimodule A B) {q : ℤ} (φ : (lMod M).grading q) :
    M.rightModule.M →ₗ[R] (oppAlgebra A).A :=
  ((lPres M).homogeneousEquiv q φ).val

theorem lv_mem (M : Bimodule A B) {p q : ℤ} (φ : (lMod M).grading q) {x : M.rightModule.M}
    (hx : x ∈ M.rightModule.grading p) : lv M φ x ∈ (oppAlgebra A).grading (p + q) :=
  ((lPres M).homogeneousEquiv q φ).property.1 p x hx

theorem lv_rlin (M : Bimodule A B) {q : ℤ} (φ : (lMod M).grading q) (x : M.rightModule.M)
    (a : (oppAlgebra A).A) :
    lv M φ (MulOpposite.op a • (show (opBim M).rightModule.M from x)) = lv M φ x * a :=
  ((lPres M).homogeneousEquiv q φ).property.2 a x

/-- The value map of a homogeneous element of the left dual. -/
def lev (M : Bimodule A B) {q : ℤ} (φ : (lMod M).grading q) : M.rightModule.M →ₗ[R] A.A :=
  (opposite R A).equiv.toLinearMap ∘ₗ lv M φ

theorem lev_apply (M : Bimodule A B) {q : ℤ} (φ : (lMod M).grading q) (x : M.rightModule.M) :
    lev M φ x = (opposite R A).equiv (lv M φ x) := rfl

theorem lev_mem (M : Bimodule A B) {p q : ℤ} (φ : (lMod M).grading q) {x : M.rightModule.M}
    (hx : x ∈ M.rightModule.grading p) : lev M φ x ∈ A.grading (p + q) := by
  exact ((opposite R A).mem_grading_iff (p + q) _).mp (lv_mem M φ hx)

/-- **Left linearity** of the value map, with the Koszul sign. -/
theorem lev_lact (M : Bimodule A B) {p q m : ℤ} (φ : (lMod M).grading q) {x : M.rightModule.M}
    (hx : x ∈ M.rightModule.grading p) {a : A.A} (ha : a ∈ A.grading m) :
    lev M φ (lact M a x) = (q * m).negOnePow • (a * lev M φ x) := by
  set a' : (oppAlgebra A).A := (opposite R A).equiv.symm a
  have ha' : a' ∈ (oppAlgebra A).grading m := by
    rw [(opposite R A).mem_grading_iff]; simpa [a'] using ha
  have hlin := lv_rlin M φ x a'
  rw [opBim_rsmul M x hx a' ha', map_zsmul_unit] at hlin
  simp only [a', LinearEquiv.apply_symm_apply] at hlin
  have hy := lv_mem M φ hx
  have hmul := (opposite R A).map_mul_of_mem (p + q) m _ a' hy ha'
  have h2 := congrArg (opposite R A).equiv hlin
  rw [map_zsmul_unit, hmul] at h2
  simp only [a', LinearEquiv.apply_symm_apply] at h2
  rw [lev_apply, lev_apply]
  have hs : (m * p).negOnePow * ((p + q) * m).negOnePow = (q * m).negOnePow := by
    rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
    exact ⟨m * p, by ring⟩
  calc (opposite R A).equiv (lv M φ (lact M a x))
      = (m * p).negOnePow • ((m * p).negOnePow •
          (opposite R A).equiv (lv M φ (lact M a x))) := by
        rw [smul_smul, ← Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _), one_smul]
    _ = (q * m).negOnePow • (a * (opposite R A).equiv (lv M φ x)) := by
        rw [h2, smul_smul, hs]

theorem lv_congr (M : Bimodule A B) {q q' : ℤ} (hq : q = q') (φ : (lMod M).M)
    (h : φ ∈ (lMod M).grading q) (h' : φ ∈ (lMod M).grading q') :
    lv M ⟨φ, h⟩ = lv M ⟨φ, h'⟩ := by
  subst hq; rfl

theorem lv_zsmul (M : Bimodule A B) {q : ℤ} (c : ℤˣ) (φ : (lMod M).M)
    (h : φ ∈ (lMod M).grading q) (h' : c • φ ∈ (lMod M).grading q) :
    lv M ⟨c • φ, h'⟩ = c • lv M ⟨φ, h⟩ := by
  have : (⟨c • φ, h'⟩ : (lMod M).grading q) = c • ⟨φ, h⟩ := rfl
  rw [lv, this, map_zsmul_unit]
  rfl

/-- The left action on a Hom bimodule is the homogeneous postcomposition map. -/
theorem lact_homBimod {C : DifferentialGradedAlgebra.{u, u} R} (T : Bimodule A B)
    (P : Bimodule C B) {n : ℤ} (c : C.A) (hc : c ∈ C.grading n) (φ : (homMod T P).M) :
    lact (homBimod T P) c φ = (homActH T P ⟨c, hc⟩).val φ := by
  rw [lact, leftActionTotal_apply C A _ _ n ⟨c, hc⟩]
  exact congrArg (fun f : (homMod T P).M →ₗ[R] (homMod T P).M => f φ)
    (totalizeCochain_homogeneousMapCochain A (homMod T P) n (homActH T P ⟨c, hc⟩))

/-- **The right `A`-action on the left dual**: `ev (φ a) x = (-1)^{|a||x|} (ev φ x) a`. -/
theorem lev_rsmul (M : Bimodule A B) {p q m : ℤ} (φ : (lMod M).grading q) {a : A.A}
    (ha : a ∈ A.grading m)
    (h : (MulOpposite.op a • (show (lDual M).rightModule.M from (φ : (lMod M).M))) ∈
      (lMod M).grading (q + m)) {x : M.rightModule.M} (hx : x ∈ M.rightModule.grading p) :
    lev M ⟨_, h⟩ x = (m * p).negOnePow • (lev M φ x * a) := by
  set a' : (oppAlgebra A).A := (opposite R A).equiv.symm a
  have ha' : a' ∈ (oppAlgebra A).grading m := by
    rw [(opposite R A).mem_grading_iff]; simpa [a'] using ha
  have e1 := unopBim_rsmul (homBimod (opBim M) (regularBimodule (oppAlgebra A)))
    (φ : (lMod M).M) φ.property a ha
  rw [lact_homBimod _ _ a' ha'] at e1
  have hψ := homActH_mem (regularBimodule (oppAlgebra A)) (opBim M) ⟨a', ha'⟩ φ
  have hψ' : (homActH (opBim M) (regularBimodule (oppAlgebra A)) ⟨a', ha'⟩).val φ ∈
      (lMod M).grading (q + m) := by rw [add_comm]; exact hψ
  have e2 : lv M ⟨_, h⟩ = (m * q).negOnePow • lv M ⟨_, hψ'⟩ := by
    have h'' : (m * q).negOnePow •
        (homActH (opBim M) (regularBimodule (oppAlgebra A)) ⟨a', ha'⟩).val φ ∈
        (lMod M).grading (q + m) := by have h0 := h; rw [e1] at h0; exact h0
    rw [show (⟨_, h⟩ : (lMod M).grading (q + m)) = ⟨_, h''⟩ from Subtype.ext e1]
    exact lv_zsmul M _ _ hψ' h''
  have e3 : lv M ⟨_, hψ'⟩ x = a' * lv M φ x := by
    rw [lv_congr M (add_comm q m) _ hψ' hψ]
    exact (homActH_val (regularBimodule (oppAlgebra A)) (opBim M) ⟨a', ha'⟩ φ hψ x).trans
      (leftMulRegular_apply ⟨a', ha'⟩ _)
  rw [lev_apply, lev_apply, e2, LinearMap.smul_apply, e3, map_zsmul_unit,
    (opposite R A).map_mul_of_mem m (p + q) a' _ ha' (lv_mem M φ hx)]
  simp only [a', LinearEquiv.apply_symm_apply, smul_smul]
  congr 1
  apply negOnePow_mul_eq'
  exact ⟨m * q, by ring⟩


/-- **The left `B`-action on the left dual** is precomposition with the right action:
`ev (b φ) x = (-1)^{|b|(|φ| + |x|)} ev φ (x b)`. -/
theorem lev_lactDual (M : Bimodule A B) {p q m : ℤ} (φ : (lMod M).grading q) {b : B.A}
    (hb : b ∈ B.grading m)
    (h : lact (lDual M) b (φ : (lMod M).M) ∈ (lMod M).grading (q + m))
    {x : M.rightModule.M} (hx : x ∈ M.rightModule.grading p) :
    lev M ⟨_, h⟩ x = (m * q + m * p).negOnePow • lev M φ (MulOpposite.op b • x) := by
  set b' : (oppAlgebra B).A := (opposite R B).equiv.symm b
  have hb' : b' ∈ (oppAlgebra B).grading m := by
    rw [(opposite R B).mem_grading_iff]; simpa [b'] using hb
  have e1 := unopBim_lact (homBimod (opBim M) (regularBimodule (oppAlgebra A)))
    (φ : (lMod M).M) φ.property b hb
  have hψ : MulOpposite.op b' • (φ : (lMod M).M) ∈ (lMod M).grading (q + m) :=
    (lMod M).smul_mem q m _ b' φ.property hb'
  have e2 : lv M ⟨_, h⟩ = (m * q).negOnePow • lv M ⟨_, hψ⟩ := by
    have h'' : (m * q).negOnePow • (MulOpposite.op b' • (φ : (lMod M).M)) ∈
        (lMod M).grading (q + m) := by have h0 := h; rw [e1] at h0; exact h0
    rw [show (⟨_, h⟩ : (lMod M).grading (q + m)) = ⟨_, h''⟩ from Subtype.ext e1]
    exact lv_zsmul M _ _ hψ h''
  have e3 : lv M ⟨_, hψ⟩ x = lv M φ (lact (opBim M) b' x) := by
    have := (lPres M).map_smul q m p φ ⟨b', hb'⟩ ⟨x, hx⟩
    refine this.trans ?_
    congr 1
    rw [lact, leftActionTotal_apply (oppAlgebra B) (oppAlgebra A) (opBim M).rightModule
      (opBim M).leftAction.val m ⟨b', hb'⟩,
      totalizeCochain_apply (oppAlgebra A) (opBim M).rightModule m p _ ⟨x, hx⟩]
    rfl
  rw [lev_apply, lev_apply, e2, LinearMap.smul_apply, e3, opBim_lact M x hx b' hb']
  simp only [b', LinearEquiv.apply_symm_apply, Units.smul_def, map_zsmul, smul_smul,
    Int.negOnePow_add, Units.val_mul]

/-- **The differential of the left dual**: `ev (d φ) x = d (ev φ x) - (-1)^{|φ|} ev φ (d x)`. -/
theorem lev_d (M : Bimodule A B) {q : ℤ} (φ : (lMod M).grading q)
    (h : (lMod M).d (φ : (lMod M).M) ∈ (lMod M).grading (q + 1)) (x : M.rightModule.M) :
    lev M ⟨_, h⟩ x = A.d (lev M φ x) - q.negOnePow • lev M φ (M.rightModule.d x) := by
  have e := (lPres M).map_d q φ
  have e' : lv M ⟨_, h⟩ x = (homogeneousMapDifferential (oppAlgebra A)
      ((lPres M).homogeneousEquiv q φ)).val x := by
    rw [← e]; rfl
  rw [lev_apply, lev_apply, lev_apply, e']
  change (opposite R A).equiv ((oppAlgebra A).d (lv M φ x) -
    DifferentialGraded.gradedSign R q • lv M φ (M.rightModule.d x)) = _
  rw [map_sub, (opposite R A).map_d, ← DifferentialGraded.intCast_negOnePow, map_smul,
    Units.smul_def, Int.cast_smul_eq_zsmul]

/-! ### The evaluation `ε : M → Hom_A(Λ M, A)` -/

/-- `lev` at a fixed `x`, linear in the homogeneous element. -/
def levL (M : Bimodule A B) (q : ℤ) (x : M.rightModule.M) : (lMod M).grading q →ₗ[R] A.A where
  toFun φ := lev M φ x
  map_add' φ ψ := by
    simp only [lev_apply, lv, map_add, Submodule.coe_add]
    exact (opposite R A).equiv.map_add _ _
  map_smul' r φ := by
    simp only [lev_apply, lv, map_smul, Submodule.coe_smul, RingHom.id_apply]
    exact (opposite R A).equiv.map_smul _ _

/-- The value `φ ↦ (-1)^{p |φ|} ev φ x` of the evaluation at `x`, for `x` of degree `p`. -/
def epsVal (M : Bimodule A B) (p : ℤ) (x : M.rightModule.M) : (lMod M).M →ₗ[R] A.A :=
  (DirectSum.toModule R ℤ A.A (fun q => ((p * q).negOnePow : ℤ) • levL M q x)).comp
    (DirectSum.decomposeLinearEquiv (lMod M).grading).toLinearMap

theorem epsVal_apply (M : Bimodule A B) (p : ℤ) (x : M.rightModule.M) {q : ℤ}
    (φ : (lMod M).grading q) : epsVal M p x φ = (p * q).negOnePow • lev M φ x := by
  have hdec : DirectSum.decomposeLinearEquiv (lMod M).grading (φ : (lMod M).M) =
      DirectSum.lof R ℤ (fun i => (lMod M).grading i) q φ := by simp
  simp only [epsVal, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hdec,
    DirectSum.toModule_lof, LinearMap.smul_apply, Units.smul_def]
  rfl

/-- Two linear maps out of `lMod M` agreeing on homogeneous elements are equal. -/
theorem lMod_ext (M : Bimodule A B) {V : Type u} [AddCommGroup V] [Module R V]
    {f g : (lMod M).M →ₗ[R] V} (h : ∀ q (φ : (lMod M).grading q), f φ = g φ) : f = g := by
  ext φ
  induction φ using DirectSum.Decomposition.inductionOn (lMod M).grading with
  | zero => simp
  | add φ ψ hφ hψ => simp only [map_add, hφ, hψ]
  | homogeneous φ => exact h _ φ

/-- `epsVal` on the right `A`-module of the left dual. -/
def epsValD (M : Bimodule A B) (p : ℤ) (x : M.rightModule.M) :
    (lDual M).rightModule.M →ₗ[R] A.A := epsVal M p x

theorem epsValD_apply (M : Bimodule A B) (p : ℤ) (x : M.rightModule.M) {q : ℤ}
    (φ : (lMod M).M) (hφ : φ ∈ (lMod M).grading q) :
    epsValD M p x φ = (p * q).negOnePow • lev M ⟨φ, hφ⟩ x :=
  epsVal_apply M p x ⟨φ, hφ⟩

theorem epsValD_mem (M : Bimodule A B) {p : ℤ} {x : M.rightModule.M}
    (hx : x ∈ M.rightModule.grading p) :
    epsValD M p x ∈ HomogeneousMap A (lDual M).rightModule (regularModule A) p := by
  refine ⟨fun i φ hφ => ?_, fun a φ => ?_⟩
  · rw [epsValD_apply M p x φ hφ, Units.smul_def, add_comm]
    exact zsmul_mem (lev_mem M ⟨φ, hφ⟩ hx) _
  · change epsValD M p x (MulOpposite.op a • φ) = epsValD M p x φ * a
    induction a using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp
    | add a b ha hb =>
      rw [MulOpposite.op_add, add_smul, map_add, ha, hb, mul_add]
    | @homogeneous m a =>
      induction φ using DirectSum.Decomposition.inductionOn (lDual M).rightModule.grading with
      | zero => simp
      | add φ ψ hφ hψ => rw [smul_add, map_add, hφ, hψ, map_add, add_mul]
      | @homogeneous q φ =>
        have h : (MulOpposite.op (a : A.A) • (φ : (lDual M).rightModule.M)) ∈
            (lMod M).grading (q + m) :=
          (lDual M).rightModule.smul_mem q m _ a φ.property a.property
        rw [epsValD_apply M p x _ h, epsValD_apply M p x _ φ.property,
          lev_rsmul M ⟨_, φ.property⟩ a.property h hx]
        simp only [Units.smul_def, smul_smul, smul_mul_assoc]
        congr 1
        rw [← Units.val_mul, ← Int.negOnePow_add]
        congr 1
        rw [Int.negOnePow_eq_iff]
        exact ⟨m * p, by ring⟩

theorem epsVal_add (M : Bimodule A B) (p : ℤ) (x y : M.rightModule.M) :
    epsVal M p (x + y) = epsVal M p x + epsVal M p y :=
  lMod_ext M fun q φ => by
    rw [LinearMap.add_apply, epsVal_apply, epsVal_apply, epsVal_apply, map_add, smul_add]

theorem epsVal_smul (M : Bimodule A B) (p : ℤ) (r : R) (x : M.rightModule.M) :
    epsVal M p (r • x) = r • epsVal M p x :=
  lMod_ext M fun q φ => by
    rw [LinearMap.smul_apply, epsVal_apply, epsVal_apply, map_smul, smul_comm]

/-- The presentation of the double dual `Hom_A(Λ M, A)`. -/
abbrev ddPres (M : Bimodule A B) := homDualPresentation (lDual M)

/-- The degree-`p` piece of the evaluation. -/
def epsG (M : Bimodule A B) (p : ℤ) :
    M.rightModule.grading p →ₗ[R] (ddPres M).module.grading p where
  toFun x := ((ddPres M).homogeneousEquiv p).symm ⟨epsValD M p x, epsValD_mem M x.property⟩
  map_add' x y := by
    rw [← map_add]; congr 1; exact Subtype.ext (epsVal_add M p x y)
  map_smul' r x := by
    rw [RingHom.id_apply, ← map_smul]; congr 1; exact Subtype.ext (epsVal_smul M p r x)

/-- The evaluation `ε : M → Hom_A(Λ M, A)`, as a linear map. -/
def epsL (M : Bimodule A B) : M.rightModule.M →ₗ[R] (ddPres M).module.M :=
  (DirectSum.toModule R ℤ (ddPres M).module.M
      (fun p => ((ddPres M).module.grading p).subtype ∘ₗ epsG M p)).comp
    (DirectSum.decomposeLinearEquiv M.rightModule.grading).toLinearMap

theorem epsL_apply_grading (M : Bimodule A B) {p : ℤ} (x : M.rightModule.grading p) :
    epsL M (x : M.rightModule.M) = (epsG M p x : (ddPres M).module.M) := by
  have hdec : DirectSum.decomposeLinearEquiv M.rightModule.grading (x : M.rightModule.M) =
      DirectSum.lof R ℤ (fun i => M.rightModule.grading i) p x := by simp
  simp only [epsL, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hdec,
    DirectSum.toModule_lof, Submodule.coe_subtype]

theorem epsL_mem (M : Bimodule A B) {p : ℤ} {x : M.rightModule.M}
    (hx : x ∈ M.rightModule.grading p) : epsL M x ∈ (ddPres M).module.grading p := by
  rw [show x = ((⟨x, hx⟩ : M.rightModule.grading p) : M.rightModule.M) from rfl,
    epsL_apply_grading]
  exact (epsG M p ⟨x, hx⟩).property

/-- **The value of the evaluation**: `ε x φ = (-1)^{|x| |φ|} ev φ x`. -/
theorem epsL_val (M : Bimodule A B) {p q : ℤ} {x : M.rightModule.M}
    (hx : x ∈ M.rightModule.grading p) (h : epsL M x ∈ (ddPres M).module.grading p)
    (φ : (lMod M).M) (hφ : φ ∈ (lMod M).grading q) :
    ((ddPres M).homogeneousEquiv p ⟨epsL M x, h⟩).val φ = (p * q).negOnePow • lev M ⟨φ, hφ⟩ x := by
  rw [show (⟨epsL M x, h⟩ : (ddPres M).module.grading p) = epsG M p ⟨x, hx⟩ from
    Subtype.ext (epsL_apply_grading M ⟨x, hx⟩)]
  simp only [epsG, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
  exact epsValD_apply M p x φ hφ

/-- The left action of a homogeneous element on a bimodule, on a homogeneous element. -/
theorem lact_apply_grading {C D : DifferentialGradedAlgebra.{u, u} R} (N : Bimodule C D)
    {n p : ℤ} (c : C.grading n) (y : N.rightModule.grading p) :
    lact N (c : C.A) (y : N.rightModule.M) =
      ((show N.rightModule.grading (p + n) from
        (N.leftAction.val.action n c).v p (p + n) (by omega) y) : N.rightModule.M) := by
  rw [lact, leftActionTotal_apply C D N.rightModule N.leftAction.val n c]
  exact totalizeCochain_apply_of_eq D N.rightModule n p (p + n) rfl _ y

/-- Changing a unit sign by an even amount. -/
theorem negOnePow_smul_congr {V : Type*} [AddCommGroup V] {a b : ℤ} (h : Even (a - b)) (v : V) :
    a.negOnePow • v = b.negOnePow • v := by
  rw [(Int.negOnePow_eq_iff a b).mpr h]

/-- `ε` is right `B`-linear. -/
theorem epsL_rsmul (M : Bimodule A B) (x : M.rightModule.M) (b : B.A) :
    epsL M (MulOpposite.op b • x) = MulOpposite.op b • epsL M x := by
  induction b using DirectSum.Decomposition.inductionOn B.grading with
  | zero => simp
  | add a b ha hb => rw [MulOpposite.op_add, add_smul, map_add, ha, hb, add_smul]
  | @homogeneous m b =>
    induction x using DirectSum.Decomposition.inductionOn M.rightModule.grading with
    | zero => simp
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | @homogeneous p x =>
      have hbx : MulOpposite.op (b : B.A) • (x : M.rightModule.M) ∈
          M.rightModule.grading (p + m) :=
        M.rightModule.smul_mem p m _ b x.property b.property
      let y : (ddPres M).module.grading p := ⟨_, epsL_mem M x.property⟩
      have hy : MulOpposite.op (b : B.A) • (y : (ddPres M).module.M) ∈
          (ddPres M).module.grading (p + m) :=
        (ddPres M).module.smul_mem p m _ b y.property b.property
      refine eq_of_homogeneousEquiv (H := ddPres M) ⟨_, epsL_mem M hbx⟩ ⟨_, hy⟩ fun z => ?_
      induction z using DirectSum.Decomposition.inductionOn (lDual M).rightModule.grading with
      | zero => simp only [map_zero]
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | @homogeneous q z =>
        have hm := (ddPres M).map_smul p m q y b z
        refine Eq.trans ?_ hm.symm
        rw [← lact_apply_grading (lDual M) b z]
        have hbz : lact (lDual M) (b : B.A) (z : (lDual M).rightModule.M) ∈ (lMod M).grading (q + m) := by
          rw [lact_apply_grading (lDual M) b z]; exact Submodule.coe_mem _
        rw [epsL_val M hbx _ _ z.property,
          show ((ddPres M).homogeneousEquiv p y).val (lact (lDual M) (b : B.A) (z : (lDual M).rightModule.M))
            = ((ddPres M).homogeneousEquiv p ⟨_, epsL_mem M x.property⟩).val
              (lact (lDual M) (b : B.A) (z : (lDual M).rightModule.M)) from rfl,
          epsL_val M x.property _ _ hbz, lev_lactDual M ⟨_, z.property⟩ b.property hbz x.property,
          smul_smul, ← Int.negOnePow_add]
        apply negOnePow_smul_congr
        exact ⟨-(p * m), by ring⟩

/-- The sign identity behind `ε ∘ d = d ∘ ε`. -/
theorem eps_d_sign {V : Type*} [AddCommGroup V] [Module R V] (p q : ℤ) (D L : V) :
    ((p + 1) * q).negOnePow • L = (p * q).negOnePow • D -
      DifferentialGraded.gradedSign R p • ((p * (q + 1)).negOnePow • (D - q.negOnePow • L)) := by
  rw [← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul, ← Units.smul_def,
    smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, ← Int.negOnePow_add,
    ← Int.negOnePow_add,
    negOnePow_smul_congr (a := p + p * (q + 1)) (b := p * q) ⟨p, by ring⟩,
    negOnePow_smul_congr (a := p + p * (q + 1) + q) (b := (p + 1) * q) ⟨p, by ring⟩]
  abel

/-- `ε` commutes with the differentials. -/
theorem epsL_d (M : Bimodule A B) (x : M.rightModule.M) :
    epsL M (M.rightModule.d x) = (ddPres M).module.d (epsL M x) := by
  induction x using DirectSum.Decomposition.inductionOn M.rightModule.grading with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous p x =>
    have hdx : M.rightModule.d x ∈ M.rightModule.grading (p + 1) :=
      M.rightModule.d_mem p x x.property
    let y : (ddPres M).module.grading p := ⟨_, epsL_mem M x.property⟩
    have hdy : (ddPres M).module.d y ∈ (ddPres M).module.grading (p + 1) :=
      ((ddPres M).module.gradedDifferential p y).property
    refine eq_of_homogeneousEquiv (H := ddPres M) ⟨_, epsL_mem M hdx⟩ ⟨_, hdy⟩ fun z => ?_
    induction z using DirectSum.Decomposition.inductionOn (lDual M).rightModule.grading with
    | zero => simp only [map_zero]
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | @homogeneous q z =>
      rw [show (⟨(ddPres M).module.d y, hdy⟩ : (ddPres M).module.grading (p + 1)) =
        (ddPres M).module.gradedDifferential p y from rfl, (ddPres M).map_d p y]
      simp only [homogeneousMapDifferential_val, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.smul_apply]
      have hdz : (lDual M).rightModule.d z ∈ (lMod M).grading (q + 1) :=
        (lDual M).rightModule.d_mem q z z.property
      rw [epsL_val M hdx _ _ z.property,
        show ((ddPres M).homogeneousEquiv p y).val z = ((ddPres M).homogeneousEquiv p
          ⟨_, epsL_mem M x.property⟩).val (z : (lDual M).rightModule.M) from rfl,
        show ((ddPres M).homogeneousEquiv p y).val ((lDual M).rightModule.d z) =
          ((ddPres M).homogeneousEquiv p ⟨_, epsL_mem M x.property⟩).val
            ((lDual M).rightModule.d z) from rfl,
        epsL_val M x.property _ _ z.property, epsL_val M x.property _ _ hdz]
      have hl : lev M ⟨(lDual M).rightModule.d z, hdz⟩ (x : M.rightModule.M) =
          A.d (lev M ⟨(z : (lDual M).rightModule.M), z.property⟩ x) -
            q.negOnePow • lev M ⟨(z : (lDual M).rightModule.M), z.property⟩
              (M.rightModule.d x) :=
        lev_d M ⟨_, z.property⟩ hdz x
      rw [hl, map_zsmul_unit]
      exact eps_d_sign p q _ _

theorem eps_lact_sign (p q n : ℤ) (a L : A.A) :
    ((p + n) * q).negOnePow • ((q * n).negOnePow • (a * L)) = a * ((p * q).negOnePow • L) := by
  rw [smul_smul, ← Int.negOnePow_add, mul_smul_comm]
  exact negOnePow_smul_congr ⟨q * n, by ring⟩ _

/-- `ε` is left `A`-linear. -/
theorem epsL_lact (M : Bimodule A B) {n p : ℤ} (a : A.grading n) (x : M.rightModule.grading p) :
    epsL M ((show M.rightModule.grading (p + n) from
        (M.leftAction.val.action n a).v p (p + n) (by omega) x) : M.rightModule.M) =
      ((homDualSmul (lDual M) a ⟨_, epsL_mem M x.property⟩ :
        (homDualModule (lDual M)).grading (p + n)) : (homDualModule (lDual M)).M) := by
  have hax := lact_apply_grading M a x
  have hmem : lact M (a : A.A) (x : M.rightModule.M) ∈ M.rightModule.grading (p + n) := by
    rw [hax]; exact Submodule.coe_mem _
  rw [← hax]
  refine eq_of_homogeneousEquiv (H := ddPres M) ⟨_, epsL_mem M hmem⟩
    (homDualSmul (lDual M) a ⟨_, epsL_mem M x.property⟩) fun z => ?_
  induction z using DirectSum.Decomposition.inductionOn (lDual M).rightModule.grading with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | @homogeneous q z =>
    rw [homDualBimodule_action_apply (lDual M) n p q a _ z, epsL_val M hmem _ _ z.property]
    have e1 : ((homDualPresentation (lDual M)).homogeneousEquiv p ⟨_, epsL_mem M x.property⟩).val
        (z : (lDual M).rightModule.M) =
          (p * q).negOnePow • lev M ⟨(z : (lDual M).rightModule.M), z.property⟩ x :=
      epsL_val M x.property _ _ z.property
    have e2 := lev_lact M ⟨(z : (lDual M).rightModule.M), z.property⟩ x.property a.property
    exact (congrArg (fun t => ((p + n) * q).negOnePow • t) e2).trans
      ((eps_lact_sign p q n _ _).trans (congrArg (fun t => (a : A.A) * t) e1.symm))

/-- **The evaluation** `ε : M → Hom_A(Λ M, A)`, a map of bimodules. -/
def eps (M : Bimodule A B) : M ⟶ homDualBimodule (lDual M) where
  rightHom :=
    { toFun := epsL M
      map_smul := epsL_rsmul M
      map_grading := fun _ _ hx => epsL_mem M hx
      map_d := LinearMap.ext (epsL_d M) }
  map_left _ _ a x := epsL_lact M a x

theorem eps_toFun (M : Bimodule A B) : (eps M).rightHom.toFun = epsL M := rfl

end DifferentialGraded.Bimodule
