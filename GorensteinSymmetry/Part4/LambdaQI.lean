module

public import GorensteinSymmetry.Part4.JfNatural
public import GorensteinSymmetry.Part4.QFactor
public import GorensteinSymmetry.Part5.AmplitudeReduction

/-! # The map `λ : L e_v → Hom_B(K, V)` is a quasi-isomorphism

For a K-projective window module `K` and `b : K → Φ(e_v L)` with `g π (Q b)` invertible, put
`β = b ≫ Φ(ι) ≫ σ₀ : K → V`. Then `λ(x) = x · β` is a quasi-isomorphism of complexes
`L e_v → Hom_B(K, V)`: a cycle `x ∈ L^n e_v` is left multiplication `e_v L → L[n]`, and
`homotopic_bijective` compares these with maps `K → Φ(L[n]) ≅ V[n]`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DifferentialGradedModule DifferentialGraded
  DifferentialGraded.Bimodule

namespace GorensteinSymmetry.Part4

open Part23

universe u

variable {k : Type u} [Field k]

/-! ### Complexes over `k` -/

section K0

variable {C : DifferentialGradedAlgebra.{u, u} k}

/-- The right action of `kᵐᵒᵖ` by scalars. -/
@[instance_reducible] def kopModule (V : Type u) [AddCommGroup V] [Module k V] :
    Module (MulOpposite k) V :=
  Module.compHom V (RingEquiv.toOpposite k).symm.toRingHom

lemma kop_smul (V : Type u) [AddCommGroup V] [Module k V] (a : MulOpposite k) (x : V) :
    (kopModule V).toSMul.smul a x = a.unop • x := rfl

/-- A dg module as a complex over `k`. -/
@[reducible] def toK0 (M : DifferentialGradedModule.{u, u, u} C) :
    DifferentialGradedModule.{u, u, u} (DifferentialGradedAlgebra.degreeZero k k) :=
  letI := kopModule (k := k) M.M
  { M := M.M
    isScalarTower := ⟨fun r s x ↦ by
      change (r • s).unop • x = r • (s.unop • x)
      rw [MulOpposite.unop_smul, smul_assoc]⟩
    grading := M.grading
    smul_mem := fun n m x a hx ha ↦ by
      change a • x ∈ M.grading (n + m)
      by_cases hm : m = 0
      · subst hm
        simpa using (M.grading n).smul_mem a hx
      · have : a = 0 := by
          have h : a ∈ DifferentialGradedAlgebra.degreeZeroGrading k k m := ha
          rw [DifferentialGradedAlgebra.degreeZeroGrading_eq_bot k k hm] at h
          exact h
        subst this
        rw [zero_smul]
        exact zero_mem _
    d := M.d
    d_comp_d := M.d_comp_d
    d_mem := M.d_mem
    leibniz := fun n m x a hx ha ↦ by
      change M.d (a • x) = a • M.d x + (n.negOnePow : ℤ) • ((0 : k) • x)
      rw [map_smul, zero_smul, smul_zero, add_zero] }

/-- A map of dg modules as a map of complexes over `k`. -/
def toK0Map {M N : DifferentialGradedModule.{u, u, u} C} (f : M ⟶ N) : toK0 M ⟶ toK0 N where
  toFun := f.toFun
  map_smul x a := f.toFun.map_smul a x
  map_grading := f.map_grading
  map_d := f.map_d

lemma quasiIso_toK0Map_iff {M N : DifferentialGradedModule.{u, u, u} C} (f : M ⟶ N) :
    QuasiIso ((forgetToCochainComplex _).map (toK0Map f)) ↔
      QuasiIso ((forgetToCochainComplex C).map f) := Iff.rfl

/-- `M → M[0]`. -/
def toShiftZero (M : DifferentialGradedModule.{u, u, u} C) : M ⟶ shift M 0 where
  toFun := LinearMap.id
  map_smul _ _ := rfl
  map_grading _ _ h := by simpa using h
  map_d := LinearMap.ext fun x ↦ by simp [shift_d]

/-- Scalars act through the right action. -/
lemma op_algebraMap_smul' (B : DifferentialGradedAlgebra.{u, u} k)
    (N : DifferentialGradedModule.{u, u, u} B) (s : k) (y : N.M) :
    MulOpposite.op (algebraMap k B.A s) • y = s • y := by
  rw [show MulOpposite.op (algebraMap k B.A s) = algebraMap k B.Aᵐᵒᵖ s from rfl,
    IsScalarTower.algebraMap_smul B.Aᵐᵒᵖ s y]

end K0

/-! ### Left multiplications and `σ` -/

section Mul

variable {L : DifferentialGradedAlgebra.{u, u} k}

/-- Rows commute with shifts. -/
def rowsShiftHom (M : DifferentialGradedModule.{u, u, u} L) (n : ℤ) :
    rowsMod (shift M n) ⟶ shift (rowsMod M) n where
  toFun := LinearMap.id
  map_smul _ _ := rfl
  map_grading _ _ h := h
  map_d := LinearMap.ext fun _ ↦ rfl

/-- Left multiplication by a cycle `c` of degree `n`, on a summand of the regular module. -/
def gmul {f : regularModule L ⟶ regularModule L} {c : L.A} {n : ℤ} (hc : c ∈ L.grading n)
    (hdc : L.d c = 0) : DirectedStructure.fixObj f ⟶ shift (regularModule L) n where
  toFun := LinearMap.mulLeft k c ∘ₗ (𝟙 (regularModule L) - f).kernelι.toFun
  map_smul y a := by
    change c * ((𝟙 (regularModule L) - f).kernelι.toFun y * a) = c * (𝟙 (regularModule L) - f).kernelι.toFun y * a
    rw [mul_assoc]
  map_grading p y hy := by
    change c * (𝟙 (regularModule L) - f).kernelι.toFun y ∈ L.grading (p + n)
    rw [add_comm]
    exact SetLike.mul_mem_graded hc ((𝟙 (regularModule L) - f).kernelι.map_grading p y hy)
  map_d := LinearMap.ext fun y ↦ by
    change c * ((𝟙 (regularModule L) - f).kernelι.toFun ∘ₗ (DirectedStructure.fixObj f).d) y =
      (n.negOnePow : ℤ) • L.d (c * (𝟙 (regularModule L) - f).kernelι.toFun y)
    rw [(𝟙 (regularModule L) - f).kernelι.map_d]
    change c * L.d _ = _
    rw [DifferentialGradedAlgebra.d_mul_of_mem L hc, hdc, zero_mul, zero_add, smul_smul,
      ← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ ⟨n, rfl⟩, Units.val_one, one_smul]

lemma gmul_apply {f : regularModule L ⟶ regularModule L} {c : L.A} {n : ℤ}
    (hc : c ∈ L.grading n) (hdc : L.d c = 0) (y : (DirectedStructure.fixObj f).M) :
    (gmul hc hdc).toFun y = c * (𝟙 (regularModule L) - f).kernelι.toFun y := rfl

/-- Left multiplication by a cycle `c` of degree `n` on a bimodule. -/
def latHom {B' : DifferentialGradedAlgebra.{u, u} k} (N : Bimodule L B') {c : L.A} {n : ℤ}
    (hc : c ∈ L.grading n) (hdc : L.d c = 0) : N.rightModule ⟶ shift N.rightModule n where
  toFun := leftActionTotal L B' N.rightModule N.leftAction.val c
  map_smul x b := ((mem_homogeneousMapSubmodule B').1 (leftMulHomogeneous N ⟨c, hc⟩).property).2 b x
  map_grading p x hx := leftActionTotal_apply_mem L B' N.rightModule N.leftAction.val ⟨c, hc⟩
    ⟨x, hx⟩
  map_d := LinearMap.ext fun x ↦ by
    change leftActionTotal L B' N.rightModule N.leftAction.val c (N.rightModule.d x) =
      (n.negOnePow : ℤ) • N.rightModule.d (leftActionTotal L B' N.rightModule N.leftAction.val c x)
    rw [show c = ((⟨c, hc⟩ : L.grading n) : L.A) from rfl,
      leftActionTotal_leibniz L B' N.rightModule N.leftAction.val ⟨c, hc⟩ x]
    change _ = (n.negOnePow : ℤ) • (leftActionTotal L B' N.rightModule N.leftAction.val (L.d c) x + _)
    rw [hdc, map_zero, LinearMap.zero_apply, zero_add, smul_smul, ← Units.val_mul,
      ← Int.negOnePow_add, Int.negOnePow_even _ ⟨n, rfl⟩, Units.val_one, one_smul]

/-- `σ ∘ Φ(c ·) = c · (σ ∘ Φ(ι))` on `e_v L ⊗_L N`. -/
theorem gmul_tensor {B' : DifferentialGradedAlgebra.{u, u} k} (N : Bimodule L B') (E : Idems L)
    (v : E.ι) {c : L.A} {n : ℤ} (hc : c ∈ L.grading n) (hdc : L.d c = 0) :
    (tensorCompFunctor N).map (gmul (f := E.leftMul v) hc hdc) ≫ (tensorShiftRegularIso N n).hom =
      (tensorCompFunctor N).map (𝟙 _ - E.leftMul v).kernelι ≫ (Idems.tensorRegIso N).hom ≫
        latHom N hc hdc := by
  refine tensorObj_hom_ext' N (E.proj v) _ _ fun y p ↦ ?_
  change (tensorShiftRegularIso N n).hom.toFun (((tensorCompFunctor N).map _).toFun _) =
    leftActionTotal L B' N.rightModule N.leftAction.val c ((Idems.tensorRegIso N).hom.toFun
      (((tensorCompFunctor N).map _).toFun _))
  rw [tensorCompFunctor_map_pure', tensorCompFunctor_map_pure']
  refine (tensorShiftRegularIso_hom_pure N n _ p).trans ?_
  rw [Idems.tensorRegIso_hom_apply, gmul_apply, leftActionTotal_mul_apply]

variable {ε : DGIdem L}

/-- Every map `ε L ⟶ L[n]` is left multiplication by a cycle `c` with `c ε = c`. -/
lemma exists_gmul {n : ℤ} (g : idemObj ε ⟶ shift (regularModule L) n) :
    ∃ (c : L.A) (hc : c ∈ L.grading n) (hdc : L.d c = 0),
      c * ε.val = c ∧ g = gmul (f := idemLmul ε) hc hdc := by
  have hc : g.toFun (idemGen ε) ∈ L.grading n := by
    have := mem_zero_of_idem g
    change _ ∈ L.grading (0 + n) at this
    rwa [zero_add] at this
  have hdc : L.d (g.toFun (idemGen ε)) = 0 := by
    have h := d_of_idem g
    change n.negOnePow • L.d _ = 0 at h
    exact (smul_eq_zero_iff_eq _).1 h
  refine ⟨_, hc, hdc, fix_of_idem g, (eq_idemHom g).trans ?_⟩
  exact Hom.ext (LinearMap.ext fun p ↦ rfl)

/-- A null-homotopic `c ·` has `c = ± d y` with `y ε = y`. -/
lemma exists_of_gmul_null {c : L.A} {n : ℤ} (hc : c ∈ L.grading n) (hdc : L.d c = 0)
    (hce : c * ε.val = c) (h : Homotopic (gmul (f := idemLmul ε) hc hdc) 0) :
    ∃ y ∈ L.grading (n - 1), y * ε.val = y ∧ c = n.negOnePow • L.d y := by
  obtain ⟨H⟩ := h
  refine ⟨H.toLinearMap (idemGen ε), ?_, ?_, ?_⟩
  · have := H.map_grading 0 (idemGen ε) ε.mem_zero
    change _ ∈ L.grading (0 - 1 + n) at this
    rwa [show (0 : ℤ) - 1 + n = n - 1 by ring] at this
  · have := H.toLinearMap.map_smul (MulOpposite.op ε.val) (idemGen ε)
    rw [show MulOpposite.op ε.val • idemGen ε = idemGen ε from idemGen_smul ε (idemGen ε)] at this
    exact this.symm
  · have := H.homotopy_eq (idemGen ε)
    rw [d_idemGen, map_zero, add_zero] at this
    change c * ε.val - 0 = _ at this
    rw [hce, sub_zero] at this
    exact this

end Mul

/-! ### `σ`, `β` and `λ` -/

section Lambda

variable (D : RelationBlockData k)

/-- `σ_n : Φ(L[n]) → V[n]`. -/
def sigmaN (n : ℤ) : Phi D (shift (regularModule D.L.toDGA) n) ⟶ shift (Vb D).rightModule n :=
  rowsMap (tensorShiftRegularIso D.S_L.P_T n).hom ≫ rowsShiftHom D.S_L.P_T.rightModule n

/-- The inverse of `σ_n`. -/
def sigmaInv (n : ℤ) : shift (Vb D).rightModule n ⟶ Phi D (shift (regularModule D.L.toDGA) n) :=
  (show shift (rowsMod D.S_L.P_T.rightModule) n ⟶ rowsMod (shift D.S_L.P_T.rightModule n) from
    { toFun := LinearMap.id
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ h ↦ h
      map_d := LinearMap.ext fun _ ↦ rfl }) ≫ rowsMap (tensorShiftRegularIso D.S_L.P_T n).inv

lemma sigmaN_sigmaInv (n : ℤ) : sigmaN D n ≫ sigmaInv D n = 𝟙 _ :=
  Hom.ext (LinearMap.ext fun x ↦ funext fun h ↦
    congrArg (fun φ ↦ φ.toFun (x h)) (tensorShiftRegularIso D.S_L.P_T n).hom_inv_id)

lemma sigmaInv_sigmaN (n : ℤ) : sigmaInv D n ≫ sigmaN D n = 𝟙 _ :=
  Hom.ext (LinearMap.ext fun x ↦ funext fun h ↦
    congrArg (fun φ ↦ φ.toFun (x h)) (tensorShiftRegularIso D.S_L.P_T n).inv_hom_id)

variable {D} {v : D.L.V} {K : DifferentialGradedModule.{u, u, u} (Window.dga D.L.toDGA)}

/-- `β = b ≫ Φ(ι) ≫ σ₀ : K → V`. -/
def betaV (b : K ⟶ Phi D ((DGMatrixSubst.vtx D.L).proj v)) : K ⟶ (Vb D).rightModule :=
  b ≫ PhiMap D (𝟙 _ - (DGMatrixSubst.vtx D.L).leftMul v).kernelι ≫
    rowsMap (Idems.tensorRegIso D.S_L.P_T).hom

/-- **`σ_n ∘ Φ(c ·) ∘ b = c · β`.** -/
theorem b_gmul (b : K ⟶ Phi D ((DGMatrixSubst.vtx D.L).proj v)) {c : D.L.toDGA.A} {n : ℤ}
    (hc : c ∈ D.L.toDGA.grading n) (hdc : D.L.toDGA.d c = 0) (κ : K.M) :
    (b ≫ PhiMap D (gmul (f := (DGMatrixSubst.vtx D.L).leftMul v) hc hdc) ≫ sigmaN D n).toFun κ =
      leftActionTotal D.L.toDGA _ (Vb D).rightModule (Vb D).leftAction.val c ((betaV b).toFun κ) := by
  funext h
  have e := congrArg (fun g ↦ g.toFun (b.toFun κ h))
    (gmul_tensor D.S_L.P_T (DGMatrixSubst.vtx D.L) v hc hdc)
  refine e.trans ?_
  exact (latN_rowsBim D.S_L.P_T c ((betaV b).toFun κ) h).symm

variable (K) in
/-- `K` as a `(k, B)`-bimodule. -/
abbrev Kb : Bimodule (DifferentialGradedAlgebra.degreeZero k k) (Window.dga D.L.toDGA) :=
  Part5.degreeZeroLeftBimodule k _ K

variable (D K) in
/-- `Hom_B(K, V)`, an `(L, k)`-bimodule. -/
abbrev HKV : Bimodule D.L.toDGA (DifferentialGradedAlgebra.degreeZero k k) :=
  homBimod (Kb K) (Vb D)

variable (D K) in
/-- The presentation of `Hom_B(K, V)`. -/
abbrev HP := homPres (Kb K) (Vb D)

lemma betaV_mem (b : K ⟶ Phi D ((DGMatrixSubst.vtx D.L).proj v)) :
    (betaV b).toFun ∈ homogeneousMapSubmodule _ K (Vb D).rightModule 0 :=
  ⟨fun i x hx ↦ by simpa using (betaV b).map_grading i x hx, fun a x ↦ (betaV b).map_smul x a⟩

/-- `β` as a degree-zero element of `Hom_B(K, V)`. -/
def betaHat (b : K ⟶ Phi D ((DGMatrixSubst.vtx D.L).proj v)) : (HKV D K).rightModule.M :=
  (((HP D K).homogeneousEquiv 0).symm ⟨(betaV b).toFun, betaV_mem b⟩ : (HP D K).module.M)

lemma betaHat_mem (b : K ⟶ Phi D ((DGMatrixSubst.vtx D.L).proj v)) :
    betaHat b ∈ (HKV D K).rightModule.grading 0 :=
  (((HP D K).homogeneousEquiv 0).symm ⟨(betaV b).toFun, betaV_mem b⟩).property

lemma betaHat_equiv (b : K ⟶ Phi D ((DGMatrixSubst.vtx D.L).proj v)) :
    ((HP D K).homogeneousEquiv 0 ⟨betaHat b, betaHat_mem b⟩).val = (betaV b).toFun := by
  change ((HP D K).homogeneousEquiv 0 (((HP D K).homogeneousEquiv 0).symm _)).val = _
  rw [LinearEquiv.apply_symm_apply]

lemma d_betaHat (b : K ⟶ Phi D ((DGMatrixSubst.vtx D.L).proj v)) :
    (HKV D K).rightModule.d (betaHat b) = 0 := by
  refine ((HP D K).d_eq_zero_iff 0 ⟨betaHat b, betaHat_mem b⟩).2 ?_
  refine (homogeneousMapDifferential_eq_zero_iff_exists_hom_shift _ _ _ _ _).2
    ⟨betaV b ≫ toShiftZero _, ?_⟩
  rw [betaHat_equiv]
  rfl

variable (v) in
/-- The vertex data of the final algebra. -/
abbrev VD (D : RelationBlockData k) : VertexData D.L.toDGA := FreeGradedQuiverPathData.vertexData D.L

variable (D v) in
/-- `L e_v`, as the right `Lᵒᵖ`-module `e_v Lᵒᵖ`. -/
abbrev DL : DifferentialGradedModule.{u, u, u} (oppAlgebra D.L.toDGA) :=
  idemObj ((VD D).oppCorner.idem v)

/-- The element of `L` underlying an element of `e_v Lᵒᵖ`. -/
def elt : (DL D v).M →ₗ[k] D.L.toDGA.A :=
  (DifferentialGradedAlgebra.opposite k D.L.toDGA).equiv.toLinearMap ∘ₗ
    (𝟙 _ - idemLmul ((VD D).oppCorner.idem v)).kernelι.toFun

lemma elt_mem {n : ℤ} {x : (DL D v).M} (hx : x ∈ (DL D v).grading n) :
    elt x ∈ D.L.toDGA.grading n :=
  ((DifferentialGradedAlgebra.opposite k D.L.toDGA).mem_grading_iff n _).1 hx

lemma elt_d (x : (DL D v).M) : elt ((DL D v).d x) = D.L.toDGA.d (elt x) :=
  (DifferentialGradedAlgebra.opposite k D.L.toDGA).map_d _

/-- **`λ : L e_v → Hom_B(K, V)`**, `x ↦ x · β`. -/
def lam (b : K ⟶ Phi D ((DGMatrixSubst.vtx D.L).proj v)) :
    toK0 (DL D v) ⟶ (HKV D K).rightModule where
  toFun := (leftActionTotal D.L.toDGA _ (HKV D K).rightModule (HKV D K).leftAction.val).flip
    (betaHat b) ∘ₗ elt
  map_smul x a := by
    change ((leftActionTotal D.L.toDGA _ (HKV D K).rightModule (HKV D K).leftAction.val).flip
      (betaHat b) ∘ₗ elt) ((a : k) • x) = _
    refine (LinearMap.map_smul _ (a : k) x).trans ?_
    exact (op_algebraMap_smul' _ (HKV D K).rightModule a _).symm
  map_grading n x hx := by
    have h := leftActionTotal_apply_mem D.L.toDGA _ (HKV D K).rightModule
      (HKV D K).leftAction.val ⟨elt x, elt_mem hx⟩ ⟨betaHat b, betaHat_mem b⟩
    rw [zero_add] at h
    exact h
  map_d := by
    refine LinearMap.ext fun x ↦ ?_
    change leftActionTotal D.L.toDGA _ (HKV D K).rightModule (HKV D K).leftAction.val
      (elt ((DL D v).d x)) (betaHat b) = (HKV D K).rightModule.d
        (leftActionTotal D.L.toDGA _ (HKV D K).rightModule (HKV D K).leftAction.val (elt x)
          (betaHat b))
    induction x using DirectSum.Decomposition.inductionOn (DL D v).grading with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | @homogeneous n x =>
      rw [show elt (x : (DL D v).M) = ((⟨elt (x : (DL D v).M), elt_mem x.2⟩ :
          D.L.toDGA.grading n) : D.L.toDGA.A) from rfl,
        leftActionTotal_leibniz D.L.toDGA _ (HKV D K).rightModule (HKV D K).leftAction.val,
        d_betaHat, map_zero, smul_zero, add_zero, elt_d]

lemma lam_apply (b : K ⟶ Phi D ((DGMatrixSubst.vtx D.L).proj v)) (x : (DL D v).M) :
    (lam b).toFun x = leftActionTotal D.L.toDGA _ (HKV D K).rightModule (HKV D K).leftAction.val
      (elt x) (betaHat b) := rfl

/-- The map presented by `λ x` is `c · β`, `c` the element of `x`. -/
lemma lam_equiv (b : K ⟶ Phi D ((DGMatrixSubst.vtx D.L).proj v)) {n : ℤ} {x : (DL D v).M}
    (hx : x ∈ (DL D v).grading n) (κ : K.M) :
    ((HP D K).homogeneousEquiv n ⟨(lam b).toFun x, (lam b).map_grading n x hx⟩).val κ =
      leftActionTotal D.L.toDGA _ (Vb D).rightModule (Vb D).leftAction.val (elt x)
        ((betaV b).toFun κ) := by
  have e1 : (lam b).toFun x = (((HP D K).homogeneousEquiv (n + 0)).symm
      (homogeneousMapComp _ rfl (leftMulHomogeneous (Vb D) ⟨elt x, elt_mem hx⟩)
        ((HP D K).homogeneousEquiv 0 ⟨betaHat b, betaHat_mem b⟩)) : (HP D K).module.M) := by
    rw [lam_apply]
    refine (congrArg (fun f ↦ f (betaHat b)) (leftActionTotal_apply D.L.toDGA _
      (HKV D K).rightModule (HKV D K).leftAction.val n ⟨elt x, elt_mem hx⟩)).trans ?_
    change totalizeCochain _ _ n (homogeneousMapCochain _ _ n
      (homActH (Kb K) (Vb D) ⟨elt x, elt_mem hx⟩)) (betaHat b) = _
    rw [totalizeCochain_homogeneousMapCochain]
    exact homPostcompHomogeneousMap_apply _ _ _ _ _ _ n 0 _ ⟨betaHat b, betaHat_mem b⟩
  have e2 := ((HP D K).homogeneousEquiv_val_eq_iff (show n = n + 0 by simp)
    ⟨(lam b).toFun x, (lam b).map_grading n x hx⟩ (((HP D K).homogeneousEquiv (n + 0)).symm
      (homogeneousMapComp _ rfl (leftMulHomogeneous (Vb D) ⟨elt x, elt_mem hx⟩)
        ((HP D K).homogeneousEquiv 0 ⟨betaHat b, betaHat_mem b⟩)))).2 e1
  rw [e2, LinearEquiv.apply_symm_apply]
  change leftActionTotal D.L.toDGA _ (Vb D).rightModule (Vb D).leftAction.val (elt x)
    (((HP D K).homogeneousEquiv 0 ⟨betaHat b, betaHat_mem b⟩).val κ) = _
  rw [betaHat_equiv]
  rfl

variable (D v) in
/-- The vertex idempotent `e_v` as a closed idempotent. -/
abbrev evIdem : DGIdem D.L.toDGA := ⟨(VD D).e v, (VD D).e_mul_self v, (VD D).e_mem v, (VD D).d_e v⟩

lemma opp_mul_e {n : ℤ} {a : (oppAlgebra D.L.toDGA).A} (ha : a ∈ (oppAlgebra D.L.toDGA).grading n) :
    (DifferentialGradedAlgebra.opposite k D.L.toDGA).equiv ((VD D).oppCorner.e v * a) =
      (DifferentialGradedAlgebra.opposite k D.L.toDGA).equiv a * (VD D).e v := by
  rw [(DifferentialGradedAlgebra.opposite k D.L.toDGA).map_mul_of_mem 0 n _ _
    ((VD D).oppCorner.e_mem v) ha, zero_mul, Int.negOnePow_zero, one_smul]
  change _ * (DifferentialGradedAlgebra.opposite k D.L.toDGA).equiv
    ((DifferentialGradedAlgebra.opposite k D.L.toDGA).equiv.symm _) = _
  rw [LinearEquiv.apply_symm_apply]

lemma opp_symm_mem {n : ℤ} {c : D.L.toDGA.A} (hc : c ∈ D.L.toDGA.grading n) :
    (DifferentialGradedAlgebra.opposite k D.L.toDGA).equiv.symm c ∈
      (oppAlgebra D.L.toDGA).grading n :=
  ((DifferentialGradedAlgebra.opposite k D.L.toDGA).mem_grading_iff n _).2 (by
    rwa [LinearEquiv.apply_symm_apply])

variable (v) in
/-- The element of `e_v Lᵒᵖ` given by `c ∈ L e_v`. -/
def mkDL {n : ℤ} (c : D.L.toDGA.A) (hc : c ∈ D.L.toDGA.grading n) (hce : c * (VD D).e v = c) :
    (DL D v).M :=
  ⟨(DifferentialGradedAlgebra.opposite k D.L.toDGA).equiv.symm c,
    (mem_idemObj_iff _ _).2 ((DifferentialGradedAlgebra.opposite k D.L.toDGA).equiv.injective (by
      change (DifferentialGradedAlgebra.opposite k D.L.toDGA).equiv ((VD D).oppCorner.e v * _) = _
      rw [opp_mul_e (opp_symm_mem hc), LinearEquiv.apply_symm_apply, hce]))⟩

lemma elt_mkDL {n : ℤ} {c : D.L.toDGA.A} (hc : c ∈ D.L.toDGA.grading n)
    (hce : c * (VD D).e v = c) : elt (mkDL v c hc hce) = c :=
  (DifferentialGradedAlgebra.opposite k D.L.toDGA).equiv.apply_symm_apply c

lemma mkDL_mem {n : ℤ} {c : D.L.toDGA.A} (hc : c ∈ D.L.toDGA.grading n)
    (hce : c * (VD D).e v = c) : mkDL v c hc hce ∈ (DL D v).grading n :=
  opp_symm_mem hc

lemma elt_injective : Function.Injective (elt (D := D) (v := v)) := fun _ _ h ↦
  Subtype.ext ((DifferentialGradedAlgebra.opposite k D.L.toDGA).equiv.injective h)

lemma elt_mul_e {n : ℤ} {x : (DL D v).M} (hx : x ∈ (DL D v).grading n) :
    elt x * (VD D).e v = elt x := by
  have h := ((mem_idemObj_iff _ _).1 x.property)
  have h2 := congrArg (DifferentialGradedAlgebra.opposite k D.L.toDGA).equiv h
  exact (opp_mul_e (v := v) (a := x.1) hx).symm.trans h2

lemma d_mkDL {n : ℤ} {c : D.L.toDGA.A} (hc : c ∈ D.L.toDGA.grading n)
    (hce : c * (VD D).e v = c) (hdc : D.L.toDGA.d c = 0) : (DL D v).d (mkDL v c hc hce) = 0 :=
  elt_injective (by rw [elt_d, elt_mkDL, hdc, map_zero])

/-- **`λ` is a quasi-isomorphism** when `b` is the cell model of `e_v L` (`K` K-projective and
`gπ(b)` invertible). -/
theorem isQuasiIsomorphism_lam (b : K ⟶ Phi D ((DGMatrixSubst.vtx D.L).proj v))
    (hK : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj K))
    (hb : IsIso ((gpi D).map ((toDerivedCategory' _).map b))) :
    IsQuasiIsomorphism (lam b) := by
  intro n
  have hX₀ : (acyclic' _).leftOrthogonal
      ((toHomotopyCategory _).obj ((DGMatrixSubst.vtx D.L).proj v)) := leftOrthogonal_idem (evIdem D v)
  obtain ⟨hsurj, hinj⟩ := homotopic_bijective D hX₀ hK b hb (shift (regularModule D.L.toDGA) n)
  constructor
  · intro y hy hdy
    obtain ⟨Hy, hHy⟩ := (HP D K).exists_hom_shift n ⟨y, hy⟩ hdy
    change K ⟶ shift (Vb D).rightModule n at Hy
    obtain ⟨g, hg⟩ := hsurj (Hy ≫ sigmaInv D n)
    obtain ⟨c, hc, hdc, hce, rfl⟩ := exists_gmul (ε := evIdem D v) g
    refine ⟨mkDL v c hc hce, mkDL_mem hc hce, d_mkDL hc hce hdc, ?_⟩
    have hsub : (Hy - b ≫ PhiMap D (gmul (f := idemLmul (evIdem D v)) hc hdc) ≫ sigmaN D n).toFun =
        ((HP D K).homogeneousEquiv n (⟨y, hy⟩ - ⟨(lam b).toFun (mkDL v c hc hce),
          (lam b).map_grading n _ (mkDL_mem hc hce)⟩)).val := by
      rw [map_sub, Hom.hom_sub_toFun, hHy, Submodule.coe_sub]
      congr 1
      refine LinearMap.ext fun κ ↦ (b_gmul b hc hdc κ).trans (Eq.trans ?_
        (lam_equiv b (mkDL_mem hc hce) κ).symm)
      rw [elt_mkDL]
    have hhom : Homotopic (Hy - b ≫ PhiMap D (gmul (f := idemLmul (evIdem D v)) hc hdc) ≫
        sigmaN D n) 0 := by
      refine (toHomotopyCategory_map_eq_zero_iff _).1 ?_
      rw [Functor.map_sub, sub_eq_zero, ← Category.assoc, Functor.map_comp, hg,
        ← Functor.map_comp, Category.assoc, sigmaInv_sigmaN, Category.comp_id]
    obtain ⟨z, hz, hdz⟩ := ((HP D K).exists_d_eq_iff_homotopic_zero n _ _ hsub).2 hhom
    exact ⟨z, hz, hdz⟩
  · intro x hx hdx ⟨z, hz, hdz⟩
    have hc := elt_mem hx
    have hdc : D.L.toDGA.d (elt x) = 0 := by rw [← elt_d, hdx, map_zero]
    have hG : (b ≫ PhiMap D (gmul (f := idemLmul (evIdem D v)) hc hdc) ≫ sigmaN D n).toFun =
        ((HP D K).homogeneousEquiv n ⟨(lam b).toFun x, (lam b).map_grading n x hx⟩).val :=
      LinearMap.ext fun κ ↦ (b_gmul b hc hdc κ).trans (lam_equiv b hx κ).symm
    have h0 := ((HP D K).exists_d_eq_iff_homotopic_zero n _ _ hG).1 ⟨z, hz, hdz⟩
    have hc0 : (0 : D.L.toDGA.A) ∈ D.L.toDGA.grading n := Submodule.zero_mem _
    have hdc0 : D.L.toDGA.d 0 = 0 := map_zero _
    have h00 : b ≫ PhiMap D (gmul (f := idemLmul (evIdem D v)) hc0 hdc0) ≫ sigmaN D n = 0 :=
      Hom.ext (LinearMap.ext fun κ ↦ by
        refine (b_gmul b hc0 hdc0 κ).trans ?_
        rw [map_zero, LinearMap.zero_apply]
        rfl)
    have h1 : (toHomotopyCategory _).map (b ≫ PhiMap D (gmul (f := idemLmul (evIdem D v)) hc hdc)) =
        (toHomotopyCategory _).map (b ≫ PhiMap D (gmul (f := idemLmul (evIdem D v)) hc0 hdc0)) := by
      have e1 := (toHomotopyCategory_map_eq_zero_iff _).2 h0
      have e2 := congrArg (toHomotopyCategory _).map h00
      rw [Functor.map_zero] at e2
      have key : ∀ φ : K ⟶ Phi D (shift (regularModule D.L.toDGA) n),
          (toHomotopyCategory _).map (φ ≫ sigmaN D n) = 0 → (toHomotopyCategory _).map φ = 0 :=
        fun φ h ↦ by
          rw [← Category.comp_id φ, ← sigmaN_sigmaInv D n, ← Category.assoc, Functor.map_comp, h,
            zero_comp]
      exact (key _ (by rw [Category.assoc]; exact e1)).trans
        (key _ (by rw [Category.assoc]; exact e2)).symm
    have h2 := hinj _ _ h1
    have h3 : Homotopic (gmul (f := idemLmul (evIdem D v)) hc hdc) 0 := by
      refine (toHomotopyCategory_map_eq_zero_iff _).1 (h2.trans ?_)
      rw [← Functor.map_zero (toHomotopyCategory D.L.toDGA)]
      congr 1
    obtain ⟨y, hy, hye, hcy⟩ := exists_of_gmul_null hc hdc (elt_mul_e hx) h3
    have hy' : n.negOnePow • y ∈ D.L.toDGA.grading (n - 1) := by
      rw [Units.smul_def]; exact zsmul_mem hy _
    have hye' : n.negOnePow • y * (VD D).e v = n.negOnePow • y := by
      rw [Units.smul_def, smul_mul_assoc, hye]
    refine ⟨mkDL v _ hy' hye', mkDL_mem hy' hye', elt_injective ?_⟩
    change elt ((DL D v).d _) = _
    rw [elt_d, elt_mkDL, hcy, Units.smul_def, Units.smul_def, map_zsmul]

end Lambda

end GorensteinSymmetry.Part4
