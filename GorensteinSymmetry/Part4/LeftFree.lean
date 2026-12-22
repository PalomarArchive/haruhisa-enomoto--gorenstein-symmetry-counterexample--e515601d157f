module

public import GorensteinSymmetry.Part4.EnvelopeTensor
public import GorensteinSymmetry.Part4.WindowFirstLocalization
public import GorensteinSymmetry.Part4.WindowResolution

/-! # Bimodules that are finite free on the left

An `(L, B')`-bimodule `N` whose left `L`-module is a retract of `L^ι`, `ι` finite, by maps of
degree zero commuting with the differential, restricts to a retract of `(Lᵒᵖ)^ι` over `Lᵒᵖ`.
Hence `Q (N|_{Lᵒᵖ})` is compact in `D(Lᵒᵖ)` (`LeftFreeData.isCompactObject_ZA`). -/

open CategoryTheory CategoryTheory.Limits DifferentialGradedModule DifferentialGraded
  DifferentialGraded.Bimodule
open scoped TensorProduct

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part4

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance 10000] DifferentialGradedModule.instIsTriangulatedHomotopyCategory'

open Part23 EnvTensor

universe u

variable {k : Type u} [Field k]

/-- A finite product of copies of the regular module is compact. -/
lemma isCompactObject_finitePi_regular (C : DifferentialGradedAlgebra.{u, u} k) (ι : Type)
    [Fintype ι] [DecidableEq ι] :
    IsCompactObject.{u} ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj
      (finitePiDGModule (fun _ : ι ↦ regularModule C))) := by
  let N : ULift.{u} ι → DifferentialGradedModule.{u, u, u} C := fun _ ↦ regularModule C
  have hc := isColimit_q_mapCocone_directSumObj N
    (fun _ ↦ leftOrthogonal_acyclic_toHomotopyCategory_regularModule C)
  have hreg : IsCompactObject.{u}
      ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj (regularModule C)) :=
    inferInstance
  let Z : ULift.{u} ι → derivedCategory' C :=
    fun _ ↦ (toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj (regularModule C)
  have hZ : IsCompactObject.{u} (∐ Z) := isCompactObject_sigma Z fun _ ↦ hreg
  refine isCompactObject_of_iso ?_ hZ
  exact ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).mapIso
      (finitePiIsoDirectSum (fun _ : ι ↦ regularModule C))) ≪≫
    (hc.coconePointUniqueUpToIso (colimit.isColimit _)) ≪≫
    HasColimit.isoOfNatIso (Discrete.natIso fun _ ↦ Iso.refl _)

variable {L B' : DifferentialGradedAlgebra.{u, u} k} (N : Bimodule L B') (ι : Type) [Fintype ι]
  [DecidableEq ι]

/-- The left action of `L` on `N`. -/
abbrev latN (a : L.A) : N.rightModule.M →ₗ[k] N.rightModule.M :=
  leftActionTotal L B' N.rightModule N.leftAction.val a

/-- A presentation of the left `L`-module of `N` as a retract of `L^ι`. -/
structure LeftFreeData where
  i : N.rightModule.M →ₗ[k] (ι → L.A)
  r : (ι → L.A) →ₗ[k] N.rightModule.M
  r_i : ∀ x, r (i x) = x
  i_mem : ∀ n x, x ∈ N.rightModule.grading n → ∀ j, i x j ∈ L.grading n
  r_mem : ∀ n f, (∀ j, f j ∈ L.grading n) → r f ∈ N.rightModule.grading n
  i_d : ∀ x j, i (N.rightModule.d x) j = L.d (i x j)
  r_d : ∀ f, r (fun j ↦ L.d (f j)) = N.rightModule.d (r f)
  i_l : ∀ a x j, i (latN N a x) j = a * i x j
  r_l : ∀ a f, r (fun j ↦ a * f j) = latN N a (r f)

namespace LeftFreeData

variable {N ι} (h : LeftFreeData N ι)

/-- `N` read over `Lᵒᵖ ⊗ B'`. -/
abbrev Zt : DifferentialGradedModule.{u, u, u} (tensorAlgebra L B') := toTensorModule L B' N

/-- `(Lᵒᵖ)^ι`. -/
abbrev F : DifferentialGradedModule.{u, u, u} (oppAlgebra L) :=
  finitePiDGModule (fun _ : ι ↦ regularModule (oppAlgebra L))

omit [DecidableEq ι] in
/-- The action of `Lᵒᵖ` on `N|_{Lᵒᵖ}`, on homogeneous elements. -/
lemma smul_ZA {m p : ℤ} {a : (oppAlgebra L).A} (ha : a ∈ (oppAlgebra L).grading m)
    {x : N.rightModule.M} (hx : x ∈ N.rightModule.grading p) :
    ExtTensor.rmul (ZA (Zt (N := N))) a x = ((m * p).negOnePow : ℤ) • latN N (ε L a) x := by
  have h := tensorActionApply_includeLeft L B' N (⟨a, ha⟩ : (oppAlgebra L).grading m)
    (⟨x, hx⟩ : N.rightModule.grading p)
  rw [Units.smul_def] at h
  exact h

lemma opp_mul {p m : ℤ} {y : L.A} (hy : y ∈ L.grading p) {a : (oppAlgebra L).A}
    (ha : a ∈ (oppAlgebra L).grading m) :
    ε L ((ε L).symm y * a) = ((m * p).negOnePow : ℤ) • (ε L a * y) := by
  have hy' : (ε L).symm y ∈ (oppAlgebra L).grading p :=
    ((DifferentialGradedAlgebra.opposite k L).mem_grading_iff p _).2
      (by rw [LinearEquiv.apply_symm_apply]; exact hy)
  rw [ε_mul_of_mem hy' ha, LinearEquiv.apply_symm_apply, mul_comm p m]

/-- `N|_{Lᵒᵖ} → (Lᵒᵖ)^ι`. -/
def iHom : ZA (Zt (N := N)) ⟶ F (L := L) (ι := ι) where
  toFun := LinearMap.pi fun j ↦ (ε L).symm.toLinearMap ∘ₗ LinearMap.proj j ∘ₗ h.i
  map_smul x a := by
    change (fun j ↦ (ε L).symm (h.i (ExtTensor.rmul (ZA (Zt (N := N))) a x) j)) =
      fun j ↦ (ε L).symm (h.i x j) * a
    induction a using DirectSum.Decomposition.inductionOn (oppAlgebra L).grading with
    | zero => funext j; simp
    | add a a' ha ha' =>
      funext j
      rw [map_add, LinearMap.add_apply, map_add, Pi.add_apply, map_add, congrFun ha j,
        congrFun ha' j, mul_add]
    | @homogeneous m a =>
      induction x using DirectSum.Decomposition.inductionOn N.rightModule.grading with
      | zero => funext j; simp
      | add x x' hx hx' =>
        funext j
        rw [map_add, map_add, Pi.add_apply, map_add, congrFun hx j, congrFun hx' j, map_add,
          Pi.add_apply, map_add, add_mul]
      | @homogeneous p x =>
        funext j
        apply (ε L).injective
        rw [smul_ZA a.2 x.2, map_zsmul, Pi.smul_apply, h.i_l, map_zsmul, map_zsmul,
          LinearEquiv.apply_symm_apply, opp_mul (h.i_mem p x x.2 j) a.2]
  map_grading n x hx j :=
    ((DifferentialGradedAlgebra.opposite k L).mem_grading_iff n _).2
      (by
        show (ε L) ((ε L).symm (h.i x j)) ∈ L.grading n
        rw [LinearEquiv.apply_symm_apply]; exact h.i_mem n x hx j)
  map_d := LinearMap.ext fun x ↦ funext fun j ↦ by
    apply (ε L).injective
    change ε L ((ε L).symm (h.i (N.rightModule.d x) j)) =
      ε L ((oppAlgebra L).d ((ε L).symm (h.i x j)))
    rw [(DifferentialGradedAlgebra.opposite k L).map_d, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, h.i_d]

/-- `(Lᵒᵖ)^ι → N|_{Lᵒᵖ}`. -/
def rHom : F (L := L) (ι := ι) ⟶ ZA (Zt (N := N)) where
  toFun := h.r ∘ₗ LinearMap.pi fun j ↦ (ε L).toLinearMap ∘ₗ LinearMap.proj j
  map_smul f a := by
    change h.r (fun j ↦ ε L (f j * a)) = ExtTensor.rmul (ZA (Zt (N := N))) a (h.r fun j ↦ ε L (f j))
    induction a using DirectSum.Decomposition.inductionOn (oppAlgebra L).grading with
    | zero =>
      simp only [mul_zero, map_zero]
      exact map_zero h.r
    | add a a' ha ha' =>
      rw [show (fun j ↦ ε L (f j * (a + a'))) = (fun j ↦ ε L (f j * a)) + (fun j ↦ ε L (f j * a'))
        from funext fun j ↦ by simp [mul_add], map_add, ha, ha', map_add, LinearMap.add_apply]
    | @homogeneous m a =>
      induction f using DirectSum.Decomposition.inductionOn (F (L := L) (ι := ι)).grading with
      | zero =>
        have h0 : (fun j ↦ ε L ((0 : (F (L := L) (ι := ι)).M) j * (a : (oppAlgebra L).A))) =
            (0 : ι → L.A) := funext fun j ↦ by
          show ε L (0 * (a : (oppAlgebra L).A)) = 0
          rw [zero_mul, map_zero]
        have h0' : (fun j ↦ ε L ((0 : (F (L := L) (ι := ι)).M) j)) = (0 : ι → L.A) :=
          funext fun j ↦ by
            show ε L 0 = 0
            rw [map_zero]
        rw [h0, h0', map_zero, map_zero]
      | add f f' hf hf' =>
        have e1 : (fun j ↦ ε L ((f + f') j * (a : (oppAlgebra L).A))) =
            (fun j ↦ ε L (f j * a)) + fun j ↦ ε L (f' j * a) :=
          funext fun j ↦ by
            show ε L ((f j + f' j) * (a : (oppAlgebra L).A)) = ε L (f j * a) + ε L (f' j * a)
            rw [add_mul, map_add]
        have e2 : (fun j ↦ ε L ((f + f') j)) = (fun j ↦ ε L (f j)) + fun j ↦ ε L (f' j) :=
          funext fun j ↦ by
            show ε L (f j + f' j) = ε L (f j) + ε L (f' j)
            rw [map_add]
        rw [e1, e2, map_add, map_add, hf, hf', map_add]
      | @homogeneous p f =>
        have hf : ∀ j, ε L ((f : (F (L := L) (ι := ι)).M) j) ∈ L.grading p := fun j ↦
          ((DifferentialGradedAlgebra.opposite k L).mem_grading_iff p _).1 (f.2 j)
        have e1 : (fun j ↦ ε L ((f : (F (L := L) (ι := ι)).M) j * (a : (oppAlgebra L).A))) =
            ((m * p).negOnePow : ℤ) • fun j ↦ ε L a * ε L (f.1 j) := funext fun j ↦ by
          have := opp_mul (hf j) a.2
          rw [LinearEquiv.symm_apply_apply] at this
          rw [Pi.smul_apply]
          exact this
        rw [e1, map_zsmul, h.r_l, smul_ZA a.2 (h.r_mem p _ hf)]
  map_grading n f hf := h.r_mem n _ fun j ↦
    ((DifferentialGradedAlgebra.opposite k L).mem_grading_iff n _).1 (hf j)
  map_d := LinearMap.ext fun f ↦ by
    change h.r (fun j ↦ ε L ((oppAlgebra L).d (f j))) = N.rightModule.d (h.r fun j ↦ ε L (f j))
    rw [← h.r_d]
    congr 1
    funext j
    exact (DifferentialGradedAlgebra.opposite k L).map_d _

lemma iHom_rHom : h.iHom ≫ h.rHom = 𝟙 _ := by
  refine Hom.ext (LinearMap.ext fun x ↦ ?_)
  change h.r (fun j ↦ ε L ((ε L).symm (h.i x j))) = x
  simp only [LinearEquiv.apply_symm_apply]
  exact h.r_i x

include h in
/-- **`Q (N|_{Lᵒᵖ})` is compact.** -/
theorem isCompactObject_ZA :
    IsCompactObject.{u} ((quasiIsomorphisms' _).Q.obj ((toHomotopyCategory _).obj
      (ZA (Zt (N := N))))) :=
  isCompactObject_of_retract (isCompactObject_finitePi_regular (oppAlgebra L) ι)
    ((toDerivedCategory' _).map h.iHom) ((toDerivedCategory' _).map h.rHom)
    (by rw [← Functor.map_comp, h.iHom_rHom, CategoryTheory.Functor.map_id]; rfl)

end LeftFreeData


/-! ### The left action of a bimodule built from a left module -/

section Mk

variable {A B : DifferentialGradedAlgebra.{u, u} k}

/-- The total left action of `mkBimoduleOfLeftModule` is the given scalar multiplication. -/
lemma leftActionTotal_mk (M : DifferentialGradedModule.{u, u, u} B) (hModA : Module A.A M.M)
    (hTower : @IsScalarTower k A.A M.M _ hModA.toSMul _)
    (hsmul_mem : ∀ (m n : ℤ) (a : A.A) (x : M.M),
      a ∈ A.grading m → x ∈ M.grading n → @SMul.smul A.A M.M hModA.toSMul a x ∈ M.grading (m + n))
    (hleibniz : ∀ (m n : ℤ) (a : A.A) (x : M.M),
      a ∈ A.grading m → x ∈ M.grading n →
        M.d (@SMul.smul A.A M.M hModA.toSMul a x) =
          @SMul.smul A.A M.M hModA.toSMul (A.d a) x +
            (m.negOnePow : ℤ) • @SMul.smul A.A M.M hModA.toSMul a (M.d x))
    (hcomm : ∀ (a : A.A) (x : M.M) (b : B.A),
      @SMul.smul A.A M.M hModA.toSMul a (MulOpposite.op b • x) =
        MulOpposite.op b • @SMul.smul A.A M.M hModA.toSMul a x) (a : A.A) (x : M.M) :
    leftActionTotal A B (mkBimoduleOfLeftModule M hModA hTower hsmul_mem hleibniz hcomm).rightModule
      (mkBimoduleOfLeftModule M hModA hTower hsmul_mem hleibniz hcomm).leftAction.val a x =
      @SMul.smul A.A M.M hModA.toSMul a x := by
  letI := hModA
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero =>
    simp only [map_zero]
    exact (zero_smul A.A x).symm
  | add a a' ha ha' =>
    rw [map_add]
    exact (congrArg₂ (· + ·) ha ha').trans (add_smul a a' x).symm
  | @homogeneous n a =>
    exact leftActionTotal_eq_of (mkBimoduleOfLeftModule M hModA hTower hsmul_mem hleibniz hcomm) a (DistribSMul.toAddMonoidHom M.M (a : A.A))
      (fun q y ↦ mkBimoduleOfLeftModule_leftAct M hModA hTower hsmul_mem hleibniz hcomm n q a y) x

end Mk

/-! ### Rows of a bimodule -/

section Rows

variable {C L : DifferentialGradedAlgebra.{u, u} k} (M : Bimodule C L)

/-- The left module of a bimodule. -/
@[instance_reducible]
def leftMod : Module C.A M.rightModule.M :=
  Module.compHom M.rightModule.M
    (leftActionAlgHom C L M.rightModule M.leftAction.val).toRingHom

lemma leftMod_smul (a : C.A) (x : M.rightModule.M) :
    @SMul.smul C.A M.rightModule.M (leftMod M).toSMul a x = latN M a x := rfl

lemma latN_op_smul (a : C.A) (b : L.A) (y : M.rightModule.M) :
    latN M a (MulOpposite.op b • y) = MulOpposite.op b • latN M a y := by
  induction a using DirectSum.Decomposition.inductionOn C.grading with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha', smul_add]
  | @homogeneous n a =>
    induction b using DirectSum.Decomposition.inductionOn L.grading with
    | zero => simp
    | add b b' hb hb' => simp only [MulOpposite.op_add, add_smul, map_add, hb, hb']
    | @homogeneous q b =>
      exact leftActionTotal_commutes C L M.rightModule M.leftAction.val M.leftAction.property a b y

/-- **Rows `M³` of a bimodule**, an `(C, B)`-bimodule for the window `B` of `L`. -/
def rowsBim : Bimodule C (Window.dga L) :=
  letI : Module C.A M.rightModule.M := leftMod M
  mkBimoduleOfLeftModule (rowsMod M.rightModule) (Pi.module _ _ _)
    (@IsScalarTower.mk k C.A (Fin 3 → M.rightModule.M) _
      (Pi.module (Fin 3) (fun _ ↦ M.rightModule.M) C.A).toSMul _
      fun c a x ↦ funext fun h ↦ by
        change latN M (c • a) (x h) = c • latN M a (x h)
        simp only [latN, map_smul, LinearMap.smul_apply])
    (fun m n a x ha hx h ↦ by
      change latN M a (x h) ∈ M.rightModule.grading (m + n)
      rw [add_comm]
      exact leftActionTotal_apply_mem C L M.rightModule M.leftAction.val ⟨a, ha⟩ ⟨x h, hx h⟩)
    (fun m n a x ha hx ↦ funext fun h ↦
      leftActionTotal_leibniz C L M.rightModule M.leftAction.val ⟨a, ha⟩ (x h))
    (fun a x b ↦ funext fun h ↦ by
      change latN M a (∑ i, MulOpposite.op (Window.mat b i h) • x i) =
        ∑ i, MulOpposite.op (Window.mat b i h) • latN M a (x i)
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ latN_op_smul M a _ _)

lemma rowsBim_rightModule : (rowsBim M).rightModule = rowsMod M.rightModule := rfl

lemma latN_rowsBim (a : C.A) (x : (rowsBim M).rightModule.M) (h : Fin 3) :
    latN (rowsBim M) a x h = latN M a (x h) := by
  let _ : Module C.A M.rightModule.M := leftMod M
  unfold rowsBim latN
  erw [leftActionTotal_mk]
  rfl

variable {M} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Rows of a bimodule that is finite free on the left are finite free on the left. -/
def LeftFreeData.rows (h : LeftFreeData M ι) : LeftFreeData (rowsBim M) (Fin 3 × ι) where
  i := LinearMap.pi fun j ↦ LinearMap.proj (R := k) (φ := fun _ : ι ↦ C.A) j.2 ∘ₗ h.i ∘ₗ
    LinearMap.proj (R := k) (φ := fun _ : Fin 3 ↦ M.rightModule.M) j.1
  r := LinearMap.pi fun w ↦ h.r ∘ₗ LinearMap.pi fun j ↦
    LinearMap.proj (R := k) (φ := fun _ : Fin 3 × ι ↦ C.A) (w, j)
  r_i x := funext fun w ↦ h.r_i (x w)
  i_mem n x hx j := h.i_mem n (x j.1) (hx j.1) j.2
  r_mem n f hf w := h.r_mem n _ fun j ↦ hf (w, j)
  i_d x j := h.i_d (x j.1) j.2
  r_d f := funext fun w ↦ h.r_d fun j ↦ f (w, j)
  i_l a x j := by
    change h.i (latN (rowsBim M) a x j.1) j.2 = a * h.i (x j.1) j.2
    rw [latN_rowsBim, h.i_l]
  r_l a f := funext fun w ↦ by
    change h.r (fun j ↦ a * f (w, j)) = latN (rowsBim M) a _ w
    rw [latN_rowsBim, h.r_l]
    rfl

end Rows

/-! ### The left module of `P_T` -/

section Rep

variable {T : FreeGradedQuiverDGA k} {B_L : DifferentialGradedAlgebra.{u, u} k} (R_L : MatrixRep T B_L)

lemma d_mul_idem (p : DGIdem B_L) (x : B_L.A) : B_L.d (x * p.val) = B_L.d x * p.val := by
  induction x using DirectSum.Decomposition.inductionOn B_L.grading with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, add_mul, h₁, h₂]
  | @homogeneous r x =>
    have := B_L.leibniz r 0 x.1 p.val x.2 p.mem_zero
    rw [p.d_eq_zero, mul_zero, smul_zero, add_zero] at this
    exact this

lemma latN_repBimodule (a : B_L.A) (f : (repBimodule R_L).rightModule.M) (v : T.V) (α : R_L.Idx v) :
    ((latN (repBimodule R_L) a f : RepCarrier R_L) v α).1 = a * ((f : RepCarrier R_L) v α).1 := by
  unfold repBimodule latN
  dsimp only
  erw [leftActionTotal_mk]
  rfl

/-- `P_T` is finite free on the left: `L e_α` is a summand of `L`. -/
def leftFreeRep : LeftFreeData (repBimodule R_L) (Σ v : T.V, R_L.Idx v) where
  i := { toFun := fun f j ↦ ((f : RepCarrier R_L) j.1 j.2).1
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl }
  r := { toFun := fun g ↦ (fun v α ↦ ⟨g ⟨v, α⟩ * (R_L.idem α).val, by
            show _ * _ * _ = _; rw [mul_assoc, (R_L.idem α).idem]⟩ : RepCarrier R_L)
         map_add' := fun g g' ↦ funext fun v ↦ funext fun α ↦ Subtype.ext (add_mul _ _ _)
         map_smul' := fun c g ↦ funext fun v ↦ funext fun α ↦ Subtype.ext (smul_mul_assoc _ _ _) }
  r_i f := funext fun v ↦ funext fun α ↦ Subtype.ext ((f : RepCarrier R_L) v α).2
  i_mem n f hf j := hf j.1 j.2
  r_mem n g hg v α := by
    have := SetLike.mul_mem_graded (hg ⟨v, α⟩) (R_L.idem α).mem_zero
    rwa [add_zero] at this
  i_d f j := rfl
  r_d g := funext fun v ↦ funext fun α ↦ Subtype.ext (d_mul_idem _ _).symm
  i_l a f j := latN_repBimodule R_L a f j.1 j.2
  r_l a g := funext fun v ↦ funext fun α ↦ Subtype.ext <| by
    rw [latN_repBimodule]
    exact mul_assoc _ _ _

end Rep

end GorensteinSymmetry.Part4

end
