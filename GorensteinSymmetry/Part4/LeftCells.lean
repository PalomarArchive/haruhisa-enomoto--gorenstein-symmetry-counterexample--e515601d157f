module

public import GorensteinSymmetry.Part4.LeftWorld
public import GorensteinSymmetry.Part4.CellModules
public import StacksFrontier.Algebra.DifferentialGraded.Module.MappingConeAdmissible

/-! # Cell bimodules have the duality property

A right dg module `Z` over `Aᵒᵖ ⊗ C` is an `(A, C)`-bimodule `ofTensorModule Z`. When `C` is
finite-dimensional, every shift of a cell module `Z` over `Aᵒᵖ ⊗ C` has the duality property
`Good`. The proof is an induction over the cell structure. Maps of modules over `Aᵒᵖ ⊗ C` are
left-linear; the cone sequence splits as graded modules; and the free module `(Aᵒᵖ ⊗ C)[n]` is
left-linearly isomorphic to `A ⊠ C[n]` by the sign `(-1)^{n p}` on `Aᵒᵖ`-degree `p`. -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule DifferentialGradedAlgebra GorensteinSymmetry.Part4
open scoped TensorProduct

namespace DifferentialGraded.Bimodule

universe u

variable {k : Type u} [Field k] {A C C' : DifferentialGradedAlgebra.{u, u} k}

/-! ### Inverses -/

/-- A left-linear chain map with a linear two-sided inverse has a left-linear inverse. -/
def LMap.symm {M : Bimodule A C} {M' : Bimodule A C'} (f : LMap M M')
    (h : M'.rightModule.M →ₗ[k] M.rightModule.M) (hfh : ∀ y, f.toFun (h y) = y)
    (hhf : ∀ x, h (f.toFun x) = x) : LMap M' M where
  toFun := h
  map_grading n y hy := by
    have hf : ∀ i x, x ∈ M.rightModule.grading i →
        f.toFun x ∈ M'.rightModule.grading (i + 0) := fun i x hx => by
      rw [add_zero]; exact f.map_grading i x hx
    have := mem_of_graded (𝒱 := M.rightModule.grading) (𝒲 := M'.rightModule.grading) f.toFun hf
      (Function.LeftInverse.injective hhf) (p := n) (x := h y) (by rw [hfh]; exact hy)
    rwa [sub_zero] at this
  map_lact a y := by
    conv_lhs => rw [← hfh y]
    rw [← f.map_lact, hhf]
  map_d y := by
    conv_lhs => rw [← hfh y]
    rw [← f.map_d, hhf]

/-! ### Maps of modules over `Aᵒᵖ ⊗ C` -/

section Tensor

variable {Z Z' : DifferentialGradedModule.{u, u, u} (tensorAlgebra A C)}

/-- `a ↦ aᵒᵖ ⊗ 1`. -/
abbrev ilt (a : A.A) : (tensorAlgebra A C).A :=
  GradedTensorProduct.includeLeft (oppAlgebra A).grading C.grading
    ((DifferentialGradedAlgebra.opposite k A).equiv.symm a)

/-- **A graded map commuting with `Aᵒᵖ ⊗ 1` is left-linear.** -/
def tmG (g : Z.M →ₗ[k] Z'.M) (hg : ∀ q x, x ∈ Z.grading q → g x ∈ Z'.grading q)
    (hs : ∀ (j : ℤ) (a : A.A), a ∈ A.grading j → ∀ x : Z.M,
      g (MulOpposite.op (ilt (C := C) a) • x) = MulOpposite.op (ilt (C := C) a) • g x) :
    LGMap (ofTensorModule A C Z) (ofTensorModule A C Z') where
  toFun := g
  map_grading := hg
  map_lact a x := by
    induction a using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp
    | add a b ha hb =>
      rw [show lact (ofTensorModule A C Z) (a + b) =
          lact (ofTensorModule A C Z) a + lact (ofTensorModule A C Z) b from map_add _ a b,
        show lact (ofTensorModule A C Z') (a + b) =
          lact (ofTensorModule A C Z') a + lact (ofTensorModule A C Z') b from map_add _ a b,
        LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]
    | @homogeneous j a =>
      induction x using DirectSum.Decomposition.inductionOn Z.grading with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
      | @homogeneous p x =>
        have h1 := ofTensorModule_leftActionTotal_apply A C Z a ⟨(x : Z.M), x.2⟩
        have h2 := ofTensorModule_leftActionTotal_apply A C Z' a ⟨g x, hg p x x.2⟩
        refine (congrArg g h1).trans (((map_zsmul_unit g _ _).trans ?_).trans h2.symm)
        exact congrArg _ (hs j a a.2 x)

/-- **A chain map commuting with `Aᵒᵖ ⊗ 1` is a left-linear chain map.** -/
def tmL (g : Z.M →ₗ[k] Z'.M) (hg : ∀ q x, x ∈ Z.grading q → g x ∈ Z'.grading q)
    (hs : ∀ (j : ℤ) (a : A.A), a ∈ A.grading j → ∀ x : Z.M,
      g (MulOpposite.op (ilt (C := C) a) • x) = MulOpposite.op (ilt (C := C) a) • g x)
    (hd : ∀ x, g (Z.d x) = Z'.d (g x)) : LMap (ofTensorModule A C Z) (ofTensorModule A C Z') :=
  { tmG g hg hs with map_d := hd }

/-- The shift of a homomorphism, as a left-linear chain map. -/
def homL (f : Z ⟶ Z') (n : ℤ) :
    LMap (ofTensorModule A C (shift Z n)) (ofTensorModule A C (shift Z' n)) :=
  tmL (Z := shift Z n) (Z' := shift Z' n) f.toFun (fun _ x hx => f.map_grading _ x hx)
    (fun _ _ _ x => f.map_smul x _) (fun x => LinearMap.congr_fun (shiftMap f n).map_d x)

/-- The shift of a graded homomorphism, as a graded left-linear map. -/
def ghomG (f : DifferentialGradedModule.GradedHom Z Z') (n : ℤ) :
    LGMap (ofTensorModule A C (shift Z n)) (ofTensorModule A C (shift Z' n)) :=
  tmG (Z := shift Z n) (Z' := shift Z' n) f.toFun (fun _ x hx => f.map_grading _ x hx)
    (fun _ _ _ x => f.map_smul x _)

/-- `Z[m][n] → Z[m + n]`. -/
def ssL (Z : DifferentialGradedModule.{u, u, u} (tensorAlgebra A C)) (m n : ℤ) :
    LMap (ofTensorModule A C (shift (shift Z m) n)) (ofTensorModule A C (shift Z (m + n))) :=
  tmL (Z := shift (shift Z m) n) (Z' := shift Z (m + n)) LinearMap.id
    (fun q x hx => by
      change x ∈ Z.grading (q + n + m) at hx
      change x ∈ Z.grading (q + (m + n))
      rwa [show q + (m + n) = q + n + m by ring])
    (fun _ _ _ _ => rfl)
    (fun x => by
      change n.negOnePow • m.negOnePow • Z.d x = (m + n).negOnePow • Z.d x
      rw [smul_smul, ← Int.negOnePow_add, add_comm])

end Tensor

/-! ### The free module -/

section Free

open ExtTensor

variable (A C) in
/-- The signed comparison `(Aᵒᵖ ⊗ C)[n] → Aᵒᵖ ⊠ C[n]`: `(-1)^{n p}` on `Aᵒᵖ`-degree `p`. -/
def tw (n : ℤ) : (shift (regularModule (tensorAlgebra A C)) n).M →ₗ[k]
    (extTensor (regularModule (oppAlgebra A)) (shift (regularModule C) n)).M :=
  TensorProduct.map (sign (regularModule (oppAlgebra A)) n) LinearMap.id

variable (A C) in
/-- The inverse of `tw`, given by the same formula. -/
def tw' (n : ℤ) : (extTensor (regularModule (oppAlgebra A)) (shift (regularModule C) n)).M →ₗ[k]
    (shift (regularModule (tensorAlgebra A C)) n).M :=
  TensorProduct.map (sign (regularModule (oppAlgebra A)) n) LinearMap.id

theorem tw_tmul (n : ℤ) {i : ℤ} {m : (oppAlgebra A).A} (hm : m ∈ (oppAlgebra A).grading i)
    (b : C.A) :
    tw A C n (m ᵍ⊗ₜ[k] b : (oppAlgebra A).grading ᵍ⊗[k] C.grading) =
      (n * i).negOnePow • (m ⊗ₜ[k] b : (oppAlgebra A).A ⊗[k] C.A) := by
  change TensorProduct.map (sign (regularModule (oppAlgebra A)) n) LinearMap.id (m ⊗ₜ[k] b) = _
  rw [TensorProduct.map_tmul, sign_apply_of_mem (N := regularModule (oppAlgebra A)) n i hm,
    LinearMap.id_apply, zsmul_tmul, Units.smul_def]

theorem sign_sign (n : ℤ) (x : (oppAlgebra A).A) :
    sign (regularModule (oppAlgebra A)) n (sign (regularModule (oppAlgebra A)) n x) = x := by
  rw [← LinearMap.comp_apply, ← sign_add]
  have : sign (regularModule (oppAlgebra A)) (n + n) = LinearMap.id :=
    linearMap_ext fun q x hx => by
      rw [sign_apply_of_mem _ q hx, Int.negOnePow_even _ ⟨n * q, by ring⟩]
      simp
  rw [this, LinearMap.id_apply]

theorem map_sign_sign (n : ℤ) (x : (oppAlgebra A).A ⊗[k] C.A) :
    TensorProduct.map (sign (regularModule (oppAlgebra A)) n) LinearMap.id
      (TensorProduct.map (sign (regularModule (oppAlgebra A)) n) LinearMap.id x) = x := by
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]
  have : sign (regularModule (oppAlgebra A)) n ∘ₗ sign (regularModule (oppAlgebra A)) n =
      LinearMap.id := LinearMap.ext (sign_sign n)
  rw [this, TensorProduct.map_id, LinearMap.id_apply]

theorem tw_grading (n q : ℤ) (x : (shift (regularModule (tensorAlgebra A C)) n).M)
    (hx : x ∈ (shift (regularModule (tensorAlgebra A C)) n).grading q) :
    tw A C n x ∈
      (extTensor (regularModule (oppAlgebra A)) (shift (regularModule C) n)).grading q := by
  change x ∈ tensorProductGrading _ _ (q + n) at hx
  change _ ∈ absModGrading _ _ q
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, r, m, b, hm, hb, hir, rfl⟩ := hx
    rw [tw_tmul n hm b, Units.smul_def]
    refine zsmul_mem ?_ _
    have h := absModTmul_mem (regularModule (oppAlgebra A)) (shift (regularModule C) n) i (r - n)
      m b hm (show b ∈ C.grading (r - n + n) by rwa [sub_add_cancel])
    rwa [show i + (r - n) = q by omega] at h
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The right action on `Aᵒᵖ ⊠ C[n]`, as an instance. -/
instance twModule (n : ℤ) : Module (tensorAlgebra A C).Aᵐᵒᵖ
    (extTensor (regularModule (oppAlgebra A)) (shift (regularModule C) n)).M :=
  (extTensor (regularModule (oppAlgebra A)) (shift (regularModule C) n)).rmodule

theorem tw_smul (n j : ℤ) (a : A.A) (ha : a ∈ A.grading j)
    (x : (shift (regularModule (tensorAlgebra A C)) n).M) :
    tw A C n (MulOpposite.op (ilt (C := C) a) • x) = MulOpposite.op (ilt (C := C) a) • tw A C n x := by
  set c := (DifferentialGradedAlgebra.opposite k A).equiv.symm a with hc_def
  have hc : c ∈ (oppAlgebra A).grading j := by
    rw [(DifferentialGradedAlgebra.opposite k A).mem_grading_iff, LinearEquiv.apply_symm_apply]
    exact ha
  have hilt : ilt (C := C) a = (c ᵍ⊗ₜ[k] (1 : C.A) : (oppAlgebra A).grading ᵍ⊗[k] C.grading) := rfl
  have key : tw A C n ∘ₗ rmul (shift (regularModule (tensorAlgebra A C)) n) (ilt (C := C) a) =
      rmul (extTensor (regularModule (oppAlgebra A)) (shift (regularModule C) n))
        (ilt (C := C) a) ∘ₗ tw A C n := by
    refine GradedTensorProduct.hom_ext (𝒜 := (oppAlgebra A).grading) (ℬ := C.grading)
      (TensorProduct.ext' fun m b => ?_)
    induction m using DirectSum.Decomposition.inductionOn (oppAlgebra A).grading with
    | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
    | add m m' hm hm' => rw [TensorProduct.add_tmul, map_add, map_add, hm, hm']
    | @homogeneous i m =>
      induction b using DirectSum.Decomposition.inductionOn C.grading with
      | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
      | add b b' hb hb' => rw [TensorProduct.tmul_add, map_add, map_add, hb, hb']
      | @homogeneous q b =>
        rw [LinearMap.comp_apply, LinearMap.comp_apply]
        change tw A C n ((((m : (oppAlgebra A).A) ᵍ⊗ₜ[k] (b : C.A)) *
            ((c : (oppAlgebra A).A) ᵍ⊗ₜ[k] (1 : C.A)) : (oppAlgebra A).grading ᵍ⊗[k] C.grading)) =
          MulOpposite.op (ilt (C := C) a) • tw A C n ((m : (oppAlgebra A).A) ᵍ⊗ₜ[k] (b : C.A))
        have hmul := GradedTensorProduct.tmul_coe_mul_coe_tmul (R := k) (𝒜 := (oppAlgebra A).grading)
          (ℬ := C.grading) (m : (oppAlgebra A).A) b (⟨c, hc⟩ : (oppAlgebra A).grading j) (1 : C.A)
        rw [hmul, map_units_smul, tw_tmul n (SetLike.GradedMul.mul_mem m.2 hc), tw_tmul n m.2,
          Units.smul_def ((n * i).negOnePow)]
        have hb' : (b : C.A) ∈ (shift (regularModule C) n).grading (q - n) := by
          change (b : C.A) ∈ C.grading (q - n + n); rw [sub_add_cancel]; exact b.2
        have e1 : ∀ (z : ℤ) (y : (extTensor (regularModule (oppAlgebra A))
            (shift (regularModule C) n)).M), MulOpposite.op (ilt (C := C) a) • (z • y) =
              z • (MulOpposite.op (ilt (C := C) a) • y) := fun z y =>
          smul_zsmul (M := regularModule (oppAlgebra A)) (N := shift (regularModule C) n) z _ y
        have e2 : MulOpposite.op (ilt (C := C) a) • ((m : (oppAlgebra A).A) ⊗ₜ[k] (b : C.A) :
            (extTensor (regularModule (oppAlgebra A)) (shift (regularModule C) n)).M) =
            ((j * (q - n)).negOnePow : ℤ) • (((m : (oppAlgebra A).A) * c) ⊗ₜ[k] (b : C.A)) := by
          refine (smul_tmul_tmul (M := regularModule (oppAlgebra A))
            (N := shift (regularModule C) n) hc 1 (m : (oppAlgebra A).A) hb').trans ?_
          rw [MulOpposite.op_one, one_smul]
          rfl
        rw [e1, e2, mul_one, ← Int.negOnePow_def, ← Units.smul_def, ← Units.smul_def, smul_smul,
          smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add]
        exact negOnePow_smul_congr ⟨n * j, by ring⟩ _
  exact LinearMap.congr_fun key x

theorem tw_d (n : ℤ) (x : (shift (regularModule (tensorAlgebra A C)) n).M) :
    tw A C n ((shift (regularModule (tensorAlgebra A C)) n).d x) =
      (extTensor (regularModule (oppAlgebra A)) (shift (regularModule C) n)).d (tw A C n x) := by
  have key : tw A C n ∘ₗ (shift (regularModule (tensorAlgebra A C)) n).d =
      (extTensor (regularModule (oppAlgebra A)) (shift (regularModule C) n)).d ∘ₗ tw A C n := by
    refine GradedTensorProduct.hom_ext (𝒜 := (oppAlgebra A).grading) (ℬ := C.grading)
      (TensorProduct.ext' fun m b => ?_)
    induction m using DirectSum.Decomposition.inductionOn (oppAlgebra A).grading with
    | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
    | add m m' hm hm' => rw [TensorProduct.add_tmul, map_add, map_add, hm, hm']
    | @homogeneous i m =>
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      change tw A C n (n.negOnePow • (tensorProduct (oppAlgebra A) C).d
          ((m : (oppAlgebra A).A) ᵍ⊗ₜ[k] b)) =
        absModDifferential (regularModule (oppAlgebra A)) (shift (regularModule C) n)
          (tw A C n ((m : (oppAlgebra A).A) ᵍ⊗ₜ[k] b))
      rw [tensorProductDifferential_tmul (oppAlgebra A) C i m b, map_units_smul, map_add, map_zsmul,
        tw_tmul n ((oppAlgebra A).d_mem i _ m.2), tw_tmul n m.2, tw_tmul n m.2, map_units_smul,
        absModDifferential_tmul (regularModule (oppAlgebra A)) (shift (regularModule C) n) i m b]
      change _ = (n * i).negOnePow • (((oppAlgebra A).d m ⊗ₜ[k] b +
        ((i.negOnePow : ℤ)) • ((m : (oppAlgebra A).A) ⊗ₜ[k] (n.negOnePow • C.d b)) :
          (oppAlgebra A).A ⊗[k] C.A) : (extTensor (regularModule (oppAlgebra A))
            (shift (regularModule C) n)).M)
      rw [show ((m : (oppAlgebra A).A) ⊗ₜ[k] (n.negOnePow • C.d b) : (oppAlgebra A).A ⊗[k] C.A) =
          n.negOnePow • ((m : (oppAlgebra A).A) ⊗ₜ[k] C.d b) by
        rw [Units.smul_def, tmul_zsmul, Units.smul_def]]
      simp only [← Units.smul_def, smul_add, smul_smul, ← Int.negOnePow_add]
      congr 2
      · negpow
      · negpow
  exact LinearMap.congr_fun key x

/-- **`(Aᵒᵖ ⊗ C)[n] ≅ A ⊠ C[n]` left-linearly.** -/
def twL (n : ℤ) : LMap (ofTensorModule A C (shift (regularModule (tensorAlgebra A C)) n))
    (Ind A (shift (regularModule C) n)) :=
  tmL (tw A C n) (tw_grading n) (tw_smul n) (tw_d n)

theorem good_free [FiniteDimensional k C.A] (n : ℤ) :
    Good (ofTensorModule A C (shift (regularModule (tensorAlgebra A C)) n)) := by
  have : FiniteDimensional k (shift (regularModule C) n).M := ‹FiniteDimensional k C.A›
  exact Good.of_retract (twL n) ((twL n).symm (tw' A C n) (map_sign_sign n) (map_sign_sign n))
    (map_sign_sign n) (good_ind A (shift (regularModule C) n))

end Free

/-! ### The induction over cells -/

section Cells

/-- Every shift of `Z` has the duality property. -/
def Good' (Z : DifferentialGradedModule.{u, u, u} (tensorAlgebra A C)) : Prop :=
  ∀ n, Good (ofTensorModule A C (shift Z n))

variable {Z Z' : DifferentialGradedModule.{u, u, u} (tensorAlgebra A C)}

theorem good'_zero (h : Subsingleton Z.M) : Good' Z := fun _ =>
  Good.of_subsingleton (fun x => @Subsingleton.elim Z.M h _ _) (good_ind_rankOne A 0)

theorem good'_iso (e : Z ≅ Z') (h : Good' Z) : Good' Z' := fun n =>
  Good.of_retract (homL e.inv n) (homL e.hom n)
    (fun x => LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun e.inv_hom_id) x)
    (h n)

theorem good'_shift (m : ℤ) (h : Good' Z) : Good' (shift Z m) := fun n =>
  Good.of_retract (ssL Z m n) ((ssL Z m n).symm LinearMap.id (fun _ => rfl) (fun _ => rfl))
    (fun _ => rfl) (h (m + n))

/-- The cone sequence `Z' → C(f) → Z[1]`, split left-linearly. -/
def coneSplit (f : Z ⟶ Z') (n : ℤ) :
    LSplit (ofTensorModule A C (shift Z' n)) (ofTensorModule A C (shift (coneModule f) n))
      (ofTensorModule A C (shift (shift Z 1) n)) where
  f := homL (coneInclusion f) n
  g := homL (coneProjection f) n
  s := ghomG (mappingConeGradedInr f) n
  π := ghomG (mappingConeGradedFst f) n
  hπf x := mappingConeGradedFst_mappingConeInclusion f x
  hgs x := mappingConeProjection_mappingConeGradedInr f x
  hdec x := by
    change ((x : Z'.M × Z.M).1, (0 : Z.M)) + ((0 : Z'.M), (x : Z'.M × Z.M).2) = x
    rw [Prod.mk_add_mk, add_zero, zero_add]
    rfl

theorem good'_cone (f : Z ⟶ Z') (h : Good' Z) (h' : Good' Z') : Good' (coneModule f) := fun n =>
  Good.of_split (coneSplit f n) (h' n) (good'_shift 1 h n)

end Cells

theorem good'_proj [FiniteDimensional k C.A] (E : Idems (tensorAlgebra A C)) (x : E.ι) :
    Good' (E.proj x) := by
  intro n
  refine Good.of_retract (homL (𝟙 (regularModule (tensorAlgebra A C)) - E.leftMul x).kernelι n)
    (homL (DirectedStructure.fixRetr (E.leftMul_idem x)) n) ?_ (good_free n)
  intro y
  obtain ⟨y, hy⟩ := (show ↥((𝟙 (regularModule (tensorAlgebra A C)) - E.leftMul x).ker) from y)
  exact Subtype.ext ((DirectedStructure.mem_fix_iff (E.leftMul x) _).mp hy)

/-- **Every shift of a cell module over `Aᵒᵖ ⊗ C` has the duality property**, for `C`
finite-dimensional. -/
theorem good'_of_isCell [FiniteDimensional k C.A] {E : Idems (tensorAlgebra A C)}
    {Z : DifferentialGradedModule.{u, u, u} (tensorAlgebra A C)} (h : IsCell E Z) : Good' Z := by
  induction h with
  | zero M hM => exact good'_zero hM
  | proj x => exact good'_proj E x
  | ofShift n _ hM => exact good'_shift n hM
  | cone f _ _ hM hN => exact good'_cone f hM hN
  | iso e _ hM => exact good'_iso e hM


end DifferentialGraded.Bimodule
