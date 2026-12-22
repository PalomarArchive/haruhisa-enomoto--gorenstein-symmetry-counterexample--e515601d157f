module

public import GorensteinSymmetry.Part23.ElementwiseQuasiIso
public import StacksFrontier.Algebra.DifferentialGraded.TensorProductInclusion
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedHomLeftOrthogonal
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorRegularRight

/-! # K-projectivity over a field

Over a field `k`, every acyclic dg module is contractible over `k`
(`Contraction.d_contr_add_contr_d`). Consequently the regular module of `X ⊗ Y`, restricted to
`Y`, is K-projective over `Y` (`kProj_tensorRes`), and restriction from `X ⊗ Y` to `Y`
preserves K-projectivity (`kProj_restrict`). -/

open CategoryTheory DifferentialGradedModule
open scoped TensorProduct

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k] {A : DifferentialGradedAlgebra.{u, u} k}
  (Z : DifferentialGradedModule.{u, u, u} A)

namespace Contraction

/-- The cycles of degree `n`. -/
def cyc (n : ℤ) : Submodule k (Z.grading n) := LinearMap.ker (Z.d ∘ₗ (Z.grading n).subtype)

/-- A complement of the cycles. -/
def cpl (n : ℤ) : Submodule k (Z.grading n) := (Submodule.exists_isCompl (cyc Z n)).choose

lemma isCompl (n : ℤ) : IsCompl (cyc Z n) (cpl Z n) :=
  (Submodule.exists_isCompl (cyc Z n)).choose_spec

lemma d_mem_succ {n : ℤ} {x : Z.M} (hx : x ∈ Z.grading n) : Z.d x ∈ Z.grading (n + 1) :=
  Z.d_mem n x hx

/-- The differential from the complement in degree `n` to the cycles in degree `n + 1`. -/
def dc (n : ℤ) : cpl Z n →ₗ[k] cyc Z (n + 1) where
  toFun c := ⟨⟨Z.d c.1.1, Z.d_mem n _ c.1.2⟩, by
    change Z.d (Z.d c.1.1) = 0
    exact LinearMap.congr_fun Z.d_comp_d _⟩
  map_add' a b := by ext; simp
  map_smul' r a := by ext; simp

variable {Z}

lemma dc_bijective (hZ : Z.toCochainComplex.Acyclic) (n : ℤ) : Function.Bijective (dc Z n) := by
  constructor
  · intro a b h
    have h1 : Z.d (a.1.1 - b.1.1) = 0 := by
      have := congrArg (fun z : cyc Z (n + 1) ↦ z.1.1) h
      simp only [dc, LinearMap.coe_mk, AddHom.coe_mk] at this
      rw [map_sub, this, sub_self]
    have hmem : a.1 - b.1 ∈ cyc Z n := h1
    have hmem' : a.1 - b.1 ∈ cpl Z n := sub_mem a.2 b.2
    have h0 := (isCompl Z n).disjoint.eq_bot ▸ (Submodule.mem_inf.2 ⟨hmem, hmem'⟩)
    rw [Submodule.mem_bot, sub_eq_zero] at h0
    exact Subtype.ext h0
  · intro κ
    obtain ⟨y, hy, hdy⟩ := (Part23.exactAt_toCochainComplex_iff Z (n + 1)).1 (hZ (n + 1))
      κ.1.1 κ.1.2 κ.2
    have hy' : y ∈ Z.grading n := by simpa using hy
    obtain ⟨yK, yC, hyKC, -⟩ := Submodule.existsUnique_add_of_isCompl (isCompl Z n)
      (⟨y, hy'⟩ : Z.grading n)
    refine ⟨yC, Subtype.ext (Subtype.ext ?_)⟩
    change Z.d yC.1.1 = κ.1.1
    have hsum := congrArg Subtype.val hyKC
    simp only [Submodule.coe_add] at hsum
    have hK : Z.d yK.1.1 = 0 := yK.2
    rw [← hdy, ← hsum, map_add, hK, zero_add]


/-- `d` as a linear equivalence from the complement onto the cycles of the next degree. -/
def dcEquiv (hZ : Z.toCochainComplex.Acyclic) (n : ℤ) : cpl Z n ≃ₗ[k] cyc Z (n + 1) :=
  LinearEquiv.ofBijective _ (dc_bijective hZ n)

/-- The contraction on degree `m = n + 1`. -/
def tAux (hZ : Z.toCochainComplex.Acyclic) (n m : ℤ) (h : n + 1 = m) :
    Z.grading m →ₗ[k] Z.M := by
  subst h
  exact (Z.grading n).subtype ∘ₗ (cpl Z n).subtype ∘ₗ (dcEquiv hZ n).symm.toLinearMap ∘ₗ
    Submodule.projectionOnto (cyc Z (n + 1)) (cpl Z (n + 1)) (isCompl Z (n + 1))

variable (Z) in
/-- Elements of the complement, as a set of elements of `Z`. -/
def cplSet (n : ℤ) : Set Z.M := {x | ∃ c : cpl Z n, c.1.1 = x}

lemma tAux_mem (hZ : Z.toCochainComplex.Acyclic) (n m : ℤ) (h : n + 1 = m) (x : Z.grading m) :
    tAux hZ n m h x ∈ Z.grading n := by
  subst h
  exact ((dcEquiv hZ n).symm _).1.2

lemma d_tAux (hZ : Z.toCochainComplex.Acyclic) (n m : ℤ) (h : n + 1 = m) (x : Z.grading m) :
    Z.d (tAux hZ n m h x) =
      (Submodule.projectionOnto (cyc Z m) (cpl Z m) (isCompl Z m) x).1.1 := by
  subst h
  have := congrArg (fun z : cyc Z (n + 1) ↦ z.1.1) ((dcEquiv hZ n).apply_symm_apply
    (Submodule.projectionOnto (cyc Z (n + 1)) (cpl Z (n + 1)) (isCompl Z (n + 1)) x))
  exact this

lemma tAux_d (hZ : Z.toCochainComplex.Acyclic) (n m : ℤ) (h : n + 1 = m) {x : Z.M}
    (hx : x ∈ cplSet Z n) (hdx : Z.d x ∈ Z.grading m) :
    tAux hZ n m h ⟨Z.d x, hdx⟩ = x := by
  subst h
  obtain ⟨c, rfl⟩ := hx
  have hcyc : (⟨Z.d c.1.1, hdx⟩ : Z.grading (n + 1)) ∈ cyc Z (n + 1) := by
    change Z.d (Z.d c.1.1) = 0
    exact LinearMap.congr_fun Z.d_comp_d _
  let κ : cyc Z (n + 1) := ⟨⟨Z.d c.1.1, hdx⟩, hcyc⟩
  have hp := Submodule.projectionOnto_apply_left (isCompl Z (n + 1)) κ
  change ((dcEquiv hZ n).symm (Submodule.projectionOnto (cyc Z (n + 1)) (cpl Z (n + 1))
    (isCompl Z (n + 1)) κ.1)).1.1 = c.1.1
  rw [hp]
  have : κ = dcEquiv hZ n c := rfl
  rw [this, LinearEquiv.symm_apply_apply]

/-- **The contraction of an acyclic module over a field.** -/
def contr (hZ : Z.toCochainComplex.Acyclic) : Z.M →ₗ[k] Z.M :=
  DirectSum.toModule k ℤ Z.M (fun m ↦ tAux hZ (m - 1) m (by omega)) ∘ₗ
    (DirectSum.decomposeLinearEquiv Z.grading).toLinearMap

lemma contr_of_mem (hZ : Z.toCochainComplex.Acyclic) {m : ℤ} {x : Z.M} (hx : x ∈ Z.grading m) :
    contr hZ x = tAux hZ (m - 1) m (by omega) ⟨x, hx⟩ := by
  simp only [contr, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hx]
  rw [← DirectSum.lof_eq_of k, DirectSum.toModule_lof]

lemma contr_mem (hZ : Z.toCochainComplex.Acyclic) {m : ℤ} {x : Z.M} (hx : x ∈ Z.grading m) :
    contr hZ x ∈ Z.grading (m - 1) := by
  rw [contr_of_mem hZ hx]; exact tAux_mem hZ _ _ _ _

lemma d_contr_add_contr_d_of_mem (hZ : Z.toCochainComplex.Acyclic) {m : ℤ} {x : Z.M}
    (hx : x ∈ Z.grading m) : Z.d (contr hZ x) + contr hZ (Z.d x) = x := by
  set x' : Z.grading m := ⟨x, hx⟩
  have hsplit := LinearMap.congr_fun (Submodule.subtype_comp_projectionOnto_add_eq_id
    (isCompl Z m)) x'
  set κ := Submodule.projectionOnto (cyc Z m) (cpl Z m) (isCompl Z m) x'
  set c := Submodule.projectionOnto (cpl Z m) (cyc Z m) (isCompl Z m).symm x'
  have hx' : x = κ.1.1 + c.1.1 := by
    have := congrArg Subtype.val hsplit
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, LinearMap.id_coe, id_eq, Submodule.coe_add] at this
    exact this.symm
  have hκ : Z.d κ.1.1 = 0 := κ.2
  have hdx : Z.d x = Z.d c.1.1 := by rw [hx', map_add, hκ, zero_add]
  have hdmem : Z.d x ∈ Z.grading (m + 1) := Z.d_mem m x hx
  rw [contr_of_mem hZ hx, d_tAux, contr_of_mem hZ hdmem]
  have hc : c.1.1 ∈ cplSet Z (m + 1 - 1) := by
    rw [show m + 1 - 1 = m by omega]; exact ⟨c, rfl⟩
  have : (⟨Z.d x, hdmem⟩ : Z.grading (m + 1)) = ⟨Z.d c.1.1, hdx ▸ hdmem⟩ := Subtype.ext hdx
  rw [this, tAux_d hZ _ _ _ hc]
  exact hx'.symm

lemma d_contr_add_contr_d (hZ : Z.toCochainComplex.Acyclic) (x : Z.M) :
    Z.d (contr hZ x) + contr hZ (Z.d x) = x := by
  induction x using DirectSum.Decomposition.inductionOn Z.grading with
  | zero => simp
  | homogeneous x => exact d_contr_add_contr_d_of_mem hZ x.2
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, add_add_add_comm, hx, hy]

end Contraction


/-! ### `X ⊗ Y` restricted to `Y` -/

section TensorRestrict

open DifferentialGradedAlgebra

variable {X Y : DifferentialGradedAlgebra.{u, u} k}

theorem tensorProduct_induction {P : (tensorProduct X Y).A → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (hom : ∀ (p q : ℤ) (a : X.A) (c : Y.A), a ∈ X.grading p → c ∈ Y.grading q →
      P ((a ᵍ⊗ₜ[k] c : X.grading ᵍ⊗[k] Y.grading)))
    (x : (tensorProduct X Y).A) : P x := by
  obtain ⟨y, rfl⟩ := (GradedTensorProduct.of k X.grading Y.grading).surjective x
  induction y using TensorProduct.inductionOn with
  | add p q hp hq => rw [map_add]; exact add _ _ hp hq
  | tmul a c =>
    induction a using DirectSum.Decomposition.inductionOn X.grading with
    | zero => simpa using zero
    | add a a' ha ha' => rw [TensorProduct.add_tmul, map_add]; exact add _ _ ha ha'
    | @homogeneous p a =>
      induction c using DirectSum.Decomposition.inductionOn Y.grading with
      | zero => simpa using zero
      | add c c' hc hc' => rw [TensorProduct.tmul_add, map_add]; exact add _ _ hc hc'
      | @homogeneous q c => exact hom p q a c a.2 c.2

variable (X Y) in
/-- `X ⊗ Y` as a right `Y`-module. -/
abbrev tensorRes : DifferentialGradedModule.{u, u, u} Y :=
  restrictScalars (tensorInclRight X Y) (regularModule (tensorProduct X Y))

lemma tensorRes_smul (t : (tensorProduct X Y).A) (y : Y.A) :
    (MulOpposite.op y • (show (tensorRes X Y).M from t) : (tensorRes X Y).M) =
      t * (show (tensorProduct X Y).A from ((1 : X.A) ᵍ⊗ₜ[k] y : X.grading ᵍ⊗[k] Y.grading)) :=
  rfl

lemma tmul_mul_one_tmul {q : ℤ} (a : X.A) {c : Y.A} (hc : c ∈ Y.grading q) (y : Y.A) :
    (show (tensorProduct X Y).A from (a ᵍ⊗ₜ[k] c : X.grading ᵍ⊗[k] Y.grading)) *
      (show (tensorProduct X Y).A from ((1 : X.A) ᵍ⊗ₜ[k] y : X.grading ᵍ⊗[k] Y.grading)) =
      (a ᵍ⊗ₜ[k] (c * y) : X.grading ᵍ⊗[k] Y.grading) := by
  have := GradedTensorProduct.tmul_coe_mul_zero_coe_tmul X.grading Y.grading a
    (⟨c, hc⟩ : Y.grading q) (⟨1, SetLike.GradedOne.one_mem⟩ : X.grading 0) y
  simpa using this

variable {Z : DifferentialGradedModule.{u, u, u} Y} (hZ : Z.toCochainComplex.Acyclic)
  (f : tensorRes X Y ⟶ Z)

/-- `x ↦ f (x ⊗ 1)`. -/
def tensorResG : X.A →ₗ[k] Z.M :=
  f.toFun ∘ₗ (GradedTensorProduct.of k X.grading Y.grading).toLinearMap ∘ₗ
    (TensorProduct.mk k X.A Y.A).flip 1

lemma tensorResG_apply (a : X.A) :
    tensorResG f a = f.toFun ((a ᵍ⊗ₜ[k] (1 : Y.A) : X.grading ᵍ⊗[k] Y.grading)) := rfl

/-- The bilinear map `(x, c) ↦ s (f (x ⊗ 1)) c`. -/
def tensorResBil : X.A →ₗ[k] Y.A →ₗ[k] Z.M :=
  LinearMap.mk₂ k (fun x c ↦ MulOpposite.op c • Contraction.contr hZ (tensorResG f x))
    (fun x x' c ↦ by rw [map_add, map_add, smul_add])
    (fun r x c ↦ by rw [map_smul, map_smul, smul_comm])
    (fun x c c' ↦ by rw [MulOpposite.op_add, add_smul])
    (fun r x c ↦ by rw [MulOpposite.op_smul, smul_assoc])

/-- The homotopy, as a `k`-linear map. -/
def tensorResHk : (tensorProduct X Y).A →ₗ[k] Z.M :=
  TensorProduct.lift (tensorResBil hZ f) ∘ₗ
    (GradedTensorProduct.of k X.grading Y.grading).symm.toLinearMap

lemma tensorResHk_tmul (a : X.A) (c : Y.A) :
    tensorResHk hZ f (a ᵍ⊗ₜ[k] c : X.grading ᵍ⊗[k] Y.grading) =
      MulOpposite.op c • Contraction.contr hZ (tensorResG f a) := by
  change TensorProduct.lift (tensorResBil hZ f)
    ((GradedTensorProduct.of k X.grading Y.grading).symm
      (GradedTensorProduct.of k X.grading Y.grading (a ⊗ₜ c))) = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.lift.tmul]
  rfl

lemma tensorResHk_smul (y : Y.A) (t : (tensorProduct X Y).A) :
    tensorResHk hZ f (show (tensorProduct X Y).A from
      (MulOpposite.op y • (show (tensorRes X Y).M from t) : (tensorRes X Y).M)) =
      MulOpposite.op y • tensorResHk hZ f t := by
  induction t using tensorProduct_induction with
  | zero =>
    rw [smul_zero, map_zero, smul_zero]
  | add t t' ht ht' => rw [smul_add, map_add, map_add, smul_add, ht, ht']
  | hom p q a c ha hc =>
    rw [tensorRes_smul, tmul_mul_one_tmul a hc, tensorResHk_tmul, tensorResHk_tmul,
      MulOpposite.op_mul, mul_smul]

lemma tensorResHk_mem {n : ℤ} {t : (tensorProduct X Y).A}
    (ht : t ∈ (tensorProduct X Y).grading n) :
    tensorResHk hZ f t ∈ Z.grading (n - 1) := by
  have ht' : t ∈ tensorProductGrading X Y n := ht
  clear ht
  rw [tensorProductGrading] at ht'
  induction ht' using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p, q, a, c, ha, hc, hpq, rfl⟩ := hz
    rw [tensorResHk_tmul]
    have hg : tensorResG f a ∈ Z.grading p := by
      have := f.map_grading (p + 0) _ (tmul_mem_grading X Y p 0 a 1 ha SetLike.GradedOne.one_mem)
      rw [add_zero] at this
      exact this
    have := Z.smul_mem (p - 1) q _ c (Contraction.contr_mem hZ hg) hc
    rw [show p - 1 + q = n - 1 by omega] at this
    exact this
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ r hy

lemma tensorResG_d (a : X.A) : tensorResG f (X.d a) = Z.d (tensorResG f a) := by
  induction a using DirectSum.Decomposition.inductionOn X.grading with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, ha, ha']
  | @homogeneous p a =>
    rw [tensorResG_apply, tensorResG_apply]
    have h1 := tensorProductDifferential_tmul X Y p a (1 : Y.A)
    rw [d_one_eq_zero, tmul_zero_right', smul_zero, add_zero] at h1
    rw [← h1]
    exact LinearMap.congr_fun f.map_d _

lemma tensorRes_homotopy_eq (t : (tensorProduct X Y).A) :
    f.toFun t = Z.d (tensorResHk hZ f t) + tensorResHk hZ f ((tensorProduct X Y).d t) := by
  induction t using tensorProduct_induction with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']; abel
  | hom p q a c ha hc =>
    rw [tensorProductDifferential_tmul X Y p ⟨a, ha⟩ c, map_add, map_zsmul]
    simp only []
    rw [tensorResHk_tmul, tensorResHk_tmul, tensorResHk_tmul, tensorResG_d]
    have hg : tensorResG f a ∈ Z.grading p := by
      have := f.map_grading (p + 0) _ (tmul_mem_grading X Y p 0 a 1 ha SetLike.GradedOne.one_mem)
      rw [add_zero] at this
      exact this
    rw [Z.leibniz (p - 1) q _ c (Contraction.contr_mem hZ hg) hc]
    have key := Contraction.d_contr_add_contr_d hZ (tensorResG f a)
    have hsign : ((p - 1).negOnePow : ℤ) + (p.negOnePow : ℤ) = 0 := by
      have := Int.negOnePow_succ (p - 1)
      rw [sub_add_cancel] at this
      rw [this]; simp
    calc f.toFun (a ᵍ⊗ₜ[k] c : X.grading ᵍ⊗[k] Y.grading)
        = f.toFun (MulOpposite.op c • (show (tensorRes X Y).M from
            (a ᵍ⊗ₜ[k] (1 : Y.A) : X.grading ᵍ⊗[k] Y.grading))) := by
          rw [tensorRes_smul, tmul_mul_one_tmul a (SetLike.GradedOne.one_mem (A := Y.grading)) c,
            one_mul]
      _ = MulOpposite.op c • tensorResG f a := f.map_smul _ _
      _ = _ := by
          set g := tensorResG f a
          set W := MulOpposite.op (Y.d c) • Contraction.contr hZ g
          conv_lhs => rw [← key]
          rw [smul_add, eq_comm, ← sub_eq_zero]
          have e : ((p - 1).negOnePow : ℤ) • W + (p.negOnePow : ℤ) • W = 0 := by
            rw [← add_smul, hsign, zero_smul]
          rw [← e]; abel

/-- **`X ⊗ Y` is K-projective as a right `Y`-module**, over a field. -/
theorem kProj_tensorRes :
    (acyclic' Y).leftOrthogonal ((toHomotopyCategory Y).obj (tensorRes X Y)) := by
  intro N g hN
  obtain ⟨N'⟩ := N
  induction g using Quot.inductionOn with
  | _ f =>
    change (toHomotopyCategory Y).map f = 0
    refine (CategoryTheory.Quotient.sound (homotopyRel Y) ⟨?_⟩).trans
      ((toHomotopyCategory Y).map_zero _ _)
    exact
      { toLinearMap :=
          { toFun := tensorResHk hN f
            map_add' := map_add _
            map_smul' := fun m t ↦ tensorResHk_smul hN f m.unop t }
        map_grading := fun n t ht ↦ tensorResHk_mem hN f ht
        homotopy_eq := fun t ↦ by
          rw [Hom.hom_zero_toFun, LinearMap.zero_apply, sub_zero]
          exact tensorRes_homotopy_eq hN f t }

section General

variable {S T : DifferentialGradedAlgebra.{u, u} k} (φ : S.Hom T)

/-- The homotopy-level adjunction `res ⊣ Hom_S(T, -)`. -/
def resHomotopyAdj :
    restrictScalarsHomotopyFunctor φ ⊣
      homHomotopyCategoryFunctor _ _ (DifferentialGraded.Bimodule.regularRight φ).rightModule
        (DifferentialGraded.Bimodule.regularRight φ).leftAction :=
  (DifferentialGraded.Bimodule.tensorHomotopyFunctor_adj_homHomotopyCategoryFunctor
    (DifferentialGraded.Bimodule.regularRight φ)).ofNatIsoLeft
    (DifferentialGraded.Bimodule.tensorHomotopyRegularRightIso φ)

variable {φ}
variable (hT : (acyclic' S).leftOrthogonal
  ((toHomotopyCategory S).obj (restrictScalars φ (regularModule T))))
include hT

lemma acyclic_homHomotopy {Zh : HomotopyCategory S} (hZ : acyclic' S Zh) :
    acyclic' T ((homHomotopyCategoryFunctor _ _
      (DifferentialGraded.Bimodule.regularRight φ).rightModule
      (DifferentialGraded.Bimodule.regularRight φ).leftAction).obj Zh) := by
  set H := (homHomotopyCategoryFunctor _ _
      (DifferentialGraded.Bimodule.regularRight φ).rightModule
      (DifferentialGraded.Bimodule.regularRight φ).leftAction).obj Zh
  intro i
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  have h1 := (degreeZeroHomology_shift_isZero_iff T H.as i).1
  refine h1 ?_
  refine Limits.IsZero.of_iso ?_ ((homShiftCoyonedaIso _ _ _ _ i).app Zh)
  have : Subsingleton ((toHomotopyCategory S).obj (restrictScalars φ (regularModule T)) ⟶
      Zh⟦i⟧) :=
    ⟨fun a b ↦ (hT a (ObjectProperty.le_shift _ i _ hZ)).trans
      (hT b (ObjectProperty.le_shift _ i _ hZ)).symm⟩
  exact @ModuleCat.isZero_of_subsingleton _ _ _ this

/-- **Restriction along `φ` preserves K-projectivity** when `T` is K-projective over `S`, over a
field. -/
theorem kProj_restrictOf {E : DifferentialGradedModule.{u, u, u} T}
    (hE : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj E)) :
    (acyclic' S).leftOrthogonal ((toHomotopyCategory S).obj (restrictScalars φ E)) := by
  intro Zh g hZ
  have h0 : ((resHomotopyAdj φ).homEquiv ((toHomotopyCategory _).obj E) Zh) g = 0 :=
    hE _ (acyclic_homHomotopy hT hZ)
  have h1 := congrArg ((resHomotopyAdj φ).homEquiv ((toHomotopyCategory _).obj E) Zh).symm h0
  refine (Equiv.symm_apply_apply _ g).symm.trans (h1.trans ?_)
  have : (restrictScalarsHomotopyFunctor φ).IsLeftAdjoint := (resHomotopyAdj φ).isLeftAdjoint
  have : (restrictScalarsHomotopyFunctor φ).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  rw [Adjunction.homEquiv_counit, Functor.map_zero, Limits.zero_comp]
  rfl

end General

/-- **Restriction from `X ⊗ Y` to `Y` preserves K-projectivity**, over a field. -/
theorem kProj_restrict {E : DifferentialGradedModule.{u, u, u} (tensorProduct X Y)}
    (hE : (acyclic' _).leftOrthogonal ((toHomotopyCategory _).obj E)) :
    (acyclic' Y).leftOrthogonal
      ((toHomotopyCategory Y).obj (restrictScalars (tensorInclRight X Y) E)) :=
  kProj_restrictOf kProj_tensorRes hE

end TensorRestrict



end GorensteinSymmetry.Part4
end
