module

public import GorensteinSymmetry.Part4.QCorner
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorNatTransCommShift

/-! # Indecomposable summands of `Q = Lᵒᵖ ⊠ P`

The corner idempotents `ε_v` of `extLeft` for the vertex idempotents of `Lᵒᵖ`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
open scoped TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

open Part23 Window

universe u

variable {k : Type u} [Field k]

/-! ### Sums of `1 ⊗ f` -/

section Sum

variable {A B : DifferentialGradedAlgebra.{u, u} k}

lemma sum_toFun {M N : DifferentialGradedModule.{u, u, u} B} {ι : Type*} (s : Finset ι)
    (f : ι → (M ⟶ N)) : (∑ i ∈ s, f i).toFun = ∑ i ∈ s, (f i).toFun := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Hom.hom_add_toFun, ih]

lemma derivedTensorNatTrans_sum {N N' : Bimodule A B} {ι : Type*} (s : Finset ι)
    (f : ι → (N ⟶ N')) (g : N ⟶ N')
    (h : ∑ i ∈ s, (f i).rightHom.toFun = g.rightHom.toFun) :
    ∑ i ∈ s, derivedTensorNatTrans (f i) = derivedTensorNatTrans g := by
  have := (derivedTensorFunctor_isLeftDerivedFunctor N').isRightKanExtension
  refine Functor.hom_ext_of_isRightKanExtension (derivedTensorFunctor N')
    (derivedTensorFunctorCounit N') _ _ ?_
  ext M
  obtain ⟨M⟩ := M
  change (∑ i ∈ s, derivedTensorNatTrans (f i)).app
      ((quasiIsomorphisms' A).Q.obj ((toHomotopyCategory A).obj M)) ≫ _ =
    (derivedTensorNatTrans g).app _ ≫ _
  rw [NatTrans.app_sum, Preadditive.sum_comp]
  refine (Finset.sum_congr rfl fun i _ ↦ derivedTensorNatTrans_app_comp_counit (f i)
    ((toHomotopyCategory A).obj M)).trans
      (Eq.trans ?_ (derivedTensorNatTrans_app_comp_counit g ((toHomotopyCategory A).obj M)).symm)
  rw [← Preadditive.comp_sum]
  congr 1
  simp_rw [ordinaryTensorNatTrans_app, tensorHomotopyNatTrans_app]
  rw [← Functor.map_sum]
  congr 1
  simp_rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← Functor.map_sum]
  congr 3
  refine tensorObj_hom_ext N M _ _ fun x y ↦ ?_
  rw [sum_toFun]
  refine (LinearMap.sum_apply s (fun i ↦ ((tensorModuleNatTrans (f i)).app M).toFun) _).trans ?_
  change ∑ i ∈ s, (tensorHomOfBimoduleHom (f i) M).toFun ((tensorPure N M).toLinearMap x y) =
    (tensorHomOfBimoduleHom g M).toFun ((tensorPure N M).toLinearMap x y)
  simp_rw [tensorHomOfBimoduleHom_pure]
  rw [← map_sum, ← h, LinearMap.sum_apply]

end Sum

/-! ### Corner data -/

/-- A complete family of orthogonal closed idempotents of degree `0` with one-dimensional
degree-`0` corners, on a connective algebra. -/
structure CornerData (X : DifferentialGradedAlgebra.{u, u} k) where
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  e : ι → X.A
  e_mem : ∀ v, e v ∈ X.grading 0
  d_e : ∀ v, X.d (e v) = 0
  e_mul_self : ∀ v, e v * e v = e v
  e_mul_ne : ∀ v w, v ≠ w → e v * e w = 0
  sum_e : ∑ v, e v = 1
  diag0 : ∀ v (x : X.A), x ∈ X.grading 0 → ∃ c : k, e v * x * e v = c • e v
  connective : ∀ n : ℤ, 0 < n → X.grading n = ⊥

attribute [instance] CornerData.fintype CornerData.decEq

namespace CornerData

open DifferentialGradedAlgebra

variable {X Y : DifferentialGradedAlgebra.{u, u} k} (E : CornerData X)

/-- The corner endomorphism of the regular bimodule for the vertex `v`. -/
abbrev corner (v : E.ι) : regular (tensorInclRight X Y) ⟶ regular (tensorInclRight X Y) :=
  cornerEnd (E.e v) (E.e_mem v) (E.d_e v)

lemma corner_toFun (v : E.ι) (x : (tensorProduct X Y).A) :
    (E.corner (Y := Y) v).rightHom.toFun x = (tensorInclLeft X Y).toAlgebraHom (E.e v) * x := rfl

lemma corner_comp (v w : E.ι) (x : (tensorProduct X Y).A) :
    (E.corner (Y := Y) v ≫ E.corner w).rightHom.toFun x =
      (tensorInclLeft X Y).toAlgebraHom (E.e w * E.e v) * x := by
  change (tensorInclLeft X Y).toAlgebraHom (E.e w) * ((tensorInclLeft X Y).toAlgebraHom (E.e v) * x) = _
  rw [← mul_assoc, ← map_mul]

/-- **The corner idempotent `ε_v` of `extLeft`.** -/
abbrev eps (v : E.ι) := derivedTensorNatTrans (E.corner (Y := Y) v)

lemma eps_idem (v : E.ι) : E.eps (Y := Y) v ≫ E.eps v = E.eps v := by
  rw [← derivedTensorNatTrans_comp]
  congr 1
  refine Bimodule.Hom.ext (DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ ?_))
  exact (corner_comp E v v x).trans (by rw [E.e_mul_self]; rfl)

lemma eps_orth {v w : E.ι} (h : v ≠ w) : E.eps (Y := Y) v ≫ E.eps w = 0 := by
  rw [← derivedTensorNatTrans_comp]
  have := derivedTensorNatTrans_sum (∅ : Finset E.ι) (fun _ ↦ E.corner (Y := Y) v)
    (E.corner v ≫ E.corner w) (by
      rw [Finset.sum_empty]
      refine LinearMap.ext fun (x : (tensorProduct X Y).A) ↦ ?_
      refine Eq.trans ?_ (corner_comp E v w x).symm
      rw [E.e_mul_ne w v (Ne.symm h), map_zero]
      exact (zero_mul x).symm)
  rw [← this, Finset.sum_empty]

lemma sum_eps : ∑ v, E.eps (Y := Y) v = 𝟙 _ := by
  rw [derivedTensorNatTrans_sum Finset.univ (fun v ↦ E.corner (Y := Y) v) (𝟙 _),
    derivedTensorNatTrans_id]
  refine LinearMap.ext fun (x : (tensorProduct X Y).A) ↦ ?_
  refine (LinearMap.sum_apply Finset.univ (fun v ↦ (E.corner (Y := Y) v).rightHom.toFun) x).trans ?_
  refine (Finset.sum_congr rfl fun v _ ↦ corner_toFun E v x).trans ?_
  show ∑ v, (tensorInclLeft X Y).toAlgebraHom (E.e v) * x = x
  rw [← Finset.sum_mul, ← map_sum, E.sum_e, map_one, one_mul]


/-! ### Corner-surjectivity -/

variable (X Y) in
/-- `extLeft = - ⊗^L (X ⊗ Y)`. -/
abbrev ext : derivedCategory' Y ⥤ derivedCategory' (tensorProduct X Y) :=
  derivedTensorFunctor (regular (tensorInclRight X Y))

/-- Every `ε_v`-corner map `ext M ⟶ ext N` comes from a map `M ⟶ N`. -/
abbrev CSurj (v : E.ι) (M N : derivedCategory' Y) : Prop :=
  ∀ g : (ext X Y).obj M ⟶ (ext X Y).obj N, (E.eps v).app M ≫ g ≫ (E.eps v).app N = g →
    ∃ f : M ⟶ N, g = (ext X Y).map f ≫ (E.eps v).app N

variable {E}

lemma eps_app_idem (v : E.ι) (M : derivedCategory' Y) :
    (E.eps v).app M ≫ (E.eps v).app M = (E.eps v).app M := by
  rw [← NatTrans.comp_app, E.eps_idem]

@[reassoc]
lemma eps_nat (v : E.ι) {M N : derivedCategory' Y} (f : M ⟶ N) :
    (ext X Y).map f ≫ (E.eps v).app N = (E.eps v).app M ≫ (ext X Y).map f :=
  (E.eps v).naturality f

lemma CSurj.of_iso {v : E.ι} {M N M' N' : derivedCategory' Y} (h : E.CSurj v M N)
    (eM : M ≅ M') (eN : N ≅ N') : E.CSurj v M' N' := by
  intro g hg
  obtain ⟨f, hf⟩ := h ((ext X Y).map eM.hom ≫ g ≫ (ext X Y).map eN.inv) (by
    simp only [Category.assoc]
    rw [eps_nat, ← eps_nat_assoc, reassoc_of% hg])
  refine ⟨eM.inv ≫ f ≫ eN.hom, ?_⟩
  have : g = (ext X Y).map eM.inv ≫ ((ext X Y).map eM.hom ≫ g ≫ (ext X Y).map eN.inv) ≫
      (ext X Y).map eN.hom := by
    simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id, ← CategoryTheory.Functor.map_comp_assoc,
      Category.id_comp]
  rw [this, hf, Category.assoc, ← eps_nat]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]

lemma CSurj.biprod_left {v : E.ι} {M₁ M₂ N : derivedCategory' Y} (h₁ : E.CSurj v M₁ N)
    (h₂ : E.CSurj v M₂ N) : E.CSurj v (M₁ ⊞ M₂) N := by
  intro g hg
  have hc : ∀ {M : derivedCategory' Y} (i : M ⟶ M₁ ⊞ M₂),
      (E.eps v).app M ≫ ((ext X Y).map i ≫ g) ≫ (E.eps v).app N = (ext X Y).map i ≫ g := by
    intro M i
    simp only [Category.assoc]
    rw [← eps_nat_assoc, hg]
  obtain ⟨f₁, hf₁⟩ := h₁ _ (hc biprod.inl)
  obtain ⟨f₂, hf₂⟩ := h₂ _ (hc biprod.inr)
  refine ⟨biprod.desc f₁ f₂, ?_⟩
  have htot : g = (ext X Y).map biprod.fst ≫ ((ext X Y).map biprod.inl ≫ g) +
      (ext X Y).map biprod.snd ≫ ((ext X Y).map biprod.inr ≫ g) := by
    simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, ← Preadditive.add_comp,
      ← Functor.map_add, biprod.total, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [htot, hf₁, hf₂]
  simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, ← Preadditive.add_comp,
    ← Functor.map_add]
  congr 2
  ext <;> simp

lemma CSurj.biprod_right {v : E.ι} {M N₁ N₂ : derivedCategory' Y} (h₁ : E.CSurj v M N₁)
    (h₂ : E.CSurj v M N₂) : E.CSurj v M (N₁ ⊞ N₂) := by
  intro g hg
  have hc : ∀ {N : derivedCategory' Y} (p : N₁ ⊞ N₂ ⟶ N),
      (E.eps v).app M ≫ (g ≫ (ext X Y).map p) ≫ (E.eps v).app N = g ≫ (ext X Y).map p := by
    intro N p
    simp only [Category.assoc]
    rw [eps_nat, reassoc_of% hg]
  obtain ⟨f₁, hf₁⟩ := h₁ _ (hc biprod.fst)
  obtain ⟨f₂, hf₂⟩ := h₂ _ (hc biprod.snd)
  refine ⟨biprod.lift f₁ f₂, ?_⟩
  have htot : g = (g ≫ (ext X Y).map biprod.fst) ≫ (ext X Y).map biprod.inl +
      (g ≫ (ext X Y).map biprod.snd) ≫ (ext X Y).map biprod.inr := by
    simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, ← Preadditive.comp_add,
      ← Functor.map_add, biprod.total, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [htot, hf₁, hf₂]
  simp only [Category.assoc, ← eps_nat]
  simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, ← Preadditive.add_comp,
    ← Functor.map_add]
  congr 2
  ext <;> simp

lemma CSurj.shift {v : E.ι} {M N : derivedCategory' Y} (h : E.CSurj v M N) (n : ℤ) :
    E.CSurj v (M⟦n⟧) (N⟦n⟧) := by
  intro g hg
  obtain ⟨h₁, hh₁⟩ := (shiftFunctor (derivedCategory' (tensorProduct X Y)) n).map_surjective
    (((ext X Y).commShiftIso n).inv.app M ≫ g ≫ ((ext X Y).commShiftIso n).hom.app N)
  have hcorner : (E.eps v).app M ≫ h₁ ≫ (E.eps v).app N = h₁ := by
    apply (shiftFunctor (derivedCategory' (tensorProduct X Y)) n).map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hh₁,
      NatTrans.shift_app (E.eps v) n M, NatTrans.shift_app (E.eps v) n N]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
    rw [reassoc_of% hg]
  obtain ⟨f, hf⟩ := h h₁ hcorner
  refine ⟨f⟦n⟧', ?_⟩
  have : g = ((ext X Y).commShiftIso n).hom.app M ≫
      (CategoryTheory.shiftFunctor _ n).map h₁ ≫ ((ext X Y).commShiftIso n).inv.app N := by
    rw [hh₁]; simp only [Category.assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc]
    exact (Category.comp_id g).symm
  rw [this, hf, CategoryTheory.Functor.map_comp, NatTrans.shift_app (E.eps v) n N]
  simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [← Functor.commShiftIso_hom_naturality_assoc, Iso.hom_inv_id_app_assoc]
  exact congrArg _ (Category.comp_id _)

lemma CSurj.of_triangle {v : E.ι} (T : Triangle (derivedCategory' Y)) (hT : T ∈ distTriang _)
    {N : derivedCategory' Y} (h₁ : ∀ f : T.obj₁ ⟶ N, f = 0) (h₂ : E.CSurj v T.obj₂ N)
    (h₃ : E.CSurj v (T.obj₁⟦(1 : ℤ)⟧) N) : E.CSurj v T.obj₃ N := by
  intro g hg
  obtain ⟨f₂, hf₂⟩ := h₂ ((ext X Y).map T.mor₂ ≫ g) (by
    simp only [Category.assoc]; rw [← eps_nat_assoc, hg])
  obtain ⟨x, hx⟩ := Triangle.yoneda_exact₂ T hT f₂ (h₁ _)
  have hT' := (ext X Y).map_distinguished T hT
  have hg' : ((ext X Y).mapTriangle.obj T).mor₂ ≫
      (g - (ext X Y).map x ≫ (E.eps v).app N) = 0 := by
    change (ext X Y).map T.mor₂ ≫ _ = 0
    rw [Preadditive.comp_sub, hf₂, hx, CategoryTheory.Functor.map_comp, Category.assoc, sub_self]
  obtain ⟨H, hH⟩ := Triangle.yoneda_exact₃ _ hT' _ hg'
  let H' := ((ext X Y).commShiftIso (1 : ℤ)).hom.app T.obj₁ ≫ H
  have hH' : g - (ext X Y).map x ≫ (E.eps v).app N = (ext X Y).map T.mor₃ ≫ H' := by
    rw [hH]; simp only [Functor.mapTriangle_obj, Triangle.mk_mor₃, Category.assoc, H']
  have hD : (E.eps v).app T.obj₃ ≫ (g - (ext X Y).map x ≫ (E.eps v).app N) ≫ (E.eps v).app N =
      g - (ext X Y).map x ≫ (E.eps v).app N := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, hg]
    simp only [Category.assoc]
    rw [eps_app_idem, ← eps_nat_assoc, eps_app_idem]
  rw [hH'] at hD
  obtain ⟨y, hy⟩ := h₃ ((E.eps v).app _ ≫ H' ≫ (E.eps v).app N) (by
    simp only [Category.assoc, eps_app_idem]
    rw [← Category.assoc ((E.eps v).app _), eps_app_idem])
  refine ⟨x + T.mor₃ ≫ y, ?_⟩
  rw [CategoryTheory.Functor.map_add, Preadditive.add_comp, CategoryTheory.Functor.map_comp,
    Category.assoc, ← hy, eps_nat_assoc]
  rw [Category.assoc] at hD
  rw [hD, ← hH', add_sub_cancel]

end CornerData

/-! ### Corners on a projective layer -/

section Layer

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower DifferentialGradedModule.absModDecomposition
  ExtTensor.rmod ExtTensor.isScalarTower

open DifferentialGradedAlgebra

namespace CornerData

variable {X Y : DifferentialGradedAlgebra.{u, u} k} (E : CornerData X) (v : E.ι) (ε : DGIdem Y)
  {M : DifferentialGradedModule.{u, u, u} Y}

/-- The element `e ⊗ ε` of `X ⊗ Y`. -/
abbrev eTensor : (tensorProduct X Y).A :=
  (show (tensorProduct X Y).A from ((E.e v) ᵍ⊗ₜ[k] ε.val : X.grading ᵍ⊗[k] Y.grading))

/-- The corner map `e (-) e ⊗ (-) ε` of `X ⊠ M`. -/
def cornerMap (z : (ExtTensor.extTensor (regularModule X) M).M) :
    (ExtTensor.extTensor (regularModule X) M).M :=
  (extMap (lmul (E.e v) (E.e_mem v) (E.d_e v)) (𝟙 M)).toFun (MulOpposite.op (E.eTensor v ε) • z)

lemma corner_elem (hM : ∀ q : ℤ, 0 < q → ∀ x ∈ M.grading q, MulOpposite.op ε.val • x = x → x = 0)
    {z : (ExtTensor.extTensor (regularModule X) M).M}
    (hz : z ∈ (ExtTensor.extTensor (regularModule X) M).grading 0) :
    ∃ x₀ ∈ M.grading 0, MulOpposite.op ε.val • x₀ = x₀ ∧
      E.cornerMap v ε z = (E.e v ⊗ₜ[k] x₀ : X.A ⊗[k] M.M) := by
  change z ∈ absModGrading (regularModule X) M 0 at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p, q, l, m, hl, hm, hpq, rfl⟩ := hz
    have hεm : MulOpposite.op ε.val • m ∈ M.grading q := by
      have := M.smul_mem q 0 m ε.val hm ε.mem_zero
      rwa [add_zero] at this
    have hεε : MulOpposite.op ε.val • MulOpposite.op ε.val • m = MulOpposite.op ε.val • m := by
      rw [← mul_smul, ← MulOpposite.op_mul, ε.idem]
    have hval : E.cornerMap v ε (l ⊗ₜ[k] m) =
        (E.e v * (l * E.e v)) ⊗ₜ[k] (MulOpposite.op ε.val • m) := by
      unfold cornerMap
      rw [ExtTensor.smul_tmul_tmul (M := regularModule X) (N := M) (E.e_mem v) ε.val l hm,
        zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      rfl
    rcases lt_trichotomy q 0 with hq | hq | hq
    · have hp : 0 < p := by omega
      have hl0 : l = 0 := by
        have : l ∈ (⊥ : Submodule k X.A) := E.connective p hp ▸ hl
        exact (Submodule.mem_bot k).1 this
      refine ⟨0, zero_mem _, smul_zero _, ?_⟩
      rw [hval, hl0, zero_mul, mul_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
    · subst hq
      have hp : p = 0 := by omega
      subst hp
      obtain ⟨c, hc⟩ := E.diag0 v l hl
      refine ⟨c • MulOpposite.op ε.val • m, Submodule.smul_mem _ c hεm, ?_, ?_⟩
      · rw [smul_comm, hεε]
      · rw [hval, ← mul_assoc, hc, TensorProduct.smul_tmul]
    · refine ⟨0, zero_mem _, smul_zero _, ?_⟩
      rw [hval, hM q hq _ hεm hεε, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
  | zero =>
    refine ⟨0, zero_mem _, smul_zero _, ?_⟩
    unfold cornerMap
    rw [smul_zero, map_zero, TensorProduct.tmul_zero]
  | add z z' _ _ hz hz' =>
    obtain ⟨x, hx, hxe, hxz⟩ := hz
    obtain ⟨x', hx', hxe', hxz'⟩ := hz'
    refine ⟨x + x', add_mem hx hx', by rw [smul_add, hxe, hxe'], ?_⟩
    unfold cornerMap at *
    rw [smul_add, map_add, hxz, hxz', TensorProduct.tmul_add]
  | smul r z _ hz =>
    obtain ⟨x, hx, hxe, hxz⟩ := hz
    refine ⟨r • x, Submodule.smul_mem _ r hx, by rw [smul_comm, hxe], ?_⟩
    unfold cornerMap at *
    rw [smul_comm _ r z, map_smul, hxz, TensorProduct.tmul_smul]


lemma extMap_comp {V V' V'' : DifferentialGradedModule.{u, u, u} X}
    {N N' N'' : DifferentialGradedModule.{u, u, u} Y} (g : V ⟶ V') (g' : V' ⟶ V'') (f : N ⟶ N')
    (f' : N' ⟶ N'') : extMap g f ≫ extMap g' f' = extMap (g ≫ g') (f ≫ f') :=
  Hom.ext (TensorProduct.ext' fun _ _ ↦ rfl)

/-- The transport of maps `ext(ε B) ⟶ ext M` to maps `ψ(ε) (X ⊗ Y) ⟶ X ⊠ M`. -/
def transp (g : (ext X Y).obj ((toDerivedCategory' Y).obj (idemObj ε)) ⟶
    (ext X Y).obj ((toDerivedCategory' Y).obj M)) :
    (toDerivedCategory' (tensorProduct X Y)).obj (idemObj (ε.map (tensorInclRight X Y))) ⟶
      (toDerivedCategory' (tensorProduct X Y)).obj (ExtTensor.extTensor (regularModule X) M) :=
  (toDerivedCategory' _).map (idemExtIso ε).inv ≫ (extIso (idemObj ε)).inv ≫ g ≫ (extIso M).hom

lemma transp_injective {g g'} (h : transp ε (M := M) (X := X) g = transp ε g') : g = g' := by
  unfold transp at h
  simpa only [cancel_epi, cancel_mono] using h

lemma extIso_inv_corner (N : DifferentialGradedModule.{u, u, u} Y) :
    (extIso (X := X) N).inv ≫ (E.eps v).app ((toDerivedCategory' Y).obj N) =
      (toDerivedCategory' _).map (extMap (lmul (E.e v) (E.e_mem v) (E.d_e v)) (𝟙 N)) ≫
        (extIso N).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← extIso_corner, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The corner map on `ψ(ε) (X ⊗ Y)`. -/
abbrev srcCorner : idemObj (ε.map (tensorInclRight X Y)) ⟶ idemObj (ε.map (tensorInclRight X Y)) :=
  (idemExtIso ε).inv ≫ extMap (lmul (E.e v) (E.e_mem v) (E.d_e v)) (𝟙 _) ≫ (idemExtIso ε).hom

lemma transp_corner (g : (ext X Y).obj ((toDerivedCategory' Y).obj (idemObj ε)) ⟶
    (ext X Y).obj ((toDerivedCategory' Y).obj M)) :
    transp ε ((E.eps v).app _ ≫ g ≫ (E.eps v).app _) =
      (toDerivedCategory' _).map (E.srcCorner v ε) ≫ transp ε g ≫
        (toDerivedCategory' _).map (extMap (lmul (E.e v) (E.e_mem v) (E.d_e v)) (𝟙 M)) := by
  unfold transp srcCorner
  simp only [Category.assoc, extIso_corner, CategoryTheory.Functor.map_comp]
  rw [← Category.assoc (extIso (idemObj ε)).inv, extIso_inv_corner E v (idemObj ε),
    Category.assoc]
  simp only [← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id, Category.comp_id]

lemma transp_map (f : idemObj ε ⟶ M) :
    transp ε ((ext X Y).map ((toDerivedCategory' Y).map f) ≫ (E.eps v).app _) =
      (toDerivedCategory' _).map
        ((idemExtIso ε).inv ≫ extMap (lmul (E.e v) (E.e_mem v) (E.d_e v)) f) := by
  unfold transp
  simp only [Category.assoc, extIso_corner]
  rw [← Category.assoc ((ext X Y).map _), extIso_natural (X := X) f, Category.assoc,
    Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp, extMap_comp, Category.id_comp,
    Category.comp_id, CategoryTheory.Functor.map_comp]

lemma srcCorner_value (z : (ExtTensor.extTensor (regularModule X) M).M) (hz hdz) :
    (E.srcCorner v ε ≫ idemHom (ε.map (tensorInclRight X Y)) z hz hdz ≫
      extMap (lmul (E.e v) (E.e_mem v) (E.d_e v)) (𝟙 M)).toFun (idemGen _) = E.cornerMap v ε z := by
  have hgen : (idemExtIso (X := X) ε).inv.toFun (idemGen _) = extGen ε := extGen_fix ε
  change (extMap (lmul (E.e v) (E.e_mem v) (E.d_e v)) (𝟙 M)).toFun
      ((idemHom _ z hz hdz).toFun ((idemExtIso ε).hom.toFun
        ((extMap (lmul (E.e v) (E.e_mem v) (E.d_e v)) (𝟙 _)).toFun
          ((idemExtIso ε).inv.toFun (idemGen _))))) = _
  rw [hgen, extMap_tmul, idemHom_apply]
  unfold cornerMap
  congr 3
  refine (idemExt₀_tmul ε _ _).trans ?_
  have h1 : (lmul (E.e v) (E.e_mem v) (E.d_e v)).toFun 1 = E.e v := mul_one _
  rw [h1]
  rfl

lemma inv_extMap_value (x₀ : M.M) (hx₀ hdx₀) (hx₀e : MulOpposite.op ε.val • x₀ = x₀) :
    ((idemExtIso ε).inv ≫ extMap (lmul (E.e v) (E.e_mem v) (E.d_e v))
      (idemHom ε x₀ hx₀ hdx₀)).toFun (idemGen (ε.map (tensorInclRight X Y))) =
      (E.e v ⊗ₜ[k] x₀ : X.A ⊗[k] M.M) := by
  have hgen : (idemExtIso (X := X) ε).inv.toFun (idemGen _) = extGen ε := extGen_fix ε
  change (extMap (lmul (E.e v) (E.e_mem v) (E.d_e v)) (idemHom ε x₀ hx₀ hdx₀)).toFun
      ((idemExtIso ε).inv.toFun (idemGen _)) = _
  rw [hgen, extMap_tmul, idemHom_gen _ _ _ hx₀e]
  change (E.e v * 1) ⊗ₜ[k] x₀ = _
  rw [mul_one]

/-- **Corner maps out of a projective layer come from maps.** -/
theorem csurj_idem
    (hM : ∀ q : ℤ, 0 < q → ∀ x ∈ M.grading q, MulOpposite.op ε.val • x = x → x = 0) :
    E.CSurj v ((toDerivedCategory' Y).obj (idemObj ε)) ((toDerivedCategory' Y).obj M) := by
  intro g hg
  obtain ⟨z, hz, hdz, hzfix, hz'⟩ := exists_idemHom (ε.map (tensorInclRight X Y)) (transp ε g)
  obtain ⟨x₀, hx₀, hx₀e, hx₀z⟩ := E.corner_elem v ε hM hz
  have hdx₀ : M.d x₀ = 0 := by
    refine hM 1 one_pos _ ?_ ?_
    · have := M.d_mem 0 x₀ hx₀
      rwa [zero_add] at this
    · have := d_smul_of_mem M hx₀ ε.val
      rw [ε.d_eq_zero, hx₀e, MulOpposite.op_zero, zero_smul, smul_zero, add_zero] at this
      exact this.symm
  refine ⟨(toDerivedCategory' Y).map (idemHom ε x₀ hx₀ hdx₀), transp_injective ε ?_⟩
  rw [transp_map, ← hg, transp_corner, hz', ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp]
  congr 1
  rw [eq_idemHom ((idemExtIso ε).inv ≫ _), eq_idemHom (E.srcCorner v ε ≫ _)]
  congr 1
  rw [srcCorner_value, inv_extMap_value _ _ _ _ _ _ hx₀e, hx₀z]

end CornerData

end Layer

/-! ### The vertex corners of `Lᵒᵖ` -/

section Opp

variable {L : DifferentialGradedAlgebra.{u, u} k}

lemma opp_mul_zero {a b : (oppAlgebra L).A} (ha : a ∈ (oppAlgebra L).grading 0)
    (hb : b ∈ (oppAlgebra L).grading 0) :
    (DifferentialGradedAlgebra.opposite k L).equiv (a * b) =
      (DifferentialGradedAlgebra.opposite k L).equiv b *
        (DifferentialGradedAlgebra.opposite k L).equiv a := by
  rw [(DifferentialGradedAlgebra.opposite k L).map_mul_of_mem 0 0 a b ha hb, zero_mul,
    Int.negOnePow_zero, one_smul]

/-- The vertex idempotents of `Lᵒᵖ`. -/
def VertexData.oppCorner (T : VertexData L) : CornerData (oppAlgebra L) where
  ι := T.V
  e v := (DifferentialGradedAlgebra.opposite k L).equiv.symm (T.e v)
  e_mem v := ((DifferentialGradedAlgebra.opposite k L).mem_grading_iff 0 _).2 (by
    rw [LinearEquiv.apply_symm_apply]; exact T.e_mem v)
  d_e v := (DifferentialGradedAlgebra.opposite k L).equiv.injective (by
    rw [(DifferentialGradedAlgebra.opposite k L).map_d, LinearEquiv.apply_symm_apply, T.d_e,
      map_zero])
  e_mul_self v := (DifferentialGradedAlgebra.opposite k L).equiv.injective (by
    rw [opp_mul_zero, LinearEquiv.apply_symm_apply, T.e_mul_self]
    all_goals exact ((DifferentialGradedAlgebra.opposite k L).mem_grading_iff 0 _).2 (by
      rw [LinearEquiv.apply_symm_apply]; exact T.e_mem v))
  e_mul_ne v w h := (DifferentialGradedAlgebra.opposite k L).equiv.injective (by
    rw [opp_mul_zero, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      T.e_mul_ne w v (Ne.symm h), map_zero]
    · exact ((DifferentialGradedAlgebra.opposite k L).mem_grading_iff 0 _).2 (by
        rw [LinearEquiv.apply_symm_apply]; exact T.e_mem v)
    · exact ((DifferentialGradedAlgebra.opposite k L).mem_grading_iff 0 _).2 (by
        rw [LinearEquiv.apply_symm_apply]; exact T.e_mem w))
  sum_e := (DifferentialGradedAlgebra.opposite k L).equiv.injective (by
    rw [map_sum, (DifferentialGradedAlgebra.opposite k L).map_one]
    simp only [LinearEquiv.apply_symm_apply]
    exact T.sum_e)
  diag0 v x hx := by
    have hx' := ((DifferentialGradedAlgebra.opposite k L).mem_grading_iff 0 x).1 hx
    have he : (DifferentialGradedAlgebra.opposite k L).equiv.symm (T.e v) ∈
        (oppAlgebra L).grading 0 := ((DifferentialGradedAlgebra.opposite k L).mem_grading_iff 0 _).2
      (by rw [LinearEquiv.apply_symm_apply]; exact T.e_mem v)
    obtain ⟨c, hc⟩ := T.diag0 v _ hx'
    refine ⟨c, (DifferentialGradedAlgebra.opposite k L).equiv.injective ?_⟩
    have hex : (DifferentialGradedAlgebra.opposite k L).equiv.symm (T.e v) * x ∈
        (oppAlgebra L).grading 0 := by
      have := SetLike.mul_mem_graded he hx
      rwa [zero_add] at this
    rw [opp_mul_zero hex he, opp_mul_zero he hx, LinearEquiv.apply_symm_apply, ← mul_assoc, hc,
      map_smul, LinearEquiv.apply_symm_apply]
  connective n hn := by
    rw [eq_bot_iff]
    intro x hx
    have h := ((DifferentialGradedAlgebra.opposite k L).mem_grading_iff n x).1 hx
    rw [T.connective n hn, Submodule.mem_bot] at h
    rw [Submodule.mem_bot]
    exact (DifferentialGradedAlgebra.opposite k L).equiv.map_eq_zero_iff.1 h

end Opp

/-! ### Corners of `Q = Lᵒᵖ ⊠ P` -/

section Window

variable {L : DifferentialGradedAlgebra.{u, u} k} (T : VertexData L) (v : T.V)

lemma hom_layer_kern_eq_zero (h : Fin 3) (a : Fin 2) (t : ℤ)
    (ht : t ≠ ((a.castSucc : Fin 3) : ℤ) - h)
    (f : (toDerivedCategory' (dga L)).obj (layer L h) ⟶ (kernObj L a)⟦t⟧) : f = 0 := by
  have := subsingleton_idem (X := (kern L a).shift t) (layerIdem L h)
    (fun x hx he ↦ kern_elem_eq_zero a h (q := t) ht x (by simpa using hx) he)
  have := (Iso.homCongr (Iso.refl ((toDerivedCategory' (dga L)).obj (layer L h)))
    (DirectedStructure.toDerivedShiftIso (kern L a) t)).symm.subsingleton
  exact Subsingleton.elim _ _

lemma csurj_layer_kern (h : Fin 3) (a : Fin 2) (t : ℤ) (ht : ((a.castSucc : Fin 3) : ℤ) - h ≤ t) :
    T.oppCorner.CSurj v ((toDerivedCategory' (dga L)).obj (layer L h)) ((kernObj L a)⟦t⟧) :=
  (T.oppCorner.csurj_idem v (layerIdem L h) (M := (kern L a).shift t)
    (fun q hq x hx he ↦ kern_elem_eq_zero a h (q := q + t) (by omega) x (by simpa using hx) he)).of_iso
      (Iso.refl _) (DirectedStructure.toDerivedShiftIso (kern L a) t)


lemma csurj_kern (b a : Fin 2) (t : ℤ)
    (ht : ((a.castSucc : Fin 3) : ℤ) - (b.castSucc : Fin 3) ≤ t) :
    T.oppCorner.CSurj v (kernObj L b) ((kernObj L a)⟦t⟧) := by
  obtain ⟨δ, hT⟩ := exists_distTriang_link L b
  have hb := coe_succ_eq b
  refine CornerData.CSurj.of_triangle _ hT
    (fun f ↦ hom_layer_kern_eq_zero b.succ a t (by omega) f)
    (csurj_layer_kern T v b.castSucc a t ht) ?_
  exact ((csurj_layer_kern T v b.succ a (t - 1) (by omega)).shift 1).of_iso (Iso.refl _)
    ((shiftFunctorAdd' _ (t - 1) 1 t (by omega)).app _).symm

/-- **Corner maps `Q ⟶ Q` come from endomorphisms of `P`.** -/
lemma csurj_kernP : T.oppCorner.CSurj v (kernP L) (kernP L) := by
  have h00 : T.oppCorner.CSurj v (kernObj L 0) (kernObj L 0) :=
    (csurj_kern T v 0 0 0 (by simp)).of_iso (Iso.refl _) ((shiftFunctorZero _ ℤ).app _)
  have h01 : T.oppCorner.CSurj v (kernObj L 0) ((kernObj L 1)⟦(1 : ℤ)⟧) :=
    csurj_kern T v 0 1 1 (by simp)
  have h10 : T.oppCorner.CSurj v ((kernObj L 1)⟦(1 : ℤ)⟧) (kernObj L 0) :=
    ((csurj_kern T v 1 0 (-1) (by simp)).shift 1).of_iso (Iso.refl _)
      ((shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by omega)).app _)
  have h11 : T.oppCorner.CSurj v ((kernObj L 1)⟦(1 : ℤ)⟧) ((kernObj L 1)⟦(1 : ℤ)⟧) :=
    (csurj_kern T v 1 1 0 (by simp)).shift 1 |>.of_iso (Iso.refl _)
      ((CategoryTheory.shiftFunctor _ (1 : ℤ)).mapIso ((shiftFunctorZero _ ℤ).app _))
  exact (h00.biprod_right h01).biprod_left (h10.biprod_right h11)

end Window

/-! ### Classification of the indecomposable summands of `Q` -/

section Classify

variable {L : DifferentialGradedAlgebra.{u, u} k}

lemma homFin_layer_kern [∀ n, FiniteDimensional k (L.grading n)] (h : Fin 3) (a : Fin 2) :
    HomFin k ((toDerivedCategory' (dga L)).obj (layer L h)) (kernObj L a) :=
  homFin_idem (layerIdem L h) fun j ↦ ⟨LinearMap.range (kernFix a h), inferInstance, fun x hx he ↦ by
    by_cases hj : j = ((a.castSucc : Fin 3) : ℤ) - h
    · subst hj; exact mem_range_kernFix a h x hx he
    · rw [kern_elem_eq_zero a h hj x hx he]; exact zero_mem _⟩

lemma homFin_kern_kern [∀ n, FiniteDimensional k (L.grading n)] (b a : Fin 2) :
    HomFin k (kernObj L b) (kernObj L a) := by
  obtain ⟨δ, hT⟩ := exists_distTriang_link L b
  exact HomFin.of_triangle hT (homFin_layer_kern b.castSucc a)
    ((homFin_layer_kern b.succ a).shift_left 1)

lemma finiteDimensional_kernP [∀ n, FiniteDimensional k (L.grading n)] :
    FiniteDimensional k (kernP L ⟶ kernP L) := by
  have h := fun b a ↦ homFin_kern_kern (L := L) b a
  have H : HomFin k (kernP L) (kernP L) :=
    ((h 0 0).biprod_right ((h 0 1).shift_right 1)).biprod_left
      (((h 1 0).biprod_right ((h 1 1).shift_right 1)).shift_left 1)
  haveI := H 0
  exact (Linear.homCongr k (Iso.refl _) ((shiftFunctorZero _ ℤ).app (kernP L))).finiteDimensional

variable (T : VertexData L)

lemma compPow_corner {C D : Type*} [Category C] [Category D] (F : C ⥤ D) (ε : F ⟶ F) (hε : ε ≫ ε = ε)
    {P : C} (f : P ⟶ P) (n : ℕ) :
    compPow (F.map f ≫ ε.app P) (n + 1) = F.map (compPow f (n + 1)) ≫ ε.app P := by
  induction n with
  | zero => simp [compPow]
  | succ n ih =>
    rw [compPow_succ, ih, compPow_succ f (n + 1), F.map_comp, Category.assoc, ← Category.assoc (ε.app P),
      ← ε.naturality, Category.assoc, ← NatTrans.comp_app, hε, Category.assoc]


lemma comp_compPow_of_comm {C : Type*} [Category C] {P : C} {a b : P ⟶ P} (h : a ≫ b = b ≫ a)
    (m : ℕ) : a ≫ compPow b m = compPow b m ≫ a := by
  induction m with
  | zero => simp [compPow]
  | succ m ih => rw [compPow_succ, ← Category.assoc, ih, Category.assoc, h, Category.assoc]

lemma compPow_comp_of_comm {C : Type*} [Category C] {P : C} {a b : P ⟶ P} (h : a ≫ b = b ≫ a)
    (m : ℕ) : compPow (a ≫ b) m = compPow a m ≫ compPow b m := by
  induction m with
  | zero => simp [compPow]
  | succ m ih =>
    rw [compPow_succ, ih, compPow_succ, compPow_succ, Category.assoc, Category.assoc,
      ← Category.assoc (compPow b m) a b, ← comp_compPow_of_comm h m, Category.assoc]

lemma compPow_idem {C : Type*} [Category C] {P : C} {a : P ⟶ P} (h : a ≫ a = a) (m : ℕ) :
    compPow a (m + 1) = a := by
  induction m with
  | zero => simp [compPow]
  | succ m ih => rw [compPow_succ, ih, h]

variable (L) in
/-- `Lᵒᵖ ⊠ - : D(B) ⥤ D(Lᵒᵖ ⊗ B)`. -/
abbrev extW := CornerData.ext (oppAlgebra L) (dga L)

/-- The corner idempotent `ε_v` at `M`. -/
abbrev epsW (v : T.V) (M : derivedCategory' (dga L)) : (extW L).obj M ⟶ (extW L).obj M :=
  (T.oppCorner.eps v).app M

@[reassoc]
lemma epsW_idem (v : T.V) (M : derivedCategory' (dga L)) : epsW T v M ≫ epsW T v M = epsW T v M :=
  CornerData.eps_app_idem (E := T.oppCorner) v M

lemma epsW_nat (v : T.V) {M N : derivedCategory' (dga L)} (g : M ⟶ N) :
    (extW L).map g ≫ epsW T v N = epsW T v M ≫ (extW L).map g :=
  CornerData.eps_nat (E := T.oppCorner) v g

/-- **An idempotent corner endomorphism of `Lᵒᵖ ⊠ P` comes from an idempotent of `P`.** -/
lemma exists_idem_of_corner [∀ n, FiniteDimensional k (L.grading n)] (v : T.V)
    (e : (extW L).obj (kernP L) ⟶ (extW L).obj (kernP L))
    (he : e ≫ e = e) (hc : epsW T v _ ≫ e ≫ epsW T v _ = e) :
    ∃ w : kernP L ⟶ kernP L, w ≫ w = w ∧ e = (extW L).map w ≫ epsW T v _ := by
  haveI := finiteDimensional_kernP (L := L)
  obtain ⟨f, hf⟩ := csurj_kernP T v e hc
  obtain ⟨n, w, ψ, hn, hww, hfw, hwfn, -, hψf, hfψ⟩ := exists_fitting_idempotent (k := k) f
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hεε := epsW_idem T v (kernP L)
  have he' : e = (extW L).map (compPow f (m + 1)) ≫ epsW T v _ := by
    rw [← compPow_corner (extW L) (T.oppCorner.eps v) (T.oppCorner.eps_idem v), ← hf,
      compPow_idem he]
  have hw : w = compPow ψ (m + 1) ≫ compPow f (m + 1) := by
    rw [← compPow_comp_of_comm (hψf.trans hfψ.symm), hψf, compPow_idem hww]
  have hwf : compPow f (m + 1) ≫ w = compPow f (m + 1) := by
    rw [← comp_compPow_of_comm hfw.symm, hwfn]
  refine ⟨w, hww, ?_⟩
  have h1 : e ≫ ((extW L).map w ≫ epsW T v _) = e := by
    rw [he', Category.assoc, ← Category.assoc (epsW T v _), ← epsW_nat, Category.assoc, hεε,
      ← Category.assoc, ← Functor.map_comp, hwf]
  have h2 : ((extW L).map w ≫ epsW T v _) ≫ e = (extW L).map w ≫ epsW T v _ := by
    have : (extW L).map w ≫ epsW T v _ = (extW L).map (compPow ψ (m + 1)) ≫ e := by
      rw [he', hw, Functor.map_comp, Category.assoc]
    rw [this, Category.assoc, he]
  have h3 : e ≫ ((extW L).map w ≫ epsW T v _) = ((extW L).map w ≫ epsW T v _) ≫ e := by
    rw [he', Category.assoc, ← Category.assoc (epsW T v _), ← epsW_nat, Category.assoc, hεε,
      ← Category.assoc, ← Functor.map_comp, Category.assoc, ← Category.assoc (epsW T v _),
      ← epsW_nat, Category.assoc, hεε, ← Category.assoc ((extW L).map w), ← Functor.map_comp,
      ← comp_compPow_of_comm hfw.symm]
  rw [← h2, ← h3, h1]


lemma finiteDimensional_of_retract {C : DifferentialGradedAlgebra.{u, u} k}
    {A B : derivedCategory' C} [FiniteDimensional k (B ⟶ B)] (r : Retract A B) :
    FiniteDimensional k (A ⟶ A) := by
  let Φ : (A ⟶ A) →ₗ[k] (B ⟶ B) :=
    { toFun := fun x ↦ r.r ≫ x ≫ r.i
      map_add' := fun x y ↦ by simp [Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun c x ↦ by simp [Linear.smul_comp, Linear.comp_smul] }
  refine FiniteDimensional.of_injective Φ fun x y hxy ↦ ?_
  have := congrArg (fun z ↦ r.i ≫ z ≫ r.r) hxy
  simpa [Φ, reassoc_of% r.retract, r.retract] using this

/-- **The indecomposable summands of `Lᵒᵖ ⊠ P`.** Each is the image of a corner idempotent
`ε_v` on `Lᵒᵖ ⊠ R` for a summand `R` of `P`. -/
theorem exists_corner_of_indecSummand [∀ n, FiniteDimensional k (L.grading n)]
    {P' : derivedCategory' (DifferentialGradedAlgebra.tensorProduct (oppAlgebra L) (dga L))}
    (hP : IndecSummand ((extW L).obj (kernP L)) P') :
    ∃ (v : T.V) (R : derivedCategory' (dga L)) (iR : R ⟶ kernP L) (pR : kernP L ⟶ R)
      (α : P' ⟶ (extW L).obj R) (β : (extW L).obj R ⟶ P'),
      iR ≫ pR = 𝟙 R ∧ α ≫ β = 𝟙 P' ∧ β ≫ α = epsW T v R := by
  obtain ⟨hP0, ⟨r⟩, hind⟩ := indecSummand_iff_retract.1 hP
  haveI : FiniteDimensional k ((extW L).obj (kernP L) ⟶ (extW L).obj (kernP L)) := by
    haveI := homFin_extKernP (L := L) 0
    exact (Linear.homCongr k (Iso.refl _) ((shiftFunctorZero _ ℤ).app _)).finiteDimensional
  haveI := finiteDimensional_of_retract r
  have hsum : ∑ v, r.i ≫ epsW T v _ ≫ r.r = 𝟙 P' := by
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp]
    have : ∑ v, epsW T v (kernP L) = 𝟙 _ := by
      rw [← NatTrans.app_sum]
      exact congrArg (fun τ ↦ τ.app (kernP L)) (T.oppCorner.sum_eps (Y := dga L))
    rw [this, Category.id_comp, r.retract]
  obtain ⟨v, -, hv⟩ := exists_isIso_of_sum_eq_id_of_indec hP0 hind Finset.univ _ hsum
  have hεε := epsW_idem T v (kernP L)
  obtain ⟨φ', hφ1, -⟩ := hv.out
  let i' := r.i ≫ epsW T v _
  let r' := epsW T v _ ≫ r.r ≫ φ'
  have hir : i' ≫ r' = 𝟙 P' := by
    simp only [i', r', Category.assoc, epsW_idem_assoc]
    simpa only [Category.assoc] using hφ1
  obtain ⟨w, hww, hw⟩ := exists_idem_of_corner T v (r' ≫ i')
    (by rw [Category.assoc, reassoc_of% hir])
    (by simp only [i', r', Category.assoc, epsW_idem_assoc, epsW_idem])
  obtain ⟨R, iR, pR, hip, hpi⟩ := IsIdempotentComplete.idempotents_split (kernP L) w hww
  have hεR := epsW_idem T v R
  refine ⟨v, R, iR, pR, i' ≫ (extW L).map pR ≫ epsW T v R,
    epsW T v R ≫ (extW L).map iR ≫ r', hip, ?_, ?_⟩
  · have : (extW L).map pR ≫ epsW T v R ≫ epsW T v R ≫ (extW L).map iR =
        (extW L).map w ≫ epsW T v _ := by
      rw [reassoc_of% hεR, ← epsW_nat, ← Category.assoc, ← Functor.map_comp, hpi]
    simp only [Category.assoc]
    rw [reassoc_of% this, ← reassoc_of% hw, reassoc_of% hir, hir]
  · have : (extW L).map iR ≫ (r' ≫ i') ≫ (extW L).map pR = epsW T v R := by
      rw [hw]
      simp only [Category.assoc]
      rw [← epsW_nat, ← hpi]
      simp only [← Functor.map_comp_assoc, Category.assoc]
      rw [reassoc_of% hip, hip, CategoryTheory.Functor.map_id, Category.id_comp]
    have this' : (extW L).map iR ≫ r' ≫ i' ≫ (extW L).map pR = epsW T v R := by
      simpa only [Category.assoc] using this
    simp only [Category.assoc]
    rw [reassoc_of% this', hεR, hεR]

end Classify

end GorensteinSymmetry.Part4
