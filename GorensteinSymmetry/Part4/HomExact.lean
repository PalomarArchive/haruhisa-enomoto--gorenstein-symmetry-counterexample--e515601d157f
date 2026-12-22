module

public import GorensteinSymmetry.Part4.HomBimodule
public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomPrecomposition
public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomExact
public import StacksFrontier.Algebra.DifferentialGraded.Endomorphism.BimoduleAdmissible
public import StacksFrontier.Algebra.DifferentialGraded.Endomorphism.BimoduleTensorEquivalence
public import StacksFrontier.Algebra.DifferentialGraded.Module.OrthogonalAcyclic
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorAdmissible
public import StacksFrontier.Algebra.DifferentialGraded.Module.CanonicalDeltaFunctorStacksSign

/-! # The Hom bimodule is exact in its first variable

Precomposition with a homomorphism of graded `(A, B)`-bimodules `T₁ → T₂` (not necessarily
compatible with the differentials) is a homomorphism of graded `(C, A)`-bimodules
`Hom_B(T₂, M) → Hom_B(T₁, M)`, and with a homomorphism of dg bimodules it is a homomorphism of
dg bimodules. Precomposition is contravariantly functorial and additive, so it carries an
admissible short exact sequence `K → L → M` of bimodules to an admissible short exact sequence
`Hom(M, N) → Hom(L, N) → Hom(K, N)`, read as right dg modules over `Cᵒᵖ ⊗ A`. Its triangle is
distinguished, with the two precompositions as its first two maps. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Pretriangulated CochainComplex.HomComplex
  DifferentialGradedModule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace DifferentialGraded.Bimodule

universe u

variable {R : Type u} [CommRing R] {A B C : DifferentialGradedAlgebra.{u, u} R}

/-! ### Precomposition with a graded bimodule map on presentations -/

section Graded

variable {M N : Bimodule A B} (g : GradedHom A B M N) {P : DifferentialGradedModule B}
  (HN : HomModuleData A B N.rightModule P N.leftAction)
  (HM : HomModuleData A B M.rightModule P M.leftAction)

/-- The graded piece of precomposition with a graded bimodule map. -/
def gPrecompGraded (n : ℤ) : HN.module.grading n →ₗ[R] HM.module.grading n :=
  (HM.homogeneousEquiv n).symm.toLinearMap ∘ₗ
    homogeneousMapPrecompₗ (P := P) g.rightHom.toHomogeneousMap n ∘ₗ
      (HN.homogeneousEquiv n).toLinearMap

theorem gPrecompGraded_apply (n : ℤ) (x : HN.module.grading n) (z : M.rightModule.M) :
    (HM.homogeneousEquiv n (gPrecompGraded g HN HM n x)).val z =
      (HN.homogeneousEquiv n x).val (g.rightHom.toFun z) := by
  simp only [gPrecompGraded, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply, homogeneousMapPrecompₗ_val, GradedHom.toHomogeneousMap_val,
    LinearMap.comp_apply]

/-- Precomposition with a graded bimodule map, as a linear map of presentations. -/
def gPrecompLinearMap : HN.module.M →ₗ[R] HM.module.M :=
  (DirectSum.toModule R ℤ HM.module.M
      (fun n => (HM.module.grading n).subtype ∘ₗ gPrecompGraded g HN HM n)).comp
    (DirectSum.decomposeLinearEquiv HN.module.grading).toLinearMap

theorem gPrecompLinearMap_apply_grading (n : ℤ) (x : HN.module.grading n) :
    gPrecompLinearMap g HN HM (x : HN.module.M) = (gPrecompGraded g HN HM n x : HM.module.M) := by
  have hdec : DirectSum.decomposeLinearEquiv HN.module.grading (x : HN.module.M) =
      DirectSum.lof R ℤ (fun i => HN.module.grading i) n x := by simp
  simp only [gPrecompLinearMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hdec,
    DirectSum.toModule_lof, Submodule.coe_subtype]

theorem gPrecompLinearMap_mem (n : ℤ) (x : HN.module.M) (hx : x ∈ HN.module.grading n) :
    gPrecompLinearMap g HN HM x ∈ HM.module.grading n := by
  rw [show x = ((⟨x, hx⟩ : HN.module.grading n) : HN.module.M) from rfl,
    gPrecompLinearMap_apply_grading]
  exact (gPrecompGraded g HN HM n ⟨x, hx⟩).property

/-- The value of the homogeneous map attached to the precomposite of a homogeneous element. -/
theorem gPrecompLinearMap_val (n : ℤ) (x : HN.module.grading n) (z : M.rightModule.M) :
    (HM.homogeneousEquiv n ⟨gPrecompLinearMap g HN HM x,
      gPrecompLinearMap_mem g HN HM n x x.property⟩).val z =
      (HN.homogeneousEquiv n x).val (g.rightHom.toFun z) := by
  rw [← gPrecompGraded_apply g HN HM n x z,
    show (⟨gPrecompLinearMap g HN HM x, gPrecompLinearMap_mem g HN HM n x x.property⟩ :
      HM.module.grading n) = gPrecompGraded g HN HM n x from
      Subtype.ext (gPrecompLinearMap_apply_grading g HN HM n x)]

/-- An element of a presentation is determined by the homogeneous maps of its components. -/
theorem eq_of_homogeneousEquiv {H : HomModuleData A B M.rightModule P M.leftAction}
    {n : ℤ} (y y' : H.module.grading n)
    (h : ∀ z, (H.homogeneousEquiv n y).val z = (H.homogeneousEquiv n y').val z) :
    (y : H.module.M) = y' :=
  congrArg Subtype.val ((H.homogeneousEquiv n).injective (Subtype.ext (LinearMap.ext h)))

theorem gPrecompLinearMap_op_smul (x : HN.module.M) (a : A.A) :
    gPrecompLinearMap g HN HM (MulOpposite.op a • x) =
      MulOpposite.op a • gPrecompLinearMap g HN HM x := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | @homogeneous m a =>
    induction x using DirectSum.Decomposition.inductionOn HN.module.grading with
    | zero => simp
    | @homogeneous n x =>
      have hmemN : MulOpposite.op (a : A.A) • (x : HN.module.M) ∈ HN.module.grading (n + m) :=
        HN.module.smul_mem n m (x : HN.module.M) (a : A.A) x.property a.property
      let y : HM.module.grading n := ⟨_, gPrecompLinearMap_mem g HN HM n x x.property⟩
      have hmemM : MulOpposite.op (a : A.A) • (y : HM.module.M) ∈ HM.module.grading (n + m) :=
        HM.module.smul_mem n m _ (a : A.A) y.property a.property
      rw [show MulOpposite.op (a : A.A) • gPrecompLinearMap g HN HM (x : HN.module.M) =
        ((⟨_, hmemM⟩ : HM.module.grading (n + m)) : HM.module.M) from rfl]
      rw [show MulOpposite.op (a : A.A) • (x : HN.module.M) =
        ((⟨_, hmemN⟩ : HN.module.grading (n + m)) : HN.module.M) from rfl]
      refine eq_of_homogeneousEquiv (H := HM)
        ⟨_, gPrecompLinearMap_mem g HN HM (n + m) _ hmemN⟩ ⟨_, hmemM⟩ fun z => ?_
      induction z using DirectSum.Decomposition.inductionOn M.rightModule.grading with
      | zero => simp only [map_zero]
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | @homogeneous p z =>
        rw [gPrecompLinearMap_val g HN HM (n + m) ⟨_, hmemN⟩, HM.map_smul n m p y a z,
          HN.map_smul n m p x a
          ⟨g.rightHom.toFun z, g.rightHom.map_grading p z z.property⟩]
        change _ = (HM.homogeneousEquiv n y).val _
        rw [gPrecompLinearMap_val]
        congr 1
        exact (g.map_left m p a z).symm
    | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | add a b ha hb =>
    rw [MulOpposite.op_add, add_smul, map_add, ha, hb, add_smul]

/-- Precomposition with a graded bimodule map, as a graded homomorphism of presentations. -/
def gPrecomp : DifferentialGradedModule.GradedHom HN.module HM.module where
  toFun := gPrecompLinearMap g HN HM
  map_smul x a := gPrecompLinearMap_op_smul g HN HM x a
  map_grading n x hx := gPrecompLinearMap_mem g HN HM n x hx

theorem gPrecompLinearMap_val' (n : ℤ) (x : HN.module.M) (hx : x ∈ HN.module.grading n)
    (hy : gPrecompLinearMap g HN HM x ∈ HM.module.grading n) (z : M.rightModule.M) :
    (HM.homogeneousEquiv n ⟨gPrecompLinearMap g HN HM x, hy⟩).val z =
      (HN.homogeneousEquiv n ⟨x, hx⟩).val (g.rightHom.toFun z) :=
  gPrecompLinearMap_val g HN HM n ⟨x, hx⟩ z

end Graded

/-! ### Functoriality and additivity of precomposition -/

section Identities

variable {T₁ T₂ T₃ : Bimodule A B} {P : DifferentialGradedModule B}
  (H₁ : HomModuleData A B T₁.rightModule P T₁.leftAction)
  (H₂ : HomModuleData A B T₂.rightModule P T₂.leftAction)
  (H₃ : HomModuleData A B T₃.rightModule P T₃.leftAction)

/-- Two linear maps out of a presentation agree once they agree on homogeneous elements, where
both are homogeneous with the same homogeneous maps. -/
theorem linearMap_ext_of_homogeneous {H : HomModuleData A B T₂.rightModule P T₂.leftAction}
    (φ ψ : H₁.module.M →ₗ[R] H.module.M)
    (hφ : ∀ n (x : H₁.module.M), x ∈ H₁.module.grading n → φ x ∈ H.module.grading n)
    (hψ : ∀ n (x : H₁.module.M), x ∈ H₁.module.grading n → ψ x ∈ H.module.grading n)
    (h : ∀ n (x : H₁.module.M) (hx : x ∈ H₁.module.grading n) z,
      (H.homogeneousEquiv n ⟨φ x, hφ n x hx⟩).val z =
        (H.homogeneousEquiv n ⟨ψ x, hψ n x hx⟩).val z) :
    φ = ψ := by
  ext x
  induction x using DirectSum.Decomposition.inductionOn H₁.module.grading with
  | zero => simp
  | @homogeneous n x =>
    exact eq_of_homogeneousEquiv (H := H) ⟨_, hφ n _ x.property⟩ ⟨_, hψ n _ x.property⟩
      (h n x x.property)
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem gPrecompLinearMap_comp (g₁ : GradedHom A B T₁ T₂) (g₂ : GradedHom A B T₂ T₃)
    (g₃ : GradedHom A B T₁ T₃) (h : ∀ z, g₃.rightHom.toFun z = g₂.rightHom.toFun (g₁.rightHom.toFun z)) :
    gPrecompLinearMap g₃ H₃ H₁ = gPrecompLinearMap g₁ H₂ H₁ ∘ₗ gPrecompLinearMap g₂ H₃ H₂ := by
  refine linearMap_ext_of_homogeneous H₃ _ _ (gPrecompLinearMap_mem g₃ H₃ H₁)
    (fun n x hx => gPrecompLinearMap_mem g₁ H₂ H₁ n _ (gPrecompLinearMap_mem g₂ H₃ H₂ n x hx))
    fun n x hx z => ?_
  rw [gPrecompLinearMap_val' g₃ H₃ H₁ n x hx]
  change _ = (H₁.homogeneousEquiv n ⟨gPrecompLinearMap g₁ H₂ H₁ (gPrecompLinearMap g₂ H₃ H₂ x), _⟩).val z
  rw [gPrecompLinearMap_val' g₁ H₂ H₁ n _ (gPrecompLinearMap_mem g₂ H₃ H₂ n x hx),
    gPrecompLinearMap_val' g₂ H₃ H₂ n x hx, h]

theorem gPrecompLinearMap_id (g : GradedHom A B T₁ T₁) (h : ∀ z, g.rightHom.toFun z = z) :
    gPrecompLinearMap g H₁ H₁ = LinearMap.id := by
  refine linearMap_ext_of_homogeneous H₁ _ _ (gPrecompLinearMap_mem g H₁ H₁)
    (fun n x hx => hx) fun n x hx z => ?_
  rw [gPrecompLinearMap_val' g H₁ H₁ n x hx, h]
  rfl

theorem gPrecompLinearMap_zero (g : GradedHom A B T₁ T₂) (h : ∀ z, g.rightHom.toFun z = 0) :
    gPrecompLinearMap g H₂ H₁ = 0 := by
  refine linearMap_ext_of_homogeneous H₂ _ _ (gPrecompLinearMap_mem g H₂ H₁)
    (fun n x _ => Submodule.zero_mem _) fun n x hx z => ?_
  rw [gPrecompLinearMap_val' g H₂ H₁ n x hx, h, map_zero]
  change 0 = (H₁.homogeneousEquiv n 0).val z
  rw [map_zero]
  rfl

theorem gPrecompLinearMap_add (g₁ g₂ g₃ : GradedHom A B T₁ T₂)
    (h : ∀ z, g₃.rightHom.toFun z = g₁.rightHom.toFun z + g₂.rightHom.toFun z) :
    gPrecompLinearMap g₃ H₂ H₁ = gPrecompLinearMap g₁ H₂ H₁ + gPrecompLinearMap g₂ H₂ H₁ := by
  refine linearMap_ext_of_homogeneous H₂ _ _ (gPrecompLinearMap_mem g₃ H₂ H₁)
    (fun n x hx => Submodule.add_mem _ (gPrecompLinearMap_mem g₁ H₂ H₁ n x hx)
      (gPrecompLinearMap_mem g₂ H₂ H₁ n x hx)) fun n x hx z => ?_
  rw [gPrecompLinearMap_val' g₃ H₂ H₁ n x hx, h, map_add]
  change _ = (H₁.homogeneousEquiv n (⟨_, gPrecompLinearMap_mem g₁ H₂ H₁ n x hx⟩ +
    ⟨_, gPrecompLinearMap_mem g₂ H₂ H₁ n x hx⟩)).val z
  rw [map_add]
  change _ = (H₁.homogeneousEquiv n ⟨_, gPrecompLinearMap_mem g₁ H₂ H₁ n x hx⟩).val z +
    (H₁.homogeneousEquiv n ⟨_, gPrecompLinearMap_mem g₂ H₂ H₁ n x hx⟩).val z
  rw [gPrecompLinearMap_val' g₁ H₂ H₁ n x hx, gPrecompLinearMap_val' g₂ H₂ H₁ n x hx]

end Identities

/-! ### Precomposition on Hom bimodules -/

section HomBimod

variable {T₁ T₂ : Bimodule A B} (M : Bimodule C B)

/-- The left action on `Hom_B(T, M)` is postcomposition with the left multiplication. -/
theorem homActH_val (T : Bimodule A B) {n p : ℤ} (c : C.grading n) (x : (homMod T M).grading p)
    (hy : (homActH T M c).val x ∈ (homMod T M).grading (n + p)) (z : T.rightModule.M) :
    ((homPres T M).homogeneousEquiv (n + p) ⟨(homActH T M c).val x, hy⟩).val z =
      (leftMulHomogeneous M c).val (((homPres T M).homogeneousEquiv p x).val z) := by
  have h := homPostcompHomogeneousMap_apply A B T.rightModule T.leftAction (homPres T M)
    (homPres T M) n p (leftMulHomogeneous M c) x
  rw [show (⟨(homActH T M c).val x, hy⟩ : (homMod T M).grading (n + p)) =
      ((homPres T M).homogeneousEquiv (n + p)).symm
        (homogeneousMapComp B (rfl : n + p = n + p) (leftMulHomogeneous M c)
          ((homPres T M).homogeneousEquiv p x)) from Subtype.ext h, LinearEquiv.apply_symm_apply]
  rfl

theorem homActH_mem (T : Bimodule A B) {n p : ℤ} (c : C.grading n) (x : (homMod T M).grading p) :
    (homActH T M c).val x ∈ (homMod T M).grading (n + p) := by
  simpa [add_comm] using (homActH T M c).property.1 p x x.property

/-- Precomposition commutes with the left action. -/
theorem gPrecomp_homActH (g : GradedHom A B T₁ T₂) {n p : ℤ} (c : C.grading n)
    (x : (homMod T₂ M).grading p) :
    gPrecompLinearMap g (homPres T₂ M) (homPres T₁ M) ((homActH T₂ M c).val x) =
      (homActH T₁ M c).val (gPrecompLinearMap g (homPres T₂ M) (homPres T₁ M) x) := by
  let y : (homMod T₁ M).grading p :=
    ⟨_, gPrecompLinearMap_mem g (homPres T₂ M) (homPres T₁ M) p x x.property⟩
  refine eq_of_homogeneousEquiv (H := homPres T₁ M)
    ⟨_, gPrecompLinearMap_mem g (homPres T₂ M) (homPres T₁ M) (n + p) _ (homActH_mem M T₂ c x)⟩
    ⟨_, homActH_mem M T₁ c y⟩ fun z => ?_
  rw [gPrecompLinearMap_val' g (homPres T₂ M) (homPres T₁ M) (n + p) _ (homActH_mem M T₂ c x),
    homActH_val M T₂ c x, homActH_val M T₁ c y]
  congr 1
  exact (gPrecompLinearMap_val' g (homPres T₂ M) (homPres T₁ M) p x x.property y.property z).symm

/-- Precomposition with a graded bimodule map, as a graded bimodule map of Hom bimodules. -/
def homGMap (g : GradedHom A B T₁ T₂) : GradedHom C A (homBimod T₂ M) (homBimod T₁ M) where
  rightHom := gPrecomp g (homPres T₂ M) (homPres T₁ M)
  map_left n p c x := gPrecomp_homActH M g c x

theorem homGMap_toFun (g : GradedHom A B T₁ T₂) :
    (homGMap M g).rightHom.toFun = gPrecompLinearMap g (homPres T₂ M) (homPres T₁ M) := rfl

theorem gPrecompLinearMap_d (f : T₁ ⟶ T₂) (x : (homMod T₂ M).M) :
    gPrecompLinearMap f.toGradedHom (homPres T₂ M) (homPres T₁ M) ((homMod T₂ M).d x) =
      (homMod T₁ M).d (gPrecompLinearMap f.toGradedHom (homPres T₂ M) (homPres T₁ M) x) := by
  induction x using DirectSum.Decomposition.inductionOn (homMod T₂ M).grading with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous n x =>
    let y : (homMod T₁ M).grading n :=
      ⟨_, gPrecompLinearMap_mem f.toGradedHom (homPres T₂ M) (homPres T₁ M) n x x.property⟩
    have hdx : (homMod T₂ M).d x ∈ (homMod T₂ M).grading (n + 1) :=
      ((homMod T₂ M).gradedDifferential n x).property
    have hdy : (homMod T₁ M).d y ∈ (homMod T₁ M).grading (n + 1) :=
      ((homMod T₁ M).gradedDifferential n y).property
    refine eq_of_homogeneousEquiv (H := homPres T₁ M)
      ⟨_, gPrecompLinearMap_mem f.toGradedHom (homPres T₂ M) (homPres T₁ M) (n + 1) _ hdx⟩
      ⟨_, hdy⟩ fun z => ?_
    rw [gPrecompLinearMap_val' f.toGradedHom (homPres T₂ M) (homPres T₁ M) (n + 1) _ hdx]
    have h₂ := (homPres T₂ M).map_d n x
    have h₁ := (homPres T₁ M).map_d n y
    rw [show (⟨(homMod T₂ M).d x, hdx⟩ : (homMod T₂ M).grading (n + 1)) =
      (homMod T₂ M).gradedDifferential n x from rfl, h₂,
      show (⟨(homMod T₁ M).d y, hdy⟩ : (homMod T₁ M).grading (n + 1)) =
      (homMod T₁ M).gradedDifferential n y from rfl, h₁]
    simp only [homogeneousMapDifferential_val, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply]
    rw [gPrecompLinearMap_val' f.toGradedHom (homPres T₂ M) (homPres T₁ M) n x x.property,
      gPrecompLinearMap_val' f.toGradedHom (homPres T₂ M) (homPres T₁ M) n x x.property]
    congr 3
    exact (LinearMap.congr_fun f.rightHom.map_d z).symm

/-- Precomposition with a bimodule map, as a bimodule map of Hom bimodules. -/
def homHMap (f : T₁ ⟶ T₂) : homBimod T₂ M ⟶ homBimod T₁ M where
  rightHom :=
    { toFun := gPrecompLinearMap f.toGradedHom (homPres T₂ M) (homPres T₁ M)
      map_smul := (homGMap M f.toGradedHom).rightHom.map_smul
      map_grading := (homGMap M f.toGradedHom).rightHom.map_grading
      map_d := LinearMap.ext (gPrecompLinearMap_d M f) }
  map_left := (homGMap M f.toGradedHom).map_left

theorem homHMap_toFun (f : T₁ ⟶ T₂) :
    (homHMap M f).rightHom.toFun =
      gPrecompLinearMap f.toGradedHom (homPres T₂ M) (homPres T₁ M) := rfl

end HomBimod

/-! ### Graded bimodule maps as graded maps over `Aᵒᵖ ⊗ B` -/

/-- A graded bimodule map is a graded map of right modules over `Aᵒᵖ ⊗ B`. -/
def toTensorGradedHom {M N : Bimodule A B} (u : GradedHom A B M N) :
    DifferentialGradedModule.GradedHom (toTensorModule A B M) (toTensorModule A B N) where
  toFun := u.rightHom.toFun
  map_grading := u.rightHom.map_grading
  map_smul := by
    intro x t
    change u.rightHom.toFun (tensorActionApply A B M t x) =
      tensorActionApply A B N t (u.rightHom.toFun x)
    induction t using DifferentialGradedAlgebra.tensorProduct_induction (oppAlgebra A) B with
    | hzero => simp only [tensorActionApply_zero, map_zero]
    | hadd s t hs ht => simp only [tensorActionApply_add, map_add, hs, ht]
    | htmul m n a b =>
      induction x using DirectSum.Decomposition.inductionOn M.rightModule.grading with
      | zero => simp only [tensorActionApply_zero_right, map_zero]
      | add x y hx hy => simp only [tensorActionApply_add_right, map_add, hx, hy]
      | @homogeneous p x =>
        have h : tensorActionApply A B N
            (GradedTensorProduct.tmul R (𝒜 := (oppAlgebra A).grading) (ℬ := B.grading)
              (a : (oppAlgebra A).A) (b : B.A)) (u.rightHom.toFun x) =
            (m * p).negOnePow • leftActionTotal A B N.rightModule N.leftAction.val
              ((DifferentialGradedAlgebra.opposite R A).equiv a)
              (MulOpposite.op (b : B.A) • u.rightHom.toFun x) :=
          tensorActionApply_tmul A B N a b ⟨_, u.rightHom.map_grading p x x.property⟩
        rw [tensorActionApply_tmul A B M a b x, h, DifferentialGraded.map_units_smul,
          GradedHom.map_leftActionTotal u, u.rightHom.map_smul]

/-- The composite of graded bimodule maps. -/
def gComp {T₁ T₂ T₃ : Bimodule A B} (u : GradedHom A B T₁ T₂) (v : GradedHom A B T₂ T₃) :
    GradedHom A B T₁ T₃ where
  rightHom :=
    { toFun := v.rightHom.toFun ∘ₗ u.rightHom.toFun
      map_smul := fun x a => by
        simp only [LinearMap.comp_apply, u.rightHom.map_smul, v.rightHom.map_smul]
      map_grading := fun n x hx => v.rightHom.map_grading n _ (u.rightHom.map_grading n x hx) }
  map_left n p a x := by
    change v.rightHom.toFun (u.rightHom.toFun _) = _
    rw [u.map_left n p a x]
    exact v.map_left n p a ⟨_, u.rightHom.map_grading p x x.property⟩

/-! ### Exactness -/

section Exact

variable {K L M : Bimodule A B} {f : K ⟶ L} {g : L ⟶ M}

theorem CompatibleSplittings.decomp (c : CompatibleSplittings f g)
    (hfg : IsAdmissibleShortExact A B f g) (x : L.rightModule.M) :
    x = f.rightHom.toFun (c.π.rightHom.toFun x) + c.s.rightHom.toFun (g.rightHom.toFun x) := by
  obtain ⟨y, hy⟩ : x - c.s.rightHom.toFun (g.rightHom.toFun x) ∈
      LinearMap.range f.rightHom.toFun := by
    rw [hfg.exact, LinearMap.mem_ker, map_sub, c.hs, sub_self]
  have hπs : c.π.rightHom.toFun (c.s.rightHom.toFun (g.rightHom.toFun x)) = 0 :=
    LinearMap.mem_ker.mp (c.hker ▸ ⟨_, rfl⟩)
  have hy' : y = c.π.rightHom.toFun x := by
    have := congrArg c.π.rightHom.toFun hy
    rw [c.hπ, map_sub, hπs, sub_zero] at this
    exact this
  rw [← hy', hy, sub_add_cancel]

variable (N : Bimodule C B)

/-- **Contravariant exactness of the Hom bimodule.** -/
theorem isAdmissibleShortExact_homHMap (hfg : IsAdmissibleShortExact A B f g) :
    DifferentialGradedModule.IsAdmissibleShortExact
      ((tensorFunctor C A).map (homHMap N g)) ((tensorFunctor C A).map (homHMap N f)) := by
  obtain ⟨c⟩ := nonempty_compatibleSplittings f g hfg
  have hgf : ∀ x, g.rightHom.toFun (f.rightHom.toFun x) = 0 :=
    fun x => LinearMap.mem_ker.mp (hfg.exact ▸ ⟨x, rfl⟩)
  -- `s* g* = id`, `f* π* = id`, `f* g* = 0`, `g* s* + π* f* = id`.
  have hsg : (gPrecompLinearMap c.s (homPres L N) (homPres M N)) ∘ₗ (gPrecompLinearMap g.toGradedHom (homPres M N) (homPres L N)) = LinearMap.id := by
    rw [← gPrecompLinearMap_comp _ _ _ c.s g.toGradedHom (Hom.toGradedHom A B (𝟙 M))
      fun z => (c.hs z).symm]
    exact gPrecompLinearMap_id _ _ fun z => rfl
  have hfπ : (gPrecompLinearMap f.toGradedHom (homPres L N) (homPres K N)) ∘ₗ (gPrecompLinearMap c.π (homPres K N) (homPres L N)) = LinearMap.id := by
    rw [← gPrecompLinearMap_comp _ _ _ f.toGradedHom c.π (Hom.toGradedHom A B (𝟙 K))
      fun z => (c.hπ z).symm]
    exact gPrecompLinearMap_id _ _ fun z => rfl
  have hfg' : (gPrecompLinearMap f.toGradedHom (homPres L N) (homPres K N)) ∘ₗ (gPrecompLinearMap g.toGradedHom (homPres M N) (homPres L N)) = 0 := by
    rw [← gPrecompLinearMap_comp _ _ _ f.toGradedHom g.toGradedHom
      (Hom.toGradedHom A B (f ≫ g)) fun z => rfl]
    exact gPrecompLinearMap_zero _ _ _ fun z => hgf z
  have hdec : (gPrecompLinearMap g.toGradedHom (homPres M N) (homPres L N)) ∘ₗ (gPrecompLinearMap c.s (homPres L N) (homPres M N)) + (gPrecompLinearMap c.π (homPres K N) (homPres L N)) ∘ₗ (gPrecompLinearMap f.toGradedHom (homPres L N) (homPres K N)) =
      LinearMap.id := by
    rw [← gPrecompLinearMap_comp _ _ _ g.toGradedHom c.s (gComp g.toGradedHom c.s) fun z => rfl,
      ← gPrecompLinearMap_comp _ _ _ c.π f.toGradedHom (gComp c.π f.toGradedHom) fun z => rfl,
      ← gPrecompLinearMap_add _ _ _ _ (Hom.toGradedHom A B (𝟙 L)) fun z => ?_]
    · exact gPrecompLinearMap_id _ _ fun z => rfl
    · change z = c.s.rightHom.toFun (g.rightHom.toFun z) + f.rightHom.toFun (c.π.rightHom.toFun z)
      rw [add_comm]
      exact c.decomp hfg z
  refine
    { injective := fun x y h => ?_
      surjective := fun x => ⟨gPrecompLinearMap c.π (homPres K N) (homPres L N) x, LinearMap.congr_fun hfπ x⟩
      exact := ?_
      admissibleMono := ⟨toTensorGradedHom (homGMap N c.s), fun x => LinearMap.congr_fun hsg x⟩
      admissibleEpi := ⟨toTensorGradedHom (homGMap N c.π), fun x => LinearMap.congr_fun hfπ x⟩ }
  · have h1 : gPrecompLinearMap c.s (homPres L N) (homPres M N)
        (gPrecompLinearMap g.toGradedHom (homPres M N) (homPres L N) x) = x :=
      LinearMap.congr_fun hsg x
    have h2 : gPrecompLinearMap c.s (homPres L N) (homPres M N)
        (gPrecompLinearMap g.toGradedHom (homPres M N) (homPres L N) y) = y :=
      LinearMap.congr_fun hsg y
    exact h1.symm.trans ((congrArg _ h).trans h2)
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact LinearMap.congr_fun hfg' y
    · intro hx
      refine ⟨gPrecompLinearMap c.s (homPres L N) (homPres M N) x, ?_⟩
      have h3 : gPrecompLinearMap g.toGradedHom (homPres M N) (homPres L N)
          (gPrecompLinearMap c.s (homPres L N) (homPres M N) x) +
          gPrecompLinearMap c.π (homPres K N) (homPres L N)
            (gPrecompLinearMap f.toGradedHom (homPres L N) (homPres K N) x) = x :=
        LinearMap.congr_fun hdec x
      have hx' : gPrecompLinearMap f.toGradedHom (homPres L N) (homPres K N) x = 0 := hx
      rw [hx', map_zero, add_zero] at h3
      exact h3

/-- **The triangle of the Hom bimodules.** For an admissible short exact sequence
`K → L → M` of bimodules, `Hom(M, N) → Hom(L, N) → Hom(K, N)` is a distinguished triangle in
`D(Cᵒᵖ ⊗ A)`. -/
theorem exists_distTriang_homHMap (hfg : IsAdmissibleShortExact A B f g) :
    ∃ w, Triangle.mk ((toDerivedCategory' (tensorAlgebra C A)).map
        ((tensorFunctor C A).map (homHMap N g)))
      ((toDerivedCategory' (tensorAlgebra C A)).map ((tensorFunctor C A).map (homHMap N f))) w ∈
        distTriang _ :=
  ⟨_, (quasiIsomorphisms' (tensorAlgebra C A)).Q.map_distinguished _
    (associatedTriangle_mem_distTriang _ _ _ (isAdmissibleShortExact_homHMap N hfg))⟩

end Exact

end DifferentialGraded.Bimodule
