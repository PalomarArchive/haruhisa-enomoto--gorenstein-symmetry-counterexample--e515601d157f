module

public import GorensteinSymmetry.Part5.ShiftedHom
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Int.Interval

/-! # Compactness over a field concentrated in degree zero -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open GorensteinSymmetry.Part5.Triangular
open scoped ZeroObject

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part5

universe u

/-! ### `degreeZeroLeftBimodule` and compactness criterion on `D(degreeZero k k)` -/

section DegreeZeroField

variable (k : Type u) [Field k]

/-- Any right dg `C`-module viewed as a left dg module over `degreeZero k k` via its `k`-vector
space structure. -/
def degreeZeroLeftMod (C : DifferentialGradedAlgebra.{u, u} k)
    (M : DifferentialGradedModule.{u, u, u} C) :
    DifferentialGraded.LeftModule (DifferentialGradedAlgebra.degreeZero k k) where
  M := M.M
  isScalarTower := IsScalarTower.left k
  grading := M.grading
  decomposition := M.decomposition
  smul_mem m n c x hc hx := by
    by_cases hm : m = 0
    · subst hm
      simpa only [zero_add] using (M.grading n).smul_mem c hx
    · have hc0 : c = 0 := by
        change c ∈ degreeZeroGrading k k m at hc
        rw [DifferentialGradedAlgebra.degreeZeroGrading_eq_bot k k hm] at hc
        exact hc
      subst hc0
      rw [zero_smul]
      exact (M.grading (m + n)).zero_mem
  d := M.d
  d_comp_d := M.d_comp_d
  d_mem := M.d_mem
  leibniz m n c x hc hx := by
    by_cases hm : m = 0
    · subst hm
      change M.d (c • x) = (0 : k) • x + ((0 : ℤ).negOnePow : ℤ) • (c • M.d x)
      simp [M.d.map_smul]
    · have hc0 : c = 0 := by
        change c ∈ degreeZeroGrading k k m at hc
        rw [DifferentialGradedAlgebra.degreeZeroGrading_eq_bot k k hm] at hc
        exact hc
      subst hc0
      change M.d ((0 : k) • x) = (0 : k) • x + (m.negOnePow : ℤ) • ((0 : k) • M.d x)
      simp

/-- Scalar multiplication by a homogeneous element of `degreeZero k k` as a homogeneous right
`C`-linear map on `M`. -/
def degreeZeroLeftMul (C : DifferentialGradedAlgebra.{u, u} k)
    (M : DifferentialGradedModule.{u, u, u} C) {n : ℤ}
    (c : (DifferentialGradedAlgebra.degreeZero k k).grading n) :
    HomogeneousMap C M M n :=
  ⟨c.1 • LinearMap.id, by
    rw [mem_homogeneousMapSubmodule]
    refine ⟨fun i x hx ↦ ?_, fun b x ↦ ?_⟩
    · dsimp only [LinearMap.smul_apply, LinearMap.id_apply]
      by_cases hn : n = 0
      · subst hn
        simpa only [add_zero] using (M.grading i).smul_mem c.1 hx
      · have hc0 : c.1 = 0 := by
          have hc : c.1 ∈ degreeZeroGrading k k n := c.2
          rw [DifferentialGradedAlgebra.degreeZeroGrading_eq_bot k k hn] at hc
          exact hc
        simp [hc0]
    · change c.1 • (MulOpposite.op b • x) = MulOpposite.op b • (c.1 • x)
      exact (smul_comm (MulOpposite.op b) c.1 x).symm⟩

/-- Bimodule structure making any right dg `C`-module a dg `(degreeZero k k, C)`-bimodule. -/
def degreeZeroBimoduleStructure (C : DifferentialGradedAlgebra.{u, u} k)
    (M : DifferentialGradedModule.{u, u, u} C) :
    BimoduleStructure (DifferentialGradedAlgebra.degreeZero k k) C M :=
  ⟨DifferentialGraded.LeftModule.leftAction (DifferentialGradedAlgebra.degreeZero k k)
      (degreeZeroLeftMod k C M) M.toCochainComplex (Iso.refl _),
    fun n c ↦ ⟨degreeZeroLeftMul k C M c, fun p x ↦
      congrArg Subtype.val
        (DifferentialGraded.LeftModule.leftAction_apply (DifferentialGradedAlgebra.degreeZero k k)
          (degreeZeroLeftMod k C M) M.toCochainComplex (Iso.refl _) n p c x)⟩⟩

/-- Any right dg `C`-module promoted to a dg `(degreeZero k k, C)`-bimodule. -/
def degreeZeroLeftBimodule (C : DifferentialGradedAlgebra.{u, u} k)
    (M : DifferentialGradedModule.{u, u, u} C) :
    DifferentialGraded.Bimodule (DifferentialGradedAlgebra.degreeZero k k) C where
  rightModule := M
  leftAction := degreeZeroBimoduleStructure k C M

/-- For `A = degreeZero k k` and `n ≠ 0`, `Hom_{D(A)}(A, A⟦n⟧) = 0`. -/
lemma subsingleton_regularShift_degreeZero_field {n : ℤ} (hn : n ≠ 0) :
    Subsingleton
      ((toDerivedCategory' (DifferentialGradedAlgebra.degreeZero k k)).obj
          (regularModule (DifferentialGradedAlgebra.degreeZero k k)) ⟶
        ((toDerivedCategory' (DifferentialGradedAlgebra.degreeZero k k)).obj
          (regularModule (DifferentialGradedAlgebra.degreeZero k k)))⟦n⟧) := by
  let A := DifferentialGradedAlgebra.degreeZero k k
  have hA : ∀ i : ℤ, i ≠ 0 → A.grading i = ⊥ :=
    fun _ hi ↦ DifferentialGradedAlgebra.degreeZeroGrading_eq_bot k k hi
  have hsubC : Subsingleton (A.Cohomology n) :=
    DifferentialGradedAlgebra.subsingleton_cohomology A hA hn
  exact (cohomologyEquivDerivedShiftHom A n).symm.subsingleton

/-- For `A = degreeZero k k`, `c ↦ c • 𝟙 (reg_k)` is a `k`-linear equivalence
`k ≃ₗ[k] (reg_k ⟶ reg_k)`. -/
def endEquiv_regular_degreeZero_field :
    k ≃ₗ[k]
      ((toDerivedCategory' (DifferentialGradedAlgebra.degreeZero k k)).obj
          (regularModule (DifferentialGradedAlgebra.degreeZero k k)) ⟶
        (toDerivedCategory' (DifferentialGradedAlgebra.degreeZero k k)).obj
          (regularModule (DifferentialGradedAlgebra.degreeZero k k))) := by
  let A := DifferentialGradedAlgebra.degreeZero k k
  have hA : ∀ i : ℤ, i ≠ 0 → A.grading i = ⊥ :=
    fun _ hi ↦ DifferentialGradedAlgebra.degreeZeroGrading_eq_bot k k hi
  let reg := (toDerivedCategory' A).obj (regularModule A)
  let eEnd : k ≃ₗ[k] (reg ⟶ reg) :=
    (regularEndAlgEquiv A hA).toLinearEquiv.trans
      { toFun := End.asHom
        invFun := End.of
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  refine
    { toFun := fun c ↦ c • 𝟙 reg
      invFun := eEnd.symm
      left_inv := fun c ↦ ?_
      right_inv := fun f ↦ ?_
      map_add' := fun _ _ ↦ by simp [add_smul]
      map_smul' := fun _ _ ↦ by simp [smul_smul] }
  · dsimp only
    have he : eEnd c = c • 𝟙 reg := by
      have h1 : (regularEndAlgEquiv A hA) c = c • (1 : End reg) := by
        simpa [Algebra.algebraMap_eq_smul_one] using (regularEndAlgEquiv A hA).commutes c
      exact congrArg End.asHom h1
    rw [← he, eEnd.symm_apply_apply]
  · dsimp only
    have he : eEnd (eEnd.symm f) = (eEnd.symm f) • 𝟙 reg := by
      have h1 : (regularEndAlgEquiv A hA) (eEnd.symm f) = (eEnd.symm f) • (1 : End reg) := by
        simpa [Algebra.algebraMap_eq_smul_one] using (regularEndAlgEquiv A hA).commutes (eEnd.symm f)
      exact congrArg End.asHom h1
    rw [← he, eEnd.apply_symm_apply]

lemma endEquiv_regular_degreeZero_field_apply (c : k) :
    endEquiv_regular_degreeZero_field k c =
      c • 𝟙 ((toDerivedCategory' (DifferentialGradedAlgebra.degreeZero k k)).obj
        (regularModule (DifferentialGradedAlgebra.degreeZero k k))) := rfl

/-- Compactness criterion in `D(degreeZero k k)`: any object `X` with finite-dimensional and
bounded shifted Hom spaces from the regular module is compact. -/
theorem isCompactObject_degreeZero_field_of_proper_hom
    (X : derivedCategory' (DifferentialGradedAlgebra.degreeZero k k))
    (hfin : ∀ n : ℤ, FiniteDimensional k
      ((toDerivedCategory' (DifferentialGradedAlgebra.degreeZero k k)).obj
        (regularModule (DifferentialGradedAlgebra.degreeZero k k)) ⟶ X⟦n⟧))
    (hbdd : ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) < |n| →
      Subsingleton ((toDerivedCategory' (DifferentialGradedAlgebra.degreeZero k k)).obj
        (regularModule (DifferentialGradedAlgebra.degreeZero k k)) ⟶ X⟦n⟧)) :
    IsCompactObject.{u} X := by
  classical
  let A := DifferentialGradedAlgebra.degreeZero k k
  let reg := (toDerivedCategory' A).obj (regularModule A)
  have : HasFiniteBiproducts (derivedCategory' A) := hasFiniteBiproducts_derivedCategory' A
  obtain ⟨N, hN⟩ := hbdd
  have hfinL : ∀ m : ℤ, FiniteDimensional k (reg⟦m⟧ ⟶ X) := fun m ↦ by
    have := hfin (-m)
    exact (homShiftToRightLinearEquiv (k := k) reg X m).symm.finiteDimensional
  let r (m : ℤ) : ℕ := Module.finrank k (reg⟦m⟧ ⟶ X)
  let b (m : ℤ) : Module.Basis (Fin (r m)) k (reg⟦m⟧ ⟶ X) :=
    have : FiniteDimensional k (reg⟦m⟧ ⟶ X) := hfinL m
    Module.finBasis k (reg⟦m⟧ ⟶ X)
  let I : Type := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let J : Type := Σ i : I, Fin (r i.1)
  let F : J → derivedCategory' A := fun p ↦ reg⟦p.1.1⟧
  let Y : derivedCategory' A := ⨁ F
  let φ : Y ⟶ X := biproduct.desc (fun p : J ↦ b p.1.1 p.2)
  have hY : IsCompactObject.{u} Y :=
    isCompactObject_biproduct F fun p ↦
      isCompactObject_shift (isCompactObject_q_regularModule A) p.1.1
  have hreg_ne : ∀ {m n : ℤ}, m ≠ n → Subsingleton (reg⟦m⟧ ⟶ reg⟦n⟧) := fun {m n} hmn ↦ by
    have : Subsingleton (reg ⟶ reg⟦n - m⟧) :=
      subsingleton_regularShift_degreeZero_field k (sub_ne_zero.mpr hmn.symm)
    exact (homShiftSubLinearEquiv (k := k) reg reg m n).injective.subsingleton
  have hreg_eq : ∀ (m : ℤ), ∃ e : k ≃ₗ[k] (reg⟦m⟧ ⟶ reg⟦m⟧), ∀ c : k, e c = c • 𝟙 (reg⟦m⟧) := by
    intro m
    let e := (endEquiv_regular_degreeZero_field k).trans
      (homShiftCancelLinearEquiv (k := k) reg reg m)
    refine ⟨e, fun c ↦ ?_⟩
    change (c • 𝟙 reg)⟦m⟧' = c • 𝟙 (reg⟦m⟧)
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  have hbij : ∀ m : ℤ, Function.Bijective (fun g : reg⟦m⟧ ⟶ Y ↦ g ≫ φ) := by
    intro m
    by_cases hm : (N : ℤ) < |m|
    · have hXsub : Subsingleton (reg⟦m⟧ ⟶ X) := by
        have h1 : Subsingleton (reg ⟶ X⟦-m⟧) := hN (-m) (by simpa [abs_neg] using hm)
        exact (homShiftToRightLinearEquiv (k := k) reg X m).injective.subsingleton
      have hYsub : Subsingleton (reg⟦m⟧ ⟶ Y) := by
        refine subsingleton_of_forall_eq 0 fun g ↦ ?_
        apply biproduct.hom_ext
        intro p
        have hpI : -(N : ℤ) ≤ p.1.1 ∧ p.1.1 ≤ (N : ℤ) := Finset.mem_Icc.mp p.1.2
        have hne : m ≠ p.1.1 := by
          intro heq
          rw [heq] at hm
          have : |p.1.1| ≤ (N : ℤ) := abs_le.mpr hpI
          omega
        exact (hreg_ne hne).elim _ _
      exact ⟨fun _ _ _ ↦ hYsub.elim _ _, fun x ↦ ⟨0, hXsub.elim _ _⟩⟩
    · have hmem : m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        rw [Finset.mem_Icc]
        exact abs_le.mp (le_of_not_gt hm)
      let i₀ : I := ⟨m, hmem⟩
      obtain ⟨em, hem⟩ := hreg_eq m
      let α : (Fin (r m) → k) → (reg⟦m⟧ ⟶ Y) :=
        fun c ↦ ∑ j : Fin (r m), c j • biproduct.ι F ⟨i₀, j⟩
      have hα_π : ∀ (c : Fin (r m) → k) (j : Fin (r m)),
          α c ≫ biproduct.π F ⟨i₀, j⟩ = c j • 𝟙 (reg⟦m⟧) := by
        intro c j
        dsimp only [α]
        rw [Preadditive.sum_comp]
        rw [Finset.sum_eq_single j]
        · rw [Linear.smul_comp]
          have hδ : biproduct.ι F ⟨i₀, j⟩ ≫ biproduct.π F ⟨i₀, j⟩ = 𝟙 (F ⟨i₀, j⟩) := by
            simp
          exact congrArg (c j • ·) hδ
        · intro j' _ hne
          rw [Linear.smul_comp]
          have h0 : biproduct.ι F ⟨i₀, j'⟩ ≫ biproduct.π F ⟨i₀, j⟩ = 0 :=
            biproduct.ι_π_ne F (fun h ↦ hne (by cases h; rfl))
          rw [h0, smul_zero]
        · intro h; exact (h (Finset.mem_univ j)).elim
      have hα_bij : Function.Bijective α := by
        constructor
        · intro c₁ c₂ h
          funext j
          have h1 := congrArg (· ≫ biproduct.π F ⟨i₀, j⟩) h
          rw [hα_π c₁ j, hα_π c₂ j, ← hem (c₁ j), ← hem (c₂ j)] at h1
          exact em.injective h1
        · intro g
          let c : Fin (r m) → k := fun j ↦ em.symm (g ≫ biproduct.π F ⟨i₀, j⟩)
          refine ⟨c, ?_⟩
          apply biproduct.hom_ext
          intro p
          by_cases hp : p.1 = i₀
          · rcases p with ⟨p₁, p₂⟩
            dsimp only at hp
            subst hp
            rw [hα_π c p₂]
            dsimp only [c]
            rw [← hem, em.apply_symm_apply]
          · have hne : m ≠ p.1.1 := fun h ↦ hp (Subtype.ext h.symm)
            exact (hreg_ne hne).elim _ _
      have hcomp : (fun c : Fin (r m) → k ↦ α c ≫ φ) = (b m).equivFun.symm := by
        funext c
        dsimp only [α, φ]
        rw [Preadditive.sum_comp]
        have h1 : ∀ j : Fin (r m),
            (c j • biproduct.ι F ⟨i₀, j⟩) ≫ biproduct.desc (fun p : J ↦ b p.1.1 p.2) =
              c j • b m j := fun j ↦ by
          rw [Linear.smul_comp, biproduct.ι_desc]
        simp_rw [h1]
        exact ((b m).equivFun_symm_apply c).symm
      have hcomp_bij : Function.Bijective (fun c : Fin (r m) → k ↦ α c ≫ φ) := by
        rw [hcomp]
        exact (b m).equivFun.symm.bijective
      refine ⟨fun g₁ g₂ hg ↦ ?_, fun y ↦ ?_⟩
      · obtain ⟨c₁, rfl⟩ := hα_bij.2 g₁
        obtain ⟨c₂, rfl⟩ := hα_bij.2 g₂
        exact congrArg α (hcomp_bij.1 hg)
      · obtain ⟨c, hc⟩ := hcomp_bij.2 y
        exact ⟨α c, hc⟩
  have : IsIso φ := isIso_of_bijective_regularShift_hom φ hbij
  exact isCompactObject_of_iso (asIso φ).symm hY

/-- For `M₀ = degreeZeroLeftBimodule k C M_dg` with `M_dg` compact in `D(C)`, under
`CompactHomProper k C` and `HasCompactSerreEquiv k C`, `RHom_C(M₀, S_C(C))` is compact in
`D(degreeZero k k)`. -/
lemma isCompactObject_derivedHom_degreeZeroLeftBimodule
    {C : DifferentialGradedAlgebra.{u, u} k}
    (hProp : CompactHomProper k C) (hSerre : HasCompactSerreEquiv k C)
    (M_dg : DifferentialGradedModule.{u, u, u} C)
    (hM : IsCompactObject.{u} ((toDerivedCategory' C).obj M_dg)) :
    IsCompactObject.{u}
      ((derivedHomData (DifferentialGradedAlgebra.degreeZero k k) C
          (degreeZeroLeftBimodule k C M_dg).rightModule
          (degreeZeroLeftBimodule k C M_dg).leftAction).functor.obj
        ((rightSerreFunctor k C).obj ((toDerivedCategory' C).obj (regularModule C)))) := by
  let A := DifferentialGradedAlgebra.degreeZero k k
  let M₀ := degreeZeroLeftBimodule k C M_dg
  let regA := (toDerivedCategory' A).obj (regularModule A)
  let SC := (rightSerreFunctor k C).obj ((toDerivedCategory' C).obj (regularModule C))
  let RHomM₀ := (derivedHomData A C M₀.rightModule M₀.leftAction).functor
  let adjM := derivedTensorFunctor_adj_derivedHomFunctor M₀
  have : (derivedTensorFunctor M₀).Linear k := derivedTensorFunctor_linear M₀
  have hSC : IsCompactObject.{u} SC :=
    isCompactObject_rightSerreFunctor_obj k C
      (isCompactObject_dualBimodule_of_hasCompactSerreEquiv hSerre)
      (isCompactObject_q_regularModule C)
  let eqAt (n : ℤ) : (regA ⟶ (RHomM₀.obj SC)⟦n⟧) ≃ₗ[k] ((toDerivedCategory' C).obj M_dg ⟶ SC⟦n⟧) :=
    let e1 : (regA ⟶ (RHomM₀.obj SC)⟦n⟧) ≃ₗ[k] (regA⟦-n⟧ ⟶ RHomM₀.obj SC) :=
      homShiftToLeftLinearEquiv regA (RHomM₀.obj SC) n
    let e2 : (regA⟦-n⟧ ⟶ RHomM₀.obj SC) ≃ₗ[k] ((derivedTensorFunctor M₀).obj (regA⟦-n⟧) ⟶ SC) :=
      adjSymmLinearEquiv adjM (regA⟦-n⟧) SC
    let isoTen : (derivedTensorFunctor M₀).obj (regA⟦-n⟧) ≅ ((toDerivedCategory' C).obj M_dg)⟦-n⟧ :=
      ((derivedTensorFunctor M₀).commShiftIso (-n)).app regA ≪≫
        (shiftFunctor (derivedCategory' C) (-n)).mapIso (derivedTensorRegularIso M₀)
    let e3 : ((derivedTensorFunctor M₀).obj (regA⟦-n⟧) ⟶ SC) ≃ₗ[k]
        (((toDerivedCategory' C).obj M_dg)⟦-n⟧ ⟶ SC) :=
      homIsoLeftEquiv isoTen
    let e4 : (((toDerivedCategory' C).obj M_dg)⟦-n⟧ ⟶ SC) ≃ₗ[k]
        ((toDerivedCategory' C).obj M_dg ⟶ SC⟦n⟧) :=
      (homShiftToLeftLinearEquiv ((toDerivedCategory' C).obj M_dg) SC n).symm
    ((e1.trans e2).trans e3).trans e4
  refine isCompactObject_degreeZero_field_of_proper_hom k (RHomM₀.obj SC) (fun n ↦ ?_) ?_
  · have : FiniteDimensional k ((toDerivedCategory' C).obj M_dg ⟶ SC⟦n⟧) :=
      hProp.1 _ _ hM (isCompactObject_shift hSC n)
    exact (eqAt n).symm.finiteDimensional
  · obtain ⟨N, hN⟩ := hProp.2 ((toDerivedCategory' C).obj M_dg) SC hM hSC
    refine ⟨N, fun n hn ↦ ?_⟩
    have : Subsingleton ((toDerivedCategory' C).obj M_dg ⟶ SC⟦n⟧) := hN n hn
    exact (eqAt n).injective.subsingleton

end DegreeZeroField

end GorensteinSymmetry.Part5
