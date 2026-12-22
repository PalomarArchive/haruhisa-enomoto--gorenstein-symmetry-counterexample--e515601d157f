module

public import GorensteinSymmetry.Part23.ConnectiveReduction
public import GorensteinSymmetry.Part4.DirectedSimple
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedColimits
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryCoproducts
public import GorensteinSymmetry.Part4.RoofsAndRetracts
public import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-! # Essential images detected by truncations over a connective algebra

Let `B` be a connective dg algebra and `r : D(L) ⥤ D(B)` a fully faithful triangulated
functor which preserves countable direct sums. Let `S` be a triangulated subcategory of
`D(B)` stable under the smart truncations `τ_{≤ n}`. If every object of `S` with cohomology in
a single degree lies in the essential image of `r`, then so does every bounded-below object
of `S` (`mem_essImage_of_boundedBelow`), and an object of `S` with no nonzero map to the image
of `r` is zero (`isZero_of_forall_hom_eq_zero`). With a left adjoint of `r` this gives
`S ⊆ essImage r` (`mem_essImage_of_adjunction`).

The proof: bounded objects by induction on the amplitude, bounded-below objects as the
telescope of their truncations, and an object `C` with `H^q(C) ≠ 0` maps nontrivially to the
cone of `τ_{≤ q-1} C ⟶ C`, which is bounded below. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

open Part23

universe u

variable {k : Type u} [Field k]

/-! ### Cohomology on the derived category -/

section Cohomology

variable (B : DifferentialGradedAlgebra.{u, u} k)

instance isHomological_degreeZeroCohomologyOnLocalization' :
    (degreeZeroCohomologyOnLocalization' B).IsHomological := by
  have : (quasiIsomorphisms' B).Q.mapArrow.EssSurj :=
    Localization.essSurj_mapArrow (quasiIsomorphisms' B).Q (quasiIsomorphisms' B)
  have : (degreeZeroCohomologyOnHomotopy' B).IsHomological :=
    degreeZeroHomologyOnHomotopy_isHomological B
  exact Functor.isHomological_of_localization (quasiIsomorphisms' B).Q
    (degreeZeroCohomologyOnLocalization' B)
    (degreeZeroCohomologyOnHomotopy' B) (degreeZeroCohomologyOnLocalizationIso' B)

/-- Degree-`q` cohomology on `D(B)`. -/
def dH (q : ℤ) : derivedCategory' B ⥤ ModuleCat.{u} k :=
  shiftFunctor (derivedCategory' B) q ⋙ degreeZeroCohomologyOnLocalization' B

instance (q : ℤ) : (dH B q).PreservesZeroMorphisms := by
  dsimp only [dH]; infer_instance

/-- On a dg module, degree-`q` cohomology in `D(B)` is the cohomology of the complex. -/
def dHIso (q : ℤ) : toDerivedCategory' B ⋙ dH B q ≅
    forgetToCochainComplex B ⋙
      HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) q :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (toHomotopyCategory B)
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (((quasiIsomorphisms' B).Q.commShiftIso q).symm)
          (degreeZeroCohomologyOnLocalization' B) ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (shiftFunctor (HomotopyCategory B) q)
          (degreeZeroCohomologyOnLocalizationIso' B)) ≪≫
    homologyShiftFactorsIso B q

variable {B}

lemma isZero_dH_iff (M : DifferentialGradedModule.{u, u, u} B) (q : ℤ) :
    IsZero ((dH B q).obj ((toDerivedCategory' B).obj M)) ↔
      M.toCochainComplex.ExactAt q := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact ((dHIso B q).app M).isZero_iff

lemma isIso_dH_map_iff {M N : DifferentialGradedModule.{u, u, u} B} (f : M ⟶ N) (q : ℤ) :
    IsIso ((dH B q).map ((toDerivedCategory' B).map f)) ↔
      QuasiIsoAt ((forgetToCochainComplex B).map f) q := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact NatIso.isIso_map_iff (dHIso B q) f

/-- A dg module representing an object of `D(B)`. -/
abbrev rep (X : derivedCategory' B) : DifferentialGradedModule.{u, u, u} B :=
  ((quasiIsomorphisms' B).Q.objPreimage X).as

/-- The representing dg module is isomorphic to the object. -/
def repIso (X : derivedCategory' B) : (toDerivedCategory' B).obj (rep X) ≅ X :=
  (quasiIsomorphisms' B).Q.objObjPreimageIso X

/-- An object of `D(B)` with vanishing cohomology is zero. -/
lemma isZero_of_forall_isZero_dH (X : derivedCategory' B) (h : ∀ q, IsZero ((dH B q).obj X)) :
    IsZero X := by
  let M := ((quasiIsomorphisms' B).Q.objPreimage X).as
  let e : (toDerivedCategory' B).obj M ≅ X := (quasiIsomorphisms' B).Q.objObjPreimageIso X
  refine IsZero.of_iso ?_ e.symm
  have hmem : (acyclic' B) ((toHomotopyCategory B).obj M) := fun q ↦
    (isZero_dH_iff M q).1 (IsZero.of_iso (h q) ((dH B q).mapIso e))
  rw [← localization_kernel_eq_acyclic' B] at hmem
  exact hmem

end Cohomology

/-! ### Long exact sequences and truncation triangles -/

section Triangles

variable {B : DifferentialGradedAlgebra.{u, u} k}

attribute [local instance] Functor.ShiftSequence.tautological

/-- In a distinguished triangle, `H^q` of the third object vanishes when `H^q` of the first map
is onto and `H^{q+1}` of the first map is injective. -/
lemma isZero_dH_obj₃ (T : Triangle (derivedCategory' B)) (hT : T ∈ distTriang _) (q : ℤ)
    (h₁ : Epi ((dH B q).map T.mor₁)) (h₂ : Mono ((dH B (q + 1)).map T.mor₁)) :
    IsZero ((dH B q).obj T.obj₃) := by
  let F := degreeZeroCohomologyOnLocalization' B
  have hg : (F.shift q).map T.mor₂ = 0 := (F.homologySequence_epi_shift_map_mor₁_iff T hT q).1 h₁
  have hδ : F.homologySequenceδ T q (q + 1) rfl = 0 :=
    (F.homologySequence_mono_shift_map_mor₁_iff T hT q (q + 1) rfl).1 h₂
  exact (F.homologySequence_exact₃ T hT q (q + 1) rfl).isZero_X₂ hg hδ

/-- In a distinguished triangle, `H^q` of the second map is invertible when `H^q` and `H^{q+1}`
of the first object vanish. -/
lemma isIso_dH_mor₂ (T : Triangle (derivedCategory' B)) (hT : T ∈ distTriang _) (q : ℤ)
    (h₁ : IsZero ((dH B q).obj T.obj₁)) (h₂ : IsZero ((dH B (q + 1)).obj T.obj₁)) :
    IsIso ((dH B q).map T.mor₂) := by
  let F := degreeZeroCohomologyOnLocalization' B
  have hm : Mono ((F.shift q).map T.mor₂) :=
    (F.homologySequence_mono_shift_map_mor₂_iff T hT q).2 (h₁.eq_of_src _ _)
  have he : Epi ((F.shift q).map T.mor₂) :=
    (F.homologySequence_epi_shift_map_mor₂_iff T hT q (q + 1) rfl).2 (h₂.eq_of_tgt _ _)
  have : Mono ((dH B q).map T.mor₂) := hm
  have : Epi ((dH B q).map T.mor₂) := he
  exact isIso_of_mono_of_epi _

variable (hB : IsConnective B)

/-- The cone of `τ_{≤ n} M ⟶ M` has no cohomology in degrees `≤ n`, and `M` maps onto its
cohomology isomorphically in degrees `> n`. -/
lemma dH_truncCone (M : DifferentialGradedModule.{u, u, u} B) (n : ℤ)
    {C : derivedCategory' B} (g : (toDerivedCategory' B).obj M ⟶ C)
    (h : C ⟶ ((toDerivedCategory' B).obj (smartTrunc M n hB))⟦(1 : ℤ)⟧)
    (hT : Triangle.mk ((toDerivedCategory' B).map (smartTruncIncl M n hB)) g h ∈ distTriang _) :
    (∀ q ≤ n, IsZero ((dH B q).obj C)) ∧ (∀ q, n < q → IsIso ((dH B q).map g)) := by
  have hiso : ∀ q ≤ n, IsIso ((dH B q).map ((toDerivedCategory' B).map
      (smartTruncIncl M n hB))) := fun q hq ↦
    (isIso_dH_map_iff (smartTruncIncl M n hB) q).2 (quasiIsoAt_smartTruncIncl_of_le M n hB hq)
  have hzero : ∀ q, n < q → IsZero ((dH B q).obj ((toDerivedCategory' B).obj
      (smartTrunc M n hB))) := fun q hq ↦
    (isZero_dH_iff _ q).2 (exactAt_smartTrunc_of_lt M n hB hq)
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ isIso_dH_mor₂ _ hT q (hzero q hq) (hzero (q + 1) (by omega))⟩
  refine isZero_dH_obj₃ _ hT q (by have := hiso q hq; exact (inferInstance : Epi
    ((dH B q).map ((toDerivedCategory' B).map (smartTruncIncl M n hB))))) ?_
  by_cases hq' : q + 1 ≤ n
  · have := hiso (q + 1) hq'
    exact (inferInstance : Mono
      ((dH B (q + 1)).map ((toDerivedCategory' B).map (smartTruncIncl M n hB))))
  · exact ⟨fun _ _ _ ↦ (hzero (q + 1) (by omega)).eq_of_tgt _ _⟩

end Triangles

/-! ### The truncations of a module form a system with colimit the module -/

section Telescope

variable {B : DifferentialGradedAlgebra.{u, u} k} (hB : IsConnective B)
  (M : DifferentialGradedModule.{u, u, u} B)

lemma smartTruncPiece_mono {n m : ℤ} (h : n ≤ m) (i : ℤ) :
    smartTruncPiece M n i ≤ smartTruncPiece M m i := by
  intro x hx
  unfold smartTruncPiece at hx ⊢
  by_cases h1 : i < n
  · simp only [h1, ↓reduceIte] at hx
    simp only [show i < m by omega, ↓reduceIte]
    exact hx
  · by_cases h2 : i = n
    · subst h2
      simp only [lt_irrefl, ↓reduceIte] at hx
      by_cases h3 : i < m
      · simp only [h3, ↓reduceIte]; exact hx.1
      · have : i = m := by omega
        subst this
        simpa using hx
    · simp only [h1, h2, ↓reduceIte] at hx
      have hx0 : x = 0 := hx
      rw [hx0]; exact Submodule.zero_mem _

lemma smartTruncSubmodule_mono {n m : ℤ} (h : n ≤ m) :
    smartTruncSubmodule M n ≤ smartTruncSubmodule M m :=
  fun _ hx i ↦ smartTruncPiece_mono M h i (hx i)

lemma mem_smartTruncSubmodule_of_lt {n i : ℤ} (h : i < n) {x : M.M} (hx : x ∈ M.grading i) :
    x ∈ smartTruncSubmodule M n := by
  refine mem_smartTruncSubmodule_of_mem_piece M n (i := i) ?_
  unfold smartTruncPiece
  simp only [h, ↓reduceIte]
  exact hx

/-- Every element of `M` lies in some truncation `τ_{≤ n} M` with `n ≥ 0`. -/
lemma exists_mem_smartTruncSubmodule (x : M.M) : ∃ n : ℕ, x ∈ smartTruncSubmodule M n := by
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | @homogeneous i x =>
    exact ⟨(i + 1).toNat, mem_smartTruncSubmodule_of_lt M (by omega) x.2⟩
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    exact ⟨max n m, Submodule.add_mem _
      (smartTruncSubmodule_mono M (by exact_mod_cast le_max_left n m) hn)
      (smartTruncSubmodule_mono M (by exact_mod_cast le_max_right n m) hm)⟩

/-- The inclusion `τ_{≤ n} M ⟶ τ_{≤ m} M` for `n ≤ m`. -/
def smartTruncMap {n m : ℤ} (h : n ≤ m) : smartTrunc M n hB ⟶ smartTrunc M m hB where
  toFun := Submodule.inclusion (smartTruncSubmodule_mono M h)
  map_smul := fun _ _ ↦ rfl
  map_grading := fun i _ hx ↦ smartTruncPiece_mono M h i hx
  map_d := rfl

@[simp]
lemma smartTruncMap_val {n m : ℤ} (h : n ≤ m) (x : (smartTrunc M n hB).M) :
    ((smartTruncMap hB M h).toFun x).1 = x.1 := rfl

@[simp]
lemma smartTruncIncl_val {n : ℤ} (x : (smartTrunc M n hB).M) :
    (smartTruncIncl M n hB).toFun x = x.1 := rfl

/-- The system `n ↦ τ_{≤ n} M` over `ℕ`. -/
def truncSystem : ℕ ⥤ DifferentialGradedModule.{u, u, u} B where
  obj n := smartTrunc M n hB
  map f := smartTruncMap hB M (by exact_mod_cast leOfHom f)
  map_id _ := Hom.ext rfl
  map_comp _ _ := Hom.ext rfl

/-- The cocone of the inclusions `τ_{≤ n} M ⟶ M`. -/
def truncCocone : Cocone (truncSystem hB M) where
  pt := M
  ι := { app n := smartTruncIncl M n hB
         naturality _ _ _ := Hom.ext rfl }

variable {hB M}

/-- The homogeneous elements of degree `i` lie in `τ_{≤ n(i)} M`, `n(i) = (i + 1).toNat`. -/
def gradingToTrunc (hB : IsConnective B) (i : ℤ) : M.grading i →ₗ[k] (smartTrunc M ((i + 1).toNat : ℕ) hB).M :=
  LinearMap.codRestrict _ (M.grading i).subtype
    (fun x ↦ mem_smartTruncSubmodule_of_lt M (by omega) x.2)

/-- The map out of `M` attached to a cocone on the truncations. -/
def truncDescLin (c : Cocone (truncSystem hB M)) : M.M →ₗ[k] c.pt.M :=
  DirectSum.toModule k ℤ c.pt.M (fun i ↦ (c.ι.app ((i + 1).toNat)).toFun ∘ₗ gradingToTrunc hB i) ∘ₗ
    (DirectSum.decomposeLinearEquiv M.grading).toLinearMap

lemma cocone_app_val (c : Cocone (truncSystem hB M)) {n m : ℕ}
    (x : (smartTrunc M n hB).M) (y : (smartTrunc M m hB).M) (hxy : x.1 = y.1) :
    (c.ι.app n).toFun x = (c.ι.app m).toFun y := by
  have hn := c.w (homOfLE (le_max_left n m))
  have hm := c.w (homOfLE (le_max_right n m))
  have h1 : (c.ι.app n).toFun x = (c.ι.app (max n m)).toFun
      ((smartTruncMap hB M (by exact_mod_cast le_max_left n m)).toFun x) := by
    rw [← hn]; rfl
  have h2 : (c.ι.app m).toFun y = (c.ι.app (max n m)).toFun
      ((smartTruncMap hB M (by exact_mod_cast le_max_right n m)).toFun y) := by
    rw [← hm]; rfl
  rw [h1, h2]
  exact congrArg _ (Subtype.ext hxy)

lemma truncDescLin_eq (c : Cocone (truncSystem hB M)) (n : ℕ) (x : (smartTrunc M n hB).M) :
    truncDescLin c x.1 = (c.ι.app n).toFun x := by
  induction x using DirectSum.Decomposition.inductionOn (smartTrunc M n hB).grading with
  | zero =>
    change truncDescLin c 0 = (c.ι.app n).toFun 0
    simp
  | @homogeneous i x =>
    have hxi : x.1.1 ∈ M.grading i := smartTruncPiece_le_grading M n i x.2
    change (DirectSum.toModule k ℤ c.pt.M _) (DirectSum.decompose M.grading x.1.1) = _
    rw [DirectSum.decompose_of_mem M.grading hxi]
    change (DirectSum.toModule k ℤ c.pt.M _) (DirectSum.lof k ℤ (fun i ↦ M.grading i) i
      ⟨x.1.1, hxi⟩) = _
    rw [DirectSum.toModule_lof]
    exact cocone_app_val c _ _ rfl
  | add x y hx hy =>
    change truncDescLin c (x.1 + y.1) = _
    rw [map_add, hx, hy]
    exact ((c.ι.app n).toFun.map_add x y).symm

/-- Every cocone on the truncations factors through `M`. -/
def truncDesc (c : Cocone (truncSystem hB M)) : M ⟶ c.pt where
  toFun := truncDescLin c
  map_smul x a := by
    obtain ⟨n, hn⟩ := exists_mem_smartTruncSubmodule M x
    have hsm : MulOpposite.op a • x ∈ smartTruncSubmodule M n :=
      smartTruncSubmodule_smul_mem M n hB _ hn
    rw [truncDescLin_eq c n ⟨_, hsm⟩, truncDescLin_eq c n ⟨x, hn⟩]
    exact (c.ι.app n).map_smul ⟨x, hn⟩ a
  map_grading i x hx := by
    have h := truncDescLin_eq c ((i + 1).toNat) (gradingToTrunc hB i ⟨x, hx⟩)
    change truncDescLin c x = _ at h
    rw [h]
    exact (c.ι.app _).map_grading i _ (by
      change x ∈ smartTruncPiece M _ i
      unfold smartTruncPiece
      simp only [show i < (((i + 1).toNat : ℕ) : ℤ) by omega, ↓reduceIte]
      exact hx)
  map_d := LinearMap.ext fun x ↦ by
    obtain ⟨n, hn⟩ := exists_mem_smartTruncSubmodule M x
    have hd : M.d x ∈ smartTruncSubmodule M n := smartTruncSubmodule_d_mem M n hn
    change truncDescLin c (M.d x) = c.pt.d (truncDescLin c x)
    rw [truncDescLin_eq c n ⟨_, hd⟩, truncDescLin_eq c n ⟨x, hn⟩]
    exact LinearMap.congr_fun (c.ι.app n).map_d ⟨x, hn⟩

variable (hB M)

/-- `M` is the colimit of its truncations. -/
def isColimitTruncCocone : IsColimit (truncCocone hB M) where
  desc := truncDesc
  fac c n := Hom.ext (LinearMap.ext fun x ↦ truncDescLin_eq c n x)
  uniq c g hg := Hom.ext (LinearMap.ext fun x ↦ by
    obtain ⟨n, hn⟩ := exists_mem_smartTruncSubmodule M x
    change g.toFun x = truncDescLin c x
    rw [truncDescLin_eq c n ⟨x, hn⟩, ← hg n]
    rfl)

end Telescope

/-! ### Objects with cohomology in one degree -/

section Concentrated

variable {B : DifferentialGradedAlgebra.{u, u} k}

/-- The projection of `τ_{≤ N} M` onto its top cohomology is a quasi-isomorphism in degree
`N`. -/
theorem quasiIsoAt_smartTruncProj {A₀ : Type u} [Ring A₀] [Algebra k A₀] (hB : IsConnective B)
    (π : B.Hom (DifferentialGradedAlgebra.degreeZero k A₀)) (hπ : IsH0Quotient π)
    (M : DifferentialGradedModule.{u, u, u} B) (N : ℤ) :
    QuasiIsoAt ((forgetToCochainComplex B).map (smartTruncProj hB π hπ M N)) N := by
  have hnext : N + 1 = (ComplexShape.up ℤ).next N := (ComplexShape.next_eq' _ rfl).symm
  have hprev : (ComplexShape.up ℤ).prev N + 1 = N := by
    rw [ComplexShape.prev_eq' _ (show (N - 1) + 1 = N by omega)]; omega
  rw [quasiIsoAt_iff, ShortComplex.quasiIso_iff_of_zeros']
  · constructor
    · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
      intro y
      constructor
      · intro hy
        have hy' : smartTruncProjLin hB M N y.1 = 0 := congrArg Subtype.val hy
        have hyN : y.1.1 ∈ M.grading N := smartTruncPiece_le_grading M N N y.2
        change Submodule.Quotient.mk _ = 0 at hy'
        rw [Submodule.Quotient.mk_eq_zero] at hy'
        obtain ⟨w, hw, hdw⟩ := hy'
        rw [DirectSum.decompose_of_mem_same M.grading hyN] at hdw
        have hp : (ComplexShape.up ℤ).prev N = N - 1 := by omega
        have hwp : w ∈ smartTruncPiece M N ((ComplexShape.up ℤ).prev N) := by
          unfold smartTruncPiece
          simp only [show (ComplexShape.up ℤ).prev N < N by omega, ↓reduceIte]
          rw [hp]; exact hw
        refine ⟨⟨⟨w, mem_smartTruncSubmodule_of_mem_piece M N hwp⟩, hwp⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        exact (congrArg Subtype.val (toCochainComplex_d_val (smartTrunc M N hB) hprev _)).trans hdw
      · rintro ⟨w, rfl⟩
        apply Subtype.ext
        change smartTruncProjLin hB M N _ = 0
        change Submodule.Quotient.mk _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        have hval := toCochainComplex_d_val (smartTrunc M N hB) hprev w
        have key : ∀ (i : ℤ) (v : M.M), v ∈ M.grading i → i = N - 1 → v ∈ M.grading (N - 1) :=
          fun i v h hi ↦ hi ▸ h
        have hwm : w.1.1 ∈ M.grading (N - 1) :=
          key _ _ (smartTruncPiece_le_grading M N _ w.2) (by omega)
        refine ⟨w.1.1, hwm, ?_⟩
        have hdN : M.d w.1.1 ∈ M.grading N := by
          have := M.d_mem _ _ hwm
          rwa [show N - 1 + 1 = N by omega] at this
        have e : ∀ z : M.M, z = M.d w.1.1 →
            M.d w.1.1 = (DirectSum.decompose M.grading z N : M.M) := by
          intro z hz; subst hz; rw [DirectSum.decompose_of_mem_same M.grading hdN]
        exact e _ (congrArg Subtype.val hval)
    · rw [ModuleCat.epi_iff_surjective]
      intro z
      obtain ⟨⟨⟨x, hx⟩, hdx⟩, hz⟩ := Submodule.Quotient.mk_surjective _ z.1
      have hxp : x ∈ smartTruncPiece M N N := by
        unfold smartTruncPiece
        simp only [lt_irrefl N, ↓reduceIte]
        exact ⟨hx, hdx⟩
      refine ⟨⟨⟨x, mem_smartTruncSubmodule_of_mem_piece M N hxp⟩, hxp⟩, ?_⟩
      apply Subtype.ext
      refine Eq.trans ?_ hz
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1
      apply Subtype.ext; apply Subtype.ext
      exact DirectSum.decompose_of_mem_same M.grading hx
  · ext y
    apply Subtype.ext; apply Subtype.ext
    have hz : ∀ z : (smartTrunc M N hB).grading ((ComplexShape.up ℤ).next N),
        (z.1.1 : M.M) = 0 := fun z ↦ by
      have h := z.2
      change z.1.1 ∈ smartTruncPiece M N _ at h
      unfold smartTruncPiece at h
      simp only [show ¬ (ComplexShape.up ℤ).next N < N by omega,
        show (ComplexShape.up ℤ).next N ≠ N by omega, ↓reduceIte] at h
      exact h
    exact (hz _).trans rfl
  · ext y
    apply Subtype.ext
    exact (toCochainComplex_d_val (restrictScalars π (topCohomDGModule hB π hπ M N)) hprev y)
  · ext y
    apply Subtype.ext
    exact (toCochainComplex_d_val (restrictScalars π (topCohomDGModule hB π hπ M N)) hnext y)

lemma exactAt_of_grading_eq_bot (H : DifferentialGradedModule.{u, u, u} B) {q : ℤ}
    (hq : H.grading q = ⊥) : H.toCochainComplex.ExactAt q := by
  rw [exactAt_toCochainComplex_iff]
  intro x hx _
  rw [hq, Submodule.mem_bot] at hx
  exact ⟨0, Submodule.zero_mem _, by rw [map_zero, hx]⟩

/-- **An object with cohomology only in degree `0` is a dg module concentrated in degree `0`.**
It is the top cohomology of the truncation `τ_{≤ 0}` of a representative. -/
theorem exists_concentrated (hB : IsConnective B) (X : derivedCategory' B)
    (hX : ∀ q ≠ 0, IsZero ((dH B q).obj X)) :
    ∃ H : DifferentialGradedModule.{u, u, u} B, (∀ q ≠ 0, H.grading q = ⊥) ∧
      Nonempty ((toDerivedCategory' B).obj H ≅ X) := by
  let M := rep X
  let e := repIso X
  have hM : ∀ q ≠ 0, M.toCochainComplex.ExactAt q := fun q hq ↦
    (isZero_dH_iff M q).1 (IsZero.of_iso (hX q hq) ((dH B q).mapIso e))
  let π := H0Alg.quotHom B hB
  have hπ := isH0Quotient_h0QuotHom B hB
  let H := restrictScalars π (topCohomDGModule hB π hπ M 0)
  have hH : ∀ q ≠ 0, H.grading q = ⊥ := fun q hq ↦ by
    change (if q = 0 then ⊤ else ⊥) = ⊥
    simp only [hq, ↓reduceIte]
    rfl
  have hincl : IsIso ((toDerivedCategory' B).map (smartTruncIncl M 0 hB)) :=
    (isIso_q_map_toHomotopyCategory_map_iff B _).2
      (quasiIso_smartTruncIncl M 0 hB fun q hq ↦ hM q (by omega))
  have hproj : IsIso ((toDerivedCategory' B).map (smartTruncProj hB π hπ M 0)) := by
    refine (isIso_q_map_toHomotopyCategory_map_iff B _).2 ((quasiIso_iff _).2 fun q ↦ ?_)
    by_cases hq : q = 0
    · subst hq; exact quasiIsoAt_smartTruncProj hB π hπ M 0
    · have h₁ : (smartTrunc M 0 hB).toCochainComplex.ExactAt q := by
        rcases lt_or_gt_of_ne hq with hq' | hq'
        · have := quasiIsoAt_smartTruncIncl_of_le M 0 hB hq'.le
          rw [quasiIsoAt_iff_isIso_homologyMap] at this
          rw [HomologicalComplex.exactAt_iff_isZero_homology]
          exact IsZero.of_iso ((hM q hq).isZero_homology)
            (asIso (HomologicalComplex.homologyMap
              ((forgetToCochainComplex B).map (smartTruncIncl M 0 hB)) q))
        · exact exactAt_smartTrunc_of_lt M 0 hB hq'
      rw [quasiIsoAt_iff_isIso_homologyMap]
      exact ⟨⟨0, (h₁.isZero_homology).eq_of_src _ _,
        ((exactAt_of_grading_eq_bot H (hH q hq)).isZero_homology).eq_of_src _ _⟩⟩
  exact ⟨H, hH, ⟨(asIso ((toDerivedCategory' B).map (smartTruncProj hB π hπ M 0))).symm ≪≫
    asIso ((toDerivedCategory' B).map (smartTruncIncl M 0 hB)) ≪≫ e⟩⟩

end Concentrated

/-! ### Bounded objects -/

section Generation

variable {B L : DifferentialGradedAlgebra.{u, u} k} (hB : IsConnective B)
  (r : derivedCategory' L ⥤ derivedCategory' B) [r.CommShift ℤ] [r.IsTriangulated] [r.Full]
  (S : ObjectProperty (derivedCategory' B)) [S.IsTriangulated] [S.IsClosedUnderIsomorphisms]

/-- The hypotheses of the truncation argument: `S` is stable under `τ_{≤ n}`, and its dg
modules concentrated in degree `0` lie in the essential image of `r`. -/
structure TruncationData : Prop where
  trunc : ∀ (M : DifferentialGradedModule.{u, u, u} B) (n : ℤ),
    S ((toDerivedCategory' B).obj M) → S ((toDerivedCategory' B).obj (smartTrunc M n hB))
  heart : ∀ H : DifferentialGradedModule.{u, u, u} B, (∀ q ≠ 0, H.grading q = ⊥) →
    S ((toDerivedCategory' B).obj H) → r.essImage ((toDerivedCategory' B).obj H)

variable {hB r S}

/-- Objects of `S` with cohomology in a single degree lie in the essential image of `r`. -/
theorem TruncationData.heart' (hD : TruncationData hB r S) (X : derivedCategory' B) (a : ℤ)
    (hX : S X) (hq : ∀ q, q ≠ a → IsZero ((dH B q).obj X)) : r.essImage X := by
  have hY : S (X⟦a⟧) := S.le_shift a X hX
  obtain ⟨H, hH, ⟨e⟩⟩ := exists_concentrated hB (X⟦a⟧) (fun q hq' ↦
    IsZero.of_iso (hq (a + q) (by omega)) ((degreeZeroCohomologyOnLocalization' B).mapIso
      ((shiftFunctorAdd' (derivedCategory' B) a q (a + q) rfl).app X).symm))
  have h := hD.heart H hH (S.prop_of_iso e.symm hY)
  have h' : r.essImage (X⟦a⟧) := r.essImage.prop_of_iso e h
  exact r.essImage.prop_of_iso ((shiftFunctorCompIsoId (derivedCategory' B) a (-a)
    (add_neg_cancel a)).app X) (r.essImage.le_shift (-a) _ h')

/-- Objects of `S` with cohomology in `[a, a + m]` lie in the essential image of `r`. -/
theorem mem_essImage_of_bounded (hD : TruncationData hB r S) (a : ℤ) :
    ∀ (m : ℕ) (X : derivedCategory' B), S X →
      (∀ q, (q < a ∨ a + m < q) → IsZero ((dH B q).obj X)) → r.essImage X
  | 0, X, hX, hq => hD.heart' X a hX (fun q hne ↦ hq q (by omega))
  | m + 1, X, hX, hq => by
    let M := rep X
    let e := repIso X
    have hMq : ∀ q, (q < a ∨ a + (m + 1 : ℕ) < q) →
        IsZero ((dH B q).obj ((toDerivedCategory' B).obj M)) := fun q hq' ↦
      IsZero.of_iso (hq q hq') ((dH B q).mapIso e)
    have hM : S ((toDerivedCategory' B).obj M) := S.prop_of_iso e.symm hX
    obtain ⟨C, g, h, hT⟩ := distinguished_cocone_triangle
      ((toDerivedCategory' B).map (smartTruncIncl M (a + m) hB))
    obtain ⟨hC₁, hC₂⟩ := dH_truncCone hB M (a + m) g h hT
    have hτ : S ((toDerivedCategory' B).obj (smartTrunc M (a + m) hB)) := hD.trunc M (a + m) hM
    have hτe : r.essImage ((toDerivedCategory' B).obj (smartTrunc M (a + m) hB)) := by
      refine mem_essImage_of_bounded hD a m _ hτ (fun q hq' ↦ ?_)
      rcases hq' with hq' | hq'
      · have := (isIso_dH_map_iff (smartTruncIncl M (a + m) hB) q).2
          (quasiIsoAt_smartTruncIncl_of_le M (a + m) hB (by omega))
        exact IsZero.of_iso (hMq q (Or.inl hq')) (asIso ((dH B q).map
          ((toDerivedCategory' B).map (smartTruncIncl M (a + m) hB))))
      · exact (isZero_dH_iff _ q).2 (exactAt_smartTrunc_of_lt M (a + m) hB hq')
    have hCS : S C := S.ext_of_isTriangulatedClosed₃ _ hT hτ hM
    have hCe : r.essImage C := by
      refine hD.heart' C (a + m + 1) hCS (fun q hne ↦ ?_)
      by_cases hqm : q ≤ a + m
      · exact hC₁ q hqm
      · have := hC₂ q (by omega)
        exact IsZero.of_iso (hMq q (Or.inr (by omega))) (asIso ((dH B q).map g)).symm
    exact r.essImage.prop_of_iso e (r.essImage.ext_of_isTriangulatedClosed₂ _ hT hτe hCe)

/-- Objects of `S` with cohomology bounded below lie in the essential image of `r`. -/
theorem mem_essImage_of_boundedBelow [PreservesColimitsOfShape (Discrete ℕ) r]
    (hD : TruncationData hB r S) (X : derivedCategory' B) (hX : S X) (a : ℤ)
    (ha : ∀ q < a, IsZero ((dH B q).obj X)) : r.essImage X := by
  let M := rep X
  let e := repIso X
  have hM : S ((toDerivedCategory' B).obj M) := S.prop_of_iso e.symm hX
  have hMq : ∀ q < a, IsZero ((dH B q).obj ((toDerivedCategory' B).obj M)) := fun q hq ↦
    IsZero.of_iso (ha q hq) ((dH B q).mapIso e)
  have hτ : ∀ n : ℕ, r.essImage ((toDerivedCategory' B).obj (smartTrunc M n hB)) := by
    intro n
    refine mem_essImage_of_bounded hD a ((n : ℤ) - a).toNat _ (hD.trunc M n hM) (fun q hq ↦ ?_)
    by_cases hqn : q ≤ n
    · have := (isIso_dH_map_iff (smartTruncIncl M n hB) q).2
        (quasiIsoAt_smartTruncIncl_of_le M n hB hqn)
      exact IsZero.of_iso (hMq q (by omega)) (asIso ((dH B q).map
        ((toDerivedCategory' B).map (smartTruncIncl M n hB))))
    · exact (isZero_dH_iff _ q).2 (exactAt_smartTrunc_of_lt M n hB (by omega))
  let F := truncSystem hB M
  obtain ⟨w, hSE⟩ := shortExact_oneSubShift_piMap F
  obtain ⟨d, -⟩ := exists_deltaFunctorStructure_δ_eq_neg (A := B)
  have hT := d.distinguished hSE
  have : PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) (toDerivedCategory' B) :=
    derivedCategoryQ_preservesCoproducts B (ULift.{u} ℕ)
  have : PreservesColimitsOfShape (Discrete ℕ) (toDerivedCategory' B) :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence (Equiv.ulift.{u, 0})) _
  choose W eW using hτ
  have hsum : r.essImage ((toDerivedCategory' B).obj (∐ F.obj)) :=
    ⟨∐ W, ⟨(PreservesCoproduct.iso r W) ≪≫ Sigma.mapIso (fun n ↦ (eW n).some) ≪≫
      (PreservesCoproduct.iso (toDerivedCategory' B) F.obj).symm⟩⟩
  have h₃ : r.essImage ((toDerivedCategory' B).obj (colimit F)) :=
    r.essImage.ext_of_isTriangulatedClosed₃ _ hT hsum hsum
  exact r.essImage.prop_of_iso ((toDerivedCategory' B).mapIso
    (IsColimit.coconePointUniqueUpToIso (colimit.isColimit F) (isColimitTruncCocone hB M)) ≪≫ e) h₃

/-- An object of `S` with no nonzero map to the essential image of `r` is zero. -/
theorem isZero_of_forall_hom_eq_zero [PreservesColimitsOfShape (Discrete ℕ) r]
    (hD : TruncationData hB r S) (C : derivedCategory' B) (hC : S C)
    (h0 : ∀ (W : derivedCategory' L) (f : C ⟶ r.obj W), f = 0) : IsZero C := by
  refine isZero_of_forall_isZero_dH C (fun q ↦ ?_)
  let M := rep C
  let e := repIso C
  have hM : S ((toDerivedCategory' B).obj M) := S.prop_of_iso e.symm hC
  obtain ⟨C', g, h, hT⟩ := distinguished_cocone_triangle
    ((toDerivedCategory' B).map (smartTruncIncl M (q - 1) hB))
  obtain ⟨hC₁, hC₂⟩ := dH_truncCone hB M (q - 1) g h hT
  have hC'S : S C' := S.ext_of_isTriangulatedClosed₃ _ hT (hD.trunc M (q - 1) hM) hM
  obtain ⟨W, ⟨eW⟩⟩ := mem_essImage_of_boundedBelow hD C' hC'S q (fun p hp ↦ hC₁ p (by omega))
  have hg : g = 0 := by
    have := h0 W (e.inv ≫ g ≫ eW.inv)
    simpa using this
  have := hC₂ q (by omega)
  have hmono : Mono (0 : (dH B q).obj ((toDerivedCategory' B).obj M) ⟶ (dH B q).obj C') := by
    rw [← Functor.map_zero (dH B q), ← hg]
    infer_instance
  exact IsZero.of_iso (IsZero.of_mono_zero ((dH B q).obj ((toDerivedCategory' B).obj M))
    ((dH B q).obj C')) ((dH B q).mapIso e).symm

/-- **The truncation criterion.** Let `l ⊣ r` with `r` fully faithful and both functors
triangulated. If `S` contains the image of `r` and satisfies the truncation hypotheses, then
`S` is contained in the essential image of `r`. -/
theorem mem_essImage_of_adjunction [PreservesColimitsOfShape (Discrete ℕ) r] [r.Faithful]
    (hD : TruncationData hB r S) (l : derivedCategory' B ⥤ derivedCategory' L)
    [l.CommShift ℤ] [l.IsTriangulated] (adj : l ⊣ r) (hSr : ∀ W, S (r.obj W))
    (X : derivedCategory' B) (hX : S X) : r.essImage X := by
  rw [← adj.isIso_unit_app_iff_mem_essImage]
  obtain ⟨C, g, h, hT⟩ := distinguished_cocone_triangle (adj.unit.app X)
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 ?_
  have hlη : IsIso (l.map (adj.unit.app X)) := by
    have : IsIso (l.map (adj.unit.app X) ≫ adj.counit.app (l.obj X)) := by
      rw [adj.left_triangle_components X]; exact IsIso.id _
    exact IsIso.of_isIso_comp_right _ (adj.counit.app (l.obj X))
  have hlC : IsZero (l.obj C) :=
    (Triangle.isZero₃_iff_isIso₁ _ (l.map_distinguished _ hT)).2 hlη
  refine isZero_of_forall_hom_eq_zero hD C
    (S.ext_of_isTriangulatedClosed₃ _ hT hX (hSr _)) (fun W f ↦ ?_)
  have : (adj.homEquiv C W).symm f = 0 := hlC.eq_of_src _ _
  rw [← (adj.homEquiv C W).apply_symm_apply f, this, Adjunction.homEquiv_unit, Functor.map_zero,
    comp_zero]

end Generation

end GorensteinSymmetry.Part4
