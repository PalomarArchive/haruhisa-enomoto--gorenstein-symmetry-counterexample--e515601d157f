module

public import GorensteinSymmetry.Part5.DualBimodule
public import StacksFrontier.Algebra.DifferentialGraded.Module.CanonicalDeltaFunctorStacksSign
public import StacksFrontier.Algebra.DifferentialGraded.Module.Subquotient
public import StacksFrontier.Algebra.DifferentialGraded.Module.GradedSubmodule
public import StacksFrontier.Algebra.DifferentialGraded.Module.LongExactSequence
public import Mathlib.CategoryTheory.Abelian.ShortExact

/-! # Short exact sequences of dg modules and thick closures

A short exact sequence of right dg modules, exact on underlying modules, gives a
distinguished triangle in the derived category. Hence a thick subcategory
containing two of its terms contains the third. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k] {C : DifferentialGradedAlgebra.{u, u} k}

/-- A homomorphism of dg modules commutes with taking graded components. -/
lemma dgHom_map_decompose {M N : DifferentialGradedModule.{u, u, u} C} (f : M ⟶ N) (x : M.M)
    (n : ℤ) : f.toFun (DirectSum.decompose M.grading x n : M.M) =
      (DirectSum.decompose N.grading (f.toFun x) n : N.M) :=
  (DirectSum.coe_decompose_apply_map M.grading N.grading f.toFun
    (fun i y hy => f.map_grading i y hy) x n).symm

/-- A homomorphism of dg modules is determined by its values on homogeneous elements. -/
lemma dgHom_ext_of_homogeneous {M N : DifferentialGradedModule.{u, u, u} C} {f g : M ⟶ N}
    (h : ∀ n (x : M.M), x ∈ M.grading n → f.toFun x = g.toFun x) : f = g := by
  apply Hom.ext
  apply LinearMap.ext
  intro x
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero => simp
  | homogeneous x => exact h _ _ x.2
  | add x y hx hy => rw [map_add, map_add, hx, hy]

instance faithful_forgetToCochainComplex : (forgetToCochainComplex.{u, u, u} C).Faithful where
  map_injective {M N} f g hfg := by
    apply dgHom_ext_of_homogeneous
    intro n x hx
    have h := congrArg (fun φ : M.toCochainComplex ⟶ N.toCochainComplex ↦
      (ModuleCat.Hom.hom (HomologicalComplex.Hom.f φ n)) ⟨x, hx⟩) hfg
    exact congrArg Subtype.val h

lemma mono_of_injective_toFun {M N : DifferentialGradedModule.{u, u, u} C} (f : M ⟶ N)
    (hf : Function.Injective f.toFun) : Mono f :=
  ⟨fun g h hgh ↦ Hom.ext (LinearMap.ext fun x ↦ hf (by
    have := congrArg (fun φ : _ ⟶ N ↦ φ.toFun x) hgh
    exact this))⟩

lemma epi_of_surjective_toFun {M N : DifferentialGradedModule.{u, u, u} C} (f : M ⟶ N)
    (hf : Function.Surjective f.toFun) : Epi f :=
  ⟨fun g h hgh ↦ Hom.ext (LinearMap.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := hf y
    exact congrArg (fun φ : M ⟶ _ ↦ φ.toFun x) hgh)⟩

/-- A sequence of dg modules which is short exact on underlying modules is short exact. -/
lemma shortExact_of_toFun {K L M : DifferentialGradedModule.{u, u, u} C} (f : K ⟶ L) (g : L ⟶ M)
    (hf : Function.Injective f.toFun) (hg : Function.Surjective g.toFun)
    (hfg : ∀ y, g.toFun y = 0 ↔ ∃ x, f.toFun x = y) (hzero : f ≫ g = 0) :
    (ShortComplex.mk f g hzero).ShortExact := by
  apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful (forgetToCochainComplex.{u, u, u} C)
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro n
  apply ShortComplex.ShortExact.mk'
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change Function.Exact (f.gradedMap n) (g.gradedMap n)
    intro y
    constructor
    · intro hy
      have hy' : g.toFun (y : L.M) = 0 := congrArg Subtype.val hy
      obtain ⟨x, hx⟩ := (hfg _).mp hy'
      have hxn : x ∈ K.grading n := by
        have hcomp : (DirectSum.decompose K.grading x n : K.M) = x := by
          apply hf
          rw [dgHom_map_decompose, hx, DirectSum.decompose_of_mem_same _ y.2]
        exact hcomp ▸ (DirectSum.decompose K.grading x n).2
      exact ⟨⟨x, hxn⟩, Subtype.ext hx⟩
    · rintro ⟨x, rfl⟩
      apply Subtype.ext
      change g.toFun (f.toFun (x : K.M)) = 0
      exact (hfg _).mpr ⟨_, rfl⟩
  · rw [ModuleCat.mono_iff_injective]
    change Function.Injective (f.gradedMap n)
    intro x y hxy
    exact Subtype.ext (hf (congrArg Subtype.val hxy))
  · rw [ModuleCat.epi_iff_surjective]
    change Function.Surjective (g.gradedMap n)
    intro z
    obtain ⟨y, hy⟩ := hg (z : M.M)
    refine ⟨⟨(DirectSum.decompose L.grading y n : L.M), (DirectSum.decompose L.grading y n).2⟩,
      Subtype.ext ?_⟩
    change g.toFun (DirectSum.decompose L.grading y n : L.M) = (z : M.M)
    rw [dgHom_map_decompose, hy, DirectSum.decompose_of_mem_same _ z.2]

/-- A sequence of dg modules which is short exact on underlying modules gives a distinguished
triangle in the derived category. -/
lemma exists_distTriang_of_toFun {K L M : DifferentialGradedModule.{u, u, u} C} (f : K ⟶ L)
    (g : L ⟶ M) (hf : Function.Injective f.toFun) (hg : Function.Surjective g.toFun)
    (hfg : ∀ y, g.toFun y = 0 ↔ ∃ x, f.toFun x = y) :
    ∃ δ, Triangle.mk ((toDerivedCategory' C).map f) ((toDerivedCategory' C).map g) δ ∈
      distTriang (derivedCategory' C) := by
  have hzero : f ≫ g = 0 :=
    Hom.ext (LinearMap.ext fun x ↦ (hfg _).mpr ⟨x, rfl⟩)
  have hS := shortExact_of_toFun f g hf hg hfg hzero
  obtain ⟨d, -⟩ := exists_deltaFunctorStructure_δ_eq_neg (A := C)
  exact ⟨d.δ hS, d.distinguished hS⟩

section TwoOfThree

variable (P : ObjectProperty (derivedCategory' C)) [P.IsClosedUnderIsomorphisms]
variable {K L M : DifferentialGradedModule.{u, u, u} C} (f : K ⟶ L) (g : L ⟶ M)
  (hf : Function.Injective f.toFun) (hg : Function.Surjective g.toFun)
  (hfg : ∀ y, g.toFun y = 0 ↔ ∃ x, f.toFun x = y)
include hf hg hfg

lemma prop_mid_of_ses [P.IsTriangulatedClosed₂] (hK : P ((toDerivedCategory' C).obj K))
    (hM : P ((toDerivedCategory' C).obj M)) : P ((toDerivedCategory' C).obj L) := by
  obtain ⟨δ, hT⟩ := exists_distTriang_of_toFun f g hf hg hfg
  exact P.ext_of_isTriangulatedClosed₂ _ hT hK hM

lemma prop_right_of_ses [P.IsTriangulatedClosed₃] (hK : P ((toDerivedCategory' C).obj K))
    (hL : P ((toDerivedCategory' C).obj L)) : P ((toDerivedCategory' C).obj M) := by
  obtain ⟨δ, hT⟩ := exists_distTriang_of_toFun f g hf hg hfg
  exact P.ext_of_isTriangulatedClosed₃ _ hT hK hL

lemma prop_left_of_ses [P.IsTriangulatedClosed₁] (hL : P ((toDerivedCategory' C).obj L))
    (hM : P ((toDerivedCategory' C).obj M)) : P ((toDerivedCategory' C).obj K) := by
  obtain ⟨δ, hT⟩ := exists_distTriang_of_toFun f g hf hg hfg
  exact P.ext_of_isTriangulatedClosed₁ _ hT hL hM

end TwoOfThree

end GorensteinSymmetry.Part4
