module

public import GorensteinSymmetry.Part4.DirectedAlgebra

/-! # Finite directed dg algebras are proper, Serre and silting

The derived endomorphisms of the regular module are the cohomology of the algebra,
so a finite-dimensional dg algebra is proper. For a finite directed algebra the
simple modules lie in the thick closures of the regular module and of the dual
bimodule, so these two thick closures agree. This gives compactness of the dual
bimodule and the Serre equivalence. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k]

section Proper

variable (C : DifferentialGradedAlgebra.{u, u} k)

/-- The degree-`n` cocycles of a dg algebra, as a subspace. -/
def cocycleSub (n : ℤ) : Submodule k C.A where
  carrier := {a | a ∈ C.grading n ∧ C.d a = 0}
  add_mem' ha hb := ⟨Submodule.add_mem _ ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨Submodule.zero_mem _, map_zero _⟩
  smul_mem' c a ha := ⟨Submodule.smul_mem _ c ha.1, by rw [map_smul, ha.2, smul_zero]⟩

/-- A cocycle as a cocycle of the library. -/
def toCocycle {n : ℤ} (a : cocycleSub C n) : C.Cocycle n := ⟨⟨a.1, a.2.1⟩, a.2.2⟩

/-- The regular object of the derived category. -/
abbrev regObj : derivedCategory' C := (toDerivedCategory' C).obj (regularModule C)

/-- The class in the derived category of left multiplication by a cocycle. -/
def cocycleToHom (n : ℤ) : cocycleSub C n →ₗ[k] (regObj C ⟶ (regObj C)⟦n⟧) where
  toFun a := (toDerivedCategory' C).map (regularCocycleHom C n (toCocycle C a)) ≫
    (regularShiftCompare C n).hom
  map_add' a b := by
    have : regularCocycleHom C n (toCocycle C (a + b)) =
        regularCocycleHom C n (toCocycle C a) + regularCocycleHom C n (toCocycle C b) := by
      apply Hom.ext
      apply LinearMap.ext
      intro x
      rw [Hom.hom_add_toFun, LinearMap.add_apply, regularCocycleHom_toFun,
        regularCocycleHom_toFun, regularCocycleHom_toFun]
      change ((a + b : cocycleSub C n) : C.A) * x = (a : C.A) * x + (b : C.A) * x
      rw [Submodule.coe_add, add_mul]
    rw [this, Functor.map_add, Preadditive.add_comp]
  map_smul' c a := by
    have : regularCocycleHom C n (toCocycle C (c • a)) =
        c • regularCocycleHom C n (toCocycle C a) := by
      apply Hom.ext
      apply LinearMap.ext
      intro x
      rw [Hom.smul_toFun, LinearMap.smul_apply, regularCocycleHom_toFun,
        regularCocycleHom_toFun]
      change ((c • a : cocycleSub C n) : C.A) * x = c • ((a : C.A) * x)
      rw [Submodule.coe_smul, smul_mul_assoc]
    rw [this, Functor.map_smul, Linear.smul_comp]
    rfl

lemma cocycleToHom_surjective (n : ℤ) : Function.Surjective (cocycleToHom C n) := by
  intro f
  obtain ⟨x, hx⟩ := (cohomologyEquivDerivedShiftHom C n).surjective f
  induction x using Quotient.inductionOn with
  | h a =>
    refine ⟨⟨a.1.1, a.1.2, a.2⟩, ?_⟩
    rw [← hx]
    simp only [cohomologyEquivDerivedShiftHom, Equiv.trans_apply, Iso.homCongr_apply,
      Iso.refl_inv, Category.id_comp]
    rfl

instance finiteDimensional_hom_regObj [FiniteDimensional k C.A] (n : ℤ) :
    FiniteDimensional k (regObj C ⟶ (regObj C)⟦n⟧) :=
  Module.Finite.of_surjective _ (cocycleToHom_surjective C n)

lemma subsingleton_hom_regObj_of_bot {n : ℤ} (hn : C.grading n = ⊥) :
    Subsingleton (regObj C ⟶ (regObj C)⟦n⟧) := by
  have : Subsingleton (cocycleSub C n) := ⟨fun a b ↦ Subtype.ext (by
    have ha : (a : C.A) = 0 := by have := a.2.1; rw [hn] at this; exact this
    have hb : (b : C.A) = 0 := by have := b.2.1; rw [hn] at this; exact this
    rw [ha, hb])⟩
  exact (cocycleToHom_surjective C n).subsingleton

lemma exists_grading_bound [FiniteDimensional k C.A] :
    ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) < |n| → C.grading n = ⊥ := by
  classical
  have hind : iSupIndep C.grading := (DirectSum.Decomposition.isInternal C.grading).submodule_iSupIndep
  let _ := hind.fintypeNeBotOfFiniteDimensional
  refine ⟨Finset.univ.sup (fun i : {n : ℤ // C.grading n ≠ ⊥} ↦ (i.1).natAbs), fun n hn ↦ ?_⟩
  by_contra h
  have hle := Finset.le_sup (f := fun i : {n : ℤ // C.grading n ≠ ⊥} ↦ (i.1).natAbs)
    (Finset.mem_univ ⟨n, h⟩)
  simp only at hle
  have habs : ((n.natAbs : ℕ) : ℤ) = |n| := Int.natCast_natAbs n
  omega

/-- **A finite-dimensional dg algebra is proper.** -/
theorem compactHomProper_of_finiteDimensional [FiniteDimensional k C.A] :
    Part5.CompactHomProper k C := by
  let G : ObjectProperty (derivedCategory' C) := ObjectProperty.ofObj (fun _ : Unit ↦ regObj C)
  refine Part5.compactHomProper_of_generators k C G
    (Part5.isCompactObject_le_thickObj_regular k C) ?_ ?_
  · rintro _ _ ⟨⟨⟩⟩ ⟨⟨⟩⟩ n
    exact finiteDimensional_hom_regObj C n
  · rintro _ _ ⟨⟨⟩⟩ ⟨⟨⟩⟩
    obtain ⟨N, hN⟩ := exists_grading_bound C
    exact ⟨N, fun n hn ↦ subsingleton_hom_regObj_of_bot C (hN n hn)⟩

/-- **A connective dg algebra has a silting regular module.** -/
lemma silting_of_connective (hC : ∀ n : ℤ, 0 < n → C.grading n = ⊥) (i : ℤ) (hi : 0 < i) :
    Subsingleton (regObj C ⟶ (regObj C)⟦i⟧) :=
  subsingleton_hom_regObj_of_bot C (hC i hi)

end Proper

section Serre

variable {C : DifferentialGradedAlgebra.{u, u} k} (D : DirectedStructure C)
include D

lemma DirectedStructure.finiteDimensional_dualMod : FiniteDimensional k (dualMod C).M := by
  have := D.findim
  let ι : (dualMod C).M →ₗ[k] Module.Dual k C.A :=
    { toFun := Part5.KDual.dualFun
      map_add' := Part5.KDual.dualFun_add
      map_smul' := Part5.KDual.dualFun_smul }
  exact Module.Finite.of_injective ι Part5.KDual.dualFun_injective

/-- The dual bimodule lies in the thick closure of the regular module. -/
theorem DirectedStructure.dual_mem_thick_regular :
    Part5.thickObj k (regObj C) ((toDerivedCategory' C).obj (dualMod C)) := by
  have := D.finiteDimensional_dualMod
  refine D.prop_of_finiteDimensional _ (fun _ ↦ True) (fun v _ ↦ ?_) (dualMod C)
    (fun _ _ ↦ trivial)
  exact D.prop_simple_of_regular _ (ObjectProperty.le_triangEnvelope _ _ ⟨⟨⟩⟩) v

/-- The regular module lies in the thick closure of the dual bimodule. -/
theorem DirectedStructure.regular_mem_thick_dual :
    Part5.thickObj k ((toDerivedCategory' C).obj (dualMod C)) (regObj C) := by
  have := D.findim
  refine D.prop_of_finiteDimensional _ (fun _ ↦ True) (fun v _ ↦ ?_) (regularModule C)
    (fun _ _ ↦ trivial)
  exact D.prop_simple_of_dual _ (ObjectProperty.le_triangEnvelope _ _ ⟨⟨⟩⟩) v

/-- **The dual bimodule of a finite directed dg algebra is compact.** -/
theorem DirectedStructure.isCompactObject_dualMod :
    IsCompactObject.{u} ((toDerivedCategory' C).obj (dualMod C)) :=
  Part5.isCompactObject_of_mem_thickObj k (isCompactObject_q_regularModule C)
    D.dual_mem_thick_regular

/-- **A finite directed dg algebra has a Serre equivalence on compact objects.** -/
theorem DirectedStructure.hasCompactSerreEquiv : Part5.HasCompactSerreEquiv k C := by
  have := D.findim
  let S := (Part5.rightSerreFunctor k C).obj (regObj C)
  let G : ObjectProperty (derivedCategory' C) := ObjectProperty.ofObj (fun _ : Unit ↦ S)
  refine Part5.hasCompactSerreEquiv_of_essSurj_generators k C
    (compactHomProper_of_finiteDimensional C).1 D.isCompactObject_dualMod G ?_ ?_
  · have hS : G.triangEnvelope ((toDerivedCategory' C).obj (dualMod C)) :=
      G.triangEnvelope.prop_of_iso
        (DifferentialGraded.Bimodule.derivedTensorRegularIso (Part5.dualBimodule k C))
        (ObjectProperty.le_triangEnvelope _ _ ⟨⟨⟩⟩)
    have h1 : Part5.thickObj k ((toDerivedCategory' C).obj (dualMod C)) ≤ G.triangEnvelope :=
      (ObjectProperty.triangEnvelope_le_iff _).mpr (by rintro _ ⟨⟨⟩⟩; exact hS)
    have h2 : Part5.thickObj k (regObj C) ≤ G.triangEnvelope :=
      (ObjectProperty.triangEnvelope_le_iff _).mpr (by
        rintro _ ⟨⟨⟩⟩; exact h1 _ D.regular_mem_thick_dual)
    exact (Part5.isCompactObject_le_thickObj_regular k C).trans h2
  · rintro _ ⟨⟨⟩⟩
    exact ⟨regObj C, isCompactObject_q_regularModule C, ⟨Iso.refl _⟩⟩

end Serre

end GorensteinSymmetry.Part4
