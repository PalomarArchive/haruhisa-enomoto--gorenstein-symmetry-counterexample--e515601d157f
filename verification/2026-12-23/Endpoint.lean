module

public import Solution
public import Mathlib.Algebra.Category.ModuleCat.Ext.Baer
public import Mathlib.Algebra.Category.ModuleCat.InjectiveDimension

/-! # Checks of handedness, nontriviality and universe enlargement

These consequences of the Solution use only Mathlib notions in their conclusions.
They are separate from the theorem selected for comparison. -/

@[expose] public section

open CategoryTheory Abelian
open scoped MulOpposite

namespace GSCAudit
universe u v

-- Check the scalar action on R for an arbitrary ring.
theorem right_action {R : Type u} [Ring R] (r x : R) :
    (MulOpposite.op r) • x = x * r := rfl

def unopRegular (R : Type u) [Ring R] : Rᵐᵒᵖ ≃ₗ[Rᵐᵒᵖ] R where
  __ := MulOpposite.opAddEquiv.symm
  map_smul' _ _ := rfl

-- Baer's criterion gives a cyclic test in each positive degree.
theorem cyclicTest {S : Type u} [Ring S] (M : ModuleCat.{u} S) (n : ℕ)
    (bad : ¬ HasInjectiveDimensionLE M n) :
    ∃ I : Ideal S, Nontrivial (Ext.{u} (ModuleCat.of S (S ⧸ I)) M (n + 1)) := by
  by_contra h
  apply bad
  apply ModuleCat.hasInjectiveDimensionLE_of_quotients
  intro I
  have hq := not_nontrivial_iff_subsingleton.mp (fun a ↦ h ⟨I, a⟩)
  let e := (Shrink.linearEquiv S (S ⧸ I)).toModuleIso
  let d := ((extFunctor.{u} (C := ModuleCat.{u} S) (n + 1)).mapIso e.op).app M
  exact @Function.Surjective.subsingleton _ _ _ hq
    (ConcreteCategory.bijective_of_isIso d.hom).surjective

-- The conclusion uses the ordinary right action on R and only Mathlib predicates.
theorem ordinary (k : Type u) [Field k] :
    ∃ (R : Type u) (_ : Ring R) (_ : Algebra k R),
      Module.Finite k R ∧ Nontrivial R ∧ Function.Injective (algebraMap k R) ∧
      (0 ≤ injectiveDimension (ModuleCat.of R R) ∧
       injectiveDimension (ModuleCat.of R R) < ⊤) ∧
      (∃ d : ℕ, ∀ (n : ℕ), d < n → ∀ M : ModuleCat.{u} R,
        Subsingleton (Ext.{u} M (ModuleCat.of R R) n)) ∧
      injectiveDimension (ModuleCat.of Rᵐᵒᵖ R) = ⊤ ∧
      ∀ n : ℕ, ∃ I : Ideal Rᵐᵒᵖ,
        Nontrivial (Ext.{u} (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ I))
          (ModuleCat.of Rᵐᵒᵖ R) (n + 1)) := by
  obtain ⟨R, instR, instAlg, fin, left, right⟩ :=
    GorensteinSymmetry.Challenge.allFieldsRefutation k
  have hr : injectiveDimension (ModuleCat.of Rᵐᵒᵖ R) = ⊤ := by
    rw [← injectiveDimension_eq_of_iso (unopRegular R).toModuleIso]
    by_contra h
    obtain ⟨n, bound⟩ := (injectiveDimension_ne_top_iff _).mp h
    exact right n bound
  have hne : Nontrivial R := by
    by_contra h
    have hz := (ModuleCat.isZero_of_iff_subsingleton (R := Rᵐᵒᵖ)).mpr
      (not_nontrivial_iff_subsingleton.mp h)
    exact bot_ne_top (((injectiveDimension_eq_bot_iff _).mpr hz).symm.trans hr)
  refine ⟨R, instR, instAlg, fin, hne, (algebraMap k R).injective, ⟨?_, ?_⟩, ?_, hr, ?_⟩
  · rw [injectiveDimension_ge_zero_iff, ModuleCat.isZero_of_iff_subsingleton]
    exact not_subsingleton R
  · exact lt_top_iff_ne_top.mpr ((injectiveDimension_ne_top_iff _).mpr left)
  · obtain ⟨d, hd⟩ := left
    exact ⟨d, fun n hn M ↦
      HasInjectiveDimensionLT.subsingleton (ModuleCat.of R R) (d + 1) n hn M⟩
  · intro n
    apply cyclicTest
    exact fun b ↦ (injectiveDimension_ne_top_iff _).mpr ⟨n, b⟩ hr

-- The same regular modules give the same dimensions in any larger module universe.
theorem liftDimension (S : Type u) [Ring S] (M : Type u) [AddCommGroup M] [Module S M] :
    injectiveDimension (ModuleCat.of S (ULift.{v} M)) =
      injectiveDimension (ModuleCat.of S M) :=
  ModuleCat.injectiveDimension_eq_of_linearEquiv
    (M := ModuleCat.of S (ULift.{v} M)) (N := ModuleCat.of S M) ULift.moduleEquiv

theorem larger (k : Type u) [Field k] :
    ∃ (R : Type u) (_ : Ring R) (_ : Algebra k R),
      Module.Finite k R ∧ Nontrivial R ∧
      injectiveDimension (ModuleCat.of R (ULift.{v} R)) < ⊤ ∧
      injectiveDimension (ModuleCat.of Rᵐᵒᵖ (ULift.{v} R)) = ⊤ := by
  obtain ⟨R, instR, instAlg, fin, hne, _, left, _, right, _⟩ := ordinary k
  exact ⟨R, instR, instAlg, fin, hne, (liftDimension R R).trans_lt left.2,
    (liftDimension Rᵐᵒᵖ R).trans right⟩

end GSCAudit
