module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # The Gorenstein symmetry conjecture over arbitrary fields

This file states the all-fields refutation of the Gorenstein symmetry conjecture
using Mathlib definitions only. For every field `k`, there exists a
finite-dimensional associative unital `k`-algebra `A` whose left regular module
`_A A` has finite injective dimension while its right regular module `A_A`
(represented as the left regular module over `Aᵐᵒᵖ`) has infinite injective
dimension. -/

@[expose] public section

open CategoryTheory
open scoped MulOpposite

namespace GorensteinSymmetry

universe u

/-- There exists a finite-dimensional associative unital `k`-algebra `A` whose left
regular module has finite injective dimension and whose right regular module (as a
left `Aᵐᵒᵖ`-module) has infinite injective dimension. -/
def HasCounterexample (k : Type u) [Field k] : Prop :=
  ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : FiniteDimensional k A),
    (∃ n : ℕ, HasInjectiveDimensionLE (ModuleCat.of A A) n) ∧
    (∀ n : ℕ, ¬ HasInjectiveDimensionLE (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) n)

/-- The Gorenstein symmetry conjecture fails over every field. -/
def AllFieldsRefutation : Prop :=
  ∀ (k : Type u) [Field k], HasCounterexample k

end GorensteinSymmetry
