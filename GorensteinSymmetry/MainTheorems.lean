module

public import GorensteinSymmetry.Part23.FinalAlgebraData
public import GorensteinSymmetry.Part4.CorrSystemBuild
public import GorensteinSymmetry.Part5.ArrowGluing

/-! # Gorenstein asymmetry over every field

Theorem A of [A counterexample to the Gorenstein symmetry conjecture](https://hexagonmath.org/2612.01488v1).
The first three parts produce relation block data over the given field. The correction
system turns these data into the input for gluing, which proves the assertions about the
regular modules of a single ordinary algebra. -/

@[expose] public section

namespace GorensteinSymmetry

universe u

/-- **The Gorenstein symmetry conjecture fails over every field.** -/
theorem allFieldsRefutation : AllFieldsRefutation.{u} := by
  intro k _
  obtain ⟨D⟩ := Part23.relationBlockData_nonempty (k := k)
  obtain ⟨P⟩ := Part4.nonempty_part4Output_of_corrSystem (Part4.corrSystem D)
  exact Part5.hasCounterexample_of_part4Output P

end GorensteinSymmetry
