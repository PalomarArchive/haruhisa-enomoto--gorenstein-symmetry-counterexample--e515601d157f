# From Theorem A to the Lean proof

The [paper](https://hexagonmath.org/2612.01488v1) starts with a criterion
and constructs its inputs in later sections. The Lean library numbers the
parts in construction order. The table is a reading guide for the proof of
Theorem A. Each row identifies a step used in the proof, without asserting a
separate formalization of every numbered result in that section.

| Hexagon v1 | What the Lean proof uses | Entry points |
| --- | --- | --- |
| Theorem A, introduction and end of Section 7 | For each field, one finite-dimensional algebra with opposite finiteness behavior on its two sides | [Statement](../GorensteinSymmetry/Statement.lean), [MainTheorems](../GorensteinSymmetry/MainTheorems.lean), [Solution](../Solution.lean) |
| Sections 6–7 | The seventeen-vertex presentation, image recognition, path conditions and the identities on the recovered assignment | [RelationOperators](../GorensteinSymmetry/Part1/RelationOperators.lean), [OrdinaryAssignmentIdentities](../GorensteinSymmetry/Part1/OrdinaryAssignmentIdentities.lean), [RelationPullbackProof](../GorensteinSymmetry/Part23/RelationPullbackProof.lean) |
| Section 4 | Diagonal bimodule, substitution and the criterion for full faithfulness | [DiagonalCells](../GorensteinSymmetry/Part23/DiagonalCells.lean), [MatrixSubstitution](../GorensteinSymmetry/Part23/MatrixSubstitution.lean) |
| Section 5 | Eliminate the projective discrepancy and extend the substitution to a fully faithful functor | [BlockElimination](../GorensteinSymmetry/Part23/BlockElimination.lean), [FinalAlgebraFF](../GorensteinSymmetry/Part23/FinalAlgebraFF.lean), [FinalAlgebraData](../GorensteinSymmetry/Part23/FinalAlgebraData.lean) |
| Section 3 | Three layers, localization, bimodule correction and the omitted object | [WindowPath](../GorensteinSymmetry/Part4/WindowPath.lean), [CorrSystemBuild](../GorensteinSymmetry/Part4/CorrSystemBuild.lean), [CorrectionAssembly](../GorensteinSymmetry/Part4/CorrectionAssembly.lean), [FinalAssembly](../GorensteinSymmetry/Part4/FinalAssembly.lean) |
| Section 2 | Gluing, universal extensions and passage to the ordinary algebra | [ArrowGluing](../GorensteinSymmetry/Part5/ArrowGluing.lean), [UniversalExtension](../GorensteinSymmetry/Part5/UniversalExtension.lean), [TiltingToCounterexample](../GorensteinSymmetry/Part5/TiltingToCounterexample.lean), [DualRegularDimension](../GorensteinSymmetry/Ordinary/DualRegularDimension.lean) |

## How the hypotheses are discharged

The three lines after `intro k _` in [the final proof](../GorensteinSymmetry/MainTheorems.lean)
give a short way to trace the dependencies.

1. `Part23.relationBlockData_nonempty` constructs the data for the chosen field.
   The proof uses a split projective cycle map, a projective surjection onto the
   stabilized module of identities and the block elimination.
2. `Part4.corrSystem` supplies the initial state and each correction step.
   `Part4.nonempty_part4Output_of_corrSystem` iterates the step and verifies
   the conditions used by gluing, including the missing object.
3. `Part5.hasCounterexample_of_part4Output` produces the algebra and both
   conclusions for the same algebra. The [proof guide](proofs/ASYMMETRY.md)
   describes how to track the side of each module.

## Differences in presentation

The Lean proof solves the matrix cocycle equations by dimension shifting at
the last vertex in [RelativeBar](../GorensteinSymmetry/Part1/RelativeBar.lean).
It implements the correction in Section 3 using actual maps of differential
graded modules. [StepTarget](../GorensteinSymmetry/Part4/StepTarget.lean)
constructs strict data. [StepCylinder](../GorensteinSymmetry/Part4/StepCylinder.lean)
and [ThetaStep](../GorensteinSymmetry/Part4/ThetaStep.lean) keep the comparison
after changing the bimodule. These choices affect the proof and leave the
field and both conclusions of Theorem A unchanged.
