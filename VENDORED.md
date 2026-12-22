# Stacks material adapted in the proof library

The proof uses [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/tree/0fda22615cc667db43a1f335ab21abba659c976e)
at commit `0fda22615cc667db43a1f335ab21abba659c976e` under its
[Apache 2.0 license](https://github.com/AxiomMath/Stacks/blob/0fda22615cc667db43a1f335ab21abba659c976e/LICENSE).
The two local modules below avoid imports that fail against this project's
Mathlib revision. Both are used only on the proof side. The machine-readable
inventory is [module-origins.json](verification/module-origins.json).

| Local module | Upstream files | Changes |
|---|---|---|
| [InternalHomTensorIso](GorensteinSymmetry/DG/InternalHomTensorIso.lean) | [InternalHomTensorIso](https://github.com/AxiomMath/Stacks/blob/0fda22615cc667db43a1f335ab21abba659c976e/StacksFrontier/Algebra/DifferentialGraded/Module/InternalHomTensorIso.lean) | Use the shared regular module test for the internal Hom comparison and adjust imports. |
| [TensorComparison](GorensteinSymmetry/DG/TensorComparison.lean) | [DerivedTensorQuasiIsoDevissage](https://github.com/AxiomMath/Stacks/blob/0fda22615cc667db43a1f335ab21abba659c976e/StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorQuasiIsoDevissage.lean), [BimoduleFlipBalance](https://github.com/AxiomMath/Stacks/blob/0fda22615cc667db43a1f335ab21abba659c976e/StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleFlipBalance.lean) | Retain the left action identity and the tensor comparison for left orthogonal modules. Prove invariance under quasi-isomorphism using naturality on the regular module and a single dévissage argument. |
