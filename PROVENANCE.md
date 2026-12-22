# Provenance

Haruhisa Enomoto chose the problem, directed the development, specified the
formal statement and is responsible for maintaining the Lean project.
[Hexagon v1](https://hexagonmath.org/2612.01488v1) identifies him as contributor.
Its provenance statement and Section 8 describe the AI-led discovery of the
counterexample, simplification and manuscript preparation. The paper credits
GPT-6.3 Astra for the discovery and Gemini 4 Neon for the initial manuscript.

The Lean work began from a five-part account of the seventeen-vertex construction
on 12 December 2026. OpenAI Codex started the project and Claude Opus 5.5 completed
the first proof on 14 December. A separate Codex session checked that revision
against the mathematical statement, including handedness, nontriviality and
universe changes. Codex subsequently simplified the proof and prepared this
release. The earlier review predates those changes. No independent human
review of the Lean development is recorded.

## Lean sources

| Component | Revision | Use |
| --- | --- | --- |
| [Lean](https://github.com/leanprover/lean4/releases/tag/v4.37.0-rc1) | `v4.37.0-rc1` | Compiler, library, Lake and exporter |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/92ac5b105c40dbce136526a6fc8256d5ea58f558) | `92ac5b105c40dbce136526a6fc8256d5ea58f558` | Statement, module categories, homological algebra and proof infrastructure |
| [Stacks](https://github.com/AxiomMath/Stacks/tree/0fda22615cc667db43a1f335ab21abba659c976e) | `0fda22615cc667db43a1f335ab21abba659c976e` | Proof only, including differential graded modules and derived categories |

The [manifest](lake-manifest.json) pins the full dependency graph. The project
uses its own Mathlib pin when building Stacks. [VENDORED.md](VENDORED.md)
identifies the two local adaptations of Stacks and the changes to each.
The Gorenstein symmetry construction is developed here. No claim is made
about priority or the absence of another formalization.

The project uses the [Apache 2.0 license](LICENSE), as do Lean, Mathlib and
the adapted Stacks sources. The [paper](docs/MANUSCRIPT.md) has its own license.
