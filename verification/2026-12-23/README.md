# Local verification of Theorem A on 23 December 2026

The source revision is `9fbc25a2bff40a4f7b00b2c1f12e1892bc0922f6`
of this standalone repository. This record adds verification evidence.
The [input hashes](SHA256SUMS) identify the files that fix the statement,
comparison, build and provenance. Run `sha256sum -c verification/2026-12-23/SHA256SUMS`
from the project root.

The comparison concerns [Hexagon 2612.01488v1, Theorem A](https://hexagonmath.org/2612.01488v1).
The comparator selects
`GorensteinSymmetry.Challenge.allFieldsRefutation`. No hosted preflight,
editorial review or submission took place in this round.

## Checks

| Check | Local result |
| --- | --- |
| Source layout | All 331 Lean sources in the source revision passed the Palomar scan and Lean's module header parser. The largest file had 2,872 physical lines. |
| Challenge synchronization | Passed, 46 lines and 1,805 bytes. |
| Dependency provenance | The verifier accepted the canonical Mathlib revision and its eight pinned dependencies. The tenth package, Stacks, is used by the proof only. |
| Independent Challenge | All 3,748 imported modules came from the Lean toolchain or the approved Mathlib closure. The verifier reported no untrusted sources. Recompiling without the project or Stacks in the import path produced the same export byte for byte. |
| Project build | `lake build GorensteinSymmetry Challenge Solution` completed 10,388 jobs. |
| Axiom queries | All [13 declarations](axioms.txt) used only `propext`, `Classical.choice` and `Quot.sound`. |
| Full scan | [22,668 declarations](scan.txt) from the proof library and Solution. No project axiom, import of Challenge or forbidden axiom. |
| Statement consequences | [The Lean check](Endpoint.lean) derives nontriviality, the usual right action, cyclic Ext witnesses and invariance under universe enlargement. [Axiom output](endpoint.txt) |
| Lake comparator | Accepted in 590 seconds. Statement comparison, axiom check and Lean kernel replay all succeeded. |
| con-ron | [Accepted 69,962 declaration records](con-ron.txt) in verified mode with two workers in 130 seconds. |
| NanoDa | Accepted with four threads and the default stack in 140 seconds, exit 0. |
| Metadata and license | The Palomar loader and v0.4 schema accepted `formalization.yaml`. The pipeline's Licensee detector identified Apache-2.0. |

## What was built

The project started with no project build artifacts and with cached dependencies.
The first build took 427 seconds with `LEAN_NUM_THREADS=8`. It emitted
159 linter and deprecation warnings in the proof library and one warning
for the intentional theorem hole in the Challenge. Removing two trailing
spaces in `CohomologyRep.lean`, rebuilding and exporting again produced the
same Solution bytes. The axiom checks were repeated after that edit.

In a separate checkout with the same manifest and Mathlib dependency cache,
we built the 102 directly imported Stacks targets without a Stacks build cache.
All 465 resulting public `.olean` files matched the ones in the project build
byte for byte.

The scan followed constants through their types and proof bodies. The proof
of Theorem A reaches 17,105 local constants and 8,456 Stacks constants.
Every local module contributing declarations is reached. Four other modules
only collect imports, namely the root module, `Part1.QuiverAndK`,
`Part1.LineOperators` and `Part23.DiagonalResolution`.
The comparison counts declaration records in the export, which can each
represent an inductive group. The scan counts constants in Lean's environment.

## Replay

The [verification guide](../../docs/VERIFICATION.md) gives commands for
generating the two exports and repeating the checks. This run used
[PalomarSubmission 44e9b92](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61)
for the target list, dependency rules and checker selection. Lake, Lean and
NanoDa came from Lean `v4.37.0-rc1`. The `con-ron` executable from
`v4.37.0-rc2` matched the pinned SHA-256 digest
`ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de`.

| Export | Bytes | SHA-256 |
| --- | ---: | --- |
| Challenge | 99,913,480 | `1227a620579ec19bfed2c9dbb60faa9b6014d2be7c7c629f86951ac92cd20568` |
| Solution | 999,479,750 | `a1689dc0030de7b379209b437488174c66b2b5177a8e560e67152dac79d07080` |

Lake compared the saved exports. The two additional checkers ran in separate
Bubblewrap sandboxes on the same read-only Solution bytes. Each replay had
a separate 30 GiB memory limit. These local settings differ from the hosted
workflow's aggregate limits. The [Lake report](comparator-report.json) covers
the saved-export comparison. The build, exports, external kernels and
source checks were run separately. The local wrapper also passed a small
positive control and rejected a proof using `sorryAx`.

To repeat the extra statement check after building Solution, run
`lake env lean verification/2026-12-23/Endpoint.lean`. To see the axiom
dependencies of its proof bodies, use a non-module input.

```sh
{
  sed -e '1d' -e 's/^public import/import/' -e '/^@\[expose\] public section/d' verification/2026-12-23/Endpoint.lean
  echo '#print axioms GorensteinSymmetry.Challenge.allFieldsRefutation'
  echo '#print axioms GSCAudit.ordinary'
  echo '#print axioms GSCAudit.larger'
} | lake env lean -j1 --stdin
```
