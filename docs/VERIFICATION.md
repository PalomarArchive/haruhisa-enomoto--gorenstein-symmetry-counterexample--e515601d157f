# Verifying the comparison

The comparison selects exactly
`GorensteinSymmetry.Challenge.allFieldsRefutation`. The [statement](../GorensteinSymmetry/Statement.lean)
uses three Mathlib imports. The [Challenge](../Challenge.lean) copies this statement
and adds one intentional theorem hole. The [Solution](../Solution.lean) imports
the proof library and supplies the proof under the same name. The two modules
are compiled separately. The [configuration](../comparator.json) permits only
`propext`, `Classical.choice` and `Quot.sound`.

## Local procedure

Use a fresh Git checkout on Linux with Elan, Git, Python 3, uv and Bubblewrap.
Run as an unprivileged user with user namespaces enabled. The project toolchain
is selected by `lean-toolchain`. Install the additional checker toolchain without
changing that file.

```sh
elan toolchain install leanprover/lean4:v4.37.0-rc1
elan toolchain install leanprover/lean4:v4.37.0-rc2
uv run --no-project python scripts/check-lean-sources.py
uv run --no-project python scripts/generate_challenge.py --check
lake exe cache get
lake build GorensteinSymmetry Challenge Solution
uv run --no-project python scripts/audit_axioms.py
uv run --no-project python scripts/scan_axioms.py
./scripts/verify-comparator.sh
```

* The source check looks for regular UTF-8 Lean files using the module system
  and at most 10,000 physical lines each. The generation check compares
  `Challenge.lean` with its expected text without rewriting it.
* The focused audit evaluates the 13 queries in [AxiomAudit.lean](../scripts/AxiomAudit.lean)
  with proof bodies available. The [full scan](../scripts/scan_axioms.py) checks
  every declaration from the library and Solution, verifies that the imported
  modules include all library sources, and traverses references from the proof
  and from all project declarations. It rejects a project axiom, an import of
  Challenge, an unexpected axiom or unsafe code in the solution proof.
  For a per-declaration trace set `GSC_TRACE=1` on the scan command.
* [verify-comparator.sh](../scripts/verify-comparator.sh) uses a temporary
  configuration to add two independent checkers to Lake's default kernel.
  It verifies the digest of `con-ron` supplied by Lean 4.37.0-rc2, following
  [Palomar's checker pin](https://github.com/PalomarRegistry/PalomarSubmission/blob/44e9b92236abf993fa0e97c7d01046bd661a8d61/checker-revisions.json).
  NanoDa, Lean, Lake and the exporter come from the project toolchain.
  The script requires all three to accept. It leaves `comparator.json` unchanged.

## Independent replay of saved exports

The [verification record](../verification/README.md) describes the actual local
run. To inspect the stages separately, reproduce the exports below in the
built checkout. The order of the targets comes from the pinned verifier's
`comparator_export_targets` and the project's Lake primitive list.

```bash
targets=(Quot Quot.mk Quot.lift Quot.ind
         GorensteinSymmetry.Challenge.allFieldsRefutation
         propext Quot.sound Classical.choice
         Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
         Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList
         Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam
         semiOutParam outParam)
out=$(mktemp -d)
for m in Challenge Solution; do
  lake env leanexport "$m" -- "${targets[@]}" > "$out/$m.ndjson"
done
sha256sum "$out"/*.ndjson
lake comparator --json --challenge-from-export "$out/Challenge.ndjson" \
  --solution-from-export "$out/Solution.ndjson"
```

That last command checks statement agreement, axiom use and the Lean kernel
on the supplied exports. The separate independent kernel checks in the local
record used the same Solution export. For a combined rerun from source use
the script above.

## Hosted preflight

The [manual workflow](../.github/workflows/palomar-preflight.yml) calls the
[pinned Palomar verification pipeline](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61)
in full mode. It requires a public standalone GitHub repository. Its declaration
of responsibility is for the author or maintainer. A hosted preflight exercises
the registry's own preparation, isolation and resource limits. A local check
cannot certify that run. Preflight does not submit a result for registration.
