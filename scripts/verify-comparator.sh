#!/usr/bin/env bash
# Local replay for the versions in lean-toolchain and the preflight workflow.
# The registry prepares its own trusted exports and runs each kernel separately.
set -euo pipefail
cd "$(dirname "$0")/.."
command -v bwrap >/dev/null
prefix=$(lean --print-prefix)
checker="$(lean +leanprover/lean4:v4.37.0-rc2 --print-prefix)/bin/con-ron"
# PalomarSubmission/checker-revisions.json specifies this binary for 4.37.0-rc1.
echo "ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de  $checker" | sha256sum -c -
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
# Keep the submitted comparator.json free of external kernel settings.
python3 - "$tmp/config.json" "$checker" "$prefix/bin/nanoda_bin" <<'PY'
import json
from pathlib import Path
import sys

config = json.loads(Path("comparator.json").read_text())
if {"enable_nanoda", "external_kernels"} & config.keys():
    sys.exit("Unexpected local kernel setting in comparator.json")
config["external_kernels"] = {
    "con-ron": [sys.argv[2], "--jobs=2", "--verified"],
    "nanoda": [sys.argv[3]],
}
Path(sys.argv[1]).write_text(json.dumps(config))
PY
lake comparator --config "$tmp/config.json"
