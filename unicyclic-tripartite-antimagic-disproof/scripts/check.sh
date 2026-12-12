#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
lean_bin="${LEAN_BIN:-lean}"
lean_version=$("$lean_bin" --version)
[[ "$lean_version" == *"version 4.36.0"* && "$lean_version" == *"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"* ]] || {
    printf '%s\n' "Unexpected pinned Lean version: $lean_version" >&2
    exit 1
}
build="$(mktemp -d)"
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
for module in Lower Witness Disproof Bounds ThreeLeaves SmallGraph; do
    "$lean_bin" -DwarningAsError=true -o "$build/$module.olean" "$module.lean"
done
"$lean_bin" -DwarningAsError=true Audit.lean
python3 scripts/replay.py
python3 scripts/replay_threshold.py
