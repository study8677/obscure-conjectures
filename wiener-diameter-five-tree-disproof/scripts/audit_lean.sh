#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
lean_bin="${LEAN_BIN:-lean}"
version="$("$lean_bin" --version)"
[[ "$version" == *"version 4.36.0"* && "$version" == *"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"* ]] || {
  printf 'Wrong pinned Lean toolchain: %s\n' "$version" >&2
  exit 1
}
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
export LEAN_PATH="$tmp"
mods=(GraphDistance Counterexample TreeCenter TreeLayout FiniteSums TreeCounts TreeUpper Statement TreeAttainment)
for mod in "${mods[@]}"; do
    if grep -nE '\b(sorry|admit|axiom|native_decide)\b|Lean\.ofReduceBool' "$mod.lean"; then
      printf 'Forbidden token in %s.lean\n' "$mod" >&2
      exit 1
    fi
    "$lean_bin" -DwarningAsError=true -o "$tmp/$mod.olean" "$mod.lean"
done
"$lean_bin" -DwarningAsError=true Audit.lean
