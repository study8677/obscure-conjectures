#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
if [[ ! -v LEAN_BIN ]]; then LEAN_BIN=lean; fi
version=$("$LEAN_BIN" --version)
[[ "$version" =~ version\ 4\.36\.0, ]]
if grep -Eq '\b(sorry|admit|native_decide|Lean\.ofReduceBool|axiom)\b' StarIncidence.lean; then
  echo 'Forbidden proof token' >&2
  exit 1
fi
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
printf 'import Lean\n' >"$t/StarIncidence.lean"
cat StarIncidence.lean scripts/AxiomAudit.inc >>"$t/StarIncidence.lean"
{
  printf 'Lean 4.36.0, warnings as errors\n'
  "$LEAN_BIN" -DwarningAsError=true "$t/StarIncidence.lean"
} >"$t/result"
if [[ $# -eq 0 ]]; then cmp certificates/replay.txt "$t/result"; fi
cat "$t/result"
