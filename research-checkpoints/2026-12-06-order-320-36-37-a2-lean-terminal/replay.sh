#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
LEAN_BIN=${LEAN_BIN:-lean}
version=$("$LEAN_BIN" --version)
[[ "$version" =~ version\ 4\.36\.0, ]]
if grep -Eq '\b(sorry|admit|native_decide|Lean\.ofReduceBool|axiom)\b' Terminal.lean; then
  echo 'Forbidden proof token in Terminal.lean' >&2
  exit 1
fi
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
printf 'import Lean\n' >"$t/Terminal.lean"
cat Terminal.lean scripts/AxiomAudit.inc >>"$t/Terminal.lean"
{
  printf 'Lean 4.36.0, warnings as errors\n'
  "$LEAN_BIN" -DwarningAsError=true "$t/Terminal.lean"
} >"$t/result"
if [[ $# -eq 0 ]]; then cmp certificates/replay.txt "$t/result"; fi
cat "$t/result"
