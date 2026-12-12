#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
LE="${LEAN_BIN:-lean}"
expected=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
cd "$here"
version="$("$LE" --version)"
case "$version" in
  *"version 4.36.0"*"commit $expected"*) ;;
  *) printf 'Unexpected Lean: %s\n' "$version" >&2; exit 1 ;;
esac
p="$(command -v "$LE")"
LE="$(cd "$(dirname "$p")" && pwd)/$(basename "$p")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$here/"{DivisorFold,Rows,RawRows,Pulse,Audit}.lean "$here/lean-toolchain" "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp"
for m in DivisorFold Rows RawRows Pulse; do
  if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide)([^[:alnum:]_]|$)|Lean\.ofReduceBool' "$m.lean"; then
    printf 'Forbidden construct in %s\n' "$m" >&2; exit 1
  fi
  "$LE" -DwarningAsError=true -o "$m.olean" "$m.lean"
done
"$LE" -DwarningAsError=true Audit.lean
printf '%s\n' "$version"
