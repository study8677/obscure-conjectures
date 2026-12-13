#!/usr/bin/env bash
# Re-elaborate the exported headline roots and audit their loaded dependencies.
# This is read-only. It explicitly does not substitute for a cold source build.
set -euo pipefail
if [[ $# != 2 ]]; then
  echo 'usage: bash verify-readonly-audit.sh <proof-source-dir> <checked-lean-object-dir>' >&2
  exit 2
fi
proof=$(realpath "$1")
compiled=$(realpath "$2")
lean=${LEAN_BIN:-$(command -v lean)}
lean=$(realpath "$lean")
[[ "$("$lean" --version)" == *"version 4.36.0"* ]]
[[ "$("$lean" --version)" == *"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"* ]]
run() { LEAN_PATH="$compiled" "$lean" --root="$proof" -j1 -DwarningAsError=true "$1"; }
count=0
while IFS= read -r prefix; do
  run "$proof/$prefix.lean"
  count=$((count+1))
done < <(sed -nE 's/^import ([A-Za-z_][A-Za-z0-9_.]*)$/\1/p' "$proof/AuditAllLocal.lean")
(( count > 0 ))
run "$proof/AuditAllLocal.lean"
printf 'Read-only replay of %s headline roots against precompiled imports. Not a cold build.\n' "$count"
