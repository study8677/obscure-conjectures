#!/usr/bin/env bash
# Standalone verification from an exported source closure; no Lake or Mathlib.
set -euo pipefail
if [[ $# != 2 ]]; then
  echo 'usage: bash verify-standalone-lean.sh <proof-source-dir> <build-resumable.py>' >&2
  exit 2
fi
proof=$(realpath "$1")
build=$(realpath "$2")
lean=${LEAN_BIN:-$(command -v lean)}
lean=$(realpath "$lean")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 -B - "$proof" <<'PYTHON_MANIFEST'
from pathlib import Path
import sys
root = Path(sys.argv[1])
actual = sorted(x.stem for x in root.glob("*.lean") if x.stem != "AuditAllLocal")
if actual != (root / "MODULES.txt").read_text().splitlines():
    raise SystemExit("The proof directory does not match the module manifest.")
PYTHON_MANIFEST
if LC_ALL=C grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide|ofReduceBool)([^[:alnum:]_]|$)|^[[:space:]]*axiom[[:space:]]' "$proof"/*.lean; then
  echo 'Disallowed source token in the standalone closure.' >&2
  exit 5
fi
if [[ "${LEAN_STATIC_ONLY:-0}" == 1 ]]; then
  echo 'PASS (static checks only; Lean kernel was not run)'
  exit 0
fi
# Compile the exact source roots in a fresh directory. Run the audit separately
# so its declaration count is visible, not swallowed by the build driver's log.
roots=()
while IFS= read -r module; do roots+=("$module"); done < <(sed -nE 's/^import ([A-Za-z_][A-Za-z0-9_.]*)$/\1/p' "$proof/AuditAllLocal.lean")
(( ${#roots[@]} > 0 ))
LEAN_JOBS=${LEAN_JOBS:-1} python3 -B "$build" "$proof" "$work/compiled" "$lean" "${roots[@]}"
LEAN_PATH="$work/compiled" "$lean" --root="$proof" -j1 -DwarningAsError=true "$proof/AuditAllLocal.lean"
