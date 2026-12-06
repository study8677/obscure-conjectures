#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [[ -z "${LEAN_BIN:-}" ]]; then LEAN_BIN=$(command -v lean); fi
python3 -BS scripts/extract_verified_sources.py "$tmp/src"
python3 -BS scripts/build_and_audit_olean.py "$tmp/src" "$tmp/work" --lean "$LEAN_BIN" --jobs 3 | tee "$tmp/compiled.txt"
python3 -BS scripts/audit_exact_sources.py "$tmp/src" "$tmp/work" --lean "$LEAN_BIN" --jobs 4 | tee "$tmp/source.txt"
{ grep '^PASS_COMPILED:' "$tmp/compiled.txt"; grep '^PASS_SOURCE:' "$tmp/source.txt"; } | diff -u certificates/lean.txt -
python3 -BS scripts/summarize_lean.py "$tmp/compiled.txt" "$tmp/source.txt" | diff -u certificates/module-counts.json -
