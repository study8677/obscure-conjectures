#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean_bin="${LEAN:-lean}"
"$lean_bin" --version | tee /dev/stderr | grep -Eq '^Lean \(version 4\.36\.0,'
t="$(mktemp)";trap 'rm -f "$t"' EXIT
"$lean_bin" -DwarningAsError=true ExactCertificateCore.lean | tee "$t"
grep -Eq '^Recursively audited [0-9]+ local declarations\.$' "$t"
python3 scripts/certificate_fixtures.py
