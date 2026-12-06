#!/bin/sh
set -eu
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
c++ -O3 -std=c++17 scripts/cutfast.cpp -o "$d/filter"
for c in 1976 1978; do
 "$d/filter" "$c" > "$d/$c.txt" 2> "$d/$c.summary"
 diff -u "certificates/$c.summary" "$d/$c.summary"
 python3 -B - "$c" "$d/$c.txt" <<'PY'
import hashlib,sys
from pathlib import Path
c,path=sys.argv[1:]
d=hashlib.sha256(Path(path).read_bytes()).hexdigest()
assert d==Path(f'certificates/{c}.sha256').read_text().strip()
PY
 cat "$d/$c.summary"
done
