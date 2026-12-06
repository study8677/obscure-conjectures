#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
python3 -B scripts/check.py 1978 certificates > "$tmp"
python3 -B - "$tmp" <<'PY'
import hashlib,sys
from pathlib import Path
text=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(text).hexdigest()==Path('certificates/residual.sha256').read_text().strip()
PY
cat "$tmp"
