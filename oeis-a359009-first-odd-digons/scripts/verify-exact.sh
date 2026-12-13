#!/usr/bin/env bash
# Exact independent replay. This does not invoke Lean or rely on a checked .olean.
set -euo pipefail
cd "$(dirname "$0")"
certs=../certificates
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -O3 -std=c++20 -Wall -Wextra -Werror audit-separators-integer.cpp -o "$tmp/integer-scan"
node make-certified-vertices.js > "$tmp/coordinates"
expect_exit() {
  local expected=$1 code=0
  shift
  "$@" >/dev/null 2>&1 || code=$?
  if [[ "$code" != "$expected" ]]; then
    printf 'Input negative test: expected exit %s, got %s.\n' "$expected" "$code" >&2
    return 1
  fi
}
cat "$tmp/coordinates" > "$tmp/trailing-coordinates"
printf 'unexpected-token\n' >> "$tmp/trailing-coordinates"
expect_exit 2 "$tmp/integer-scan" "$tmp/coordinates" 3junk 3
expect_exit 5 "$tmp/integer-scan" "$tmp/trailing-coordinates" 3 3
echo 'PASS: malformed replay endpoints and trailing coordinate tokens are rejected.'
"$tmp/integer-scan" "$tmp/coordinates" 3 235 > "$tmp/INTEGER_REPLAY.log"
cmp "$certs/INTEGER_REPLAY.log" "$tmp/INTEGER_REPLAY.log"
python3 -B verify-integer-count.py "$tmp/INTEGER_REPLAY.log"
node certify-crescent.js 235 0 2 97 219 > "$tmp/crescents.jsonl"
node certify-crescent.js 235 0 2 18 140 >> "$tmp/crescents.jsonl"
cmp "$certs/crescents.jsonl" "$tmp/crescents.jsonl"
python3 -B generate-phase-brackets.py "$tmp/brackets"
python3 -B generate-coordinate-tapes.py "$tmp/brackets" > "$tmp/coords.json"
python3 -B cap-box-proposals.py "$tmp/coords.json" > "$tmp/CAP_BOX_PROPOSALS.json"
cmp "$certs/CAP_BOX_PROPOSALS.json" "$tmp/CAP_BOX_PROPOSALS.json"
python3 -B cap-anchor-proposals.py "$tmp/CAP_BOX_PROPOSALS.json"
python3 -B verify-cap-records.py "$tmp/CAP_BOX_PROPOSALS.json" "$tmp/crescents.jsonl"
echo 'PASS: complete exact arithmetic replay and both exceptional cap witnesses'
