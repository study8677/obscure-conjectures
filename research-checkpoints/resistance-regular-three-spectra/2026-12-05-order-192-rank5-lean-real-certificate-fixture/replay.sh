#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
small="$own/../2026-12-05-order-192-rank5-small-partitions"
compact="$own/../2026-12-05-order-192-degree29-first-batches"
scope="$own/../2026-12-05-order-192-rank5-secondpair-104"
core="$own/../2026-12-05-order-192-rank5-lean-rational-certificate-core"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
lean_bin="${LEAN:-lean}"
"$lean_bin" --version | tee /dev/stderr | grep -Eq '^Lean \(version 4\.36\.0,'
(cd "$scope";sha256sum -c ARCHIVE.sha256)
cp "$base/gram_frames.cpp" "$t/gram_frames.cpp"
(cd "$t";patch -s < "$scope/second-pair.patch")
g++ -O3 -std=c++17 "$t/gram_frames.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$small/short_dual_conditional_keep.cpp" -o "$t/short"
"$t/gram" 192_21_22_5 1 1 0 0 4 4 2>"$t/g.log" | "$t/short" 61 60 keep 2>"$t/s.log" > "$t/rows"
grep -Eq 'bases 2174$' "$t/g.log"
grep -Eq '^2174 rows, 1920 closed' "$t/s.log"
awk -F '\t' '$1==1400{print}' "$t/rows" > "$t/row"
zstd -dc "$scope/certificates.jsonl.zst" | grep '^\[1400,' > "$t/proof"
PYTHONPATH="$base:$compact:$small/scripts" python3 "$own/scripts/to_lean.py" "$t/row" "$t/proof" > "$t/FixtureData.lean"
cmp "$t/FixtureData.lean" FixtureData.lean
cp "$core/ExactCertificateCore.lean" "$t"
(cd "$t";"$lean_bin" -DwarningAsError=true -o ExactCertificateCore.olean ExactCertificateCore.lean)
(cd "$t";"$lean_bin" -DwarningAsError=true -o FixtureData.olean FixtureData.lean)
LEAN_PATH="$t" "$lean_bin" -DwarningAsError=true CheckFixture.lean
