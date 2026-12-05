#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
s=../2026-12-05-order-198-rank-six-canonical/scripts
t=$(mktemp -d); trap 'rm -r -- "$t"' EXIT
(cd certificates; sha256sum -c SHA256SUMS; cat ledger-* | tar -xf - -C "$t")
g++ -O3 -std=c++17 -Werror=aggressive-loop-optimizations "$s/gram.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$s/check_capacity.cpp" -o "$t/check"
g++ -O3 -std=c++17 ../2026-12-05-order-198-rank-six-negative-high/scripts/cap_codec.cpp -o "$t/codec"
export PYTHONPATH="$(realpath ../2026-12-05-integral-audit-through149/scripts)"
export PYTHONDONTWRITEBYTECODE=1 t
cat > "$t/one" <<'JOB'
#!/usr/bin/env bash
set -euo pipefail
c="$1";a="$2";b="$3";e="$4";n="$5";k="$6"; f="$t/p-$c-$a-$b-$e"
"$t/gram" 198_15_16_6 "$c" "$c" "$a" "$a" "$b" "$b" "$e" "$e" 2>"$f.gen" |
 "$t/check" 6 90 108 2 5 120 3 /dev/stdin <(zstd -dc "$f.cap.zst" | "$t/codec" unpack) 2>"$f.cap" |
 python3 ../2026-12-05-order-198-rank-six-negative-high/scripts/check_tail.py <(zstd -dc "$f.tail.jsonl.zst") "$k"
grep -Fx "198_15_16_6 min determinant 63 bases $n" "$f.gen"
grep -Fx "$n checked, $k kept" "$f.cap"
JOB
chmod +x "$t/one"
xargs -n6 -P "${JOBS:-4}" "$t/one" < certificates/COUNTS.tsv
