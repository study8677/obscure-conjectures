#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
r=$(pwd)
d=$(mktemp -d "${TMPDIR:-$r}/cut1966-replay.XXXXXXXX")
trap 'rm -rf "$d"' EXIT
ledger=${1-}
if [ -n "$ledger" ] && [[ "$ledger" != /* ]]; then ledger="$r/$ledger"; fi
if [ -z "$ledger" ]; then
 jobs=${JOBS:-2}
 [[ "$jobs" =~ ^[1-9][0-9]*$ ]]
 c++ -O3 -std=c++17 scripts/cutfast_balanced.cpp -o "$d/cut"
 # Use two-way ranges by default; gzip the generated runs to avoid storing all runs twice.
 for ((start=0;start<jobs;start+=2)); do
   pids=()
   for ((i=start;i<start+2&&i<jobs;i++)); do
     ("$d/cut" 1966 "$i" "$jobs" 2>"$d/$i.summary" | gzip -1n > "$d/$i.rows.gz") &
     pids+=("$!")
   done
   for pid in "${pids[@]}"; do wait "$pid"; done
 done
 : > "$d/hist"
 for ((i=0;i<jobs;i++)); do gzip -dc "$d/$i.rows.gz" >> "$d/hist"; done
 python3 -B scripts/merge_summary.py "$d"/*.summary > "$d/summary"
 diff -u certificates/screen.txt "$d/summary"
 ledger=$d/hist
fi
test "$(sha256sum "$ledger" | cut -d' ' -f1)" = "$(cat certificates/hist.sha256)"
python3 -B scripts/check.py 1966 "$ledger" certificates > "$d/out"
gzip -dc certificates/exact.txt.gz > "$d/expected"
diff -u "$d/expected" "$d/out"
head -1 "$d/out"
python3 -B scripts/deferred.py 1966 > "$d/deferred"
diff -u certificates/deferred.txt "$d/deferred"
